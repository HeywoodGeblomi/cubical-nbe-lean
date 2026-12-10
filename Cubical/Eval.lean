import Cubical.Builder
/-!
# Layer 2a: evaluation and dimension substitution (`act` = actDim)

* Systems are stored per DNF conjunct; each component is evaluated under that
  conjunct's restriction (substitution `i ↦ 0/1`), so components are always
  well-typed where they live.
* `act σ` re-invokes `evalPApp / evalTransp / evalHComp / evalGlueTy / evalGlue /
  evalUnglue` on stuck forms, so stabilised neutrals wake up when a face becomes ⊤
  or a path dimension hits 0/1.
* `transp` with `φ = ⊤` returns `a0` (trivial-face rule, not regularity). Otherwise it
  inspects the type line at a fresh dimension level and computes on U, Bool, Π, Σ,
  PathP, Glue; it is stuck (`Neu.transp`) only on a neutral line or `hcompU`.
* `hcomp` returns the wall at 1 when a face is ⊤; otherwise computes on Π, Σ,
  PathP, Glue, U (↦ `Val.hcompU`), Bool (literal base with literal-equal walls);
  stuck on neutral types, `hcompU`, and non-literal Bool data.
* Computation rules are written as HOAS templates (`Builder`) with the semantic
  inputs embedded, then evaluated; lines are re-abstracted with `Clos.dimAbs`.
All functions here are `partial` (general recursion through NbE).
-/
namespace Cubical

/-! ## Level bounds (all dimension levels occurring are `< bound`) -/
mutual
partial def bdTm : Tm → Nat
  | .var _ | .univ _ | .bool | .tt | .ff => 0
  | .pi _ a b | .sigma _ a b | .app a b | .pair a b | .ann a b => Nat.max (bdTm a) (bdTm b)
  | .lam _ b | .fst b | .snd b | .plam _ b => bdTm b
  | .pathP _ l a b => lmax [bdTm l, bdTm a, bdTm b]
  | .papp p r => Nat.max (bdTm p) r.bound
  | .transp _ l φ a => lmax [bdTm l, φ.bound, bdTm a]
  | .hcomp a sys u => lmax ([bdTm a, bdTm u] ++ sys.map fun (φ, w) => Nat.max φ.bound (bdTm w))
  | .glueTy a sys => lmax (bdTm a :: sys.map fun (φ, T, w) => lmax [φ.bound, bdTm T, bdTm w])
  | .glue sys a => lmax (bdTm a :: sys.map fun (φ, t) => Nat.max φ.bound (bdTm t))
  | .unglue sys a => lmax (bdTm a :: sys.map fun (φ, T, w) => lmax [φ.bound, bdTm T, bdTm w])
  | .boolElim m t f b => lmax [bdTm m, bdTm t, bdTm f, bdTm b]
  | .val v => bdVal v
partial def bdClos : Clos → Nat
  | .syn env denv b => lmax (bdTm b :: env.map bdVal ++ denv.map Dim.bound)
  | .dimAbs k v => Nat.max (k+1) (bdVal v)
partial def bdVal : Val → Nat
  | .univ _ | .bool | .tt | .ff => 0
  | .pi _ a c | .sigma _ a c => Nat.max (bdVal a) (bdClos c)
  | .lam _ c | .plam c => bdClos c
  | .pair a b => Nat.max (bdVal a) (bdVal b)
  | .pathP l a b => lmax [bdClos l, bdVal a, bdVal b]
  | .glueTy a sys => lmax (bdVal a :: sys.map fun (c, T, w) => lmax [c.bound, bdVal T, bdVal w])
  | .glue sys a => lmax (bdVal a :: sys.map fun (c, t) => Nat.max c.bound (bdVal t))
  | .hcompU _ sys a => lmax (bdVal a :: sys.map fun (c, w) => Nat.max c.bound (bdClos w))
  | .neu n => bdNeu n
partial def bdNeu : Neu → Nat
  | .var _ ty => bdVal ty
  | .app n v => Nat.max (bdNeu n) (bdVal v)
  | .fst n | .snd n => bdNeu n
  | .papp n r => Nat.max (bdNeu n) r.bound
  | .transp l φ a => lmax [bdClos l, φ.bound, bdVal a]
  | .hcomp a sys u => lmax ([bdVal a, bdVal u] ++ sys.map fun (c, w) => Nat.max c.bound (bdClos w))
  | .unglue sys n => lmax (bdNeu n :: sys.map fun (c, T, w) => lmax [c.bound, bdVal T, bdVal w])
  | .boolElim m t f n => lmax [bdClos m, bdVal t, bdVal f, bdNeu n]
end

def DSub.bound (σ : DSub) : Nat := lmax (σ.map fun (k, r) => Nat.max (k+1) r.bound)

/-- Extension of a partial element of a contractible fibre (used by transp Glue):
`hcomp C [ψ ↦ j. (snd contr v) @ j] (fst contr)` where `contr = snd w1 a1'`. -/
def glueExt (partials : List (FB × Bld)) (base1 a1' : Val) (T1 w1 : Val) : Bld :=
  let contr := appB (sndB (vB w1)) (vB a1')
  hcompB (fiberB (vB T1) (vB base1) (fstB (vB w1)) (vB a1'))
    (partials.map fun (x : FB × Bld) => (x.1, fun (j : DB) => pappB (appB (sndB contr) x.2) j))
    (fstB contr)

/-! ## Evaluation -/
mutual
partial def eval (ρ : List Val) (δ : List Dim) : Tm → Val
  | .var i => ρ.getD i default
  | .univ ℓ => .univ ℓ
  | .pi x a b => .pi x (eval ρ δ a) (.syn ρ δ b)
  | .lam x b => .lam x (.syn ρ δ b)
  | .app f a => evalApp (eval ρ δ f) (eval ρ δ a)
  | .sigma x a b => .sigma x (eval ρ δ a) (.syn ρ δ b)
  | .pair a b => .pair (eval ρ δ a) (eval ρ δ b)
  | .fst t => evalFst (eval ρ δ t)
  | .snd t => evalSnd (eval ρ δ t)
  | .pathP _ l a0 a1 => .pathP (.syn ρ δ l) (eval ρ δ a0) (eval ρ δ a1)
  | .plam _ b => .plam (.syn ρ δ b)
  | .papp p r => evalPApp (eval ρ δ p) (evalDimTm δ r)
  | .transp _ l φ a0 => evalTransp (.syn ρ δ l) (evalFaceTm δ φ) (eval ρ δ a0)
  | .hcomp a sys u0 => evalHComp (eval ρ δ a) (evalSysC ρ δ sys) (eval ρ δ u0)
  | .glueTy a sys => evalGlueTy (eval ρ δ a) (evalSysG ρ δ sys)
  | .glue sys a => evalGlue (evalSysV ρ δ sys) (eval ρ δ a)
  | .unglue sys u => evalUnglue (evalSysG ρ δ sys) (eval ρ δ u)
  | .bool => .bool
  | .tt => .tt
  | .ff => .ff
  | .boolElim m t f b => evalBoolElim (.syn ρ δ m) (eval ρ δ t) (eval ρ δ f) (eval ρ δ b)
  | .ann t _ => eval ρ δ t
  | .val v => v

/-- Evaluate `t` under the restriction given by the conjunction `c`. -/
partial def evalUnder (c : Conj) (ρ : List Val) (δ : List Dim) (t : Tm) : Val :=
  let σ := conjSub c
  eval (ρ.map (act σ)) (δ.map (Dim.subst σ)) (actTm σ t)

partial def evalSysC (ρ : List Val) (δ : List Dim) (sys : List (FaceTm × Tm)) : List (Conj × Clos) :=
  cmap (fun (φ, u) => (evalFaceTm δ φ).map fun c => (c, actClos (conjSub c) (.syn ρ δ u))) sys

partial def evalSysG (ρ : List Val) (δ : List Dim) (sys : List (FaceTm × Tm × Tm)) : List (Conj × Val × Val) :=
  cmap (fun (φ, T, e) => (evalFaceTm δ φ).map fun c => (c, evalUnder c ρ δ T, evalUnder c ρ δ e)) sys

partial def evalSysV (ρ : List Val) (δ : List Dim) (sys : List (FaceTm × Tm)) : List (Conj × Val) :=
  cmap (fun (φ, t) => (evalFaceTm δ φ).map fun c => (c, evalUnder c ρ δ t)) sys

partial def instT : Clos → Val → Val
  | .syn ρ δ b, v => eval (v :: ρ) δ b
  | .dimAbs _ w, _ => w

partial def instD : Clos → Dim → Val
  | .syn ρ δ b, r => eval ρ (r :: δ) b
  | .dimAbs k v, r => act [(k, r)] v

partial def evalApp : Val → Val → Val
  | .lam _ c, v => instT c v
  | .neu n, v => .neu (.app n v)
  | f, _ => f

partial def evalFst : Val → Val
  | .pair a _ => a
  | .neu n => .neu (.fst n)
  | v => v

partial def evalSnd : Val → Val
  | .pair _ b => b
  | .neu n => .neu (.snd n)
  | v => v

partial def evalPApp : Val → Dim → Val
  | .plam c, r => instD c r
  | .neu n, r =>
    match r with
    | .d0 => match typeOfNeu n with
      | .pathP _ a0 _ => a0
      | _ => .neu (.papp n r)
    | .d1 => match typeOfNeu n with
      | .pathP _ _ a1 => a1
      | _ => .neu (.papp n r)
    | _ => .neu (.papp n r)
  | v, _ => v

/-- Type of a neutral (variables carry their types). -/
partial def typeOfNeu : Neu → Val
  | .var _ ty => ty
  | .app n v => match typeOfNeu n with
    | .pi _ _ c => instT c v
    | t => t
  | .fst n => match typeOfNeu n with
    | .sigma _ a _ => a
    | t => t
  | .snd n => match typeOfNeu n with
    | .sigma _ _ c => instT c (.neu (.fst n))
    | t => t
  | .papp n r => match typeOfNeu n with
    | .pathP l _ _ => instD l r
    | t => t
  | .transp l _ _ => instD l .d1
  | .hcomp a _ _ => a
  | .unglue _ n => match typeOfNeu n with
    | .glueTy a _ => a
    | t => t
  | .boolElim m _ _ n => instT m (.neu n)

partial def evalGlueTy (a : Val) (sys : List (Conj × Val × Val)) : Val :=
  match sys.find? (·.1.isEmpty) with
  | some (_, T, _) => T
  | none => if sys.isEmpty then a else .glueTy a sys   -- Glue A [⊥ ↦ …] ≡ A

partial def evalGlue (sys : List (Conj × Val)) (a : Val) : Val :=
  match sys.find? (·.1.isEmpty) with
  | some (_, t) => t
  | none => if sys.isEmpty then a else .glue sys a     -- glue [⊥ ↦ …] a ≡ a

partial def evalUnglue (sys : List (Conj × Val × Val)) (u : Val) : Val :=
  match sys.find? (·.1.isEmpty) with
  | some (_, _, e) => evalApp (evalFst e) u
  | none => if sys.isEmpty then u else match u with
    | .glue _ a => a
    | .neu n => .neu (.unglue sys n)
    | v => v

partial def evalBoolElim (m : Clos) (t f : Val) : Val → Val
  | .tt => t
  | .ff => f
  | .neu n => .neu (.boolElim m t f n)
  | v => v

partial def evalTransp (l : Clos) (φ : FNF) (a0 : Val) : Val :=
  if φ.isTop then a0 else
  let k := bdClos l
  match instD l (.var k) with
  | .univ _ => a0
  | .bool => a0
  | .pi x dom cod =>
    eval [] [] (tTranspPi (.plam (.dimAbs k dom)) (.plam (.dimAbs k (.lam x cod))) φ a0).close
  | .sigma x dom fam =>
    eval [] [] (tTranspSigma (.plam (.dimAbs k dom)) (.plam (.dimAbs k (.lam x fam))) φ a0).close
  | .pathP lp x0 x1 =>
    eval [] [] (tTranspPath (.plam (.dimAbs k (.plam lp))) (.plam (.dimAbs k x0)) (.plam (.dimAbs k x1)) φ a0).close
  | .glueTy base gsys => transpGlue k base gsys φ a0
  | _ => .neu (.transp l φ a0)

/-- CCHM transport in Glue (arXiv:1611.02108 §6.2, transp version of arXiv:1802.01170). -/
partial def transpGlue (k : Nat) (base : Val) (gsys : List (Conj × Val × Val)) (φ : FNF) (u0 : Val) : Val :=
  let baseL : Val := .plam (.dimAbs k base)
  let gsys0 := actSysG [(k, .d0)] gsys
  let gsys1 := actSysG [(k, .d1)] gsys
  let base1 := act [(k, .d1)] base
  -- δ = ∀i.ψ : the conjunctions not mentioning the transport dimension
  let δs : List (Conj × Val × Val) :=
    (gsys.filter fun (x : Conj × Val × Val) => !x.1.mentions k).map fun (x : Conj × Val × Val) =>
      (x.1, (Val.plam (.dimAbs k x.2.1)), (Val.plam (.dimAbs k x.2.2)))
  let a0 := evalUnglue gsys0 u0
  let φB := semFaceB φ
  let tB := fun (TL : Val) (i : DB) => transpB (fun j => pappB (vB TL) (minD i j)) (orF φB (eq0F i)) (vB u0)
  let a1' := eval [] [] (compB (fun i => pappB (vB baseL) i) φB
      ((δs.map fun (c, TL, wL) => (semConjB c, fun i => appB (fstB (pappB (vB wL) i)) (tB TL i))) ++
        [(φB, fun (_ : DB) => vB a0)])
      (vB a0)).close
  let partials : List (FB × Bld) :=
    (δs.map fun (x : Conj × Val × Val) => (semConjB x.1, pairB (tB x.2.1 d1D) (plamB fun (_ : DB) => vB a1'))) ++
    [(φB, pairB (vB u0) (plamB fun (_ : DB) => vB a1'))]
  let ext : Val → Val → Bld := glueExt partials base1 a1'
  let top1 : Option (Conj × Val × Val) := gsys1.find? (fun (x : Conj × Val × Val) => x.1.isEmpty)
  match top1 with
  | some x => eval [] [] (Bld.close (fstB (ext x.2.1 x.2.2)))
  | none =>
    let walls : List (FB × (DB → Bld)) :=
      (gsys1.map fun (x : Conj × Val × Val) =>
        (semConjB x.1, fun (j : DB) => pappB (sndB (ext x.2.1 x.2.2)) (revD j))) ++
      [(φB, fun (_ : DB) => vB a1')]
    let a1 : Bld := hcompB (vB base1) walls (vB a1')
    let gl : List (FB × Bld) := gsys1.map fun (x : Conj × Val × Val) => (semConjB x.1, fstB (ext x.2.1 x.2.2))
    eval [] [] (Bld.close (glueB gl a1))

partial def evalHComp (a : Val) (sys : List (Conj × Clos)) (u0 : Val) : Val :=
  match sys.find? (·.1.isEmpty) with
  | some (_, w) => instD w .d1
  | none =>
    let sysB : List (FB × (DB → Bld)) := sys.map fun (c, w) => (semConjB c, fun k => pappB (vB (.plam w)) k)
    match a with
    | .pi x _ cod => eval [] [] (tHCompPi (.lam x cod) sysB u0).close
    | .sigma x dom fam => eval [] [] (tHCompSigma dom (.lam x fam) sysB u0).close
    | .pathP l x0 x1 => eval [] [] (tHCompPath (.plam l) x0 x1 sysB u0).close
    | .glueTy base gsys => eval [] [] (tHCompGlue base gsys sysB u0).close
    | .univ ℓ => .hcompU ℓ sys u0
    | .bool =>
      let m := lmax (sys.map fun (_, w) => bdClos w)
      let same := fun (v : Val) => match v, u0 with
        | .tt, .tt => true
        | .ff, .ff => true
        | _, _ => false
      if (match u0 with | .tt | .ff => true | _ => false) && sys.all (fun (_, w) => same (instD w (.var m)))
      then u0 else .neu (.hcomp a sys u0)
    | _ => .neu (.hcomp a sys u0)

-- Dimension substitution
partial def act (σ : DSub) (v : Val) : Val :=
  if σ.isEmpty then v else
  match v with
  | .univ ℓ => .univ ℓ
  | .pi x a c => .pi x (act σ a) (actClos σ c)
  | .lam x c => .lam x (actClos σ c)
  | .sigma x a c => .sigma x (act σ a) (actClos σ c)
  | .pair a b => .pair (act σ a) (act σ b)
  | .pathP l a0 a1 => .pathP (actClos σ l) (act σ a0) (act σ a1)
  | .plam c => .plam (actClos σ c)
  | .glueTy a sys => evalGlueTy (act σ a) (actSysG σ sys)
  | .glue sys a => evalGlue (actSysV σ sys) (act σ a)
  | .hcompU ℓ sys a => evalHComp (.univ ℓ) (actSysC σ sys) (act σ a)
  | .bool => .bool
  | .tt => .tt
  | .ff => .ff
  | .neu n => actNeu σ n

partial def actNeu (σ : DSub) : Neu → Val
  | .var k ty => .neu (.var k (act σ ty))
  | .app n v => evalApp (actNeu σ n) (act σ v)
  | .fst n => evalFst (actNeu σ n)
  | .snd n => evalSnd (actNeu σ n)
  | .papp n r => evalPApp (actNeu σ n) (r.subst σ)
  | .transp l φ a0 => evalTransp (actClos σ l) (φ.subst σ) (act σ a0)
  | .hcomp a sys u0 => evalHComp (act σ a) (actSysC σ sys) (act σ u0)
  | .unglue sys n => evalUnglue (actSysG σ sys) (actNeu σ n)
  | .boolElim m t f n => evalBoolElim (actClos σ m) (act σ t) (act σ f) (actNeu σ n)

partial def actClos (σ : DSub) : Clos → Clos
  | .syn ρ δ b => .syn (ρ.map (act σ)) (δ.map (Dim.subst σ)) (actTm σ b)
  | .dimAbs k v =>
    let σ' := σ.filter (·.1 != k)
    if σ'.any (fun (_, r) => (r.vars).contains k) then
      let k' := lmax [bdVal v, DSub.bound σ', k + 1]
      .dimAbs k' (act ((k, .var k') :: σ') v)
    else .dimAbs k (act σ' v)

partial def actTm (σ : DSub) : Tm → Tm
  | .pi x a b => .pi x (actTm σ a) (actTm σ b)
  | .lam x b => .lam x (actTm σ b)
  | .app f a => .app (actTm σ f) (actTm σ a)
  | .sigma x a b => .sigma x (actTm σ a) (actTm σ b)
  | .pair a b => .pair (actTm σ a) (actTm σ b)
  | .fst t => .fst (actTm σ t)
  | .snd t => .snd (actTm σ t)
  | .pathP i l a b => .pathP i (actTm σ l) (actTm σ a) (actTm σ b)
  | .plam i b => .plam i (actTm σ b)
  | .papp p r => .papp (actTm σ p) (r.substLvl σ)
  | .transp i l φ a => .transp i (actTm σ l) (φ.substLvl σ) (actTm σ a)
  | .hcomp a sys u => .hcomp (actTm σ a) (sys.map fun (φ, w) => (φ.substLvl σ, actTm σ w)) (actTm σ u)
  | .glueTy a sys => .glueTy (actTm σ a) (sys.map fun (φ, T, w) => (φ.substLvl σ, actTm σ T, actTm σ w))
  | .glue sys a => .glue (sys.map fun (φ, t) => (φ.substLvl σ, actTm σ t)) (actTm σ a)
  | .unglue sys a => .unglue (sys.map fun (φ, T, w) => (φ.substLvl σ, actTm σ T, actTm σ w)) (actTm σ a)
  | .boolElim m t f b => .boolElim (actTm σ m) (actTm σ t) (actTm σ f) (actTm σ b)
  | .ann t ty => .ann (actTm σ t) (actTm σ ty)
  | .val v => .val (act σ v)
  | t => t

partial def actSysC (σ : DSub) (sys : List (Conj × Clos)) : List (Conj × Clos) :=
  cmap (fun (c, w) => (FNF.subst σ [c]).map fun β => (β, actClos (conjSub β) (actClos σ w))) sys

partial def actSysG (σ : DSub) (sys : List (Conj × Val × Val)) : List (Conj × Val × Val) :=
  cmap (fun (c, T, w) => (FNF.subst σ [c]).map fun β =>
    (β, act (conjSub β) (act σ T), act (conjSub β) (act σ w))) sys

partial def actSysV (σ : DSub) (sys : List (Conj × Val)) : List (Conj × Val) :=
  cmap (fun (c, t) => (FNF.subst σ [c]).map fun β => (β, act (conjSub β) (act σ t))) sys
end

/-- `Equiv T A` as a semantic type (used by the kernel for `Glue` typing). -/
def equivV (T A : Val) : Val := eval [] [] (equivB (vB T) (vB A)).close

end Cubical
