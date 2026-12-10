import Cubical.Eval
/-!
# Layer 2b: read-back (`quote`) and definitional equality (`conv`)

* `conv` is type-directed with η for Π, Σ, PathP and Glue (patch: at `Glue A sys`,
  equal at each `T` under its face, and `unglue`-equal at `A`).
* Dimensions are compared in the free De Morgan algebra, faces as lattice elements.
* `convUnder Γ φ` splits over the DNF of `φ`, applies each conjunct's substitution
  (`act`) and compares; this is how the context face is handled.
-/
namespace Cubical

/-- Typing context. Faces are handled by eager restriction (`restrict`), so the
stored `face` is always ⊤; `convUnder` performs the DNF split. -/
structure Ctx where
  types : List Val := []
  env   : List Val := []
  denv  : List Dim := []
  lvl   : Nat := 0
  dlvl  : Nat := 0
  face  : FNF := FNF.top
  names : List String := []

def emptyCtx : Ctx := {}

namespace Ctx
def fresh (Γ : Ctx) (ty : Val) : Val := .neu (.var Γ.lvl ty)
def bindT (Γ : Ctx) (ty : Val) : Ctx :=
  { Γ with types := ty :: Γ.types, env := Γ.fresh ty :: Γ.env, lvl := Γ.lvl + 1 }
def bindD (Γ : Ctx) : Ctx :=
  { Γ with denv := .var Γ.dlvl :: Γ.denv, dlvl := Γ.dlvl + 1 }
def dimVar (Γ : Ctx) : Dim := .var Γ.dlvl
def restrict (Γ : Ctx) (c : Conj) : Ctx :=
  let σ := conjSub c
  { Γ with types := Γ.types.map (act σ), env := Γ.env.map (act σ), denv := Γ.denv.map (Dim.subst σ) }
def eval (Γ : Ctx) (t : Tm) : Val := Cubical.eval Γ.env Γ.denv t
def evalAt (Γ : Ctx) (r : Dim) (t : Tm) : Val := Cubical.eval Γ.env (r :: Γ.denv) t
end Ctx

/-- Find the component of a (restricted) system that is ⊤ under conjunction `c`. -/
def sysGAt (c : Conj) (sys : List (Conj × Val × Val)) : Option (Val × Val) :=
  ((actSysG (conjSub c) sys).find? (·.1.isEmpty)).map (·.2)
def sysCAt (c : Conj) (sys : List (Conj × Clos)) : Option Clos :=
  ((actSysC (conjSub c) sys).find? (·.1.isEmpty)).map (·.2)

mutual
partial def conv (Γ : Ctx) (ty v1 v2 : Val) : Bool :=
  match ty with
  | .pi _ dom cod =>
    let x := Γ.fresh dom
    conv (Γ.bindT dom) (instT cod x) (evalApp v1 x) (evalApp v2 x)
  | .sigma _ a b =>
    conv Γ a (evalFst v1) (evalFst v2) && conv Γ (instT b (evalFst v1)) (evalSnd v1) (evalSnd v2)
  | .pathP l _ _ =>
    let i := Γ.dimVar
    conv Γ.bindD (instD l i) (evalPApp v1 i) (evalPApp v2 i)
  | .glueTy a sys =>
    sys.all (fun (c, T, _) => let σ := conjSub c; conv Γ (act σ T) (act σ v1) (act σ v2)) &&
    conv Γ a (evalUnglue sys v1) (evalUnglue sys v2)
  | .univ _ => convTy Γ v1 v2
  | _ => convVal Γ v1 v2

partial def convVal (Γ : Ctx) (v1 v2 : Val) : Bool :=
  match v1, v2 with
  | .tt, .tt => true
  | .ff, .ff => true
  | .neu n1, .neu n2 => convNeu Γ n1 n2
  | _, _ => false

partial def convTy (Γ : Ctx) (t1 t2 : Val) : Bool :=
  match t1, t2 with
  | .univ a, .univ b => a == b
  | .bool, .bool => true
  | .pi _ a c, .pi _ b d =>
    convTy Γ a b && (let x := Γ.fresh a; convTy (Γ.bindT a) (instT c x) (instT d x))
  | .sigma _ a c, .sigma _ b d =>
    convTy Γ a b && (let x := Γ.fresh a; convTy (Γ.bindT a) (instT c x) (instT d x))
  | .pathP l1 a0 a1, .pathP l2 b0 b1 =>
    let i := Γ.dimVar
    convTy Γ.bindD (instD l1 i) (instD l2 i) &&
    conv Γ (instD l1 .d0) a0 b0 && conv Γ (instD l1 .d1) a1 b1
  | .glueTy a s1, .glueTy b s2 => convTy Γ a b && convSysG Γ a s1 s2
  | .hcompU _ s1 a, .hcompU _ s2 b => convTy Γ a b && convSysC Γ (.univ 0) true s1 s2
  | .neu n1, .neu n2 => convNeu Γ n1 n2
  | _, _ => false

partial def convSysG (Γ : Ctx) (a : Val) (s1 s2 : List (Conj × Val × Val)) : Bool :=
  FNF.eqv (s1.map (·.1)) (s2.map (·.1)) &&
  s1.all fun (c, T1, e1) =>
    match sysGAt c s2 with
    | some (T2, e2) => convTy Γ T1 T2 && conv Γ (equivV T1 (act (conjSub c) a)) e1 e2
    | none => false

/-- Compare hcomp systems (walls bind a dimension). `isTy`: walls are types. -/
partial def convSysC (Γ : Ctx) (ty : Val) (isTy : Bool) (s1 s2 : List (Conj × Clos)) : Bool :=
  FNF.eqv (s1.map (·.1)) (s2.map (·.1)) &&
  s1.all fun (c, w1) =>
    match sysCAt c s2 with
    | some w2 =>
      let k := Γ.dimVar
      if isTy then convTy Γ.bindD (instD w1 k) (instD w2 k)
      else conv Γ.bindD (act (conjSub c) ty) (instD w1 k) (instD w2 k)
    | none => false

partial def convNeu (Γ : Ctx) (n1 n2 : Neu) : Bool :=
  match n1, n2 with
  | .var a _, .var b _ => a == b
  | .app m1 v1, .app m2 v2 =>
    convNeu Γ m1 m2 && (match typeOfNeu m1 with
      | .pi _ dom _ => conv Γ dom v1 v2
      | _ => false)
  | .fst m1, .fst m2 => convNeu Γ m1 m2
  | .snd m1, .snd m2 => convNeu Γ m1 m2
  | .papp m1 r1, .papp m2 r2 => convNeu Γ m1 m2 && Dim.eqv r1 r2
  | .transp l1 φ1 a1, .transp l2 φ2 a2 =>
    let i := Γ.dimVar
    convTy Γ.bindD (instD l1 i) (instD l2 i) && FNF.eqv φ1 φ2 && conv Γ (instD l1 .d0) a1 a2
  | .hcomp t1 s1 u1, .hcomp t2 s2 u2 =>
    convTy Γ t1 t2 && convSysC Γ t1 false s1 s2 && conv Γ t1 u1 u2
  | .unglue _ m1, .unglue _ m2 => convNeu Γ m1 m2
  | .boolElim mo1 t1 f1 m1, .boolElim mo2 t2 f2 m2 =>
    let x := Γ.fresh .bool
    convTy (Γ.bindT .bool) (instT mo1 x) (instT mo2 x) &&
    conv Γ (instT mo1 .tt) t1 t2 && conv Γ (instT mo1 .ff) f1 f2 && convNeu Γ m1 m2
  | _, _ => false
end

/-- Compare under a face: split over its DNF, restrict, compare. -/
def convUnder (Γ : Ctx) (φ : FNF) (ty v1 v2 : Val) : Bool :=
  φ.all fun c => let σ := conjSub c; conv Γ (act σ ty) (act σ v1) (act σ v2)

/-! ## Quote (read-back to β-normal, η-long syntax) -/
def readConj (Γ : Ctx) (c : Conj) : FaceTm := conjToTmWith (fun k => .idx (Γ.dlvl - k - 1)) c
def readFNF (Γ : Ctx) (φ : FNF) : FaceTm := fnfToTmWith (fun k => .idx (Γ.dlvl - k - 1)) φ

mutual
partial def quote (Γ : Ctx) (ty v : Val) : Tm :=
  match ty with
  | .pi x dom cod =>
    let y := Γ.fresh dom
    .lam x (quote (Γ.bindT dom) (instT cod y) (evalApp v y))
  | .sigma _ a b => .pair (quote Γ a (evalFst v)) (quote Γ (instT b (evalFst v)) (evalSnd v))
  | .pathP l _ _ =>
    let i := Γ.dimVar
    .plam "i" (quote Γ.bindD (instD l i) (evalPApp v i))
  | .univ _ => quoteTy Γ v
  | .glueTy a sys =>
    match v with
    | .glue s b => .glue (s.map fun (c, t) =>
        (readConj Γ c, match sysGAt c sys with
          | some (T, _) => quote Γ T t
          | none => quoteVal Γ t)) (quote Γ a b)
    | _ => quoteVal Γ v
  | _ => quoteVal Γ v

partial def quoteVal (Γ : Ctx) (v : Val) : Tm :=
  match v with
  | .tt => .tt
  | .ff => .ff
  | .neu n => quoteNeu Γ n
  | .glue s b => .glue (s.map fun (c, t) => (readConj Γ c, quoteVal Γ t)) (quoteVal Γ b)
  | .pair a b => .pair (quoteVal Γ a) (quoteVal Γ b)
  | .plam c => let i := Γ.dimVar; .plam "i" (quoteVal Γ.bindD (instD c i))
  | .lam x c => let y := Γ.fresh (.univ 0); .lam x (quoteVal (Γ.bindT (.univ 0)) (instT c y))
  | t => quoteTy Γ t

partial def quoteTy (Γ : Ctx) (t : Val) : Tm :=
  match t with
  | .univ ℓ => .univ ℓ
  | .bool => .bool
  | .pi x a c => .pi x (quoteTy Γ a) (quoteTy (Γ.bindT a) (instT c (Γ.fresh a)))
  | .sigma x a c => .sigma x (quoteTy Γ a) (quoteTy (Γ.bindT a) (instT c (Γ.fresh a)))
  | .pathP l a0 a1 =>
    .pathP "i" (quoteTy Γ.bindD (instD l Γ.dimVar)) (quote Γ (instD l .d0) a0) (quote Γ (instD l .d1) a1)
  | .glueTy a sys => .glueTy (quoteTy Γ a) (sys.map fun (c, T, e) =>
      (readConj Γ c, quoteTy Γ T, quote Γ (equivV T (act (conjSub c) a)) e))
  | .hcompU ℓ sys a => .hcomp (.univ ℓ) (sys.map fun (c, w) =>
      (readConj Γ c, quoteTy Γ.bindD (instD w Γ.dimVar))) (quoteTy Γ a)
  | .neu n => quoteNeu Γ n
  | v => quoteVal Γ v

partial def quoteNeu (Γ : Ctx) (n : Neu) : Tm :=
  match n with
  | .var l _ => .var (Γ.lvl - l - 1)
  | .app m v => .app (quoteNeu Γ m) (match typeOfNeu m with
      | .pi _ dom _ => quote Γ dom v
      | _ => quoteVal Γ v)
  | .fst m => .fst (quoteNeu Γ m)
  | .snd m => .snd (quoteNeu Γ m)
  | .papp m r => .papp (quoteNeu Γ m) (readDim Γ.dlvl r)
  | .transp l φ a0 =>
    .transp "i" (quoteTy Γ.bindD (instD l Γ.dimVar)) (readFNF Γ φ) (quote Γ (instD l .d0) a0)
  | .hcomp a sys u0 =>
    .hcomp (quoteTy Γ a) (sys.map fun (c, w) =>
      (readConj Γ c, quote Γ.bindD (act (conjSub c) a) (instD w Γ.dimVar))) (quote Γ a u0)
  | .unglue sys m =>
    let a := match typeOfNeu m with
      | .glueTy a _ => a
      | t => t
    .unglue (sys.map fun (c, T, e) => (readConj Γ c, quoteTy Γ T, quote Γ (equivV T (act (conjSub c) a)) e))
      (quoteNeu Γ m)
  | .boolElim mo t f m =>
    let x := Γ.fresh .bool
    .boolElim (quoteTy (Γ.bindT .bool) (instT mo x)) (quote Γ (instT mo .tt) t)
      (quote Γ (instT mo .ff) f) (quoteNeu Γ m)
end

/-! ## Utilities on syntax -/
partial def Tm.containsGlue : Tm → Bool
  | .glueTy _ _ | .glue _ _ | .unglue _ _ => true
  | .pi _ a b | .sigma _ a b | .app a b | .pair a b | .ann a b => a.containsGlue || b.containsGlue
  | .lam _ b | .fst b | .snd b | .plam _ b | .papp b _ => b.containsGlue
  | .pathP _ l a b => l.containsGlue || a.containsGlue || b.containsGlue
  | .transp _ l _ a => l.containsGlue || a.containsGlue
  | .hcomp a sys u => a.containsGlue || u.containsGlue || sys.any (·.2.containsGlue)
  | .boolElim m t f b => m.containsGlue || t.containsGlue || f.containsGlue || b.containsGlue
  | _ => false

partial def Tm.count (p : Tm → Bool) (t : Tm) : Nat :=
  let here := if p t then 1 else 0
  here + match t with
  | .pi _ a b | .sigma _ a b | .app a b | .pair a b | .ann a b => a.count p + b.count p
  | .lam _ b | .fst b | .snd b | .plam _ b | .papp b _ => b.count p
  | .pathP _ l a b => l.count p + a.count p + b.count p
  | .transp _ l _ a => l.count p + a.count p
  | .hcomp a sys u => a.count p + u.count p + (sys.map (·.2.count p)).foldl (· + ·) 0
  | .glueTy a sys => a.count p + (sys.map fun (_, T, e) => T.count p + e.count p).foldl (· + ·) 0
  | .glue sys a => a.count p + (sys.map (·.2.count p)).foldl (· + ·) 0
  | .unglue sys a => a.count p + (sys.map fun (_, T, e) => T.count p + e.count p).foldl (· + ·) 0
  | .boolElim m t f b => m.count p + t.count p + f.count p + b.count p
  | _ => 0

/-! ## Pretty printer (names `x<level>` for terms, `i<level>` for dimensions) -/
def showDim (names : Nat → String) : DimTm → String
  | .d0 => "0"
  | .d1 => "1"
  | .idx i => names i
  | .lvl k => s!"L{k}"
  | .min r s => s!"({showDim names r} ∧ {showDim names s})"
  | .max r s => s!"({showDim names r} ∨ {showDim names s})"
  | .rev r => s!"~{showDim names r}"

def showFace (names : Nat → String) : FaceTm → String
  | .top => "⊤"
  | .bot => "⊥"
  | .eq0 r => s!"({showDim names r}=0)"
  | .eq1 r => s!"({showDim names r}=1)"
  | .and a b => s!"{showFace names a}∧{showFace names b}"
  | .or a b => s!"({showFace names a} ∨ {showFace names b})"

partial def showTm (d e : Nat) (t : Tm) : String :=
  let vn := fun (i : Nat) => if i < d then s!"x{d - i - 1}" else s!"#{i}"
  let dn := fun (i : Nat) => if i < e then s!"i{e - i - 1}" else s!"#d{i}"
  let sd := showDim dn
  let sf := showFace dn
  match t with
  | .var i => vn i
  | .univ ℓ => s!"U{ℓ}"
  | .pi _ a b => s!"(Π (x{d} : {showTm d e a}) → {showTm (d+1) e b})"
  | .lam _ b => s!"(λ x{d}. {showTm (d+1) e b})"
  | .app f a => s!"({showTm d e f} {showTm d e a})"
  | .sigma _ a b => s!"(Σ (x{d} : {showTm d e a}) × {showTm (d+1) e b})"
  | .pair a b => s!"({showTm d e a}, {showTm d e b})"
  | .fst a => s!"{showTm d e a}.1"
  | .snd a => s!"{showTm d e a}.2"
  | .pathP _ l a b => s!"(PathP (i{e}. {showTm d (e+1) l}) {showTm d e a} {showTm d e b})"
  | .plam _ b => s!"(<i{e}> {showTm d (e+1) b})"
  | .papp p r => s!"({showTm d e p} @ {sd r})"
  | .transp _ l φ a => s!"(transp (i{e}. {showTm d (e+1) l}) {sf φ} {showTm d e a})"
  | .hcomp a sys u =>
    let ws := ", ".intercalate (sys.map fun (φ, w) => s!"{sf φ} ↦ i{e}. {showTm d (e+1) w}")
    s!"(hcomp {showTm d e a} [{ws}] {showTm d e u})"
  | .glueTy a sys =>
    let ws := ", ".intercalate (sys.map fun (φ, T, w) => s!"{sf φ} ↦ ({showTm d e T}, {showTm d e w})")
    s!"(Glue {showTm d e a} [{ws}])"
  | .glue sys a =>
    let ws := ", ".intercalate (sys.map fun (φ, t) => s!"{sf φ} ↦ {showTm d e t}")
    s!"(glue [{ws}] {showTm d e a})"
  | .unglue _ a => s!"(unglue {showTm d e a})"
  | .bool => "Bool"
  | .tt => "true"
  | .ff => "false"
  | .boolElim m t f b => s!"(boolElim (x{d}. {showTm (d+1) e m}) {showTm d e t} {showTm d e f} {showTm d e b})"
  | .ann t ty => s!"({showTm d e t} : {showTm d e ty})"
  | .val _ => "<val>"

def Ctx.show (Γ : Ctx) (t : Tm) : String := showTm Γ.lvl Γ.dlvl t
def Ctx.showTy (Γ : Ctx) (v : Val) : String := Γ.show (quoteTy Γ v)
def Ctx.showVal (Γ : Ctx) (ty v : Val) : String := Γ.show (quote Γ ty v)

end Cubical
