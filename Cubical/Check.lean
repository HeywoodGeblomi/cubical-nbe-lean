import Cubical.Readback
/-!
# Layer 3: bidirectional kernel

Universe rules (patch, no cumulativity): `U ℓ : U (ℓ+1)`, `Π/Σ : U (max ℓA ℓB)`,
`PathP (i. A) a0 a1 : U ℓ` for `A : U ℓ`, `Glue A [φ ↦ (T, e)] : U ℓ` for `A, T : U ℓ`,
`Bool : U 0`.

Cubical side conditions checked:
* paths: both endpoints by NbE conversion;
* `transp (i. A) φ a0`: constancy `A ≡ A[0/i]` under each conjunct of `φ` with `i` fresh;
* `hcomp A [φ ↦ k. u] u0`: each wall under its face, wall–base agreement at `k = 0`,
  pairwise agreement of walls on overlaps;
* `Glue`: `T : U ℓ` and `e : Equiv T A` under the face, pairwise agreement on overlaps;
  `glue [φ ↦ t] a`: faces equal to the type's, `t : T` and `fst e t ≡ a` under each face;
  `unglue`: annotation must agree with the inferred `Glue` type.
-/
namespace Cubical

abbrev TC := Except String

/-- The message is a `Thunk`, so it is only built (and endpoints only quoted) on failure. -/
def guard (b : Bool) (msg : Thunk String) : TC Unit := if b then pure () else throw msg.get

def checkDimScope (Γ : Ctx) (r : DimTm) : TC Unit :=
  guard (r.inScope Γ.denv.length) s!"dimension out of scope"
def checkFaceScope (Γ : Ctx) (φ : FaceTm) : TC Unit :=
  guard (φ.inScope Γ.denv.length) s!"face out of scope"

/-- Let-binding of a term variable (used to infer β-redexes). -/
def Ctx.letT (Γ : Ctx) (ty v : Val) : Ctx := { Γ with types := ty :: Γ.types, env := v :: Γ.env }
/-- Let-binding of a dimension variable to `r` (used to infer `(<i> b) @ r`). -/
def Ctx.letD (Γ : Ctx) (r : Dim) : Ctx := { Γ with denv := r :: Γ.denv }

/-- Expand a syntactic system into (wall index, conjunct, payload). -/
def expandSys {α} (Γ : Ctx) (sys : List (FaceTm × α)) : List (Nat × Conj × α) :=
  (cmap (fun (p : Nat × (FaceTm × α)) =>
    (evalFaceTm Γ.denv p.2.1).map fun c => (p.1, c, p.2.2)) (List.zip (List.range sys.length) sys))

def pairsOf {α} : List α → List (α × α)
  | [] => []
  | a :: as => as.map (a, ·) ++ pairsOf as

mutual
partial def check (Γ : Ctx) (t : Tm) (ty : Val) : TC Unit := do
  match t, ty with
  | .lam _ b, .pi _ dom cod => check (Γ.bindT dom) b (instT cod (Γ.fresh dom))
  | .lam _ _, _ => throw s!"λ checked against non-Π type {Γ.showTy ty}"
  | .pair a b, .sigma _ A B =>
    check Γ a A
    check Γ b (instT B (Γ.eval a))
  | .pair _ _, _ => throw s!"pair checked against non-Σ type {Γ.showTy ty}"
  | .plam _ b, .pathP l a0 a1 =>
    check Γ.bindD b (instD l Γ.dimVar)
    let e0 := Γ.evalAt .d0 b
    let e1 := Γ.evalAt .d1 b
    guard (conv Γ (instD l .d0) e0 a0)
      s!"path endpoint @0 mismatch: got {Γ.showVal (instD l .d0) e0}, expected {Γ.showVal (instD l .d0) a0}"
    guard (conv Γ (instD l .d1) e1 a1)
      s!"path endpoint @1 mismatch: got {Γ.showVal (instD l .d1) e1}, expected {Γ.showVal (instD l .d1) a1}"
  | .plam _ _, _ => throw s!"path abstraction checked against non-PathP type {Γ.showTy ty}"
  | .glue sys a, .glueTy A gsys =>
    check Γ a A
    let av := Γ.eval a
    for (φ, _) in sys do checkFaceScope Γ φ
    let es := expandSys Γ sys
    guard (FNF.eqv (es.map (·.2.1)) (gsys.map (·.1))) "glue: system faces differ from the Glue type's faces"
    for (c, T, e) in gsys do
      let Γc := Γ.restrict c
      match es.find? fun (_, c', _) => c'.subsetOf c with
      | none => throw "glue: no component for a face of the Glue type"
      | some (_, _, tTm) =>
        check Γc tTm T
        let tv := Γc.eval tTm
        guard (conv Γc (act (conjSub c) A) (evalApp (evalFst e) tv) (act (conjSub c) av))
          "glue: fst e t ≢ a on the face"
  | .glue sys a, _ =>
    -- the Glue type may have reduced (a face is ⊤ here): then glue ↦ its ⊤ component
    let es := expandSys Γ sys
    match es.find? (·.2.1.isEmpty) with
    | some (_, _, tTm) => check Γ tTm ty
    | none => let _ := a; throw s!"glue checked against non-Glue type {Γ.showTy ty}"
  | _, _ =>
    let ty' ← infer Γ t
    guard (convTy Γ ty' ty) s!"type mismatch for {Γ.show t}:\n    inferred {Γ.showTy ty'}\n    expected {Γ.showTy ty}"

partial def inferUniv (Γ : Ctx) (t : Tm) : TC Level := do
  match ← infer Γ t with
  | .univ ℓ => pure ℓ
  | ty => throw s!"expected a type, but {Γ.show t} has type {Γ.showTy ty}"

partial def infer (Γ : Ctx) (t : Tm) : TC Val := do
  match t with
  | .var i =>
    match Γ.types[i]? with
    | some ty => pure ty
    | none => throw s!"unbound variable #{i}"
  | .univ ℓ => pure (.univ (ℓ + 1))
  | .bool => pure (.univ 0)
  | .tt | .ff => pure .bool
  | .pi _ a b =>
    let ℓa ← inferUniv Γ a
    let ℓb ← inferUniv (Γ.bindT (Γ.eval a)) b
    pure (.univ (Nat.max ℓa ℓb))
  | .sigma _ a b =>
    let ℓa ← inferUniv Γ a
    let ℓb ← inferUniv (Γ.bindT (Γ.eval a)) b
    pure (.univ (Nat.max ℓa ℓb))
  -- β-redexes produced by inlining definitions are inferred let-style
  | .app (.lam _ b) a =>
    let A ← infer Γ a
    infer (Γ.letT A (Γ.eval a)) b
  | .papp (.plam _ b) r =>
    checkDimScope Γ r
    infer (Γ.letD (evalDimTm Γ.denv r)) b
  | .fst (.pair a b) =>
    let A ← infer Γ a
    let _ ← infer Γ b
    pure A
  | .snd (.pair a b) =>
    let _ ← infer Γ a
    infer Γ b
  | .app f a =>
    match ← infer Γ f with
    | .pi _ dom cod =>
      check Γ a dom
      pure (instT cod (Γ.eval a))
    | ty => throw s!"application of non-function {Γ.show f} : {Γ.showTy ty}"
  | .fst p =>
    match ← infer Γ p with
    | .sigma _ a _ => pure a
    | ty => throw s!"fst of non-pair {Γ.show p} : {Γ.showTy ty}"
  | .snd p =>
    match ← infer Γ p with
    | .sigma _ _ b => pure (instT b (evalFst (Γ.eval p)))
    | ty => throw s!"snd of non-pair {Γ.show p} : {Γ.showTy ty}"
  | .pathP _ l a0 a1 =>
    let ℓ ← inferUniv Γ.bindD l
    check Γ a0 (Γ.evalAt .d0 l)
    check Γ a1 (Γ.evalAt .d1 l)
    pure (.univ ℓ)
  | .papp p r =>
    checkDimScope Γ r
    match ← infer Γ p with
    | .pathP l _ _ => pure (instD l (evalDimTm Γ.denv r))
    | ty => throw s!"path application of non-path {Γ.show p} : {Γ.showTy ty}"
  | .transp _ l φ a0 =>
    checkFaceScope Γ φ
    let _ ← inferUniv Γ.bindD l
    for c in evalFaceTm Γ.denv φ do
      let Γc := Γ.restrict c
      let li := Γc.evalAt Γc.dimVar l
      let l0 := Γc.evalAt .d0 l
      guard (convTy Γc.bindD li l0)
        s!"transp: constancy check failed: type line is not constant on φ = {showFace (fun i => s!"#d{i}") φ}\n    A(i) = {Γc.bindD.showTy li}\n    A(0) = {Γc.bindD.showTy l0}"
    check Γ a0 (Γ.evalAt .d0 l)
    pure (Γ.evalAt .d1 l)
  | .hcomp A sys u0 =>
    let _ ← inferUniv Γ A
    let a := Γ.eval A
    check Γ u0 a
    let u0v := Γ.eval u0
    for (φ, _) in sys do checkFaceScope Γ φ
    let es := expandSys Γ sys
    for (wi, c, u) in es do
      let Γc := Γ.restrict c
      let ac := act (conjSub c) a
      match check Γc.bindD u ac with
      | .error msg => throw s!"hcomp wall #{wi}: {msg}"
      | .ok _ => pure ()
      let w0 := Γc.evalAt .d0 u
      guard (conv Γc ac w0 (act (conjSub c) u0v))
        s!"hcomp wall #{wi} does not agree with the base at k=0: wall(0) = {Γc.showVal ac w0}, base = {Γc.showVal ac (act (conjSub c) u0v)}"
    for ((wi, c, u), (wj, d, v)) in pairsOf es do
      if wi != wj then
        match conjAnd c d with
        | none => pure ()
        | some m =>
          let Γm := Γ.restrict m
          let am := act (conjSub m) a
          let k := Γm.dimVar
          guard (conv Γm.bindD am (Γm.evalAt k u) (Γm.evalAt k v))
            s!"hcomp walls #{wi} and #{wj} disagree on their overlap"
    pure a
  | .glueTy A sys =>
    let ℓ ← inferUniv Γ A
    let a := Γ.eval A
    for (φ, _) in sys do checkFaceScope Γ φ
    let es := expandSys Γ sys
    for (_, c, (T, e)) in es do
      let Γc := Γ.restrict c
      check Γc T (.univ ℓ)
      check Γc e (equivV (Γc.eval T) (act (conjSub c) a))
    for ((wi, c, (T1, e1)), (wj, d, (T2, e2))) in pairsOf es do
      if wi != wj then
        match conjAnd c d with
        | none => pure ()
        | some m =>
          let Γm := Γ.restrict m
          let T1v := Γm.eval T1
          guard (convTy Γm T1v (Γm.eval T2)) "Glue: T components disagree on an overlap"
          guard (conv Γm (equivV T1v (act (conjSub m) a)) (Γm.eval e1) (Γm.eval e2))
            "Glue: equivalences disagree on an overlap"
    pure (.univ ℓ)
  | .glue _ _ => throw "cannot infer the type of glue; annotate it"
  | .unglue sys u =>
    for (φ, _) in sys do checkFaceScope Γ φ
    match ← infer Γ u with
    | .glueTy A gsys =>
      let ann := evalSysG Γ.env Γ.denv sys
      guard (FNF.eqv (ann.map (·.1)) (gsys.map (·.1))) "unglue: annotation faces differ from the Glue type"
      guard (convSysG Γ A ann gsys) "unglue: annotation differs from the Glue type"
      pure A
    | ty =>
      -- Glue type already reduced (a face is ⊤): use the ⊤ annotation component
      let es := expandSys Γ sys
      match es.find? (·.2.1.isEmpty) with
      | some (_, _, (T, e)) =>
        let _ ← inferUniv Γ T
        guard (convTy Γ (Γ.eval T) ty) "unglue: annotation T differs from the type of the argument"
        match ← infer Γ e with
        | .sigma _ (.pi _ _ cod) _ => pure (instT cod (Γ.fresh (Γ.eval T)))
        | _ => throw "unglue: equivalence annotation is not an Equiv"
      | none => throw s!"unglue of a term of non-Glue type {Γ.showTy ty}"
  | .boolElim m tt' ff' b =>
    let _ ← inferUniv (Γ.bindT .bool) m
    let mc : Clos := .syn Γ.env Γ.denv m
    check Γ tt' (instT mc .tt)
    check Γ ff' (instT mc .ff)
    check Γ b .bool
    pure (instT mc (Γ.eval b))
  | .ann t ty =>
    let _ ← inferUniv Γ ty
    let tv := Γ.eval ty
    check Γ t tv
    pure tv
  | .lam _ _ | .pair _ _ | .plam _ _ => throw s!"cannot infer the type of {Γ.show t}; annotate it"
  | .val _ => throw "internal value in user term"
end

/-- Convenience: check a term against a type term (the type is checked first). -/
def checkTy (Γ : Ctx) (t ty : Tm) : TC Unit := do
  let _ ← inferUniv Γ ty
  check Γ t (Γ.eval ty)

end Cubical
