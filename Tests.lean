import Kernel2
open Cubical

def Cubical.Ctx.bindB (Γ : Ctx) (ty : Bld) : Ctx × Bld :=
  (Γ.bindT (Γ.eval (ty Γ.lvl Γ.dlvl)), fvar Γ.lvl)
def Cubical.Ctx.bindDB (Γ : Ctx) : Ctx × DB := (Γ.bindD, fdim Γ.dlvl)
def Cubical.Ctx.tm (Γ : Ctx) (b : Bld) : Tm := b Γ.lvl Γ.dlvl
def Cubical.Ctx.ev (Γ : Ctx) (b : Bld) : Val := Γ.eval (Γ.tm b)

namespace Cubical.Tests

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

structure Tally where
  pass : Nat := 0
  fail : Nat := 0

def report (r : IO.Ref Tally) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then r.modify fun t => { t with pass := t.pass + 1 } else r.modify fun t => { t with fail := t.fail + 1 }
  IO.println s!"[{if ok then "PASS" else "FAIL"}] {name}"
  unless detail.isEmpty do IO.println s!"       {detail}"

def expectOk (r : IO.Ref Tally) (name : String) (x : TC Unit) : IO Unit :=
  match x with
  | .ok _ => report r name true
  | .error e => report r name false s!"unexpected kernel error: {e}"

/-- Expect a kernel rejection; if `needle` is given, the error message must contain it. -/
def expectFail (r : IO.Ref Tally) (name : String) (x : TC Unit) (needle : String := "") : IO Unit :=
  match x with
  | .ok _ => report r name false "kernel ACCEPTED (expected rejection)"
  | .error e =>
    if needle.isEmpty || contains e needle then report r name true s!"rejected: {e.replace "\n" "\n       "}"
    else report r name false s!"rejected for the wrong reason: {e}"

def closedCheck (tm ty : Bld) : TC Unit := checkTy emptyCtx tm.close ty.close

def main : IO UInt32 := do
  let r ← IO.mkRef ({} : Tally)
  let section_ := fun (s : String) => IO.println s!"\n=== {s} ==="

  section_ "0. Interval / face algebra sanity"
  let i : Dim := .var 0
  let j : Dim := .var 1
  report r "free De Morgan: ~(i∧j) = ~i ∨ ~j" (Dim.eqv (.rev (.min i j)) (.max (.rev i) (.rev j)))
  report r "free De Morgan: i ∧ ~i ≠ 0 (not Boolean)" (!Dim.eqv (.min i (.rev i)) .d0)
  report r "free De Morgan: i ∨ (i ∧ j) = i (absorption)" (Dim.eqv (.max i (.min i j)) i)
  report r "face: (i=0) ∨ (i=1) is not ⊤" (!(FNF.or (eqB i false) (eqB i true)).isTop)
  report r "face: (i∧j = 1) reduces to (i=1)∧(j=1)" (FNF.eqv (eqB (.min i j) true) [[(0, true), (1, true)]])
  let samples : List FNF := [[[(0, false)], [(0, true)]], [[(0, false), (1, true)], [(2, false)]],
      [[(0, true)], [(1, false), (0, false)], [(2, true), (1, true)]], [[]], []]
  report r "forallDim: DNF (CCHM) and CNF-literal-deletion versions agree on samples"
    (samples.all fun φ => (List.range 3).all fun k => FNF.eqv (forallDim k φ) (forallDimCNF k φ))

  section_ "Layer 4 definitions type-check (closed, ℓ = 0; propExt superset U0 : U1)"
  expectOk r "idEquiv : (A : U0) → Equiv A A" (closedCheck idEquiv_tm (idEquiv_ty 0))
  expectOk r "ua : (A B : U0) → Equiv A B → Path U0 A B" (closedCheck (ua_tm 0) (ua_ty 0))
  expectOk r "isPropToPathP (generic line of props)" (closedCheck (isPropToPathP_tm 0) (isPropToPathP_ty 0))
  expectOk r "subtypePath" (closedCheck (subtypePath_tm 0 0) (subtypePath_ty 0 0))
  expectOk r "isPropPathP (generic line of props)" (closedCheck (isPropPathP_tm 0) (isPropPathP_ty 0))
  expectOk r "isPropIsProp" (closedCheck isPropIsProp_tm (isPropIsProp_ty 0))
  expectOk r "propBiimplToEquiv" (closedCheck (propBiimplToEquiv_tm 0) (propBiimplToEquiv_ty 0))
  expectOk r "notEquiv : Equiv Bool Bool (cubical isoToIsEquiv)" (closedCheck notEquivB notEquiv_ty)
  expectOk r "Emb : U0 → U1" (closedCheck (lamB fun A => embB 0 A) (piB (univB 0) fun _ => univB 1))

  section_ "Test 1: stratification"
  expectFail r "check emptyCtx (hProp 0) (U 0) is rejected" (check emptyCtx (hPropB 0).close (.univ 0)) "type mismatch"
  expectOk r "check emptyCtx (hProp 0) (U 1) passes" (check emptyCtx (hPropB 0).close (.univ 1))
  expectFail r "(neg) U 0 : U 0 is rejected (no type-in-type)" (check emptyCtx (.univ 0) (.univ 0)) "type mismatch"
  expectFail r "(neg) Emb : U0 → U0 is rejected" (closedCheck (lamB fun A => embB 0 A) (piB (univB 0) fun _ => univB 0))
  expectOk r "Subset A P : U 0 for A : U0, P : A → hProp 0"
    (closedCheck (lamB fun A => lamB fun P => subsetB A P)
      (piB (univB 0) fun A => piB (piB A fun _ => hPropB 0) fun _ => univB 0))

  section_ "Test 2: transp soundness (constancy) on ua notEquiv"
  let uaNot : Bld := uaM 0 boolB boolB notEquivB
  let transpUa := fun (φ : FB) (b : Bld) => transpB (fun i => pappB uaNot i) φ b
  match infer emptyCtx (transpUa topF ttB).close with
  | .ok ty => report r "infer emptyCtx (transp (i. ua notEquiv @ i) ⊤ true) is rejected" false s!"kernel ACCEPTED with type {emptyCtx.showTy ty}"
  | .error e => report r "infer emptyCtx (transp (i. ua notEquiv @ i) ⊤ true) is rejected" (contains e "constancy") s!"rejected: {e.replace "\n" "\n       "}"
  -- positive control: the same transport with φ = ⊥ is well-typed and computes (univalence)
  match infer emptyCtx (transpUa botF ttB).close with
  | .error e => report r "(control) transp (i. ua notEquiv @ i) ⊥ true : Bool" false e
  | .ok ty =>
    let v := emptyCtx.eval (transpUa botF ttB).close
    let nf := quote emptyCtx ty v
    report r "(control) transp (i. ua notEquiv @ i) ⊥ true : Bool  and  ≡ false (closed, fully reduced)"
      (convTy emptyCtx ty .bool && conv emptyCtx .bool v .ff) s!"normal form: {emptyCtx.show nf}"
  let v2 := emptyCtx.eval (transpUa botF ffB).close
  report r "(control) transp (i. ua notEquiv @ i) ⊥ false ≡ true" (conv emptyCtx .bool v2 .tt)
    s!"normal form: {emptyCtx.show (quote emptyCtx .bool v2)}"

  section_ "Test 3: neutral stabilisation of hcomp"
  let (Γ, A) := emptyCtx.bindB (univB 0)
  let (Γ, x) := Γ.bindB A
  let (Γ, y) := Γ.bindB A
  let (Γ, z) := Γ.bindB A
  let (Γ, p) := Γ.bindB (pathB A x y)
  let (Γ, q) := Γ.bindB (pathB A x z)
  let ΓA := Γ
  let iLvl := Γ.dlvl
  let (Γ, iD) := Γ.bindDB
  let hc : Bld := hcompB A [(eq0F iD, fun k => pappB p k), (eq1F iD, fun k => pappB q k)] x
  expectOk r "hcomp A [(i=0) ↦ k. p@k, (i=1) ↦ k. q@k] x : A  (A neutral type)"
    (do let ty ← infer Γ (Γ.tm hc); guard (convTy Γ ty (Γ.ev A)) "wrong type")
  let v := Γ.ev hc
  report r "under free i it stays a stuck Neu.hcomp" (match v with | .neu (.hcomp _ _ _) => true | _ => false)
    s!"value: {Γ.show (quote Γ (Γ.ev A) v)}"
  let v0 := act [(iLvl, .d0)] v
  let v1 := act [(iLvl, .d1)] v
  report r "actDim (i ↦ 0) wakes it up to wall a at k=1: p @ 1 ≡ y"
    (conv ΓA (ΓA.ev A) v0 (ΓA.ev y)) s!"value: {ΓA.show (quote ΓA (ΓA.ev A) v0)}"
  report r "actDim (i ↦ 1) wakes it up to wall b at k=1: q @ 1 ≡ z"
    (conv ΓA (ΓA.ev A) v1 (ΓA.ev z)) s!"value: {ΓA.show (quote ΓA (ΓA.ev A) v1)}"
  report r "(neg) i ↦ 0 result is not ≡ z" (!conv ΓA (ΓA.ev A) v0 (ΓA.ev z))
  let pv := Γ.ev (pappB p iD)
  report r "neutral path application p @ i wakes up to x under i ↦ 0"
    ((match pv with | .neu (.papp _ _) => true | _ => false) && conv ΓA (ΓA.ev A) (act [(iLvl, .d0)] pv) (ΓA.ev x))
  expectFail r "(neg) hcomp wall/base mismatch: hcomp A [(i=0) ↦ k. y] x"
    (do let _ ← infer Γ (Γ.tm (hcompB A [(eq0F iD, fun _ => y)] x)); pure ()) "does not agree with the base"
  let (Γ2, p') := ΓA.bindB (pathB A x y)
  let (Γ2, iD2) := Γ2.bindDB
  expectFail r "(neg) hcomp overlap mismatch: [(i=0) ↦ k. p@k, (i=0) ↦ k. p'@k] with p, p' distinct"
    (do let _ ← infer Γ2 (Γ2.tm (hcompB A [(eq0F iD2, fun k => pappB p k), (eq0F iD2, fun k => pappB p' k)] x)); pure ())
    "disagree on their overlap"
  expectFail r "(neg) path with wrong endpoint: <i> x : Path A x y"
    (check ΓA (ΓA.tm (plamB fun _ => x)) (ΓA.ev (pathB A x y))) "endpoint @1"
  expectFail r "(neg) Glue with an equivalence of the wrong type: Glue A [(i=0) ↦ (A, idEquiv A)] where … : Equiv A A ≠ Equiv A B"
    (do let (Γg, Bt) := emptyCtx.bindB (univB 0)
        let (Γg, Ct) := Γg.bindB (univB 0)
        let (Γg, iG) := Γg.bindDB
        let _ ← infer Γg (Γg.tm (glueTyB Ct [(eq0F iG, Bt, idEquivM Bt)])); pure ())
    "type mismatch"
  expectFail r "(neg) bare ua body <i> Glue B [...] claimed at Path U0 A A (wrong endpoint)"
    (closedCheck (lamB fun A => lamB fun B => lamB fun e => plamB fun i => glueTyB B [(eq0F i, A, e), (eq1F i, B, idEquivM B)])
      (piB (univB 0) fun A => piB (univB 0) fun B => piB (equivB A B) fun _ => pathB (univB 0) A A))
    "endpoint @1"
  expectFail r "(neg) transp along a non-constant neutral line with φ = ⊤"
    (do let (Γt, Ap) := emptyCtx.bindB (univB 0)
        let (Γt, Bp) := Γt.bindB (univB 0)
        let (Γt, L) := Γt.bindB (pathB (univB 0) Ap Bp)
        let (Γt, a) := Γt.bindB Ap
        let _ ← infer Γt (Γt.tm (transpB (fun i => pappB L i) topF a)); pure ())
    "constancy"

  section_ "Test 4: subtypePathSec (section, definitional via β/η)"
  expectOk r "check emptyCtx subtypePathSec : Π A P s t p, Path _ (congIncl (subtypePath p)) p"
    (closedCheck (subtypePathSec_tm 0 0) (subtypePathSec_ty 0 0))
  expectFail r "(neg) <_> p : Path _ (congIncl (subtypePath p)) q for an unrelated q"
    (closedCheck
      (subsetTele 0 0 (fun _ _ _ _ => lamB fun p => lamB fun _ => subtypePathSecM p) false)
      (subsetTele 0 0 (fun A P s t => piB (pathB A (fstB s) (fstB t)) fun p => piB (pathB A (fstB s) (fstB t)) fun q =>
        pathB (pathB A (fstB s) (fstB t)) (congInclM (subtypePathM A P s t p)) q) true))
    "endpoint @1"

  section_ "Test 5: isPropToPathP, isPropPathP, subtypePathRet (walls, overlaps, endpoints)"
  expectOk r "isPropToPathP checks (2 walls + base, endpoints b0/b1)" (closedCheck (isPropToPathP_tm 0) (isPropToPathP_ty 0))
  expectOk r "isPropPathP checks (4 walls, 4 overlaps, boundary p/q)" (closedCheck (isPropPathP_tm 0) (isPropPathP_ty 0))
  expectOk r "subtypePathRet checks" (closedCheck (subtypePathRet_tm 0 0) (subtypePathRet_ty 0 0))
  expectFail r "(neg) isPropToPathP with (i=1)-wall replaced by `\\_ → b1` (wall/base mismatch)"
    (closedCheck
      (propLineTele 0 (fun _ _ Bp _ _ _ => lamB fun b0 => lamB fun b1 =>
        plamB fun i => hcompB (pappB Bp i) [(eq0F i, fun _ => b0), (eq1F i, fun _ => b1)]
          (transpB (fun k => pappB Bp (minD i k)) (eq0F i) b0)) false)
      (isPropToPathP_ty 0)) "does not agree with the base"
  expectFail r "(neg) isPropPathP with the (j=1)-wall using p instead of q (boundary wrong)"
    (closedCheck
      (propLineTele 0 (fun _ _ Bp _ _ hp => lamB fun b0 => lamB fun b1 => lamB fun p => lamB fun q =>
        let h := fun (i : DB) => pappB hp i
        let B := fun (i : DB) => pappB Bp i
        let _ := q
        plamB fun j => plamB fun i => hcompB (B i)
          [ (eq0F i, fun k => pappB (app2 (h d0D) b0 b0) k), (eq1F i, fun k => pappB (app2 (h d1D) b1 b1) k)
          , (eq0F j, fun k => pappB (app2 (h i) (pappB p i) (pappB p i)) k)
          , (eq1F j, fun k => pappB (app2 (h i) (pappB p i) (pappB p i)) k) ] (pappB p i)) false)
      (isPropPathP_ty 0)) "endpoint @1"

  section_ "Test 6: computational propExt"
  expectOk r "propExt : Π (P Q : hProp 0) (f : P → Q) (g : Q → P), Path (hProp 0) P Q"
    (closedCheck (propExt_tm 0) (propExt_ty 0))
  let (Γ, P) := emptyCtx.bindB (hPropB 0)
  let (Γ, Q) := Γ.bindB (hPropB 0)
  let (Γ, f) := Γ.bindB (piB (fstB P) fun _ => fstB Q)
  let (Γ, g) := Γ.bindB (piB (fstB Q) fun _ => fstB P)
  let (Γ, pp) := Γ.bindB (fstB P)
  let pe := propExtM 0 P Q f g
  let hP := Γ.ev (hPropB 0)
  report r "propExt f g @ 0 ≡ P" (conv Γ hP (Γ.ev (pappB pe d0D)) (Γ.ev P))
  report r "propExt f g @ 1 ≡ Q" (conv Γ hP (Γ.ev (pappB pe d1D)) (Γ.ev Q))
  report r "(neg) propExt f g @ 0 ≢ Q" (!conv Γ hP (Γ.ev (pappB pe d0D)) (Γ.ev Q))
  let tr := transpB (fun i => fstB (pappB pe i)) botF pp
  match infer Γ (Γ.tm tr) with
  | .error e => report r "transp (i. fst (propExt f g @ i)) ⊥ p type-checks" false e
  | .ok ty =>
    report r "transp (i. fst (propExt f g @ i)) ⊥ p type-checks at fst Q" (convTy Γ ty (Γ.ev (fstB Q)))
    let nf := quote Γ ty (Γ.ev tr)
    let nTransp := nf.count fun t => match t with | .transp .. => true | _ => false
    let nHComp := nf.count fun t => match t with | .hcomp .. => true | _ => false
    report r "its normal form contains no Glue nodes" (!nf.containsGlue)
      s!"normal form: {Γ.show nf}\n       (stuck transp nodes: {nTransp}, stuck hcomp nodes: {nHComp}; names: x0=P x1=Q x2=f x3=g x4=p)"
    let expected := hcompB (fstB Q) [] (hcompB (fstB Q) [] (transpB (fun _ => fstB Q) botF (appB f pp)))
    report r "its normal form is exactly hcomp Q.1 [] (hcomp Q.1 [] (transp (_. Q.1) ⊥ (f p)))"
      (conv Γ ty (Γ.ev tr) (Γ.ev expected))

  section_ "Extra: structural transp/hcomp rules (Π, Σ, PathP→hcompU, Glue δ-branch, hcomp Glue)"
  let uaN : Bld := uaM 0 boolB boolB notEquivB
  let idB : Bld := lamB fun b => b
  -- Π: (transp (i. Bool → ua not @ i) ⊥ id) true ≡ not true
  let tPi := appB (transpB (fun i => piB boolB fun _ => pappB uaN i) botF idB) ttB
  expectOk r "transp in Π: (transp (i. Bool → ua not @ i) ⊥ id) true : Bool"
    (do let ty ← infer emptyCtx tPi.close; guard (convTy emptyCtx ty .bool) "wrong type")
  report r "transp in Π: … ≡ false" (conv emptyCtx .bool (emptyCtx.eval tPi.close) .ff)
  -- Σ: transp (i. (ua not @ i) × Bool) ⊥ (true, true) ≡ (false, true)
  let sigT := fun (i : DB) => sigmaB (pappB uaN i) fun _ => boolB
  let tSig := transpB sigT botF (pairB ttB ttB)
  let sigV := emptyCtx.eval (sigmaB boolB fun _ => boolB).close
  expectOk r "transp in Σ type-checks" (do let _ ← infer emptyCtx tSig.close; pure ())
  report r "transp in Σ: … ≡ (false, true)" (conv emptyCtx sigV (emptyCtx.eval tSig.close) (.pair .ff .tt))
  -- inverse path: transp (i. ua not @ ~i) ⊥ true ≡ false  (uses not's own contractible fibres)
  let tInv := transpB (fun i => pappB uaN (revD i)) botF ttB
  expectOk r "transp along (ua not)⁻¹ type-checks" (do let _ ← infer emptyCtx tInv.close; pure ())
  report r "transp along (ua not)⁻¹: true ≡ false (fibre centre of notEquiv)"
    (conv emptyCtx .bool (emptyCtx.eval tInv.close) .ff) s!"nf: {emptyCtx.show (quote emptyCtx .bool (emptyCtx.eval tInv.close))}"
  -- Glue elements, hcomp in Glue, Glue transp δ-branch (line constant in i, faces on outer j)
  let jL := emptyCtx.dlvl
  let (Γj, jD) := emptyCtx.bindDB
  let gEl : Bld := glueB [(eq0F jD, ttB), (eq1F jD, ffB)] ffB
  expectOk r "glue [(j=0) ↦ true, (j=1) ↦ false] false : ua not @ j"
    (check Γj (Γj.tm gEl) (Γj.ev (pappB uaN jD)))
  expectFail r "(neg) glue [(j=0) ↦ true, (j=1) ↦ true] false : ua not @ j (fst e t ≢ a at j=1)"
    (check Γj (Γj.tm (glueB [(eq0F jD, ttB), (eq1F jD, ttB)] ffB)) (Γj.ev (pappB uaN jD))) "fst e t"
  let hcG := hcompB (pappB uaN jD) [] gEl
  expectOk r "hcomp (ua not @ j) [] (glue …) type-checks" (do let _ ← infer Γj (Γj.tm hcG); pure ())
  let hv := Γj.ev hcG
  report r "hcomp in Glue computes to a glue value under free j" (match hv with | .glue _ _ => true | _ => false)
  report r "… and under j ↦ 0 / j ↦ 1 gives true / false"
    (conv emptyCtx .bool (act [(jL, .d0)] hv) .tt && conv emptyCtx .bool (act [(jL, .d1)] hv) .ff)
  let tD := transpB (fun _ => pappB uaN jD) botF gEl
  expectOk r "transp (i. ua not @ j) ⊥ (glue …) type-checks (δ = ∀i.ψ = (j=0)∨(j=1))"
    (do let _ ← infer Γj (Γj.tm tD); pure ())
  let tv := Γj.ev tD
  report r "Glue transp δ-branch: under j ↦ 0 / j ↦ 1 gives true / false"
    (conv emptyCtx .bool (act [(jL, .d0)] tv) .tt && conv emptyCtx .bool (act [(jL, .d1)] tv) .ff)
    s!"nf (free j): {Γj.show (quote Γj (Γj.ev (pappB uaN jD)) tv)}"
  -- Glue transp, general branch: face depends on the transport dimension AND a free dimension.
  -- Line  i ↦ Glue Bool [(i=0 ∨ j=0) ↦ (Bool, notEquiv)]  ; φ[1/i] = (j=0) ≠ ⊤, δ = ∀i.ψ = (j=0).
  let gLine : DB → DB → Bld := fun jb i =>
    glueTyB boolB [(orF (eq0F i) (eq0F jb), boolB, notEquivB)]
  let tG := fun (jb : DB) (φ : FB) (a : Bld) => transpB (fun i => gLine jb i) φ a
  let jTop := (Γj.ev (gLine jD d1D)) -- type at i = 1 for free j (checked below via infer)
  let tG0 : Bld := tG jD botF ttB
  expectOk r "Glue line (i=0 ∨ j=0 ↦ (Bool, not)) over free j is a well-formed type"
    (do let _ ← infer Γj (Γj.tm (gLine jD (fdim Γj.dlvl))) ; pure ())
  expectOk r "transp (i. Glue Bool [(i=0 ∨ j=0) ↦ (Bool, not)]) ⊥ true type-checks (face at i=1 is (j=0) ≠ ⊤)"
    (do let ty ← infer Γj (Γj.tm tG0)
        guard (convTy Γj ty jTop) "result type is not the line at i=1")
  report r "… the face of the endpoint type is not ⊤ (endpoint type is a genuine Glue)"
    (match jTop with | .glueTy _ [([(_, false)], _, _)] => true | _ => false)
    s!"line@1 = {Γj.showTy jTop}"
  let tGv := Γj.ev tG0
  report r "… free-j value is a glue element (general `none` branch, not collapsed to T)"
    (match tGv with | .glue _ _ => true | _ => false)
    s!"value (free j): {Γj.showVal jTop tGv}"
  -- substitution agrees with transporting the specialised (closed) line
  let spec := fun (b : Bool) (a : Bld) =>
    emptyCtx.eval (tG (if b then d1D else d0D) botF a).close
  for (aName, a, av) in [("true", ttB, Val.tt), ("false", ffB, Val.ff)] do
    let tv := (Γj.ev (tG jD botF a))
    let at0 := act [(jL, .d0)] tv
    let at1 := act [(jL, .d1)] tv
    report r s!"transp … {aName}: j↦0 (face ⊤, T side) ≡ transport of the specialised line ≡ {aName}"
      (conv emptyCtx .bool at0 (spec false a) && conv emptyCtx .bool at0 av)
    report r s!"transp … {aName}: j↦1 (face ⊥, base) ≡ transport of the specialised line ≡ not {aName}"
      (conv emptyCtx .bool at1 (spec true a) &&
        conv emptyCtx .bool at1 (match av with | .tt => .ff | _ => .tt))
  -- the specialised result types are the specialised endpoint types
  report r "result type under j↦0 is Bool (face ⊤); under j↦1 is Bool (face ⊥, Glue collapses)"
    (convTy emptyCtx (act [(jL, .d0)] jTop) .bool && convTy emptyCtx (act [(jL, .d1)] jTop) .bool)
  -- with a non-trivial φ = (j=0): line is constant under φ, result must restrict to a0 there
  expectOk r "transp (i. Glue …) (j=0) true type-checks (constancy of the line holds on j=0)"
    (do let ty ← infer Γj (Γj.tm (tG jD (eq0F jD) ttB))
        guard (convTy Γj ty jTop) "wrong type")
  report r "… and with φ = (j=0) the value restricts to `true` under j↦0"
    (conv emptyCtx .bool (act [(jL, .d0)] (Γj.ev (tG jD (eq0F jD) ttB))) .tt)
  expectFail r "(neg) same transp with φ = (j=1): line is not constant on j=1 (rejected by the constancy check)"
    (do let _ ← infer Γj (Γj.tm (tG jD (eq1F jD) ttB)); pure ()) "constancy"
  expectFail r "(neg) transp (i. Glue …) ⊥ (λx.x): a function is not an element of the line at i=0 (≡ Bool)"
    (do let _ ← infer Γj (Γj.tm (tG jD botF idB)); pure ()) "non-Π"
  -- PathP in U: transp (i. Path U0 Bool (ua not @ i)) ⊥ refl gives an hcompU line
  let tP := transpB (fun i => pathB (univB 0) boolB (pappB uaN i)) botF (plamB fun _ => boolB)
  expectOk r "transp (i. Path U0 Bool (ua not @ i)) ⊥ (<_> Bool) : Path U0 Bool Bool"
    (do let ty ← infer emptyCtx tP.close
        guard (convTy emptyCtx ty (emptyCtx.eval (pathB (univB 0) boolB boolB).close)) "wrong type")
  let pv := emptyCtx.eval tP.close
  let mid := evalPApp pv (.var 0)
  report r "… its interior is an hcompU value; endpoints @0, @1 ≡ Bool"
    ((match mid with | .hcompU _ _ _ => true | _ => false) &&
      convTy emptyCtx (evalPApp pv .d0) .bool && convTy emptyCtx (evalPApp pv .d1) .bool)
    s!"interior (j free): {Γj.showTy mid}"
  let stuck := emptyCtx.eval (transpB (fun j => pappB tP j) botF ttB).close
  report r "[known limitation] transp along an hcompU line stays a stuck Neu.transp"
    (match stuck with | .neu (.transp _ _ _) => true | _ => false)

  section_ "Regularity tests (φ = ⊤ is definitional in CCHM; φ = ⊥ has NO regularity, by design)"
  let (ΓR, AR) := emptyCtx.bindB (univB 0)
  let (ΓR, aR) := ΓR.bindB AR
  let (ΓR, pbR) := ΓR.bindB (pathB boolB ttB ffB)
  let AV := ΓR.ev AR
  let isStuckTransp : Val → Bool := fun v => match v with | .neu (.transp _ _ _) => true | _ => false
  -- (1) syntactically constant neutral line
  let cLine := fun (_ : DB) => AR
  expectOk r "[φ=⊤] transp (_. A) ⊤ a : A  (A a neutral type)"
    (do let ty ← infer ΓR (ΓR.tm (transpB cLine topF aR)); guard (convTy ΓR ty AV) "wrong type")
  report r "[φ=⊤] transp (_. A) ⊤ a ≡ a  (trivial-face rule, definitional)"
    (conv ΓR AV (ΓR.ev (transpB cLine topF aR)) (ΓR.ev aR))
  let vBot := ΓR.ev (transpB cLine botF aR)
  expectOk r "[φ=⊥] transp (_. A) ⊥ a : A  type-checks"
    (do let ty ← infer ΓR (ΓR.tm (transpB cLine botF aR)); guard (convTy ΓR ty AV) "wrong type")
  report r "[no regularity, by design (CCHM)] transp (_. A) ⊥ a stays a stuck Neu.transp (EXPECTED, not a failure)"
    (isStuckTransp vBot) s!"nf: {ΓR.show (quote ΓR AV vBot)}"
  report r "[no regularity, by design (CCHM)] transp (_. A) ⊥ a is NOT ≡ a (EXPECTED)"
    (!conv ΓR AV vBot (ΓR.ev aR))
  -- (2) line constant only AFTER evaluation:  i ↦ (λ_. A) (p @ i),  p : Path Bool true false neutral
  let kLine := fun (i : DB) =>
    appB (annB (lamB fun _ => AR) (piB boolB fun _ => univB 0)) (pappB pbR i)
  let (ΓRi, iR) := ΓR.bindDB
  report r "(setup) the line is NOT syntactically constant: its term mentions the dimension"
    (contains (ΓRi.show (ΓRi.tm (kLine iR))) "@")
    s!"line term: {ΓRi.show (ΓRi.tm (kLine iR))}"
  report r "(setup) …but it EVALUATES to the constant line A (β-redex disappears in NbE)"
    (convTy ΓRi (ΓRi.ev (kLine iR)) (ΓRi.ev AR))
  expectOk r "[φ=⊤] transp (i. (λ_.A)(p@i)) ⊤ a : A  (constancy check passes after evaluation)"
    (do let ty ← infer ΓR (ΓR.tm (transpB kLine topF aR)); guard (convTy ΓR ty AV) "wrong type")
  report r "[φ=⊤] … ≡ a  (definitional)"
    (conv ΓR AV (ΓR.ev (transpB kLine topF aR)) (ΓR.ev aR))
  let vK := ΓR.ev (transpB kLine botF aR)
  report r "[no regularity, by design (CCHM)] transp (i. (λ_.A)(p@i)) ⊥ a stays stuck (EXPECTED), not ≡ a"
    (isStuckTransp vK && !conv ΓR AV vK (ΓR.ev aR)) s!"nf: {ΓR.show (quote ΓR AV vK)}"
  report r "… and it is conv to the stuck transp along the syntactically constant line (same evaluated line)"
    (conv ΓR AV vK vBot)
  -- (3) Π line, constant neutral codomain: structural rule fires, NOT regularity
  let (ΓP, fR) := ΓR.bindB (piB AR fun _ => AR)
  let piLine := fun (_ : DB) => piB AR fun _ => AR
  let piTy := ΓP.ev (piB AR fun _ => AR)
  report r "[φ=⊤] transp (_. A → A) ⊤ f ≡ f"
    (conv ΓP piTy (ΓP.ev (transpB piLine topF fR)) (ΓP.ev fR))
  let vPi := ΓP.ev (transpB piLine botF fR)
  report r "[no regularity, by design (CCHM)] transp (_. A → A) ⊥ f reduces structurally (λx. transp A ⊥ (f (transp A ⊥ x))), not ≡ f"
    (match vPi with | .lam .. => true | _ => false)
    s!"nf: {ΓP.show (quote ΓP piTy vPi)}\n       conv to f: {conv ΓP piTy vPi (ΓP.ev fR)}"
  -- (4) Glue line whose face is ⊥ for all i after substitution (README edge case).
  --     line i ↦ Glue A [(j=0) ↦ (T, e)], A T e neutral, j free; j ↦ 1 collapses the line to A.
  let (ΓG, TG) := ΓR.bindB (univB 0)
  let (ΓG, eG) := ΓG.bindB (equivB TG AR)
  let (ΓG, tG) := ΓG.bindB TG
  let ΓG0 := ΓG
  let jG := ΓG.dlvl
  let (ΓG, jD) := ΓG.bindDB
  let gl : Bld := glueTyB AR [(eq0F jD, TG, eG)]
  let lineG := fun (_ : DB) => gl
  let a0G : Bld := glueB [(eq0F jD, tG)] (appB (fstB eG) tG)
  expectOk r "(setup) a0 = glue [(j=0) ↦ t] (e.1 t) : Glue A [(j=0) ↦ (T,e)]"
    (check ΓG (ΓG.tm a0G) (ΓG.ev gl))
  expectOk r "[φ=⊤] transp (_. Glue A [(j=0) ↦ (T,e)]) ⊤ a0 type-checks and ≡ a0"
    (do let ty ← infer ΓG (ΓG.tm (transpB lineG topF a0G))
        guard (convTy ΓG ty (ΓG.ev gl)) "wrong type"
        guard (conv ΓG (ΓG.ev gl) (ΓG.ev (transpB lineG topF a0G)) (ΓG.ev a0G)) "not ≡ a0")
  let vG := ΓG.ev (transpB lineG botF a0G)
  expectOk r "[φ=⊥] transp (_. Glue A [(j=0) ↦ (T,e)]) ⊥ a0 type-checks"
    (do let ty ← infer ΓG (ΓG.tm (transpB lineG botF a0G)); guard (convTy ΓG ty (ΓG.ev gl)) "wrong type")
  report r "[no regularity, by design (CCHM)] transp along the constant Glue line (j free) ⊥ a0 is not collapsed to a0"
    (!conv ΓG (ΓG.ev gl) vG (ΓG.ev a0G)) s!"value: {ΓG.show (quote ΓG (ΓG.ev gl) vG)}"
  -- substitute j ↦ 1 : the line is Glue A [] ≡ A, φ(1/i) = ⊥ for all i
  let sub1 := act [(jG, .d1)] vG
  let direct1 := ΓG0.ev (transpB (fun _ => AR) botF (appB (fstB eG) tG))
  let wrapped := ΓG0.ev (hcompB AR [] (hcompB AR [] (transpB (fun _ => AR) botF (appB (fstB eG) tG))))
  report r "[known limitation, no empty-hcomp rule] (j↦1): transport-then-substitute ≢ substitute-then-transport (EXPECTED)"
    (!conv ΓG0 AV sub1 direct1)
    s!"transport-then-subst nf: {ΓG0.show (quote ΓG0 AV sub1)}\n       subst-then-transport nf: {ΓG0.show (quote ΓG0 AV direct1)}"
  report r "[known limitation] … and the discrepancy is exactly two empty hcomps: sub1 ≡ hcomp A [] (hcomp A [] direct1)"
    (conv ΓG0 AV sub1 wrapped)

  let t ← r.get
  IO.println s!"\nSUMMARY: {t.pass} passed, {t.fail} failed"
  return (if t.fail == 0 then 0 else 1)

end Cubical.Tests

def main : IO UInt32 := Cubical.Tests.main
