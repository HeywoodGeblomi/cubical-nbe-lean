import Cubical.Check
/-!
# Layer 4: superset–subset instantiation (user's §2.3 + patch definitions)

There are no implicit arguments or universe polymorphism in the object language, so:
* each user definition is a *macro* (Lean function on HOAS builders) that inlines the
  term exactly as written in §2.3 with its implicit arguments made explicit
  (this is δ-unfolding of the definition at each use);
* each definition also has a *closed generic instance* (λ-abstracted over all of its
  parameters, at concrete universe levels) that is type-checked in `emptyCtx`;
* each macro's output is wrapped in `ann _ T` with its §2.3 type, i.e. it behaves as a
  typed constant (δ-unfolding keeps the type); this is what makes β-redexes such as
  `isPropToPathP … @ i` inferable;
* universe levels are instantiated at the meta level (`ℓ = 0` for propositions and
  for `A`; `propExt` uses `subtypePath` with superset `U 0 : U 1`).
* `(i : I) → B i` arguments (I-functions, not in the core syntax) are encoded as
  paths: a type line `B` becomes `Bp : Path (U ℓ) B0 B1`, and `h : (i:I) → isProp (B i)`
  becomes `hp : PathP (i. isProp (Bp @ i)) h0 h1` (endpoints as extra arguments).
-/
namespace Cubical

/-! ## Basic definitions -/
def hPropB (ℓ : Nat) : Bld := sigmaB (univB ℓ) fun A => isPropB A
def subsetB (A P : Bld) : Bld := sigmaB A fun x => fstB (appB P x)
def congB (f p : Bld) : Bld := plamB fun i => appB f (pappB p i)
/-- `Emb A = Σ (B : U ℓ) (f : B → A), (x y : B) → isEquiv (cong f)` -/
def embB (ℓ : Nat) (A : Bld) : Bld :=
  sigmaB (univB ℓ) fun B => sigmaB (piB B fun _ => A) fun f =>
    piB B fun x => piB B fun y =>
      isEquivB (pathB B x y) (pathB A (appB f x) (appB f y))
        (annB (lamB fun p => congB f p) (piB (pathB B x y) fun _ => pathB A (appB f x) (appB f y)))

/-- `idEquiv A = (\x → x, \y → ((y, <_> y), \fib → <i> (snd fib @ ~i, <j> snd fib @ (~i ∨ j))))` -/
def idEquivM (_A : Bld) : Bld :=
  pairB (lamB fun x => x) (lamB fun y =>
    pairB (pairB y (plamB fun _ => y)) (lamB fun fib =>
      plamB fun i => pairB (pappB (sndB fib) (revD i)) (plamB fun j => pappB (sndB fib) (maxD (revD i) j))))

/-! ## 1. isPropToPathP -/
def isPropToPathPM (B : DB → Bld) (h : DB → Bld) (b0 b1 : Bld) : Bld :=
  flip annB (pathPB B b0 b1) <| plamB fun i => hcompB (B i)
    [ (eq0F i, fun _ => b0)
    , (eq1F i, fun j => pappB (app2 (h d1D) (transpB (fun k => B k) botF b0) b1) j) ]
    (transpB (fun k => B (minD i k)) (eq0F i) b0)

/-- Generic line-of-props telescope: `B0 B1 : U ℓ`, `Bp : Path (U ℓ) B0 B1`,
`h0 : isProp B0`, `h1 : isProp B1`, `hp : PathP (i. isProp (Bp @ i)) h0 h1`. -/
def propLineTele (ℓ : Nat) (k : Bld → Bld → Bld → Bld → Bld → Bld → Bld) (pi' : Bool) : Bld :=
  let bind := fun (A : Bld) (f : Bld → Bld) => if pi' then piB A f else lamB f
  bind (univB ℓ) fun B0 => bind (univB ℓ) fun B1 => bind (pathB (univB ℓ) B0 B1) fun Bp =>
  bind (isPropB B0) fun h0 => bind (isPropB B1) fun h1 =>
  bind (pathPB (fun i => isPropB (pappB Bp i)) h0 h1) fun hp => k B0 B1 Bp h0 h1 hp

def isPropToPathP_ty (ℓ : Nat) : Bld :=
  propLineTele ℓ (fun B0 B1 Bp _ _ _ => piB B0 fun b0 => piB B1 fun b1 =>
    pathPB (fun i => pappB Bp i) b0 b1) true
def isPropToPathP_tm (ℓ : Nat) : Bld :=
  propLineTele ℓ (fun _ _ Bp _ _ hp => lamB fun b0 => lamB fun b1 =>
    isPropToPathPM (fun i => pappB Bp i) (fun i => pappB hp i) b0 b1) false

/-! ## 2–3. congIncl, subtypePath, subtypePathSec -/
def congInclM (r : Bld) : Bld := plamB fun i => fstB (pappB r i)

def subtypePathM (A P s t p : Bld) : Bld :=
  flip annB (pathB (subsetB A P) s t) <| plamB fun i => pairB (pappB p i)
    (pappB (isPropToPathPM (fun i => fstB (appB P (pappB p i))) (fun i => sndB (appB P (pappB p i)))
      (sndB s) (sndB t)) i)

def subtypePathSecM (p : Bld) : Bld := plamB fun _ => p

/-- Telescope `(A : U ℓA) (P : A → hProp ℓP) (s t : Subset A P)`. -/
def subsetTele (ℓA ℓP : Nat) (k : Bld → Bld → Bld → Bld → Bld) (pi' : Bool) : Bld :=
  let bind := fun (A : Bld) (f : Bld → Bld) => if pi' then piB A f else lamB f
  bind (univB ℓA) fun A => bind (piB A fun _ => hPropB ℓP) fun P =>
  bind (subsetB A P) fun s => bind (subsetB A P) fun t => k A P s t

def subtypePath_ty (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun A P s t => piB (pathB A (fstB s) (fstB t)) fun _ => pathB (subsetB A P) s t) true
def subtypePath_tm (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun A P s t => lamB fun p => subtypePathM A P s t p) false

def subtypePathSec_ty (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun A P s t => piB (pathB A (fstB s) (fstB t)) fun p =>
    pathB (pathB A (fstB s) (fstB t)) (congInclM (subtypePathM A P s t p)) p) true
def subtypePathSec_tm (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun _ _ _ _ => lamB fun p => subtypePathSecM p) false

/-! ## 4. isPropPathP (boundary-exact 2D hcomp) -/
def isPropPathPM (B : DB → Bld) (h : DB → Bld) (b0 b1 p q : Bld) : Bld :=
  flip annB (pathB (pathPB B b0 b1) p q) <| plamB fun j => plamB fun i => hcompB (B i)
    [ (eq0F i, fun k => pappB (app2 (h d0D) b0 b0) k)
    , (eq1F i, fun k => pappB (app2 (h d1D) b1 b1) k)
    , (eq0F j, fun k => pappB (app2 (h i) (pappB p i) (pappB p i)) k)
    , (eq1F j, fun k => pappB (app2 (h i) (pappB p i) (pappB q i)) k) ]
    (pappB p i)

def isPropPathP_ty (ℓ : Nat) : Bld :=
  propLineTele ℓ (fun B0 B1 Bp _ _ _ => piB B0 fun b0 => piB B1 fun b1 =>
    isPropB (pathPB (fun i => pappB Bp i) b0 b1)) true
def isPropPathP_tm (ℓ : Nat) : Bld :=
  propLineTele ℓ (fun _ _ Bp _ _ hp => lamB fun b0 => lamB fun b1 => lamB fun p => lamB fun q =>
    isPropPathPM (fun i => pappB Bp i) (fun i => pappB hp i) b0 b1 p q) false

/-! ## 5. subtypePathRet -/
def subtypePathRetM (P s t r : Bld) : Bld :=
  let B := fun (i : DB) => fstB (appB P (fstB (pappB r i)))
  let h := fun (i : DB) => sndB (appB P (fstB (pappB r i)))
  let q1 := isPropToPathPM B h (sndB s) (sndB t)
  let q2 := plamB fun i => sndB (pappB r i)
  let sq := isPropPathPM B h (sndB s) (sndB t) q1 q2
  plamB fun j => plamB fun i => pairB (fstB (pappB r i)) (pappB (pappB sq j) i)

def subtypePathRet_ty (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun A P s t => piB (pathB (subsetB A P) s t) fun r =>
    pathB (pathB (subsetB A P) s t) (subtypePathM A P s t (congInclM r)) r) true
def subtypePathRet_tm (ℓA ℓP : Nat) : Bld :=
  subsetTele ℓA ℓP (fun _ P s t => lamB fun r => subtypePathRetM P s t r) false

/-! ## 6. ua, propBiimplToEquiv, isPropIsProp, propExt -/
/-- `ua e = <i> Glue B [(i=0) ↦ (A, e), (i=1) ↦ (B, idEquiv B)]` -/
def uaM (ℓ : Nat) (A B e : Bld) : Bld :=
  flip annB (pathB (univB ℓ) A B) <| plamB fun i => glueTyB B [(eq0F i, A, e), (eq1F i, B, idEquivM B)]

def ua_ty (ℓ : Nat) : Bld :=
  piB (univB ℓ) fun A => piB (univB ℓ) fun B => piB (equivB A B) fun _ => pathB (univB ℓ) A B
def ua_tm (ℓ : Nat) : Bld := lamB fun A => lamB fun B => lamB fun e => uaM ℓ A B e

def idEquiv_ty (ℓ : Nat) : Bld := piB (univB ℓ) fun A => equivB A A
def idEquiv_tm : Bld := lamB fun A => idEquivM A

def propBiimplToEquivM (ℓ : Nat) (P Q f g : Bld) : Bld :=
  flip annB (equivB (fstB P) (fstB Q)) <| pairB f (lamB fun y =>
    let center := pairB (appB g y) (app2 (sndB Q) (appB f (appB g y)) y)
    pairB center (lamB fun fib =>
      subtypePathM (fstB P)
        (flip annB (piB (fstB P) fun _ => hPropB ℓ) <| lamB fun x => pairB (pathB (fstB Q) (appB f x) y)
          (lamB fun p => lamB fun q => isPropPathPM (fun _ => fstB Q) (fun _ => sndB Q) (appB f x) y p q))
        center fib (app2 (sndB P) (appB g y) (fstB fib))))

/-- Telescope `(P Q : hProp ℓ) (f : fst P → fst Q) (g : fst Q → fst P)`. -/
def biimplTele (ℓ : Nat) (k : Bld → Bld → Bld → Bld → Bld) (pi' : Bool) : Bld :=
  let bind := fun (A : Bld) (f : Bld → Bld) => if pi' then piB A f else lamB f
  bind (hPropB ℓ) fun P => bind (hPropB ℓ) fun Q =>
  bind (piB (fstB P) fun _ => fstB Q) fun f => bind (piB (fstB Q) fun _ => fstB P) fun g => k P Q f g

def propBiimplToEquiv_ty (ℓ : Nat) : Bld := biimplTele ℓ (fun P Q _ _ => equivB (fstB P) (fstB Q)) true
def propBiimplToEquiv_tm (ℓ : Nat) : Bld := biimplTele ℓ (fun P Q f g => propBiimplToEquivM ℓ P Q f g) false

def isPropIsPropM (A h1 h2 : Bld) : Bld :=
  flip annB (pathB (isPropB A) h1 h2) <| plamB fun i => lamB fun x => lamB fun y =>
    pappB (isPropPathPM (fun _ => A) (fun _ => h1) x y (app2 h1 x y) (app2 h2 x y)) i

def isPropIsProp_ty (ℓ : Nat) : Bld := piB (univB ℓ) fun A => isPropB (isPropB A)
def isPropIsProp_tm : Bld := lamB fun A => lamB fun h1 => lamB fun h2 => isPropIsPropM A h1 h2

/-- `propExt f g = subtypePath {P := \X → (isProp X, isPropIsProp)} (ua (propBiimplToEquiv f g))` -/
def propExtM (ℓ : Nat) (P Q f g : Bld) : Bld :=
  subtypePathM (univB ℓ)
    (flip annB (piB (univB ℓ) fun _ => hPropB ℓ) <|
      lamB fun X => pairB (isPropB X) (lamB fun h1 => lamB fun h2 => isPropIsPropM X h1 h2))
    P Q (uaM ℓ (fstB P) (fstB Q) (propBiimplToEquivM ℓ P Q f g))

def propExt_ty (ℓ : Nat) : Bld := biimplTele ℓ (fun P Q _ _ => pathB (hPropB ℓ) P Q) true
def propExt_tm (ℓ : Nat) : Bld := biimplTele ℓ (fun P Q f g => propExtM ℓ P Q f g) false

/-! ## Bool, not, and notEquiv via the cubical `isoToIsEquiv` (Cubical library) -/
def notB : Bld := lamB fun b => boolElimB (fun _ => boolB) ffB ttB b
/-- `notnot b : Path Bool (not (not b)) b` by Bool elimination. -/
def notnotB : Bld := lamB fun b =>
  boolElimB (fun b => pathB boolB (appB notB (appB notB b)) b) (plamB fun _ => ttB) (plamB fun _ => ffB) b

/-- `isoToIsEquiv` (cubical library, `Cubical.Foundations.Isomorphism`), with
`s : (b : B) → f (g b) ≡ b`, `t : (a : A) → g (f a) ≡ a`. -/
def isoToIsEquivM (A B f g s t : Bld) : Bld :=
  let lemIso := fun (y x0 x1 p0 p1 : Bld) =>
    let fill0 := fun (i k : DB) => hcompB A
      [(eq1F i, fun j => pappB (appB t x0) (minD k j)), (eq0F i, fun _ => appB g y),
       (eq0F k, fun _ => appB g (pappB p0 (revD i)))] (appB g (pappB p0 (revD i)))
    let fill1 := fun (i k : DB) => hcompB A
      [(eq1F i, fun j => pappB (appB t x1) (minD k j)), (eq0F i, fun _ => appB g y),
       (eq0F k, fun _ => appB g (pappB p1 (revD i)))] (appB g (pappB p1 (revD i)))
    let fill2 := fun (i k : DB) => hcompB A
      [(eq1F i, fun j => fill1 (minD k j) d1D), (eq0F i, fun j => fill0 (minD k j) d1D),
       (eq0F k, fun _ => appB g y)] (appB g y)
    let p := fun (i : DB) => fill2 i d1D
    let sq := fun (i j : DB) => hcompB A
      [(eq1F i, fun k => fill1 j (revD k)), (eq0F i, fun k => fill0 j (revD k)),
       (eq1F j, fun k => pappB (appB t (p i)) (revD k)), (eq0F j, fun _ => appB g y)] (fill2 i j)
    let sq1 := fun (i j : DB) => hcompB B
      [(eq1F i, fun k => pappB (appB s (pappB p1 (revD j))) k),
       (eq0F i, fun k => pappB (appB s (pappB p0 (revD j))) k),
       (eq1F j, fun k => pappB (appB s (appB f (p i))) k),
       (eq0F j, fun k => pappB (appB s y) k)] (appB f (sq i j))
    plamB fun i => pairB (p i) (plamB fun j => sq1 i (revD j))
  lamB fun y => pairB (pairB (appB g y) (appB s y)) (lamB fun z =>
    lemIso y (appB g y) (fstB z) (appB s y) (sndB z))

def notEquivB : Bld := pairB notB (isoToIsEquivM boolB boolB notB notB notnotB notnotB)
def notEquiv_ty : Bld := equivB boolB boolB

end Cubical
