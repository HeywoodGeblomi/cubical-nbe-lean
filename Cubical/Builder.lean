import Cubical.Face
/-!
# HOAS builders for de Bruijn terms

A `Bld` is a term parametrised by the current (term-depth, dim-depth); binders are
Lean functions, so de Bruijn indices are computed automatically. Used for
(a) the computation-rule templates in `Eval` (with semantic values embedded via
`vB`), and (b) the Layer 4 object-language definitions.
-/
namespace Cubical

abbrev Bld := Nat → Nat → Tm
abbrev DB  := Nat → DimTm
abbrev FB  := Nat → FaceTm

def Bld.run (b : Bld) (d e : Nat) : Tm := b d e
def Bld.close (b : Bld) : Tm := b 0 0

private def tv (d : Nat) : Bld := fun d' _ => .var (d' - d - 1)
private def dv (e : Nat) : DB := fun e' => .idx (e' - e - 1)

/-- Variable bound in an ambient context at term level `L`. -/
def fvar (L : Nat) : Bld := fun d _ => .var (d - L - 1)
/-- Dimension variable bound in an ambient context at dimension level `L`. -/
def fdim (L : Nat) : DB := fun e => .idx (e - L - 1)

def univB (ℓ : Nat) : Bld := fun _ _ => .univ ℓ
def boolB : Bld := fun _ _ => .bool
def ttB : Bld := fun _ _ => .tt
def ffB : Bld := fun _ _ => .ff
def vB (v : Val) : Bld := fun _ _ => .val v
def lamB (f : Bld → Bld) : Bld := fun d e => .lam "x" (f (tv d) (d+1) e)
def piB (A : Bld) (f : Bld → Bld) : Bld := fun d e => .pi "x" (A d e) (f (tv d) (d+1) e)
def sigmaB (A : Bld) (f : Bld → Bld) : Bld := fun d e => .sigma "x" (A d e) (f (tv d) (d+1) e)
def appB (f a : Bld) : Bld := fun d e => .app (f d e) (a d e)
def app2 (f a b : Bld) : Bld := appB (appB f a) b
def pairB (a b : Bld) : Bld := fun d e => .pair (a d e) (b d e)
def fstB (a : Bld) : Bld := fun d e => .fst (a d e)
def sndB (a : Bld) : Bld := fun d e => .snd (a d e)
def annB (t ty : Bld) : Bld := fun d e => .ann (t d e) (ty d e)
def plamB (f : DB → Bld) : Bld := fun d e => .plam "i" (f (dv e) d (e+1))
def pathPB (A : DB → Bld) (a0 a1 : Bld) : Bld := fun d e => .pathP "i" (A (dv e) d (e+1)) (a0 d e) (a1 d e)
def pappB (p : Bld) (r : DB) : Bld := fun d e => .papp (p d e) (r e)
def transpB (A : DB → Bld) (φ : FB) (a : Bld) : Bld :=
  fun d e => .transp "i" (A (dv e) d (e+1)) (φ e) (a d e)
def hcompB (A : Bld) (sys : List (FB × (DB → Bld))) (u0 : Bld) : Bld :=
  fun d e => .hcomp (A d e) (sys.map fun (φ, u) => (φ e, u (dv e) d (e+1))) (u0 d e)
def glueTyB (A : Bld) (sys : List (FB × Bld × Bld)) : Bld :=
  fun d e => .glueTy (A d e) (sys.map fun (φ, T, w) => (φ e, T d e, w d e))
def glueB (sys : List (FB × Bld)) (a : Bld) : Bld :=
  fun d e => .glue (sys.map fun (φ, t) => (φ e, t d e)) (a d e)
def unglueB (sys : List (FB × Bld × Bld)) (u : Bld) : Bld :=
  fun d e => .unglue (sys.map fun (φ, T, w) => (φ e, T d e, w d e)) (u d e)
def boolElimB (m : Bld → Bld) (t f b : Bld) : Bld :=
  fun d e => .boolElim (m (tv d) (d+1) e) (t d e) (f d e) (b d e)

def d0D : DB := fun _ => .d0
def d1D : DB := fun _ => .d1
def minD (r s : DB) : DB := fun e => .min (r e) (s e)
def maxD (r s : DB) : DB := fun e => .max (r e) (s e)
def revD (r : DB) : DB := fun e => .rev (r e)
def semD (r : Dim) : DB := fun _ => dimToTm r

def topF : FB := fun _ => .top
def botF : FB := fun _ => .bot
def eq0F (r : DB) : FB := fun e => .eq0 (r e)
def eq1F (r : DB) : FB := fun e => .eq1 (r e)
def andF (φ ψ : FB) : FB := fun e => .and (φ e) (ψ e)
def orF (φ ψ : FB) : FB := fun e => .or (φ e) (ψ e)
def semFaceB (φ : FNF) : FB := fun _ => fnfToTmWith .lvl φ
def semConjB (c : Conj) : FB := fun _ => conjToTmWith .lvl c

/-! ## Basic HoTT vocabulary (needed by the kernel for `Glue` typing) -/
def pathB (A x y : Bld) : Bld := pathPB (fun _ => A) x y
def isContrB (A : Bld) : Bld := sigmaB A fun c => piB A fun x => pathB A c x
def isPropB (A : Bld) : Bld := piB A fun x => piB A fun y => pathB A x y
def fiberB (A B f y : Bld) : Bld := sigmaB A fun x => pathB B (appB f x) y
def isEquivB (A B f : Bld) : Bld := piB B fun y => isContrB (fiberB A B f y)
def equivB (A B : Bld) : Bld := sigmaB (piB A fun _ => B) fun f => isEquivB A B f

/-! ## Kan operations as templates -/
/-- `comp^i A [ψ-constant] [φ ↦ u] u0 = hcomp A(1) [φ ↦ k. transp (i. A(i∨k)) (ψ ∨ k=1) (u k)] (transp A ψ u0)`. -/
def compB (A : DB → Bld) (ψ : FB) (sys : List (FB × (DB → Bld))) (u0 : Bld) : Bld :=
  hcompB (A d1D)
    (sys.map fun (φ, u) => (φ, fun k => transpB (fun i => A (maxD i k)) (orF ψ (eq1F k)) (u k)))
    (transpB A ψ u0)

/-- `hfill A [φ ↦ u] u0 r = hcomp A [φ ↦ k. u (r∧k), (r=0) ↦ k. u0] u0`. -/
def hfillB (A : Bld) (sys : List (FB × (DB → Bld))) (u0 : Bld) (r : DB) : Bld :=
  hcompB A ((sys.map fun (φ, u) => (φ, fun k => u (minD r k))) ++ [(eq0F r, fun _ => u0)]) u0

/-- transp in Π: `λ a1. transp (i. B i (a i)) φ (f (a 0))`, `a i = transp (j. A(~j∨i)) (φ ∨ i=1) a1`. -/
def tTranspPi (domL codL : Val) (φ : FNF) (f : Val) : Bld :=
  let φB := semFaceB φ
  let A := fun (r : DB) => pappB (vB domL) r
  lamB fun a1 =>
    let a := fun (i : DB) => transpB (fun j => A (maxD (revD j) i)) (orF φB (eq1F i)) a1
    transpB (fun i => appB (pappB (vB codL) i) (a i)) φB (appB (vB f) (a d0D))

/-- transp in Σ: `(a 1, transp (i. B i (a i)) φ (snd u))`, `a i = transp (j. A(i∧j)) (φ ∨ i=0) (fst u)`. -/
def tTranspSigma (domL famL : Val) (φ : FNF) (u : Val) : Bld :=
  let φB := semFaceB φ
  let A := fun (r : DB) => pappB (vB domL) r
  let a := fun (i : DB) => transpB (fun j => A (minD i j)) (orF φB (eq0F i)) (fstB (vB u))
  pairB (a d1D) (transpB (fun i => appB (pappB (vB famL) i) (a i)) φB (sndB (vB u)))

/-- transp in PathP: `<j> comp^i A(i,j) [φ ↦ p@j, j=0 ↦ x0 i, j=1 ↦ x1 i] (p@j)`. -/
def tTranspPath (lfam e0 e1 : Val) (φ : FNF) (p : Val) : Bld :=
  let φB := semFaceB φ
  plamB fun j =>
    compB (fun i => pappB (pappB (vB lfam) i) j) φB
      [(φB, fun _ => pappB (vB p) j), (eq0F j, fun i => pappB (vB e0) i), (eq1F j, fun i => pappB (vB e1) i)]
      (pappB (vB p) j)

def tHCompPi (codF : Val) (sys : List (FB × (DB → Bld))) (u0 : Val) : Bld :=
  lamB fun x => hcompB (appB (vB codF) x) (sys.map fun (φ, u) => (φ, fun k => appB (u k) x)) (appB (vB u0) x)

def tHCompSigma (dom famF : Val) (sys : List (FB × (DB → Bld))) (u0 : Val) : Bld :=
  let a := fun (i : DB) => hfillB (vB dom) (sys.map fun (φ, u) => (φ, fun k => fstB (u k))) (fstB (vB u0)) i
  pairB (a d1D)
    (compB (fun i => appB (vB famF) (a i)) botF (sys.map fun (φ, u) => (φ, fun k => sndB (u k))) (sndB (vB u0)))

def tHCompPath (lineV x0 x1 : Val) (sys : List (FB × (DB → Bld))) (u0 : Val) : Bld :=
  plamB fun j => hcompB (pappB (vB lineV) j)
    ((sys.map fun (φ, u) => (φ, fun k => pappB (u k) j)) ++ [(eq0F j, fun _ => vB x0), (eq1F j, fun _ => vB x1)])
    (pappB (vB u0) j)

def gsysB (gsys : List (Conj × Val × Val)) : List (FB × Bld × Bld) :=
  gsys.map fun (c, T, w) => (semConjB c, vB T, vB w)

/-- hcomp in Glue (CCHM):
`glue [ψ ↦ hcomp T [φ ↦ u] u0] (hcomp A [φ ↦ k. unglue (u k), ψ ↦ k. w (hfill T [φ ↦ u] u0 k)] (unglue u0))`. -/
def tHCompGlue (base : Val) (gsys : List (Conj × Val × Val)) (sys : List (FB × (DB → Bld))) (u0 : Val) : Bld :=
  let ung := fun (x : Bld) => unglueB (gsysB gsys) x
  glueB (gsys.map fun (c, T, _) => (semConjB c, hcompB (vB T) sys (vB u0)))
    (hcompB (vB base)
      ((sys.map fun (φ, u) => (φ, fun k => ung (u k))) ++
       (gsys.map fun (c, T, w) => (semConjB c, fun k => appB (fstB (vB w)) (hfillB (vB T) sys (vB u0) k))))
      (ung (vB u0)))

end Cubical
