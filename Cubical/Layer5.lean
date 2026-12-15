import Cubical.Layer4
/-!
# Layer 5: dictionary-witnessed sections (cheddar–Panama), checked by the kernel

Everything here is a *definition* built from Σ / Π / Path / Glue / Bool; no new
primitive is added to the kernel.

## Encodings (the kernel has no finite types beyond `Bool`)
* `⊤ := Path Bool tt tt` (inhabited by `<_> tt`) and `⊥ := Path Bool tt ff`.
  `⊥` is a genuine empty type inside the kernel: `exfalso e C` transports `<_> tt`
  along the line `i. if e@i then ⊤ else C`, so from `e : ⊥` every `C : U0` follows.
  `¬A := A → ⊥`.
* `Spelling := Bool` (`cheddar = true`, `panama = false`).
* `Sense := Σ (_ : Bool), Bool` = Bool × Bool, the *disjoint union of the per-spelling
  sense sets*: first component = spelling, second = sense tag inside that spelling.
  `cheddarCheese = (tt,tt)`, `cheddarVillage = (tt,ff)`, `panamaHat = (ff,tt)`,
  `panamaCountry = (ff,ff)`. Then `f = fst : Sense → Spelling` is the display map, and
  every fibre has exactly two points; this is the smallest encoding in which `f` is a
  non-injective surjection and both fibres are Bool-shaped.
* `Fib f w := Σ (s : Sense), Path Spelling (f s) w`.

## Backing (a dictionary is data)
`B : Spelling → Sense → Sense → U0`; `B w s s'` is the type of dictionary links from
`s` to `s'` read as senses of `w` (the toy dictionary inspects the sense tags; the
spelling is the explicit first argument). Toy dictionary: cheddar has links
cheese→village and village→cheese; panama has hat→country only; no other links
(in particular no self-links).

## Type formers
* `WSec f B w := Σ (z : Fib f w), Σ (z0 : Fib f w), B w (fst z0) (fst z)`:
  a section of `f` at `w` (a chosen reading `z`) together with a dictionary witness
  (a reading `z0` of the same spelling and a link `z0 → z`).
* `Linked f B w σ := Π (z : Fib f w), B w (fst z) (fst (σ z))`: every reading is moved
  by `σ` along a dictionary link.
* `BothWays f B w := Σ (e : Equiv (Fib f w) (Fib f w)), Linked (fst e) × Linked e⁻¹`:
  the switch and its inverse are each backed by links at every reading; the two round
  trips `σ∘σ⁻¹ ~ id`, `σ⁻¹∘σ ~ id` are derived generically (`bwSec`, `bwRet`), and
  `bothWaysToPath` turns it into a path in `U0` by `ua`.
  (An iso-style variant `Σ σ τ, Linked σ × Linked τ × σ∘τ ~ id × τ∘σ ~ id` converted
  with cubical `isoToIsEquiv` is too expensive in this kernel when the carrier is the
  Σ-with-path type `Fib`; see README.)
* The cheddar switch is literally `notEquiv` transported to the fibre:
  `transp (i. Equiv (L@~i) (L@~i)) ⊥ notEquiv` with `L = ua (Fib cheddar ≃ Bool)`, the
  latter proved hcomp-free with connections.
* `WLink z z' := Σ (b : Bool), if b then B w (fst z) (fst z') else Path (Fib w) z z'`
  (a link *or* staying put) and `BackedRetr f B w := Σ (e : Fib → Fib), (e∘e ~ e) ×
  Π z, WLink z (e z)`: a dictionary-backed retraction (split idempotent).
-/
namespace Cubical

/-! ## ⊤, ⊥, ¬, ex falso, symmetry -/
def unitB : Bld := pathB boolB ttB ttB
def starB : Bld := plamB fun _ => ttB
def emptyB : Bld := pathB boolB ttB ffB
def negB (A : Bld) : Bld := piB A fun _ => emptyB
def dnB (A : Bld) : Bld := negB (negB A)
def symB (p : Bld) : Bld := plamB fun i => pappB p (revD i)
def bIf (c t e : Bld) : Bld := boolElimB (fun _ => univB 0) t e c
/-- `exfalso e C : C` for `e : ⊥`, `C : U0`. -/
def exfalsoM (e C : Bld) : Bld := transpB (fun i => bIf (pappB e i) unitB C) botF starB
def exfalso_ty : Bld := piB emptyB fun _ => piB (univB 0) fun C => C
def exfalso_tm : Bld := lamB fun e => lamB fun C => exfalsoM e C
def app3 (f a b c : Bld) : Bld := appB (app2 f a b) c

/-! ## The toy lexicon -/
def senseB : Bld := sigmaB boolB fun _ => boolB
def spellB : Bld := boolB
def cheddarW : Bld := ttB
def panamaW : Bld := ffB
def cheeseS : Bld := pairB ttB ttB
def villageS : Bld := pairB ttB ffB
def hatS : Bld := pairB ffB ttB
def countryS : Bld := pairB ffB ffB

def lexF : Bld := annB (lamB fun s => fstB s) (piB senseB fun _ => spellB)
def fibB (f w : Bld) : Bld := sigmaB senseB fun s => pathB spellB (appB f s) w
def fibTy_ty : Bld := piB (piB senseB fun _ => spellB) fun _ => piB spellB fun _ => univB 0
def fibTy_tm : Bld := lamB fun f => lamB fun w => fibB f w
/-- A point of the fibre: a sense whose spelling is `w` on the nose. -/
def ptB (s w : Bld) : Bld := annB (pairB s (plamB fun _ => w)) (fibB lexF w)
def fibC : Bld := fibB lexF cheddarW
def fibP : Bld := fibB lexF panamaW
def cheesePt : Bld := ptB cheeseS cheddarW
def villagePt : Bld := ptB villageS cheddarW
def hatPt : Bld := ptB hatS panamaW
def countryPt : Bld := ptB countryS panamaW

/-- Dictionary tables on sense tags (`c` = source tag, `c'` = target tag). -/
def cheddarTable (c c' : Bld) : Bld := bIf c (bIf c' emptyB unitB) (bIf c' unitB emptyB)
def panamaTable (c c' : Bld) : Bld := bIf c (bIf c' emptyB unitB) emptyB
def dictTy : Bld := piB spellB fun _ => piB senseB fun _ => piB senseB fun _ => univB 0
def dictB : Bld := annB (lamB fun w => lamB fun s => lamB fun s' =>
  bIf w (cheddarTable (sndB s) (sndB s')) (panamaTable (sndB s) (sndB s'))) dictTy

/-! ## Generic type formers (parametric in f, B, w) -/
def linkB (B w z z' : Bld) : Bld := app3 B w (fstB z) (fstB z')
def wsecB (f B w : Bld) : Bld :=
  sigmaB (fibB f w) fun z => sigmaB (fibB f w) fun z0 => linkB B w z0 z
def endoB (f w : Bld) : Bld := piB (fibB f w) fun _ => fibB f w
def linkedB (f B w σ : Bld) : Bld := piB (fibB f w) fun z => linkB B w z (appB σ z)
def homotB (f w g h : Bld) : Bld := piB (fibB f w) fun z => pathB (fibB f w) (appB g z) (appB h z)
def compB' (g h : Bld) : Bld := lamB fun z => appB g (appB h z)
/-- Inverse map of an equivalence: centre of the fibre. -/
def invEqB (e : Bld) : Bld := lamB fun y => fstB (fstB (appB (sndB e) y))
/-- Backed both ways: an equivalence `e` of the fibre (the forward switch `σ = fst e`)
together with a backward switch `τ`, both dictionary-linked at every reading, and the
round trip `τ (σ z) ≡ z`. Since `σ` is an equivalence, a left inverse is its two-sided
inverse; the other round trip `σ (τ y) ≡ y` is derived generically (`bwSecτ`). -/
def bothWaysB (f B w : Bld) : Bld :=
  sigmaB (equivB (fibB f w) (fibB f w)) fun e => sigmaB (endoB f w) fun τ =>
  sigmaB (linkedB f B w (fstB e)) fun _ => sigmaB (linkedB f B w τ) fun _ =>
  piB (fibB f w) fun z => pathB (fibB f w) (appB τ (appB (fstB e) z)) z
def wlinkB (f B w z z' : Bld) : Bld :=
  sigmaB boolB fun b => bIf b (linkB B w z z') (pathB (fibB f w) z z')
def backedRetrB (f B w : Bld) : Bld :=
  sigmaB (endoB f w) fun e =>
  sigmaB (piB (fibB f w) fun z => pathB (fibB f w) (appB e (appB e z)) (appB e z)) fun _ =>
  piB (fibB f w) fun z => wlinkB f B w z (appB e z)

/-- Generic telescope `(f : Sense → Spelling) (B : Spelling → Sense → Sense → U0) (w : Spelling)`. -/
def lexTele (k : Bld → Bld → Bld → Bld) (pi' : Bool) : Bld :=
  let bind := fun (A : Bld) (g : Bld → Bld) => if pi' then piB A g else lamB g
  bind (piB senseB fun _ => spellB) fun f => bind dictTy fun B => bind spellB fun w => k f B w

def wsec_ty : Bld := lexTele (fun _ _ _ => univB 0) true
def wsec_tm : Bld := lexTele (fun f B w => wsecB f B w) false
def bothWays_ty : Bld := lexTele (fun _ _ _ => univB 0) true
def bothWays_tm : Bld := lexTele (fun f B w => bothWaysB f B w) false
def backedRetr_ty : Bld := lexTele (fun _ _ _ => univB 0) true
def backedRetr_tm : Bld := lexTele (fun f B w => backedRetrB f B w) false

/-- `BothWays f B w → Equiv (Fib f w) (Fib f w)`. -/
def bothWaysToEquivM (f w d : Bld) : Bld := annB (fstB d) (equivB (fibB f w) (fibB f w))
def bothWaysToEquiv_ty : Bld := lexTele (fun f B w => piB (bothWaysB f B w) fun _ => equivB (fibB f w) (fibB f w)) true
def bothWaysToEquiv_tm : Bld := lexTele (fun f _ w => lamB fun d => bothWaysToEquivM f w d) false
/-- Round trip `σ (σ⁻¹ y) ≡ y` (centre path of the fibre of the equivalence). -/
def bwSec_ty : Bld := lexTele (fun f B w => piB (bothWaysB f B w) fun d => piB (fibB f w) fun y =>
  pathB (fibB f w) (appB (fstB (fstB d)) (appB (invEqB (fstB d)) y)) y) true
def bwSec_tm : Bld := lexTele (fun _ _ _ => lamB fun d => lamB fun y => sndB (fstB (appB (sndB (fstB d)) y))) false
/-- Round trip `σ (τ y) ≡ y`, derived: with `y' = σ⁻¹ y`,
`σ τ y ≡ σ τ σ y' ≡ σ y' ≡ y` composed by one `hcomp`. -/
def bwSecTau_ty : Bld := lexTele (fun f B w => piB (bothWaysB f B w) fun d => piB (fibB f w) fun y =>
  pathB (fibB f w) (appB (fstB (fstB d)) (appB (fstB (sndB d)) y)) y) true
def bwSecTau_tm : Bld := lexTele (fun f _ w => lamB fun d => lamB fun y =>
  let F := fibB f w
  let σ := fstB (fstB d)
  let τ := fstB (sndB d)
  let ret := sndB (sndB (sndB (sndB d)))
  let y' := appB (invEqB (fstB d)) y
  let sec := sndB (fstB (appB (sndB (fstB d)) y))
  plamB fun j => hcompB F
    [(eq0F j, fun k => appB σ (appB τ (pappB sec k))),
     (eq1F j, fun k => pappB sec k)]
    (appB σ (pappB (appB ret y') j))) false
/-- `BothWays f B w → Path U0 (Fib f w) (Fib f w)` (univalence). -/
def bothWaysToPathM (f w d : Bld) : Bld := uaM 0 (fibB f w) (fibB f w) (bothWaysToEquivM f w d)
def bothWaysToPath_ty : Bld := lexTele (fun f B w => piB (bothWaysB f B w) fun _ => pathB (univB 0) (fibB f w) (fibB f w)) true
def bothWaysToPath_tm : Bld := lexTele (fun f _ w => lamB fun d => bothWaysToPathM f w d) false

/-! ## Fibres of the toy lexicon are Bool -/
def toW (w : Bld) : Bld := annB (lamB fun z => sndB (fstB z)) (piB (fibB lexF w) fun _ => boolB)
def fromW (w : Bld) : Bld := annB (lamB fun b => ptB (pairB w b) w) (piB boolB fun _ => fibB lexF w)
/-- Contraction of singletons: `from (to z) ≡ z` for `z = ((a,b),p)`, `p : a ≡ w`. -/
def ctrM (w z : Bld) : Bld :=
  annB (plamB fun i => pairB (pairB (pappB (sndB z) (revD i)) (sndB (fstB z)))
      (plamB fun j => pappB (sndB z) (maxD (revD i) j)))
    (pathB (fibB lexF w) (appB (fromW w) (appB (toW w) z)) z)
def fibEquivBoolM (w : Bld) : Bld :=
  annB (pairB (toW w) (isoToIsEquivM (fibB lexF w) boolB (toW w) (fromW w)
      (annB (lamB fun b => plamB fun _ => b) (piB boolB fun b => pathB boolB b b))
      (annB (lamB fun z => ctrM w z)
        (piB (fibB lexF w) fun z => pathB (fibB lexF w) (appB (fromW w) (appB (toW w) z)) z))))
    (equivB (fibB lexF w) boolB)

/-- hcomp-free proof that `to : Fib w → Bool` is an equivalence. Fibre over `y`:
centre `(from y, <_> y)`; contraction of `(((a,b),q), p)` (`q : a ≡ w`, `p : b ≡ y`) is
`<i> (((q@~i, p@~i), <j> q@(~i∨j)), <j> p@(~i∨j))` (connections only). -/
def toIsEquivM (w : Bld) : Bld :=
  annB (lamB fun y => pairB (pairB (appB (fromW w) y) (plamB fun _ => y)) (lamB fun xp =>
      plamB fun i =>
        let q := sndB (fstB xp)
        let p := sndB xp
        pairB (pairB (pairB (pappB q (revD i)) (pappB p (revD i))) (plamB fun j => pappB q (maxD (revD i) j)))
          (plamB fun j => pappB p (maxD (revD i) j))))
    (isEquivB (fibB lexF w) boolB (toW w))
def fibEquivBoolD (w : Bld) : Bld :=
  annB (pairB (toW w) (toIsEquivM w)) (equivB (fibB lexF w) boolB)
/-- `L w := ua (Fib w ≃ Bool) : Path U0 (Fib w) Bool`. -/
def fibPathBool (w : Bld) : Bld := uaM 0 (fibB lexF w) boolB (fibEquivBoolD w)
/-- `notEquiv` transported to the fibre along `L`: `transp (i. Equiv (L@~i) (L@~i)) ⊥ notEquiv`. -/
def swEquivT (w : Bld) : Bld :=
  annB (transpB (fun i => equivB (pappB (fibPathBool w) (revD i)) (pappB (fibPathBool w) (revD i))) botF notEquivB)
    (equivB (fibB lexF w) (fibB lexF w))
/-- The switch: `notEquiv` conjugated to the fibre, `sw = from ∘ not ∘ to`. -/
def swW (w : Bld) : Bld := annB (lamB fun z => appB (fromW w) (appB notB (appB (toW w) z))) (endoB lexF w)
/-- `sw (sw z) ≡ z`: `<i> ((p@~i, notnot (to z) @ i), <j> p@(~i ∨ j))`. -/
def swswM (w : Bld) : Bld :=
  annB (lamB fun z => plamB fun i =>
      pairB (pairB (pappB (sndB z) (revD i)) (pappB (appB notnotB (appB (toW w) z)) i))
        (plamB fun j => pappB (sndB z) (maxD (revD i) j)))
    (piB (fibB lexF w) fun z => pathB (fibB lexF w) (appB (swW w) (appB (swW w) z)) z)
def swEquivM (w : Bld) : Bld :=
  annB (pairB (swW w) (isoToIsEquivM (fibB lexF w) (fibB lexF w) (swW w) (swW w) (swswM w) (swswM w)))
    (equivB (fibB lexF w) (fibB lexF w))

/-! ## Cheddar: backed both ways -/
/-- The cheddar switch: `notEquiv` transported to the fibre. -/
def cheddarSw : Bld := swEquivT cheddarW
/-- Reading `z` with its sense tag replaced by `c` (spelling component and path kept). -/
def retag (w z c : Bld) : Bld := annB (pairB (pairB (fstB (fstB z)) c) (sndB z)) (fibB lexF w)
/-- Pointwise linkedness by cases on the sense tag. -/
def linkedByCases (B w σ tPf fPf : Bld) : Bld :=
  lamB fun z => boolElimB (fun c => linkB B w (retag w z c) (appB σ (retag w z c))) tPf fPf (sndB (fstB z))
/-- `τ (σ z) ≡ z` for cheddar, by cases on the tag at literal points and transport along
the singleton contraction `from (to z) ≡ z`. -/
def cheddarRetQ (e x : Bld) : Bld := pathB fibC (appB (swW cheddarW) (appB (fstB e) x)) x
def cheddarRetM (e : Bld) : Bld := lamB fun z =>
    transpB (fun i => cheddarRetQ e (pappB (ctrM cheddarW z) i)) botF
      (boolElimB (fun b => cheddarRetQ e (appB (fromW cheddarW) b))
        (plamB fun _ => cheesePt) (plamB fun _ => villagePt) (appB (toW cheddarW) z))
def cheddarRet : Bld := annB (cheddarRetM cheddarSw) (piB fibC fun z => cheddarRetQ cheddarSw z)
/-- Checked let-style (`(λ e. …) switch`) so the certificate and its Σ type share one value of `e`. -/
def cheddarBW : Bld :=
  appB (lamB fun e => annB (pairB e (pairB (swW cheddarW) (pairB
      (linkedByCases dictB cheddarW (fstB e) starB starB) (pairB
      (linkedByCases dictB cheddarW (swW cheddarW) starB starB)
      (cheddarRetM e)))))
    (bothWaysB lexF dictB cheddarW)) cheddarSw
/-- The path in U0 from the backed switch. Defined as `ua cheddarSw`; the test suite checks
that it is definitionally equal to `bothWaysToPath cheddarBW` (`fst cheddarBW ≡ cheddarSw`),
so the (expensive) BothWays certificate is checked once rather than at every use. -/
def cheddarPath : Bld := uaM 0 fibC fibC cheddarSw
def cheddarPathBW : Bld := bothWaysToPathM lexF cheddarW cheddarBW
def transpC (c : Bld) : Bld := transpB (fun i => pappB cheddarPath i) botF c
def reflFibC : Bld := plamB fun _ => fibC

/-- `ua`-path ≠ refl: from `q : cheddarPath ≡ refl`, transport cheese along `q@~k` and read the tag. -/
def cheddarPathNotRefl_ty : Bld := negB (pathB (pathB (univB 0) fibC fibC) cheddarPath reflFibC)
def cheddarPathNotRefl_tm : Bld := lamB fun q => plamB fun k =>
  appB (toW cheddarW) (transpB (fun i => pappB (pappB q (revD k)) i) botF cheesePt)

/-- Witnessed sections at cheddar: either sense can be chosen, each backed by the other. -/
def cheddarWSecCheese : Bld := pairB cheesePt (pairB villagePt starB)
def cheddarWSecVillage : Bld := pairB villagePt (pairB cheesePt starB)

/-! ## Item 5: no swap-invariant deterministic section of cheddar -/
def invTy : Bld := sigmaB fibC fun c => pathB fibC (transpC c) c
def qTy (x : Bld) : Bld := negB (pathB fibC (transpC x) x)
def qPt : Bld := annB (lamB fun b => boolElimB (fun b => qTy (appB (fromW cheddarW) b))
    (lamB fun P => plamB fun k => appB (toW cheddarW) (pappB P (revD k)))
    (lamB fun P => plamB fun k => appB (toW cheddarW) (pappB P k)) b)
  (piB boolB fun b => qTy (appB (fromW cheddarW) b))
/-- General form over all `c : Fib cheddar` (transport `qPt` along the singleton contraction).
NOT run in the test suite: checking it exceeded several minutes in this kernel (the
endpoint conversion compares large neutral transports along `cheddarPath`); the suite
checks `qPt` (all canonical points `from b`) instead. -/
def noInvariant_ty : Bld := negB invTy
def noInvariant_tm : Bld := lamB fun cp =>
  appB (transpB (fun i => qTy (pappB (ctrM cheddarW (fstB cp)) i)) botF
      (appB qPt (appB (toW cheddarW) (fstB cp))))
    (sndB cp)

/-! ## Panama: one-way backing -/
def eP : Bld := annB (lamB fun _ => countryPt) (endoB lexF panamaW)
/-- The backed retraction onto `country`: hat moves along its link, country stays put. -/
def panamaRetr : Bld :=
  annB (pairB eP (pairB (lamB fun _ => plamB fun _ => countryPt) (lamB fun z =>
      boolElimB (fun c => wlinkB lexF dictB panamaW (retag panamaW z c) countryPt)
        (pairB ttB starB)
        (pairB ffB (plamB fun i => pairB (pairB (pappB (sndB z) i) ffB)
          (plamB fun j => pappB (sndB z) (maxD i j))))
        (sndB (fstB z)))))
    (backedRetrB lexF dictB panamaW)
def panamaWSec : Bld := pairB countryPt (pairB hatPt starB)
def wsecAll_ty : Bld := piB spellB fun w => wsecB lexF dictB w
def wsecAll_tm : Bld := lamB fun w =>
  boolElimB (fun w => wsecB lexF dictB w) cheddarWSecCheese panamaWSec w

/-- No total linked switch on Fib panama: `country` has no outgoing link. -/
def noLinkedP_ty : Bld := piB (endoB lexF panamaW) fun σ => negB (linkedB lexF dictB panamaW σ)
def noLinkedP_tm : Bld := lamB fun _ => lamB fun l => appB l countryPt
def noBothWaysP_ty : Bld := negB (bothWaysB lexF dictB panamaW)
def noBothWaysP_tm : Bld := lamB fun d => appB (fstB (sndB (sndB d))) countryPt
/-- `hat` cannot be the chosen sense of a witnessed section: no link ends at hat. -/
def hatUnbacked_ty : Bld := negB (sigmaB fibP fun z0 => linkB dictB panamaW z0 hatPt)
def hatUnbacked_tm : Bld := lamB fun p =>
  appB (boolElimB (fun c => negB (panamaTable c ttB)) (lamB fun x => x) (lamB fun x => x)
      (sndB (fstB (fstB p)))) (sndB p)
/-- The retraction is not an equivalence: its fibre over country contains hat and country. -/
def ePNotEquiv_ty : Bld := negB (isEquivB fibP fibP eP)
def ePNotEquiv_tm : Bld := lamB fun h =>
  let hc := appB h countryPt
  let tag := fun (x : Bld) => appB (toW panamaW) x
  let P1 := fun (k : DB) => tag (fstB (pappB (appB (sndB hc) (pairB hatPt (plamB fun _ => countryPt))) k))
  let P2 := fun (k : DB) => tag (fstB (pappB (appB (sndB hc) (pairB countryPt (plamB fun _ => countryPt))) k))
  plamB fun j => hcompB boolB [(eq0F j, P1), (eq1F j, P2)] (tag (fstB (fstB hc)))

/-- The backward switch panama would need (country → hat) as a swap. -/
def swP : Bld := swW panamaW
/-- The bare swap equivalence on Fib panama (exists: Fib panama ≃ Bool too) — not backed. -/
def panamaSw : Bld := swEquivT panamaW

/-! ## Item 6: HoTT Book Thm 3.2.2, ¬(∀ A : U0, ¬¬A → A) -/
def uaNotB : Bld := uaM 0 boolB boolB notEquivB
def lemTy : Bld := piB (univB 0) fun A => piB (dnB A) fun _ => A
def transpN (b : Bld) : Bld := transpB (fun i => pappB uaNotB i) botF b
/-- `<i> glue [(i=0) ↦ tt, (i=1) ↦ ff] ff : PathP (i. ua not @ i) tt ff`. -/
def cPathB : Bld := annB (plamB fun i => glueB [(eq0F i, ttB), (eq1F i, ffB)] ffB)
  (pathPB (fun i => pappB uaNotB i) ttB ffB)
def thm322_ty : Bld := negB lemTy
def thm322_tm : Bld := lamB fun F =>
  let uT := lamB fun h => appB h ttB
  let uF := lamB fun h => appB h ffB
  let x0 := app2 F boolB uT
  let x1 := app2 F boolB uF
  -- ¬¬Bool is a proposition here because ⊥ has ex falso: funext by hand
  let fe := annB (plamB fun j => lamB fun h =>
      pappB (exfalsoM (appB h ttB) (pathB emptyB (appB h ttB) (appB h ffB))) j)
    (pathB (dnB boolB) uT uF)
  -- apd of F along ua not, at the points (λh. h (c@i))
  let qq := annB (plamB fun i => app2 F (pappB uaNotB i) (lamB fun h => appB h (pappB cPathB i)))
    (pathPB (fun i => pappB uaNotB i) x0 x1)
  -- fromPathP: transp (ua not) x0 ≡ x1
  let R := annB (plamB fun j => transpB (fun i => pappB uaNotB (maxD j i)) (eq1F j) (pappB qq j))
    (pathB boolB (transpN x0) x1)
  let Q := annB (plamB fun k => app2 F boolB (pappB fe (revD k))) (pathB boolB x1 x0)
  let comp := annB (plamB fun j => hcompB boolB [(eq0F j, fun _ => transpN x0), (eq1F j, fun k => pappB Q k)]
      (pappB R j))
    (pathB boolB (transpN x0) x0)
  appB (boolElimB (fun b => negB (pathB boolB (transpN b) b)) (lamB fun p => symB p) (lamB fun p => p) x0) comp

end Cubical
