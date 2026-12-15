import Cubical.Layer4
/-!
# Layer 5: Shulman, "Idempotents in intensional type theory" (arXiv:1507.03634), kernel-expressible part

What the kernel can express (Pi, Sigma, Path, Glue/ua, Bool, U0/U1; no Nat, no sums, no HITs):

* **Thm 3.7** (a pre-idempotent on a set splits through `Sigma x. f x = x`), as one closed generic term
  `thm37_tm`, with the set hypothesis as an argument. It is instantiated on `Sense = Bool x Bool`
  with `snap (w, b) = (w, tt)`, after proving `isSet Bool` (Hedberg: a constant collapsible family
  of endofunctions on paths, with a decision by `boolElim`, absurd cases by transport along a
  `Bool -> U1` family) and `isSet (Bool x Bool)`.
* **Example 4.1** (`f x = Bool`, `I x = ua not` on the universe): the pre-idempotence witness
  typechecks, the coherence `J` is refused for it, and `f` still splits through a contractible type.

Out of scope (Table A of the Agda port: needs Nat, sums or HITs): Lemma 5.2 / Thm 5.3 (sequential
limit, needs Nat), Lemma 4.3 (`C = (Nat -> 2) = C + C`), Thm 4.6 (BAut(C), needs Nat, sums and
propositional truncation), Cor 4.7 (a metatheorem, not an internal statement).

As in `Layer4`, every definition is a macro on HOAS builders wrapped in `ann _ T` with its type.
-/
namespace Cubical

def app3 (f a b c : Bld) : Bld := appB (app2 f a b) c
def app4 (f a b c d : Bld) : Bld := appB (app3 f a b c) d

def isSetB (A : Bld) : Bld := piB A fun x => piB A fun y => isPropB (pathB A x y)
def reflB (a : Bld) : Bld := plamB fun _ => a
/-- `sym p : Path A y x` for `p : Path A x y`. -/
def symPB (A x y p : Bld) : Bld := annB (plamB fun i => pappB p (revD i)) (pathB A y x)

/-! ## Absurdity by transport: `true = false` yields every element of every `A : U0`. -/
def absurdFamB (b : Bld) : Bld :=
  boolElimB (fun _ => univB 1) (piB (univB 0) fun A => piB A fun _ => A) (piB (univB 0) fun A => A) b
/-- `p : Path Bool tt ff`, `A : U0`; result `: A`. -/
def absurdM (p A : Bld) : Bld :=
  appB (transpB (fun i => absurdFamB (pappB p i)) botF (lamB fun _A => lamB fun a => a)) A

/-! ## Hedberg: a constant family of endofunctions on paths gives `isSet` -/
def collapsibleB (X : Bld) : Bld :=
  piB X fun x => piB X fun y => piB (pathB X x y) fun _ => pathB X x y
def constFamB (X c : Bld) : Bld :=
  piB X fun x => piB X fun y => piB (pathB X x y) fun p => piB (pathB X x y) fun q =>
    pathB (pathB X x y) (app3 c x y p) (app3 c x y q)

def hedbergBody (X c cst x y p q : Bld) : Bld :=
  let a := app3 c x x (reflB x)
  let lL := fun (pp : Bld) (i : DB) => app3 c x (pappB pp i) (plamB fun j => pappB pp (minD i j))
  let mm := app4 cst x y p q
  flip annB (pathB (pathB X x y) p q) <| plamB fun j => plamB fun i => hcompB X
    [ (eq0F j, fun k => pappB (lL p i) k)
    , (eq1F j, fun k => pappB (lL q i) k)
    , (eq0F i, fun k => pappB a k)
    , (eq1F i, fun k => pappB (pappB mm j) k) ] x

def hedberg_ty : Bld :=
  piB (univB 0) fun X => piB (collapsibleB X) fun c => piB (constFamB X c) fun _ => isSetB X
def hedberg_tm : Bld :=
  flip annB hedberg_ty <| lamB fun X => lamB fun c => lamB fun cst =>
    lamB fun x => lamB fun y => lamB fun p => lamB fun q => hedbergBody X c cst x y p q

/-! ## `isSet Bool` -/
def cBoolTy : Bld := collapsibleB boolB
def cBoolM : Bld :=
  flip annB cBoolTy <| lamB fun x =>
    boolElimB (fun x => piB boolB fun y => piB (pathB boolB x y) fun _ => pathB boolB x y)
      (lamB fun y => boolElimB (fun y => piB (pathB boolB ttB y) fun _ => pathB boolB ttB y)
        (lamB fun _ => reflB ttB)
        (lamB fun p => absurdM p (pathB boolB ttB ffB)) y)
      (lamB fun y => boolElimB (fun y => piB (pathB boolB ffB y) fun _ => pathB boolB ffB y)
        (lamB fun p => absurdM (symPB boolB ffB ttB p) (pathB boolB ffB ttB))
        (lamB fun _ => reflB ffB) y)
      x

def constBoolTy : Bld := constFamB boolB cBoolM
def constBoolM : Bld :=
  let M := fun (x y : Bld) => piB (pathB boolB x y) fun p => piB (pathB boolB x y) fun q =>
    pathB (pathB boolB x y) (app3 cBoolM x y p) (app3 cBoolM x y q)
  flip annB constBoolTy <| lamB fun x =>
    boolElimB (fun x => piB boolB fun y => M x y)
      (lamB fun y => boolElimB (fun y => M ttB y)
        (lamB fun _ => lamB fun _ => reflB (reflB ttB))
        (lamB fun p => lamB fun q =>
          absurdM p (pathB (pathB boolB ttB ffB) (app3 cBoolM ttB ffB p) (app3 cBoolM ttB ffB q))) y)
      (lamB fun y => boolElimB (fun y => M ffB y)
        (lamB fun p => lamB fun q =>
          absurdM (symPB boolB ffB ttB p)
            (pathB (pathB boolB ffB ttB) (app3 cBoolM ffB ttB p) (app3 cBoolM ffB ttB q)))
        (lamB fun _ => lamB fun _ => reflB (reflB ffB)) y)
      x

def isSetBool_ty : Bld := isSetB boolB
def isSetBoolM : Bld := flip annB isSetBool_ty <| app3 hedberg_tm boolB cBoolM constBoolM

/-! ## `isSet (Bool x Bool)`, with `Bool x Bool := Sigma Bool (_. Bool)` -/
def senseB : Bld := sigmaB boolB fun _ => boolB
def isSetSense_ty : Bld := isSetB senseB
def isSetSenseM : Bld :=
  flip annB isSetSense_ty <| lamB fun u => lamB fun v => lamB fun p => lamB fun q =>
    let pf := fun (r : Bld) => annB (plamB fun i => fstB (pappB r i)) (pathB boolB (fstB u) (fstB v))
    let ps := fun (r : Bld) => annB (plamB fun i => sndB (pappB r i)) (pathB boolB (sndB u) (sndB v))
    let F := app4 isSetBoolM (fstB u) (fstB v) (pf p) (pf q)
    let G := app4 isSetBoolM (sndB u) (sndB v) (ps p) (ps q)
    plamB fun j => plamB fun i => pairB (pappB (pappB F j) i) (pappB (pappB G j) i)

/-! ## Thm 3.7 -/
def preIdemB (X f : Bld) : Bld := piB X fun x => pathB X (appB f (appB f x)) (appB f x)
def fixB (X f : Bld) : Bld := sigmaB X fun x => pathB X (appB f x) x
/-- `Splitting f = Sigma (A : U0) (s : A -> X) (r : X -> A) (H : r (s a) = a), s (r x) = f x`. -/
def splittingB (X f : Bld) : Bld :=
  sigmaB (univB 0) fun A => sigmaB (piB A fun _ => X) fun s => sigmaB (piB X fun _ => A) fun r =>
    sigmaB (piB A fun a => pathB A (appB r (appB s a)) a) fun _ =>
      piB X fun x => pathB X (appB s (appB r x)) (appB f x)

def thm37Body (X hX f I : Bld) : Bld :=
  let H := lamB fun a =>
    let p := sndB a
    plamB fun j => pairB (pappB p j)
      (pappB (isPropToPathPM (fun i => pathB X (appB f (pappB p i)) (pappB p i))
        (fun i => app2 hX (appB f (pappB p i)) (pappB p i))
        (appB I (fstB a)) p) j)
  flip annB (splittingB X f) <|
    pairB (fixB X f) (pairB (lamB fun a => fstB a) (pairB (lamB fun x => pairB (appB f x) (appB I x))
      (pairB H (lamB fun x => plamB fun _ => appB f x))))

def thm37_ty : Bld :=
  piB (univB 0) fun X => piB (isSetB X) fun _ => piB (piB X fun _ => X) fun f =>
    piB (preIdemB X f) fun _ => splittingB X f
def thm37_tm : Bld :=
  flip annB thm37_ty <| lamB fun X => lamB fun hX => lamB fun f => lamB fun I => thm37Body X hX f I

/-! ## The instance: `snap (w, b) = (w, tt)` on `Sense = Bool x Bool` -/
def snapTy : Bld := piB senseB fun _ => senseB
def snapM : Bld := flip annB snapTy <| lamB fun x => pairB (fstB x) ttB
def snapIdemM : Bld :=
  flip annB (preIdemB senseB snapM) <| lamB fun x => plamB fun _ => pairB (fstB x) ttB
/-- `thm37 Sense isSetSense snap snapIdem`. -/
def snapSplitM : Bld := app4 thm37_tm senseB isSetSenseM snapM snapIdemM
def senseSec (sp : Bld) : Bld := fstB (sndB sp)
def senseRet (sp : Bld) : Bld := fstB (sndB (sndB sp))
def senseH (sp : Bld) : Bld := fstB (sndB (sndB (sndB sp)))
def senseK (sp : Bld) : Bld := sndB (sndB (sndB (sndB sp)))
/-- the canonical fixed point `((w, tt), <_> (w, tt)) : Fix snap`. -/
def canonFix (w : Bld) : Bld := pairB (pairB w ttB) (plamB fun _ => pairB w ttB)

/-! ## Example 4.1: `f _ = Bool` on `U0`, `I _ = ua not` -/
def u0B : Bld := univB 0
def constBoolFnTy : Bld := piB u0B fun _ => u0B
def constBoolFn : Bld := flip annB constBoolFnTy <| lamB fun _ => boolB
def uaNotB : Bld := uaM 0 boolB boolB notEquivB
def ex41IncohM : Bld := flip annB (preIdemB u0B constBoolFn) <| lamB fun _ => uaNotB
def ex41CohM : Bld := flip annB (preIdemB u0B constBoolFn) <| lamB fun _ => reflB boolB
/-- `J : (x : U0) -> Path (cong f (I x)) (I (f x))` (the coherence of Def 3.5). -/
def coherenceB (X f I : Bld) : Bld :=
  piB X fun x => pathB (pathB X (appB f (appB f x)) (appB f x)) (congB f (appB I x)) (appB I (appB f x))
/-- the contractible stand-in for `Unit`: the singleton `Sigma b. Path Bool tt b`. -/
def unitB : Bld := sigmaB boolB fun b => pathB boolB ttB b
def unitCenter : Bld := pairB ttB (reflB ttB)
def ex41SplitM : Bld :=
  flip annB (splittingB u0B constBoolFn) <|
    pairB unitB (pairB (lamB fun _ => boolB) (pairB (lamB fun _ => unitCenter)
      (pairB (lamB fun a => plamB fun i => pairB (pappB (sndB a) i) (plamB fun j => pappB (sndB a) (minD i j)))
             (lamB fun _ => reflB boolB))))

end Cubical
