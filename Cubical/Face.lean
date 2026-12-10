import Cubical.Syntax
/-!
# Interval (free De Morgan algebra) and face lattice

* Smart constructors fold constants; after folding, a dimension that is equal to
  `0`/`1` in the free De Morgan algebra is *literally* `d0`/`d1` (any constant-free
  expression evaluates to the self-dual element `a` of M4 when every variable is `a`).
* `Dim.eqv`: equality in the free De Morgan algebra, decided by evaluation in the
  4-element De Morgan algebra M4 = {0, a, b, 1} (which generates the variety) over
  all valuations of the free variables.
* Faces: DNF over atoms `(i=0)`, `(i=1)` with `(i=0) ∧ (i=1) = ⊥`, absorption-reduced.
  `(r = b)` is reduced by the De Morgan face rules (`r∧s = 1 ↦ r=1 ∧ s=1`, `~r = 1 ↦ r = 0`, …).
* `forallDim` (DNF, as in CCHM) and `forallDimCNF` (CNF literal deletion, the user's
  formulation) are both implemented; the tests check they agree.
-/
namespace Cubical

def lmax (l : List Nat) : Nat := l.foldl Nat.max 0
def cmap {α β} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ cmap f as
def dedup {α} [BEq α] : List α → List α
  | [] => []
  | a :: as => let r := dedup as; if r.contains a then r else a :: r

abbrev DSub := List (Nat × Dim)

def lookupD (σ : DSub) (k : Nat) : Option Dim :=
  match σ.find? (·.1 == k) with
  | some (_, r) => some r
  | none => none

namespace Dim
def mkMin : Dim → Dim → Dim
  | .d0, _ => .d0
  | _, .d0 => .d0
  | .d1, s => s
  | r, .d1 => r
  | r, s => .min r s
def mkMax : Dim → Dim → Dim
  | .d1, _ => .d1
  | _, .d1 => .d1
  | .d0, s => s
  | r, .d0 => r
  | r, s => .max r s
def mkRev : Dim → Dim
  | .d0 => .d1
  | .d1 => .d0
  | .rev r => r
  | r => .rev r

def subst (σ : DSub) : Dim → Dim
  | .d0 => .d0
  | .d1 => .d1
  | .var k => (lookupD σ k).getD (.var k)
  | .min r s => mkMin (subst σ r) (subst σ s)
  | .max r s => mkMax (subst σ r) (subst σ s)
  | .rev r => mkRev (subst σ r)

def vars : Dim → List Nat
  | .var k => [k]
  | .min r s | .max r s => vars r ++ vars s
  | .rev r => vars r
  | _ => []

def bound : Dim → Nat
  | .var k => k + 1
  | .min r s | .max r s => Nat.max (bound r) (bound s)
  | .rev r => bound r
  | _ => 0

/-- M4 as pairs of booleans: 0=(f,f), 1=(t,t), a=(t,f), b=(f,t); ~(x,y) = (¬y,¬x). -/
def evalM4 (v : Nat → Bool × Bool) : Dim → Bool × Bool
  | .d0 => (false, false)
  | .d1 => (true, true)
  | .var k => v k
  | .min r s => let (a, b) := evalM4 v r; let (c, d) := evalM4 v s; (a && c, b && d)
  | .max r s => let (a, b) := evalM4 v r; let (c, d) := evalM4 v s; (a || c, b || d)
  | .rev r => let (a, b) := evalM4 v r; (!b, !a)

def valuations : List Nat → List (List (Nat × (Bool × Bool)))
  | [] => [[]]
  | k :: ks =>
    let rest := valuations ks
    cmap (fun x => rest.map ((k, x) :: ·))
      [(false, false), (true, true), (true, false), (false, true)]

/-- Equality in the free De Morgan algebra. -/
def eqv (r s : Dim) : Bool :=
  let vs := dedup (vars r ++ vars s)
  (valuations vs).all fun val =>
    let f := fun k => match val.find? (·.1 == k) with | some (_, x) => x | none => (false, false)
    evalM4 f r == evalM4 f s
end Dim

/-! ## Faces -/
namespace Conj
def subsetOf (c d : Conj) : Bool := c.all (d.contains ·)
def consistent (c : Conj) : Bool := c.all fun (k, b) => !c.contains (k, !b)
def norm (c : Conj) : Option Conj :=
  let c := dedup c
  if consistent c then some c else none
def mentions (c : Conj) (k : Nat) : Bool := c.any (·.1 == k)
def bound (c : Conj) : Nat := lmax (c.map (·.1 + 1))
end Conj

def conjAnd (c d : Conj) : Option Conj := Conj.norm (c ++ d)

namespace FNF
def top : FNF := [[]]
def bot : FNF := []
def isTop (φ : FNF) : Bool := φ.any (·.isEmpty)
def norm (φ : FNF) : FNF :=
  if φ.any (·.isEmpty) then [[]] else
  φ.foldl (fun acc c =>
    if acc.any (·.subsetOf c) then acc
    else (acc.filter fun d => !c.subsetOf d) ++ [c]) []
def or (a b : FNF) : FNF := norm (a ++ b)
def and (a b : FNF) : FNF := norm (cmap (fun c => b.filterMap (conjAnd c)) a)
def andAll (l : List FNF) : FNF := l.foldl FNF.and top
def orAll (l : List FNF) : FNF := l.foldl FNF.or bot
def leq (φ ψ : FNF) : Bool := φ.all fun c => ψ.any fun d => d.subsetOf c
def eqv (φ ψ : FNF) : Bool := leq φ ψ && leq ψ φ
end FNF

/-- The face `(r = b)` reduced to DNF by the De Morgan face rules. -/
def eqB : Dim → Bool → FNF
  | .d0, b => if b then FNF.bot else FNF.top
  | .d1, b => if b then FNF.top else FNF.bot
  | .var k, b => [[(k, b)]]
  | .min r s, true => FNF.and (eqB r true) (eqB s true)
  | .min r s, false => FNF.or (eqB r false) (eqB s false)
  | .max r s, true => FNF.or (eqB r true) (eqB s true)
  | .max r s, false => FNF.and (eqB r false) (eqB s false)
  | .rev r, b => eqB r (!b)

def conjSub (c : Conj) : DSub := c.map fun (k, b) => (k, if b then Dim.d1 else Dim.d0)

def FNF.subst (σ : DSub) (φ : FNF) : FNF :=
  FNF.orAll (φ.map fun c => FNF.andAll (c.map fun (k, b) => eqB ((Dim.var k).subst σ) b))

def FNF.bound (φ : FNF) : Nat := lmax (φ.map Conj.bound)

/-- `∀k. φ` in DNF (CCHM): keep the conjunctions that do not mention `k`. -/
def forallDim (k : Nat) (φ : FNF) : FNF := FNF.norm (φ.filter fun c => !c.mentions k)

/-- CNF of a DNF face (clauses = disjunctions of atoms). `⊤ ↦ []`, `⊥ ↦ [[]]`. -/
def toCNF : FNF → List (List (Nat × Bool))
  | [] => [[]]
  | c :: cs => let rest := toCNF cs; cmap (fun l => rest.map (l :: ·)) c

/-- `∀k. φ` via CNF literal deletion (user's formulation), converted back to DNF. -/
def forallDimCNF (k : Nat) (φ : FNF) : FNF :=
  let cls := (toCNF (FNF.norm φ)).map (·.filter (·.1 != k))
  FNF.andAll (cls.map fun cl => FNF.orAll (cl.map fun l => [[l]]))

/-! ## Syntax ↔ semantics for dimensions and faces -/
def evalDimTm (δ : List Dim) : DimTm → Dim
  | .d0 => .d0
  | .d1 => .d1
  | .idx i => δ.getD i .d0
  | .lvl k => .var k
  | .min r s => Dim.mkMin (evalDimTm δ r) (evalDimTm δ s)
  | .max r s => Dim.mkMax (evalDimTm δ r) (evalDimTm δ s)
  | .rev r => Dim.mkRev (evalDimTm δ r)

def evalFaceTm (δ : List Dim) : FaceTm → FNF
  | .top => FNF.top
  | .bot => FNF.bot
  | .eq0 r => eqB (evalDimTm δ r) false
  | .eq1 r => eqB (evalDimTm δ r) true
  | .and φ ψ => FNF.and (evalFaceTm δ φ) (evalFaceTm δ ψ)
  | .or φ ψ => FNF.or (evalFaceTm δ φ) (evalFaceTm δ ψ)

/-- Semantic dimension as syntax with embedded levels (for templates). -/
def dimToTm : Dim → DimTm
  | .d0 => .d0
  | .d1 => .d1
  | .var k => .lvl k
  | .min r s => .min (dimToTm r) (dimToTm s)
  | .max r s => .max (dimToTm r) (dimToTm s)
  | .rev r => .rev (dimToTm r)

def conjToTmWith (atom : Nat → DimTm) (c : Conj) : FaceTm :=
  match c with
  | [] => .top
  | a :: as => as.foldl (fun acc (k, b) => .and acc (if b then .eq1 (atom k) else .eq0 (atom k)))
      (if a.2 then .eq1 (atom a.1) else .eq0 (atom a.1))

def fnfToTmWith (atom : Nat → DimTm) (φ : FNF) : FaceTm :=
  match φ with
  | [] => .bot
  | c :: cs => cs.foldl (fun acc d => .or acc (conjToTmWith atom d)) (conjToTmWith atom c)

/-- Read back a dimension at dimension depth `dl` (levels → indices). -/
def readDim (dl : Nat) : Dim → DimTm
  | .d0 => .d0
  | .d1 => .d1
  | .var k => .idx (dl - k - 1)
  | .min r s => .min (readDim dl r) (readDim dl s)
  | .max r s => .max (readDim dl r) (readDim dl s)
  | .rev r => .rev (readDim dl r)

def DimTm.substLvl (σ : DSub) : DimTm → DimTm
  | .lvl k => match lookupD σ k with | some r => dimToTm r | none => .lvl k
  | .min r s => .min (substLvl σ r) (substLvl σ s)
  | .max r s => .max (substLvl σ r) (substLvl σ s)
  | .rev r => .rev (substLvl σ r)
  | r => r

def FaceTm.substLvl (σ : DSub) : FaceTm → FaceTm
  | .eq0 r => .eq0 (r.substLvl σ)
  | .eq1 r => .eq1 (r.substLvl σ)
  | .and φ ψ => .and (substLvl σ φ) (substLvl σ ψ)
  | .or φ ψ => .or (substLvl σ φ) (substLvl σ ψ)
  | φ => φ

def DimTm.bound : DimTm → Nat
  | .lvl k => k + 1
  | .min r s | .max r s => Nat.max (bound r) (bound s)
  | .rev r => bound r
  | _ => 0

def FaceTm.bound : FaceTm → Nat
  | .eq0 r | .eq1 r => r.bound
  | .and φ ψ | .or φ ψ => Nat.max (bound φ) (bound ψ)
  | _ => 0

/-- All dimension indices are `< n` and no internal levels occur (user-term scope check). -/
def DimTm.inScope (n : Nat) : DimTm → Bool
  | .idx i => i < n
  | .lvl _ => false
  | .min r s | .max r s => inScope n r && inScope n s
  | .rev r => inScope n r
  | _ => true

def FaceTm.inScope (n : Nat) : FaceTm → Bool
  | .eq0 r | .eq1 r => r.inScope n
  | .and φ ψ | .or φ ψ => inScope n φ && inScope n ψ
  | _ => true

end Cubical
