/-!
# Layer 1: core cubical syntax and the semantic domain

* `DimTm` / `FaceTm`: syntactic dimensions and faces. Dimension variables are
  de Bruijn **indices** (`idx`). `lvl` embeds a semantic level and is used only
  by internal computation-rule templates (never by user terms).
* `Tm`: one AST for types and terms. Term variables are de Bruijn indices.
  `Tm.val` embeds a semantic value (internal, used by templates only).
* `Dim`: semantic dimensions, variables are de Bruijn **levels**.
* `Conj`/`FNF`: faces in disjunctive normal form over atoms `(i = 0)`, `(i = 1)`
  (`i` a level). `[]` is ⊥, `[[]]` is ⊤.
* `Clos`: the single unified closure (patch: Clos/DimClos merged). `syn` binds a
  term *or* a dimension variable depending on how it is instantiated
  (`instT` / `instD`); `dimAbs k v` binds the dimension level `k` in a value.
-/
namespace Cubical

abbrev Name  := String
abbrev Level := Nat

inductive Dim where
  | d0 | d1 | var (k : Nat) | min (r s : Dim) | max (r s : Dim) | rev (r : Dim)
  deriving Repr, BEq, Inhabited

inductive DimTm where
  | d0 | d1 | idx (i : Nat) | lvl (k : Nat)
  | min (r s : DimTm) | max (r s : DimTm) | rev (r : DimTm)
  deriving Repr, BEq, Inhabited

inductive FaceTm where
  | top | bot | eq0 (r : DimTm) | eq1 (r : DimTm)
  | and (φ ψ : FaceTm) | or (φ ψ : FaceTm)
  deriving Repr, BEq, Inhabited

/-- A conjunction of atoms `(k = b)`; `b = true` means `k = 1`. -/
abbrev Conj := List (Nat × Bool)
/-- Disjunctive normal form of a face. -/
abbrev FNF := List Conj

mutual
  inductive Tm where
    | var (idx : Nat) | univ (ℓ : Level)
    | pi (x : Name) (dom cod : Tm) | lam (x : Name) (body : Tm) | app (f a : Tm)
    | sigma (x : Name) (a fam : Tm) | pair (t1 t2 : Tm) | fst (t : Tm) | snd (t : Tm)
    | pathP (i : Name) (tyLine a0 a1 : Tm) | plam (i : Name) (body : Tm) | papp (p : Tm) (r : DimTm)
    | transp (i : Name) (tyLine : Tm) (φ : FaceTm) (a0 : Tm)
    /-- `hcomp A [φ ↦ k. u] u0`: each wall binds the composition dimension `k`. -/
    | hcomp (ty : Tm) (sys : List (FaceTm × Tm)) (base : Tm)
    | glueTy (base : Tm) (sys : List (FaceTm × Tm × Tm))
    | glue (sys : List (FaceTm × Tm)) (base : Tm)
    /-- `unglue [φ ↦ (T, e)] u` (annotated, as in arXiv:1607.04156). -/
    | unglue (sys : List (FaceTm × Tm × Tm)) (t : Tm)
    | bool | tt | ff
    /-- `boolElim (x. M) t f b`; the motive binds a term variable. -/
    | boolElim (motive : Tm) (t f b : Tm)
    | ann (t ty : Tm)
    | val (v : Val)

  inductive Clos where
    | syn (env : List Val) (denv : List Dim) (body : Tm)
    | dimAbs (k : Nat) (v : Val)

  inductive Val where
    | univ (ℓ : Level)
    | pi (x : Name) (dom : Val) (cod : Clos) | lam (x : Name) (body : Clos)
    | sigma (x : Name) (a : Val) (fam : Clos) | pair (v1 v2 : Val)
    | pathP (tyLine : Clos) (a0 a1 : Val) | plam (body : Clos)
    | glueTy (base : Val) (sys : List (Conj × Val × Val))
    | glue (sys : List (Conj × Val)) (base : Val)
    /-- `hcomp (U ℓ) [φ ↦ k. E] A` as a type former (Cubical-Agda style). -/
    | hcompU (ℓ : Level) (sys : List (Conj × Clos)) (base : Val)
    | bool | tt | ff
    | neu (n : Neu)

  inductive Neu where
    /-- Variables carry their type, so path endpoints of neutrals can be recovered. -/
    | var (lvl : Nat) (ty : Val)
    | app (n : Neu) (arg : Val) | fst (n : Neu) | snd (n : Neu)
    | papp (n : Neu) (r : Dim)
    /-- Stuck only because the type line (at a fresh dimension) is neutral or `hcompU`. -/
    | transp (tyLine : Clos) (φ : FNF) (a0 : Val)
    /-- Stuck only because the type is neutral, `hcompU`, or `Bool` with non-literal data. -/
    | hcomp (ty : Val) (sys : List (Conj × Clos)) (base : Val)
    | unglue (sys : List (Conj × Val × Val)) (n : Neu)
    | boolElim (motive : Clos) (t f : Val) (n : Neu)
end

instance : Inhabited Tm := ⟨.univ 0⟩
instance : Inhabited Val := ⟨.univ 0⟩
instance : Inhabited Clos := ⟨.syn [] [] (.univ 0)⟩
instance : Inhabited Neu := ⟨.var 0 (.univ 0)⟩

end Cubical
