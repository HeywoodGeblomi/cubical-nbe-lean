namespace CubicalKernel

abbrev Name     := String
abbrev DimVar   := Nat
abbrev Level    := Nat

inductive Dim where
  | d0 | d1 | var (i : DimVar)
  | min (r s : Dim) | max (r s : Dim) | rev (r : Dim)
  deriving Repr, BEq

abbrev DimSubst := DimVar → Dim

inductive Face where
  | top | bot | eq0 (r : Dim) | eq1 (r : Dim)
  | and (φ ψ : Face) | or (φ ψ : Face)
  deriving Repr, BEq

inductive Tm where
  | var (idx : Nat) | univ (ℓ : Level)
  | pi (x : Name) (dom cod : Tm) | lam (x : Name) (body : Tm) | app (f a : Tm)
  | sigma (x : Name) (a fam : Tm) | pair (t1 t2 : Tm) | fst (t : Tm) | snd (t : Tm)
  | pathP (i : Name) (tyLine a0 a1 : Tm) | plam (i : Name) (body : Tm) | papp (p : Tm) (r : Dim)
  | transp (i : Name) (tyLine : Tm) (φ : Face) (a0 : Tm)
  | hcomp (ty : Tm) (sys : List (Face × (Name × Tm))) (base : Tm)
  | glueTy (base : Tm) (sys : List (Face × (Tm × Tm)))
  | glue (sys : List (Face × Tm)) (base : Tm)
  | unglue (sys : List (Face × (Tm × Tm))) (t : Tm)
  deriving Repr

mutual
  structure Clos where
    env : List Val
    denv : List Dim
    body : Tm
  structure DimClos where
    env : List Val
    denv : List Dim
    body : Tm

  inductive Val where
    | univ (ℓ : Level)
    | pi (x : Name) (dom : Val) (cod : Clos) | lam (x : Name) (body : Clos)
    | sigma (x : Name) (a : Val) (fam : Clos) | pair (v1 v2 : Val)
    | pathP (tyLine : DimClos) (a0 a1 : Val) | plam (body : DimClos)
    | glueTy (base : Val) (sys : List (Face × (Val × Val)))
    | glue (sys : List (Face × Val)) (base : Val)
    | neu (n : Neu)

  inductive Neu where
    | var (lvl : Nat) | app (n : Neu) (arg : Val) | fst (n : Neu) | snd (n : Neu)
    | papp (n : Neu) (r : Dim) (tyLine : DimClos) (a0 a1 : Val)
    | transp (tyLine : DimClos) (φ : Face) (a0 : Val)
    | hcomp (ty : Neu) (sys : List (Face × DimClos)) (base : Val)
    | unglue (sys : List (Face × (Val × Val))) (n : Neu)
end

structure Ctx where
  types : List Val
  env   : List Val
  denv  : List Dim
  dlvl  : Nat
  face  : Face := .top

end CubicalKernel
