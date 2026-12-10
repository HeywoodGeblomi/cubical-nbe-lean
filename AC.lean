namespace FrontierAC

def IsSurjective {X Y : Type u} (f : X → Y) : Prop :=
  ∀ y : Y, ∃ x : X, f x = y

def IsRetraction {X Y : Type u} (f : X → Y) : Prop :=
  ∃ s : Y → X, ∀ y : Y, f (s y) = y

theorem retraction_implies_surjective {X Y : Type u} {f : X → Y}
    (h : IsRetraction f) : IsSurjective f :=
  match h with
  | ⟨s, hs⟩ => fun y => ⟨s y, hs y⟩

theorem surjective_implies_retraction {X Y : Type u} {f : X → Y}
    (h : IsSurjective f) : IsRetraction f :=
  ⟨fun y => Classical.choose (h y), fun y => Classical.choose_spec (h y)⟩

theorem choice_from_surjection_splits
    (splits : ∀ {X Y : Type u} (f : X → Y), IsSurjective f → IsRetraction f)
    {I : Type u} (S : I → Type u) (h : ∀ i, Nonempty (S i)) :
    Nonempty (∀ i, S i) :=
  have hsurj : IsSurjective (Sigma.fst : (Σ i, S i) → I) := fun i =>
    Nonempty.elim (h i) fun a => ⟨⟨i, a⟩, rfl⟩
  match splits Sigma.fst hsurj with
  | ⟨s, hs⟩ => ⟨fun i => hs i ▸ (s i).2⟩

end FrontierAC
#print axioms FrontierAC.retraction_implies_surjective
#print axioms FrontierAC.surjective_implies_retraction
#print axioms FrontierAC.choice_from_surjection_splits
