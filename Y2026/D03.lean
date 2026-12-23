import Init.Data.Function 
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f :=
  sorry

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f :=
  sorry
