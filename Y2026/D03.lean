import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  intro h_surj
  obtain ⟨a, h_a⟩ := h_surj (fun y => h₁.val (f y y))
  have h := congrFun h_a a
  exact h₁.property (f a a) h

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f :=
  lawvere ⟨not, by decide⟩ f

