-- Show various intuitionistic logic judgements hold in Heyting algebras

-- The operations come first, so that the axioms can be stated with notation
class Operations (A : Type) where
  below   : A → A → Prop
  meet : A → A → A
  join : A → A → A
  bot  : A
  top  : A
  imp  : A → A → A

infix:50  " ⊑ "   => Operations.below
infixr:60 " ⇒ "   => Operations.imp
infixl:65 " ⊔ "   => Operations.join
infixl:70 " ⊓ "   => Operations.meet
notation "⊥"      => Operations.bot
notation "⊤"      => Operations.top

class HeytingAlgebra (A : Type) extends Operations A where
  -- Poset
  below_refl    : ∀ {x : A}, x ⊑ x
  below_antisymm : ∀ {x y : A}, x ⊑ y → y ⊑ x → x = y
  below_trans   : ∀ {x y z : A}, x ⊑ y → y ⊑ z → x ⊑ z

  -- Lattice operations
  meet_lb₁ : ∀ {x y : A}, (x ⊓ y) ⊑ x
  meet_lb₂ : ∀ {x y : A}, (x ⊓ y) ⊑ y
  meet_glb : ∀ {x y z : A}, z ⊑ x → z ⊑ y → z ⊑ (x ⊓ y)

  join_ub₁ : ∀ {x y : A}, x ⊑ (x ⊔ y)
  join_ub₂ : ∀ {x y : A}, y ⊑ (x ⊔ y)
  join_lub : ∀ {x y z : A}, x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z

  -- Boundedness
  bot_least    : ∀ {x : A}, ⊥ ⊑ x
  top_greatest : ∀ {x : A}, x ⊑ ⊤

  -- Exponentials
  imp_app   : ∀ {x y : A}, ((x ⇒ y) ⊓ x) ⊑ y
  imp_curry : ∀ {z x y : A}, (z ⊓ x) ⊑ y → z ⊑ (x ⇒ y)


-- Challenges

namespace Challenge
open HeytingAlgebra

variable {A : Type} [HeytingAlgebra A]

-- Helper lemma to turn equalities into inequalities
theorem eq_to_below {x y : A} (h : x = y) : x ⊑ y := by
  subst h
  exact below_refl

-- ⊓ is commutative
theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p := sorry

-- Triple negation elimination - ¬¬¬p ⊢ ¬p
theorem tne {p : A} : ((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥ ⊑ p ⇒ ⊥ := sorry

-- ⊓ distributes over ⊔
theorem meet_distrib_join {p q r : A} : p ⊓ (q ⊔ r) = p ⊓ q ⊔ p ⊓ r := sorry

end Challenge
