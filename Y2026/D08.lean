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
theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p := by
  apply below_antisymm
    <;> exact meet_glb meet_lb₂ meet_lb₁

-- Triple negation elimination - ¬¬¬p ⊢ ¬p
theorem tne {p : A} : ((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥ ⊑ p ⇒ ⊥ := by
  apply imp_curry
  refine below_trans ?_ (imp_app (x := (p ⇒ ⊥) ⇒ ⊥))
  refine meet_glb meet_lb₁ ?_
  refine below_trans meet_lb₂ ?_
  apply imp_curry
  exact below_trans (eq_to_below meet_comm) imp_app

-- ⊓ distributes over ⊔
theorem meet_distrib_join {p q r : A} : p ⊓ (q ⊔ r) = p ⊓ q ⊔ p ⊓ r := by
  apply below_antisymm
  · apply below_trans (y := ((p ⇒ ((p ⊓ q) ⊔ (p ⊓ r))) ⊓ p)) ?_ imp_app
    refine meet_glb ?_ meet_lb₁
    refine below_trans (y := (q ⊔ r)) meet_lb₂ ?_
    apply join_lub
    all_goals apply imp_curry; rw [meet_comm]
    · exact join_ub₁
    · exact join_ub₂
  · apply join_lub
    all_goals apply meet_glb; apply meet_lb₁
    · exact below_trans meet_lb₂ join_ub₁
    · exact below_trans meet_lb₂ join_ub₂

end Challenge

