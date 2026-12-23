-- Show that this memory-management language preserves the condition
-- that unique-tagged memory cells are indeed unique

-- Memory cells can be tagged either unique or aliased
inductive Uniqueness : Type where
  | unique
  | aliased

open Uniqueness

-- Stores have memory cells stored by address, for which you can look
-- up a uniqueness tag and optionally, a reference to another cell
structure Store : Type where
  σ_uniq : Nat → Uniqueness
  σ_ref : Nat → Option Nat

-- Update a lookup function with a new binding
def update {A : Type} (f : Nat → A) (m : Nat) (v : A) : Nat → A :=
  fun n => if m = n then v else f n

-- Condition for one memory address to point to another
def Pointer (r : Nat → Option Nat) (m n : Nat) : Prop :=
  r m = some n

-- Condition that unique-tagged cells have a unique pointer to them
def Unique : Store → Prop
  | ⟨u, r⟩ => ∀ (m n p : Nat),
      u p = unique →
      Pointer r m p →
      Pointer r n p →
      m = n

-- Language operations
inductive Step : Store → Store → Prop where

  -- Turn unique cells to aliased ones
  | alias {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat} :
      Step ⟨u, r⟩ ⟨update u m aliased, r⟩

  -- If a cell isn't being pointed to, it can be freshly allocated
  | alloc {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat} :
      (∀ m, ¬ Pointer r m n) →
      Step ⟨u, r⟩ ⟨update u n unique, update r n none⟩

  -- Cells can be rewritten to point to aliased cells, or unique
  -- cells with no pointer to them
  | write {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat} :
      (u n = unique → ∀ p, ¬ Pointer r p n) →
      Step ⟨u, r⟩ ⟨u, update r m (some n)⟩

infix:50 " —→ " => Step


-- Challenges

-- `alias` preserves the uniqueness property
theorem alias_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m : Nat}
    (uniq_σ : Unique ⟨u, r⟩) :
    Unique ⟨update u m aliased, r⟩ := by
  dsimp [Unique, Pointer, update] at *
  intro m₁ n p hu h_ptrm₁ h_ptrn
  split at hu
  · contradiction
  · exact uniq_σ _ _ _ hu h_ptrm₁ h_ptrn

-- `alloc` preserves the uniqueness property
theorem alloc_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (empty_to_n : ∀ (m : Nat), ¬ Pointer r m n) :
    Unique ⟨update u n unique, update r n none⟩ := by
  dsimp [Unique, Pointer, update] at *
  intro m₁ n₁ p hu h_ptrm₁ h_ptrn₁
  split at h_ptrm₁
    <;> split at h_ptrn₁
    <;> try contradiction
  split at hu
  case isTrue h =>
    subst h
    exact (empty_to_n m₁ h_ptrm₁).elim
  case isFalse h =>
    exact uniq_σ _ _ _ hu h_ptrm₁ h_ptrn₁

-- `write` preserves the uniqueness property
theorem write_unique {u : Nat → Uniqueness} {r : Nat → Option Nat} {m n : Nat}
    (uniq_σ : Unique ⟨u, r⟩)
    (uniq_empty_to_n : u n = unique → ∀ p, ¬ Pointer r p n) :
    Unique ⟨u, update r m (some n)⟩ := by
  dsimp [Unique, Pointer, update] at *
  intro m₁ n₁ p hu h_ptrm₁ h_ptrn₁
  split at h_ptrm₁ <;> split at h_ptrn₁
  case isTrue.isTrue h₁ h₂ =>
    exact h₁.symm.trans h₂
  case isFalse.isFalse =>
    exact uniq_σ _ _ _ hu h_ptrm₁ h_ptrn₁
  case isTrue.isFalse =>
    cases h_ptrm₁
    exact (uniq_empty_to_n hu n₁ h_ptrn₁).elim
  case isFalse.isTrue =>
    cases h_ptrn₁
    exact (uniq_empty_to_n hu m₁ h_ptrm₁).elim

-- The whole language preserves the uniqueness property
theorem preservation {σ σ' : Store}
    (uniq_σ : Unique σ)
    (step : σ —→ σ') :
    Unique σ' := by
  cases step with
  | alias => exact alias_unique uniq_σ
  | alloc h => exact alloc_unique uniq_σ h
  | write h => exact write_unique uniq_σ h

