-- Semiring definitions

class Operations (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R

notation "𝟘" => Operations.zero
notation "𝟙" => Operations.one
infixl:65 " ⊞ " => Operations.add
infixl:70 " ⊠ " => Operations.mul

class Semiring (R : Type) extends Operations R where
  add_assoc : ∀ a b c : R, (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)
  add_comm  : ∀ a b : R, a ⊞ b = b ⊞ a
  zero_add  : ∀ a : R, 𝟘 ⊞ a = a
  mul_assoc : ∀ a b c : R, (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c)
  one_mul   : ∀ a : R, 𝟙 ⊠ a = a
  mul_one   : ∀ a : R, a ⊠ 𝟙 = a
  zero_mul  : ∀ a : R, 𝟘 ⊠ a = 𝟘
  mul_zero  : ∀ a : R, a ⊠ 𝟘 = 𝟘
  mul_add   : ∀ a b c : R, a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c)
  add_mul   : ∀ a b c : R, (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c)

open Semiring

-- Natural numbers
instance : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

variable {R : Type} [Semiring R]

-- Sum of list of weights
def lsum : List R → R
  | []      => 𝟘
  | x :: xs => x ⊞ lsum xs

-- On a turn, you can take one step or two
inductive Move : Type where
  | one_step  : Move
  | two_step : Move

-- Weights for each of the jumps
structure Weights (R : Type) where
  one_step  : Nat → R
  two_step : Nat → R


def weight (W : Weights R) : Nat → List Move → R
  | _, [] => 𝟙
  | i, .one_step :: ms => W.one_step i ⊠ weight W (i + 1) ms
  | i, .two_step :: ms => W.two_step i ⊠ weight W (i + 2) ms


-- Brute forcing ways to climb n steps
def climbs : Nat → List (List Move)
  | 0 => [[]]
  | 1 => [[.one_step]]
  | n + 2 => ((climbs (n + 1)).map (.one_step :: ·))
                  ++ ((climbs n).map (.two_step :: ·))

-- `dp W n i` is the total weight of all the ways to climb n steps, starting from step i.
def dp (W : Weights R) : Nat → Nat → R
  | 0, _ => 𝟙
  | 1, i => W.one_step i
  | n + 2, i => (W.one_step i ⊠ dp W (n + 1) (i + 1)) ⊞ (W.two_step i ⊠ dp W n (i + 2))


def ones : Weights Nat := ⟨fun _ => 1, fun _ => 1⟩


-- Challenge

theorem lsum_append (xs ys : List R) : lsum (xs ++ ys) = lsum xs ⊞ lsum ys := by
  induction xs generalizing ys
  all_goals simp only [
    List.nil_append, List.cons_append, lsum, Semiring.zero_add, Semiring.add_assoc, *
  ]

theorem lsum_mul_left (a : R) (xs : List R) :
    a ⊠ lsum xs = lsum (xs.map (a ⊠ ·)) := by
  induction xs
  all_goals simp only [
    List.map_nil, List.map_cons, lsum, Semiring.mul_zero, Semiring.mul_add, *
  ]

-- The DP computes the total weight of all the ways to climb, in every semiring
theorem dp_correct (W : Weights R) : ∀ (n i : Nat),
    dp W n i = lsum ((climbs n).map (weight W i)) := by
  intros n i
  induction n, i using dp.induct with
  | case1 x
  | case2 i =>
    simp only [dp, climbs, List.map, lsum, weight]
    try rw [Semiring.mul_one] -- case 2
    rw [Semiring.add_comm, Semiring.zero_add]
  | case3 n i ih₁ ih₂ =>
    simp only [dp, climbs, List.map_map, List.map_append, lsum_append,
      Function.comp_def, weight, lsum_mul_left, ih₁, ih₂]

theorem weight_ones (i : Nat) (ms : List Move) : weight ones i ms = 1 := by
  induction ms generalizing i with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [weight, ih] <;> rfl

--  DP count over possible ways to climb the stairs
theorem dp_counts (n i : Nat) : dp ones n i = (climbs n).length := by
  rw [dp_correct]
  induction climbs n with
  | nil => rfl
  | cons ms climbs' ih =>
    simp only [List.map_cons, lsum, weight_ones, ih, List.length_cons]
    exact Nat.add_comm _ _
