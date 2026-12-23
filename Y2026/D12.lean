inductive Alphabet : Type where
  | star : Alphabet   
  | P : Alphabet
  | Q : Alphabet
  deriving DecidableEq, Repr

open Alphabet

inductive StarOnly : List Alphabet → Prop where
  | base : StarOnly []
  | cons (z : List Alphabet) : StarOnly z → StarOnly (z ++ [star])

inductive Theorem : List Alphabet → Type where
  | Axiom {z : List Alphabet} :
      StarOnly z → Theorem (z ++ P :: Q :: z)
  | Production {x y z s : List Alphabet} : StarOnly x → StarOnly y → StarOnly z →
      Theorem s → s = x ++ P :: (y ++ Q :: z) →
      Theorem (x ++ P :: (y ++ star :: Q :: (z ++ [star])))

-- The gap in `Model`: the third entry, in terms of the first two
def f (m n : Nat) : Nat := sorry

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  sorry

def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s :=
  sorry

def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  sorry

-- Given: restates `isomorphism`, so that it can be checked
theorem isomorphism_holds (a b c : Nat) (p : Model (a, b, c)) :
    ∃ s, ∃ p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  let ⟨s, p2, h⟩ := isomorphism a b c p
  ⟨s, p2, h⟩
