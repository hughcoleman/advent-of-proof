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
def f (m n : Nat) : Nat :=
  m + n

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  match h with
  | .Axiom (z := z) _ =>
    ⟨(z.length, 0, f z.length 0), Model.pqpred⟩
  | .Production (x := x) (y := y) _ _ _ _ _ =>
    ⟨(x.length, y.length + 1, f x.length (y.length + 1)), Model.pqpred⟩

def stars : Nat → List Alphabet
  | 0     => []
  | k + 1 => stars k ++ [star]

theorem stars_starOnly : (n : Nat) → StarOnly (stars n)
  | 0     => .base
  | k + 1 => .cons _ (stars_starOnly k)

theorem stars_length : (n : Nat) → (stars n).length = n
  | 0     => rfl
  | k + 1 => by simp [stars, stars_length k]

def bwd_construct (m n : Nat)
    : Σ' s : List Alphabet, Theorem s ×' s = stars m ++ P :: (stars n ++ Q :: stars (m + n)) :=
  match n with
  | 0 =>
    ⟨stars m ++ P :: Q :: stars m, Theorem.Axiom (stars_starOnly m), rfl⟩
  | k + 1 =>
    ⟨stars m ++ P :: (stars k ++ star :: Q :: (stars (m + k) ++ [star])),
     Theorem.Production (stars_starOnly m) (stars_starOnly k) (stars_starOnly (m + k))
                        (bwd_construct m k).2.1 (bwd_construct m k).2.2,
     by rw [← Nat.add_assoc]; simp [stars]⟩

def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s :=
  let ⟨s, th, _⟩ := bwd_construct m n
  ⟨s, th⟩

def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  fun a b c p => ⟨(bwd p).1, (bwd p).2, rfl, by
    cases p
    cases b <;> simp [bwd, bwd_construct, fwd, stars_length]⟩

-- Given: restates `isomorphism`, so that it can be checked
theorem isomorphism_holds (a b c : Nat) (p : Model (a, b, c)) :
    ∃ s, ∃ p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  let ⟨s, p2, h⟩ := isomorphism a b c p
  ⟨s, p2, h⟩
