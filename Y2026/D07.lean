namespace Ternary

inductive Tern where
  | N -- −1
  | Z -- 0
  | P -- +1
  deriving DecidableEq, Repr, Inhabited

open Tern

-- Gates

-- SUM `A ⊕ B`: addition mod 3
def sum : Tern → Tern → Tern
  | N, N => P | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => N

-- CONS `A ⊠ B`: consensus
def cons : Tern → Tern → Tern
  | N, N => N
  | P, P => P
  | _, _ => Z

-- ANY `A ⊞ B`: saturating sum
def any : Tern → Tern → Tern
  | N, N => N | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => P

-- Semantics

-- The integer a Tern stands for
def Tern.toInt : Tern → Int
  | N => -1
  | Z => 0
  | P => 1

-- Value of a little-endian list of Terns: `Σ dᵢ · 3ⁱ`
def val : List Tern → Int
  | [] => 0
  | d :: ds => d.toInt + 3 * val ds

-- Adders

-- Half adder: `(sum digit, carry)`
def halfAdd (a b : Tern) : Tern × Tern := (sum a b, cons a b)

-- Full adder
def fullAdd (a b c : Tern) : Tern × Tern :=
  let (s₁, c₁) := halfAdd a b
  let (s₂, c₂) := halfAdd s₁ c
  (s₂, any c₁ c₂)

-- Ripple-carry adder; little-endian
def add : Tern → List Tern → List Tern → List Tern
  | c, [], [] => [c]
  | c, a :: as, [] => (fullAdd a Z c).1 :: add (fullAdd a Z c).2 as []
  | c, [], b :: bs => (fullAdd Z b c).1 :: add (fullAdd Z b c).2 [] bs
  | c, a :: as, b :: bs => (fullAdd a b c).1 :: add (fullAdd a b c).2 as bs

-- a + b = sum + 3 * carry
theorem halfAdd_correct (a b : Tern) :
    a.toInt + b.toInt = (halfAdd a b).1.toInt + 3 * (halfAdd a b).2.toInt := by
  cases a <;> cases b <;> decide

-- a + b + c = sum + 3 * carry
theorem fullAdd_correct (a b c : Tern) :
    a.toInt + b.toInt + c.toInt =
      (fullAdd a b c).1.toInt + 3 * (fullAdd a b c).2.toInt := by
  cases a <;> cases b <;> cases c <;> decide


-- Consider the circuits built from the gates

inductive Circuit where
  | 𝕒 | 𝕓
  | sum (x y : Circuit)
  | cons (x y : Circuit)
  | any (x y : Circuit)

def Circuit.eval (u v : Tern) : Circuit → Tern
  | .𝕒 => u
  | .𝕓 => v
  | .sum x y => Ternary.sum (x.eval u v) (y.eval u v)
  | .cons x y => Ternary.cons (x.eval u v) (y.eval u v)
  | .any x y => Ternary.any (x.eval u v) (y.eval u v)

-- Circuits that only use `cons` and `any`
def Circuit.SumFree : Circuit → Prop
  | .𝕒 | .𝕓 => True
  | .sum _ _ => False
  | .cons x y | .any x y => x.SumFree ∧ y.SumFree

-- Challenges

-- Show that the ripple carry adder is correct
theorem add_correct (c : Tern) (xs ys : List Tern) :
    val (add c xs ys) = c.toInt + val xs + val ys := by sorry

-- Show that `sum` is not buildable with any combination of `any` and `cons`
theorem sum_not_buildable :
    ¬ ∃ c : Circuit, c.SumFree ∧ (∀ u v, c.eval u v = sum u v) := by sorry

end Ternary
