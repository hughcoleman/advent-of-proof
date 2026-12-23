/--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]

-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]


-- Challenges

theorem sum_map_sub {α : Type} (x : Int) (f : α → Int) (xs : List α) :
    (xs.map f).sum + (xs.map (fun s => x - f s)).sum = x * xs.length := by
  induction xs with
  | nil => simp
  | cons x1 xs ih =>
    simp
    rw [Int.mul_add, Int.mul_one]
    omega

theorem altSum_cons (x : Int) (xs : List Int) :
    altSum (x :: xs) = x - (altSum xs) := by
  rfl

-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length := by
  simp only [subs, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, altSum_cons, sum_map_sub, subs_length]
  rfl

