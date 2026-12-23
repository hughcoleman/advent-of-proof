
-- Show that the functional programming definition of a monad
-- satisfies the monoidal definition of a monad

-- Endofunctors and their conditions
structure Functor₁ : Type 1 where
  fob       : Type → Type
  fmap      : ∀ {A B}, (A → B) → fob A → fob B
  fmap_id   : ∀ {A}, fmap (@id A) = @id (fob A)
  fmap_comp : ∀ {A B C} (f : A → B) (g : B → C), fmap (g ∘ f) = fmap g ∘ fmap f

-- Monoid objects, naturality conditions and monoid axioms
structure Monoid₁ : Type 1 where
  T           : Functor₁
  μ           : ∀ {A}, T.fob (T.fob A) → T.fob A
  η           : ∀ {A}, A → T.fob A
  μ_nat       : ∀ {A B} (f : A → B) (x : T.fob (T.fob A)),
                  μ (T.fmap (T.fmap f) x) = T.fmap f (μ x)
  η_nat       : ∀ {A B} (f : A → B) (a : A), T.fmap f (η a) = η (f a)
  assoc       : ∀ {A} (x : T.fob (T.fob (T.fob A))), μ (μ x) = μ (T.fmap μ x)
  left_unit   : ∀ {A} (x : T.fob A), μ (η x) = x
  right_unit  : ∀ {A} (x : T.fob A), μ (T.fmap η x) = x

-- Monads as defined by the Haskell wiki
structure Monad₁ : Type 1 where
  M           : Type → Type
  ret         : ∀ {A}, A → M A
  bind        : ∀ {A B}, M A → (A → M B ) → M B
  left_id     : ∀ {A B} (a : A) (k : A → M B), bind (ret a) k = k a
  right_id    : ∀ {A} (m : M A), bind m ret = m
  bind_assoc  : ∀ {A B C} (m : M A) (k : A → M B) (h : B → M C),
                      bind (bind m k) h = bind m (fun x => bind (k x) h)

-- Challenges

namespace MonadIsMonoid
variable (Mn : Monad₁)

theorem bind_cong {A B} (m : Mn.M A) {k k' : A → Mn.M B}
    (p : ∀ x, k x = k' x) : Mn.bind m k = Mn.bind m k' :=
        congrArg (Mn.bind m) (funext p)

-- Showing that monad functors are endofunctors (given to you)
def T : Functor₁ where
  fob       := Mn.M
  fmap      := fun f m => Mn.bind m (fun x => Mn.ret (f x))
  fmap_id   := funext fun m => Mn.right_id m
  fmap_comp := fun f g => funext fun m =>
      (bind_cong Mn m fun x => (Mn.left_id (f x) (fun y => Mn.ret (g y))).symm).trans
      (Mn.bind_assoc m _ _).symm

-- Monads are monoids of endofunctors
def monoid : Monoid₁ where
  T := MonadIsMonoid.T Mn

  μ := fun mm => Mn.bind mm id

  η := Mn.ret

  μ_nat := by
    intro _ _ f x
    dsimp only [T]
    erw [Mn.bind_assoc, Mn.bind_assoc]
    apply bind_cong
    intro x'
    simp only [Mn.left_id, id]

  η_nat := by
    intro _ _ f a
    dsimp only [T]
    exact Mn.left_id _ _

  assoc := by
    intro _ x
    dsimp only [T]
    erw [Mn.bind_assoc, Mn.bind_assoc]
    apply bind_cong
    intro x'
    simp only [Mn.left_id, id]

  left_unit := by
    intro _ x
    exact Mn.left_id _ _

  right_unit := by
    intro _ x
    dsimp only [T]
    erw [Mn.bind_assoc]
    simp [Mn.left_id]
    exact Mn.right_id _

end MonadIsMonoid

namespace MonoidIsMonad
variable (Mo : Monoid₁)

-- Monoids of endofunctors are monads
def monad : Monad₁ where
  M    := Mo.T.fob
  ret  := Mo.η

  bind := fun ma f => Mo.μ (Mo.T.fmap f ma)

  left_id := by
    intro _ _ a k
    rw [Mo.η_nat]
    exact Mo.left_unit _

  right_id := by
    intros _ m
    exact Mo.right_unit _

  bind_assoc := by
    intro _ _ _ m k h
    show Mo.μ (Mo.T.fmap h (Mo.μ (Mo.T.fmap k m)))
          = Mo.μ (Mo.T.fmap (Mo.μ ∘ Mo.T.fmap h ∘ k) m)
    rw [Mo.T.fmap_comp, Mo.T.fmap_comp]
    rw [← Mo.μ_nat]
    rw [Mo.assoc]
    rfl

end MonoidIsMonad

