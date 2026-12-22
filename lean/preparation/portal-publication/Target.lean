import Mathlib

open scoped BigOperators Matrix

abbrev AERef := Matrix (Fin 4) (Fin 4) ℂ

/-- The Hermitian condition in the reference basis. -/
def aeHermitian (n : AERef) : Prop :=
  ∀ i j, star (n i j) = n j i

/-- The reference expectation on two Bell pairs, with a factor of one quarter. -/
noncomputable def aeReference (n m : AERef) : ℂ :=
  (1 / 4 : ℂ) * ∑ i, ∑ j, n i j * m i j

/-- The diagonal plus-sector and minus-sector projectors in an eigenbasis,
    together with the cross-sector terms of Eq. E1. -/
def aeAlice {A : Type} [DecidableEq A] (α : A → Bool)
    (n R : AERef) (K : Matrix A A ℂ) (i j : Fin 4) (a a' : A) : ℂ :=
  n i j * (if a = a' ∧ α a = true then 1 else 0) +
  star (n i j) * (if a = a' ∧ α a = false then 1 else 0) +
  R i j * K a a' + star (R j i) * star (K a' a)

/-- The second party has no cross-sector term in Eq. E1. -/
def aeBob {B : Type} [DecidableEq B] (β : B → Bool)
    (m : AERef) (i j : Fin 4) (b b' : B) : ℂ :=
  m i j * (if b = b' ∧ β b = true then 1 else 0) +
  star (m i j) * (if b = b' ∧ β b = false then 1 else 0)

/-- The conditional expectation on the two Bell pairs and a normalized
    auxiliary density matrix, using Eq. E1 and the Bell trace identity. -/
noncomputable def aeConditional {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (α : A → Bool) (β : B → Bool)
    (ρ : Matrix (A × B) (A × B) ℂ)
    (n m R : AERef) (K : Matrix A A ℂ) : ℂ :=
  (1 / 4 : ℂ) * ∑ a, ∑ b, ∑ a', ∑ b',
    ρ (a', b') (a, b) * ∑ i, ∑ j, aeAlice α n R K i j a a' * aeBob β m i j b b'

/-- Eq. E3 after the stated normal form and the aligned-support premise.
    The auxiliary signs are expressed in eigenbases. The identity is linear
    in each normalized auxiliary state, including mixed states. -/
def wishpool_target_prop : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (α : A → Bool) (β : B → Bool) (ρ : Matrix (A × B) (A × B) ℂ)
    (n m R : AERef) (K : Matrix A A ℂ),
    aeHermitian n → aeHermitian m →
    (∑ a, ∑ b, ρ (a, b) (a, b)) = 1 →
    (∀ a b a' b', (α a ≠ β b ∨ α a' ≠ β b') → ρ (a, b) (a', b') = 0) →
    (∀ a a', α a = α a' → K a a' = 0) →
      aeConditional α β ρ n m R K = aeReference n m
