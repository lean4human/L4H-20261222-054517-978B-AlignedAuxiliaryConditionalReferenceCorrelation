import Target

open scoped BigOperators Matrix

private theorem conjugate_reference (n m : AERef)
    (hn : aeHermitian n) (hm : aeHermitian m) :
    (∑ i, ∑ j, star (n i j) * star (m i j)) = ∑ i, ∑ j, n i j * m i j := by
  unfold aeHermitian at hn hm
  simp_rw [hn, hm]
  exact Finset.sum_comm

private lemma entry_reduction {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (α : A → Bool) (β : B → Bool)
    (ρ : Matrix (A × B) (A × B) ℂ) (n m R : AERef) (K : Matrix A A ℂ)
    (hn : aeHermitian n) (hm : aeHermitian m)
    (hs : ∀ a b a' b', (α a ≠ β b ∨ α a' ≠ β b') → ρ (a, b) (a', b') = 0)
    (hK : ∀ a a', α a = α a' → K a a' = 0)
    (a a' : A) (b b' : B) :
    ρ (a', b') (a, b) * (∑ i, ∑ j, aeAlice α n R K i j a a' * aeBob β m i j b b') =
      if a' = a ∧ b' = b then ρ (a, b) (a, b) * ∑ i, ∑ j, n i j * m i j else 0 := by
  by_cases hb : b' = b
  · subst b'
    by_cases h₁ : α a = β b
    · by_cases h₂ : α a' = β b
      · have hh : α a = α a' := h₁.trans h₂.symm
        have hk₁ := hK a a' hh
        have hk₂ := hK a' a hh.symm
        by_cases ha : a' = a
        · subst a'
          cases hβ : β b
          · have hα : α a = false := h₁.trans hβ
            simpa [aeAlice, aeBob, hk₁, hk₂, hα, hβ] using
              congrArg (fun x : ℂ => ρ (a,b) (a,b) * x) (conjugate_reference n m hn hm)
          · have hα : α a = true := h₁.trans hβ
            simp [aeAlice, aeBob, hk₁, hα, hβ]
        · simp [aeAlice, Ne.symm ha, ha, hk₁, hk₂]
      · have hzero := hs a' b a b (Or.inl h₂)
        by_cases ha : a' = a
        · subst a'
          exact (h₂ h₁).elim
        · simp [hzero, ha]
    · have hzero := hs a' b a b (Or.inr h₁)
      by_cases ha : a' = a
      · subst a'
        simp [hzero]
      · simp [hzero, ha]
  · simp [aeBob, Ne.symm hb, hb]

theorem wishpool_solution : wishpool_target_prop := by
  intro A B _ _ _ _ α β ρ n m R K hn hm htr hs hk
  unfold aeConditional aeReference
  simp_rw [entry_reduction α β ρ n m R K hn hm hs hk]
  have collapse (a : A) (b : B) :
      (∑ a' : A, ∑ b' : B, if a' = a ∧ b' = b then
        ρ (a,b) (a,b) * ∑ i, ∑ j, n i j * m i j else 0) =
      ρ (a,b) (a,b) * ∑ i, ∑ j, n i j * m i j := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha
      simp [ha]
    · simp
  simp_rw [collapse, ← Finset.sum_mul, htr, one_mul]

#print axioms wishpool_solution
