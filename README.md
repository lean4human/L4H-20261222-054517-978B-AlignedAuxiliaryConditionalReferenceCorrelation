# Conditional reference correlations in the aligned auxiliary normal form

## Original statement

Assume the two measurement operators have the auxiliary-sector forms of Equation E1, the shared reference state is the two-Bell-pair state, and the normalized conditional auxiliary state is supported on the sum of the two matching-sign sectors as in Equation C11. Assume Alice’s cross-sector operator has zero same-sign entries. Then the conditional joint correlation equals the corresponding reference correlation, as in Equation E3, for arbitrary finite auxiliary dimensions and Hermitian reference effects.

## Source or original work

Barnik Bhaumik, Abhijith S, Anil Shaji, Debashis Saha, Self-testing all two-qubit Pauli observables from fully nonlocal correlations, with applications to randomness and entanglement certification, arXiv:2612.30208v1 (December 18, 2026). Pages 21–22, Appendix E, Lemma 2 proof, Equations E1–E3. The target formalizes the normal-form implication from Equations E1 and C11 to Equation E3.

## Definitions and assumptions

Use eigenbases for the two auxiliary sign operators. The reference effects are Hermitian four by four matrices. Alice’s normal form has both diagonal sign-projector terms and the cross-sector operator and its adjoint. Bob’s normal form has only the two diagonal sign-projector terms. The conditional auxiliary matrix has trace one and entries zero whenever either of its two basis labels has mismatched Alice and Bob signs. Alice’s cross-sector operator vanishes between auxiliary labels with equal signs. This algebraic implication also applies to mixed auxiliary density matrices. The derivation of the normal form and support from observed self-testing statistics uses the preceding theorems of the source.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix E. Conditional correlations in the auxiliary normal form

https://arxiv.org/pdf/2612.30208v1

Paper 6b29e72fc055d8e48efa9218 / 19 / conditional-randomness-appendix

SHA-256: b6700f98594ac4de0658d7f5049e9fe4c9ac5e0fa25c85de978f1338c861e17c

Pages 21–22, Appendix E, Lemma 2 proof, Equations E1–E3

Lemma 2. Let one party in randomness generation protocol employ any extremal rank-1 POVM {N_a} and the other, a rank-one extremal POVM {M_b} with at most 10 outcomes whose operators |m_b⟩⟨m_b^*| are linearly independent. Then, conditioned on each outcome e of auxiliary state’s measurement, if the observed correlations self-test |ψ⟩ and the reference measurements, the correlation ⟨N_a ⊗ M_b⟩_e coincides with the corresponding reference correlation ⟨n_a ⊗ m_b⟩.
Proof. Let the first party be called Alice and other party, Bob. From Theorem 3, the POVM elements of Alice {N_a} and Bob {M_b}, can be represented as
N_a = n_a ⊗ A′_+ + n_a^* ⊗ A′_- + |n_a⟩⟨n_a^*| ⊗ K′_a + |n_a^*⟩⟨n_a| ⊗ K′_a† and M_b = m_b ⊗ B′_+ + m_b^* ⊗ B′_- . (E1)
The A′_∓ ⊗ B′_± terms vanish by Eq.(C11); the K′-terms vanish because K′_a maps A′_- into A′_+ while σ_{A′B′|e} is supported on (A′_+ B′_+) ⊕ (A′_- B′_-); and ⟨n_a^* ⊗ m_b^*⟩ = ⟨n_a ⊗ m_b⟩ for the real state |ψ′⟩. Therefore, by analogous reasoning as carried out in [56] and using properties specified earlier we can conclude that;
⟨N_a ⊗ M_b⟩_e = ⟨n_a ⊗ m_b⟩. (E3)
