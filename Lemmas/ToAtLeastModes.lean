module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private lemma distSq_self_eq_zero {d : ℕ} (x : Vec d) : distSq x x = 0 := by
  unfold distSq
  simp

theorem hasCertifiedModes_to_hasAtLeastModes {d k m : ℕ} (h : HasCertifiedModes d k m) :
    ∃ M : EqualWeightGMM d k, HasAtLeastModes (gmmDensity M) m := by
  obtain ⟨M, p, r, c, hrpos, hsep, hsc, hstrict⟩ := h
  refine ⟨M, p, ?hinj, ?hmax⟩
  · intro j₁ j₂ hjj
    by_contra hne
    have h1 : (r j₁ + r j₂) ^ 2 < distSq (p j₁) (p j₂) := hsep j₁ j₂ hne
    have h2 : (0 : ℝ) ≤ (r j₁ + r j₂) ^ 2 := sq_nonneg _
    have hpos : 0 < distSq (p j₁) (p j₂) := lt_of_le_of_lt h2 h1
    rw [hjj] at hpos
    have hzero : distSq (p j₂) (p j₂) = 0 := distSq_self_eq_zero (p j₂)
    linarith
  · intro j
    refine ⟨r j, hrpos j, ?_⟩
    intro y hyne hlt
    exact hstrict j y hyne (le_of_lt hlt)

end GmmDirectSum
