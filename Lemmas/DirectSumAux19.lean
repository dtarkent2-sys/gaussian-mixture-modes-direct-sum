module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux6

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

theorem blockGMM_density {d₁ d₂ k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (M₁ : EqualWeightGMM d₁ k₁) (M₂ : EqualWeightGMM d₂ k₂)
    {ε₁ ε₂ α : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h₁ : Real.sqrt (ε₁ ^ d₂) = ((k₁ + k₂ : ℝ) * α / k₁) * Real.sqrt ((2 * Real.pi) ^ d₂))
    (h₂ : Real.sqrt (ε₂ ^ d₁) = ((k₁ + k₂ : ℝ) * α / k₂) * Real.sqrt ((2 * Real.pi) ^ d₁)) :
    ∃ M : EqualWeightGMM (d₁ + d₂) (k₁ + k₂),
      ∀ x : Vec (d₁ + d₂),
        gmmDensity M x = α *
          (Real.exp (-(ε₁ / 2) * distSq (fun j => x (Fin.natAdd d₁ j)) 0) *
              gmmDensity M₁ (fun i => x (Fin.castAdd d₂ i)) +
            Real.exp (-(ε₂ / 2) * distSq (fun i => x (Fin.castAdd d₂ i)) 0) *
              gmmDensity M₂ (fun j => x (Fin.natAdd d₁ j))) := by
  obtain ⟨M, hM⟩ := blockGMM_density_gen hk₁ hk₂ M₁ M₂ hε₁ hε₂
  refine ⟨M, ?_⟩
  intro x
  rw [hM x]
  have hk1R : (k₁ : ℝ) ≠ 0 := by exact_mod_cast hk₁.ne'
  have hk2R : (k₂ : ℝ) ≠ 0 := by exact_mod_cast hk₂.ne'
  have hK : ((k₁ : ℝ) + (k₂ : ℝ)) ≠ 0 := by
    have hk1p : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
    have hk2p : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
    positivity
  have hsqrt1 : Real.sqrt ((2 * Real.pi) ^ d₂) ≠ 0 := by positivity
  have hsqrt2 : Real.sqrt ((2 * Real.pi) ^ d₁) ≠ 0 := by positivity
  have hc1 : (k₁ : ℝ) * Real.sqrt (ε₁ ^ d₂) /
      (((k₁ : ℝ) + (k₂ : ℝ)) * Real.sqrt ((2 * Real.pi) ^ d₂)) = α := by
    rw [h₁]
    field_simp [hk1R, hK, hsqrt1]
  have hc2 : (k₂ : ℝ) * Real.sqrt (ε₂ ^ d₁) /
      (((k₁ : ℝ) + (k₂ : ℝ)) * Real.sqrt ((2 * Real.pi) ^ d₁)) = α := by
    rw [h₂]
    field_simp [hk2R, hK, hsqrt2]
  rw [hc1, hc2]
  ring

end GmmDirectSum
