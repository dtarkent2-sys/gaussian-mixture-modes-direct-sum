module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private lemma quadForm_nonneg {d : ℕ} (P : PosDefMat d) (v : Vec d) :
    0 ≤ quadForm P.mat v := by
  by_cases h : ∃ i, v i ≠ 0
  · exact (P.pos v h).le
  · have hzero : ∀ i, v i = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    have h0 : quadForm P.mat v = 0 := by
      unfold quadForm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp [hzero i]
    rw [h0]

theorem gmmDensity_pos_le {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k) (x : Vec d) :
    0 < gmmDensity M x ∧
    gmmDensity M x ≤ ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
      ∑ i : Fin k, Real.sqrt (M.prec i).mat.det := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbase : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos h2pi d
  have hsqrt : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr hbase
  have hdenompos : (0 : ℝ) < (k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d) := mul_pos hkR hsqrt
  have hCpos : (0 : ℝ) < ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := inv_pos_of_pos hdenompos
  have htermpos : ∀ i : Fin k,
      0 < Real.sqrt (M.prec i).mat.det *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j)) := by
    intro i
    apply mul_pos
    · exact Real.sqrt_pos.mpr (M.prec i).det_pos
    · exact Real.exp_pos _
  have hsne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hSpos : (0 : ℝ) < ∑ i : Fin k,
      Real.sqrt (M.prec i).mat.det *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j)) :=
    Finset.sum_pos (fun i _ => htermpos i) hsne
  have htermle : ∀ i : Fin k,
      Real.sqrt (M.prec i).mat.det *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j))
        ≤ Real.sqrt (M.prec i).mat.det := by
    intro i
    have hq : 0 ≤ quadForm (M.prec i).mat (fun j => x j - M.mean i j) :=
      quadForm_nonneg (M.prec i) _
    have harg : -(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j) ≤ 0 := by
      nlinarith
    have hexp : Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg
    have hsqrtnonneg : (0 : ℝ) ≤ Real.sqrt (M.prec i).mat.det :=
      (Real.sqrt_pos.mpr (M.prec i).det_pos).le
    simpa using mul_le_mul_of_nonneg_left hexp hsqrtnonneg
  have hSle : (∑ i : Fin k,
      Real.sqrt (M.prec i).mat.det *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j)))
      ≤ ∑ i : Fin k, Real.sqrt (M.prec i).mat.det :=
    Finset.sum_le_sum (fun i _ => htermle i)
  constructor
  · unfold gmmDensity
    exact mul_pos hCpos hSpos
  · unfold gmmDensity
    exact mul_le_mul_of_nonneg_left hSle hCpos.le

end GmmDirectSum
