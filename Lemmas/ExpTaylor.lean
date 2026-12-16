module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private noncomputable def tay (N : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, y ^ j / ((Nat.factorial j : ℕ) : ℝ)

private lemma tay_succ (N : ℕ) (y : ℝ) :
    tay (N + 1) y = tay N y + y ^ N / ((Nat.factorial N : ℕ) : ℝ) := by
  simp only [tay, Finset.sum_range_succ]

private lemma tay_zero (y : ℝ) : tay 0 y = 0 := by
  simp [tay]

private lemma tay_one (y : ℝ) : tay 1 y = 1 := by
  simp [tay]

private lemma tay_at_zero (N : ℕ) : tay (N + 1) 0 = 1 := by
  induction N with
  | zero => simp [tay]
  | succ N ih =>
      rw [tay_succ, ih]
      simp

private lemma fact_succ_ratio (N : ℕ) (y : ℝ) :
    ((N : ℝ) + 1) * y ^ N / ((Nat.factorial (N + 1) : ℕ) : ℝ)
      = y ^ N / ((Nat.factorial N : ℕ) : ℝ) := by
  have hfac : ((Nat.factorial (N + 1) : ℕ) : ℝ) =
      ((N : ℝ) + 1) * ((Nat.factorial N : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  rw [hfac]
  have h : ((N : ℝ) + 1) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ h

private lemma hasDerivAt_tay (N : ℕ) (y : ℝ) :
    HasDerivAt (fun z => tay (N + 1) z) (tay N y) y := by
  induction N with
  | zero =>
      have hconst : HasDerivAt (fun z : ℝ => tay 1 z) (0 : ℝ) y := by
        have : (fun z : ℝ => tay 1 z) = fun _ => (1 : ℝ) := by
          funext z; simp [tay]
        rw [this]
        simpa using hasDerivAt_const y (1 : ℝ)
      simpa [tay_zero] using hconst
  | succ N ih =>
      have h2 : HasDerivAt (fun z : ℝ => z ^ (N + 1) / ((Nat.factorial (N + 1) : ℕ) : ℝ))
          (((N : ℝ) + 1) * y ^ N / ((Nat.factorial (N + 1) : ℕ) : ℝ)) y := by
        have hp := (hasDerivAt_pow (N + 1) y).div_const (((Nat.factorial (N + 1) : ℕ) : ℝ))
        simpa [Nat.add_sub_cancel] using hp
      have hsum : HasDerivAt
          (fun z : ℝ => tay (N + 1) z + z ^ (N + 1) / ((Nat.factorial (N + 1) : ℕ) : ℝ))
          (tay N y + y ^ N / ((Nat.factorial N : ℕ) : ℝ)) y := by
        have h := ih.add h2
        convert h using 1
        rw [fact_succ_ratio N y]
      have heq : (fun z : ℝ => tay (N + 1 + 1) z) =
          (fun z : ℝ => tay (N + 1) z + z ^ (N + 1) / ((Nat.factorial (N + 1) : ℕ) : ℝ)) := by
        funext z; rw [tay_succ]
      rw [heq, tay_succ N y]
      exact hsum

private noncomputable def rem (N : ℕ) (y : ℝ) : ℝ := Real.exp y - tay N y

private lemma rem_at_zero (N : ℕ) : rem (N + 1) 0 = 0 := by
  simp [rem, Real.exp_zero, tay_at_zero]

private lemma hasDerivAt_rem (N : ℕ) (y : ℝ) :
    HasDerivAt (fun z => rem (N + 1) z) (rem N y) y := by
  have h := (Real.hasDerivAt_exp y).sub (hasDerivAt_tay N y)
  convert h using 1
  · funext z; simp [rem]
  · simp [rem]

private lemma rem_mono_of_nonneg {N : ℕ} (h : ∀ y : ℝ, y ≤ 0 → 0 ≤ rem N y) :
    ∀ y : ℝ, y ≤ 0 → rem (N + 1) y ≤ 0 := by
  intro y hy
  have hdiff : Differentiable ℝ (fun z => rem (N + 1) z) :=
    fun z => (hasDerivAt_rem N z).differentiableAt
  have hcont : ContinuousOn (fun z => rem (N + 1) z) (Set.Iic 0) :=
    hdiff.continuous.continuousOn
  have hdiffOn : DifferentiableOn ℝ (fun z => rem (N + 1) z) (interior (Set.Iic 0)) :=
    hdiff.differentiableOn
  have hderiv_nonneg : ∀ z ∈ interior (Set.Iic 0), 0 ≤ deriv (fun z => rem (N + 1) z) z := by
    intro z hz
    rw [interior_Iic] at hz
    have hdz : deriv (fun z => rem (N + 1) z) z = rem N z := (hasDerivAt_rem N z).deriv
    rw [hdz]
    exact h z (le_of_lt hz)
  have hmono : MonotoneOn (fun z => rem (N + 1) z) (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont hdiffOn hderiv_nonneg
  have hle : rem (N + 1) y ≤ rem (N + 1) 0 := hmono hy (le_refl (0 : ℝ)) hy
  rwa [rem_at_zero N] at hle

private lemma rem_antitone_of_nonpos {N : ℕ} (h : ∀ y : ℝ, y ≤ 0 → rem N y ≤ 0) :
    ∀ y : ℝ, y ≤ 0 → 0 ≤ rem (N + 1) y := by
  intro y hy
  have hdiff : Differentiable ℝ (fun z => rem (N + 1) z) :=
    fun z => (hasDerivAt_rem N z).differentiableAt
  have hcont : ContinuousOn (fun z => rem (N + 1) z) (Set.Iic 0) :=
    hdiff.continuous.continuousOn
  have hdiffOn : DifferentiableOn ℝ (fun z => rem (N + 1) z) (interior (Set.Iic 0)) :=
    hdiff.differentiableOn
  have hderiv_nonpos : ∀ z ∈ interior (Set.Iic 0), deriv (fun z => rem (N + 1) z) z ≤ 0 := by
    intro z hz
    rw [interior_Iic] at hz
    have hdz : deriv (fun z => rem (N + 1) z) z = rem N z := (hasDerivAt_rem N z).deriv
    rw [hdz]
    exact h z (le_of_lt hz)
  have hanti : AntitoneOn (fun z => rem (N + 1) z) (Set.Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont hdiffOn hderiv_nonpos
  have hge : rem (N + 1) 0 ≤ rem (N + 1) y := hanti hy (le_refl (0 : ℝ)) hy
  rwa [rem_at_zero N] at hge

private lemma rem_signs (m : ℕ) :
    (∀ y : ℝ, y ≤ 0 → 0 ≤ rem (2 * m) y) ∧
    (∀ y : ℝ, y ≤ 0 → rem (2 * m + 1) y ≤ 0) := by
  induction m with
  | zero =>
      have hE0 : ∀ y : ℝ, y ≤ 0 → 0 ≤ rem (2 * 0) y := by
        intro y hy
        simp [rem, tay]
        exact (Real.exp_pos y).le
      constructor
      · exact hE0
      · intro y hy
        simpa using rem_mono_of_nonneg (N := 0) hE0 y hy
  | succ m ih =>
      have hEnew : ∀ y : ℝ, y ≤ 0 → 0 ≤ rem (2 * (m + 1)) y := by
        intro y hy
        have h := rem_antitone_of_nonpos (N := 2 * m + 1) ih.2 y hy
        have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rwa [hidx] at h
      constructor
      · exact hEnew
      · intro y hy
        have h := rem_mono_of_nonneg (N := 2 * (m + 1)) hEnew y hy
        simpa using h

theorem exp_taylor_bounds (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 2), (-x) ^ j / ((Nat.factorial j : ℕ) : ℝ)) ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ ∑ j ∈ Finset.range (2 * m + 1), (-x) ^ j / ((Nat.factorial j : ℕ) : ℝ) := by
  have hy : (-x : ℝ) ≤ 0 := by linarith
  have hE := (rem_signs (m + 1)).1 (-x) hy
  have hO := (rem_signs m).2 (-x) hy
  constructor
  · have hE' : tay (2 * m + 2) (-x) ≤ Real.exp (-x) := by
      have hE2 : 0 ≤ Real.exp (-x) - tay (2 * m + 2) (-x) := by
        simpa [rem, show 2 * (m + 1) = 2 * m + 2 by omega] using hE
      linarith
    simpa [tay] using hE'
  · have hO' : Real.exp (-x) ≤ tay (2 * m + 1) (-x) := by
      have hO2 : Real.exp (-x) - tay (2 * m + 1) (-x) ≤ 0 := by
        simpa [rem] using hO
      linarith
    simpa [tay] using hO'

end GmmDirectSum
