module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux7
public import Lemmas.DirectSumAux8

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsGaussVec_mul_deriv2_le {d : ℕ} (ε : ℝ) (hε : 0 < ε) (y v : Vec d) (t : ℝ)
    (u : ℝ → ℝ) (hC2u : ContDiff ℝ 2 u) (R M0 c L Du : ℝ)
    (hR : 0 ≤ R) (hM0 : 0 ≤ M0) (hc : 0 < c) (hL : 0 ≤ L) (hDu : 0 ≤ Du)
    (hball : distSq (fun i : Fin d => y i + t * v i) 0 ≤ R ^ 2)
    (hεR : ε * R ^ 2 ≤ 1 / 2)
    (hu0 : 0 ≤ u t) (huM : u t ≤ M0)
    (hu'' : deriv (deriv u) t ≤ -c * Du)
    (hu' : |deriv u t| ≤ L * Real.sqrt Du) :
    deriv (deriv (fun s : ℝ =>
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0) * u s)) t ≤
      -(3 / 4) * c * Du + (ε * R * L) * (Du + distSq v 0) +
        (ε ^ 2 * R ^ 2 * M0) * distSq v 0 := by
  let z : Vec d := fun i : Fin d => y i + t * v i
  let Dg : ℝ := distSq v 0
  let Et : ℝ := Real.exp (-(ε / 2) * distSq z 0)
  let dotv : ℝ := dsDot z v
  have hDg : 0 ≤ Dg := distSq_nonneg v 0
  have hz : distSq z 0 ≤ R ^ 2 := hball
  have hEtpos : 0 < Et := Real.exp_pos _
  have hEtle : Et ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnonneg : 0 ≤ (ε / 2) * distSq z 0 := mul_nonneg (by positivity) (distSq_nonneg z 0)
    linarith
  have hEtge : (3 / 4 : ℝ) ≤ Et := by
    have h1 : (ε / 2) * distSq z 0 ≤ (ε / 2) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have h2 : (ε / 2) * R ^ 2 = (ε * R ^ 2) / 2 := by ring
    have h3 : (ε / 2) * distSq z 0 ≤ 1 / 4 := by nlinarith [h1, h2, hεR]
    have harg : -(ε / 2) * distSq z 0 ≥ -(1 / 4 : ℝ) := by linarith
    have hexp1 : Real.exp (-(1 / 4 : ℝ)) ≤ Et := Real.exp_le_exp.mpr harg
    have hexp2 : (-(1 / 4 : ℝ) + 1) ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
    linarith
  have hdot_sq : dotv ^ 2 ≤ R ^ 2 * Dg := by
    have h1 := dsDot_sq_le z v
    have h2 : distSq z 0 * distSq v 0 ≤ R ^ 2 * Dg := by
      dsimp only [Dg]
      exact mul_le_mul_of_nonneg_right hz (distSq_nonneg v 0)
    exact le_trans h1 h2
  have hsqrtDg : 0 ≤ Real.sqrt Dg := Real.sqrt_nonneg Dg
  have hsqrtDu : 0 ≤ Real.sqrt Du := Real.sqrt_nonneg Du
  have hdot_abs : |dotv| ≤ R * Real.sqrt Dg := by
    have h1 := dsAbs_dot_le_vecNorm z v
    have hzN : dsVecNorm z ≤ R := dsVecNorm_le_of_distSq_le_sq z hz hR
    have hvN : dsVecNorm v = Real.sqrt Dg := rfl
    calc |dotv| ≤ dsVecNorm z * dsVecNorm v := h1
      _ ≤ R * Real.sqrt Dg := by
        rw [hvN]
        exact mul_le_mul_of_nonneg_right hzN hsqrtDg
  have hterm1 : (ε * (ε * dotv ^ 2 - Dg) * Et) * u t ≤
      (ε ^ 2 * R ^ 2 * M0) * Dg := by
    have hfac_le : ε * (ε * dotv ^ 2 - Dg) * Et ≤ ε ^ 2 * R ^ 2 * Dg := by
      have hA : ε * (ε * dotv ^ 2 - Dg) ≤ ε ^ 2 * R ^ 2 * Dg := by
        have hstep2 : ε * (ε * dotv ^ 2 - Dg) = ε ^ 2 * dotv ^ 2 - ε * Dg := by ring
        have hstep3 : ε ^ 2 * dotv ^ 2 ≤ ε ^ 2 * (R ^ 2 * Dg) :=
          mul_le_mul_of_nonneg_left hdot_sq (sq_nonneg ε)
        rw [hstep2]
        nlinarith [hstep3, mul_nonneg hε.le hDg]
      have hBnonneg' : 0 ≤ ε ^ 2 * R ^ 2 * Dg := by positivity
      calc ε * (ε * dotv ^ 2 - Dg) * Et ≤ (ε ^ 2 * R ^ 2 * Dg) * Et :=
            mul_le_mul_of_nonneg_right hA hEtpos.le
        _ ≤ (ε ^ 2 * R ^ 2 * Dg) * 1 := mul_le_mul_of_nonneg_left hEtle hBnonneg'
        _ = ε ^ 2 * R ^ 2 * Dg := by ring
    have hB2 : 0 ≤ ε ^ 2 * R ^ 2 * Dg := by positivity
    calc (ε * (ε * dotv ^ 2 - Dg) * Et) * u t
        ≤ (ε ^ 2 * R ^ 2 * Dg) * u t := mul_le_mul_of_nonneg_right hfac_le hu0
      _ ≤ (ε ^ 2 * R ^ 2 * Dg) * M0 := mul_le_mul_of_nonneg_left huM hB2
      _ = (ε ^ 2 * R ^ 2 * M0) * Dg := by ring
  have hterm2 : 2 * (-(ε * dotv) * Et) * deriv u t ≤
      (ε * R * L) * (Du + Dg) := by
    have hA_abs : |-(ε * dotv) * Et| ≤ ε * R * Real.sqrt Dg := by
      rw [abs_mul, abs_neg]
      have h1 : |ε * dotv| ≤ ε * (R * Real.sqrt Dg) := by
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left hdot_abs hε.le
      have h2 : |Et| = Et := abs_of_pos hEtpos
      calc |ε * dotv| * |Et| ≤ (ε * (R * Real.sqrt Dg)) * Et :=
            mul_le_mul h1 (le_of_eq h2) (abs_nonneg Et) (by positivity)
        _ ≤ (ε * (R * Real.sqrt Dg)) * 1 :=
            mul_le_mul_of_nonneg_left hEtle (by positivity)
        _ = ε * R * Real.sqrt Dg := by ring
    have htri : 2 * (-(ε * dotv) * Et) * deriv u t ≤
        2 * |-(ε * dotv) * Et| * |deriv u t| := by
      have hle := le_abs_self (2 * (-(ε * dotv) * Et) * deriv u t)
      calc 2 * (-(ε * dotv) * Et) * deriv u t
          ≤ |2 * (-(ε * dotv) * Et) * deriv u t| := hle
        _ = 2 * |-(ε * dotv) * Et| * |deriv u t| := by
            rw [abs_mul, abs_mul]
            norm_num
    have hmul : |-(ε * dotv) * Et| * |deriv u t| ≤
        (ε * R * Real.sqrt Dg) * (L * Real.sqrt Du) :=
      mul_le_mul hA_abs hu' (abs_nonneg _) (by positivity)
    have hsq : 2 * (Real.sqrt Dg * Real.sqrt Du) ≤ Dg + Du := by
      have hDg2 : (Real.sqrt Dg) ^ 2 = Dg := Real.sq_sqrt hDg
      have hDu2 : (Real.sqrt Du) ^ 2 = Du := Real.sq_sqrt hDu
      nlinarith [sq_nonneg (Real.sqrt Dg - Real.sqrt Du)]
    have hfac_nonneg : 0 ≤ ε * R * L := by positivity
    have hstep1 : 2 * |-(ε * dotv) * Et| * |deriv u t| ≤
        2 * ((ε * R * Real.sqrt Dg) * (L * Real.sqrt Du)) := by
      nlinarith [hmul]
    have hstep2 : 2 * ((ε * R * Real.sqrt Dg) * (L * Real.sqrt Du)) =
        (ε * R * L) * (2 * (Real.sqrt Dg * Real.sqrt Du)) := by ring
    have hstep3 : (ε * R * L) * (2 * (Real.sqrt Dg * Real.sqrt Du)) ≤
        (ε * R * L) * (Dg + Du) := mul_le_mul_of_nonneg_left hsq hfac_nonneg
    calc 2 * (-(ε * dotv) * Et) * deriv u t
        ≤ 2 * |-(ε * dotv) * Et| * |deriv u t| := htri
      _ ≤ 2 * ((ε * R * Real.sqrt Dg) * (L * Real.sqrt Du)) := hstep1
      _ = (ε * R * L) * (2 * (Real.sqrt Dg * Real.sqrt Du)) := hstep2
      _ ≤ (ε * R * L) * (Dg + Du) := hstep3
      _ = (ε * R * L) * (Du + Dg) := by ring
  have hterm3 : Et * deriv (deriv u) t ≤ -(3 / 4) * c * Du := by
    have hnonpos : deriv (deriv u) t ≤ 0 := by nlinarith [hu'', mul_nonneg hc.le hDu]
    have hdiff : Et * deriv (deriv u) t - (3 / 4) * deriv (deriv u) t =
        (Et - 3 / 4) * deriv (deriv u) t := by ring
    have hprod : (Et - 3 / 4) * deriv (deriv u) t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hnonpos
    have h1 : Et * deriv (deriv u) t ≤ (3 / 4) * deriv (deriv u) t := by nlinarith
    have hcDu : (3 / 4) * deriv (deriv u) t ≤ -(3 / 4) * c * Du := by
      have h := mul_le_mul_of_nonneg_left hu'' (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have heq : (3 / 4 : ℝ) * (-c * Du) = -(3 / 4) * c * Du := by ring
      rwa [heq] at h
    linarith
  have hform := dsDeriv2_gaussVec_mul ε y v u t hC2u
  rw [hform]
  dsimp only [dotv, Dg, Et, z] at hterm1 hterm2 hterm3 ⊢
  linarith [hterm1, hterm2, hterm3]

end GmmDirectSum
