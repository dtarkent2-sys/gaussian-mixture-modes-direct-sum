module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

noncomputable def dsBilin {d : ℕ} (P : Mat d) (u v : Vec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * P i j * v j

lemma dsBilin_comm {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i) (u v : Vec d) :
    dsBilin P u v = dsBilin P v u := by
  unfold dsBilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

lemma dsQuadForm_add_smul {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i)
    (y v : Vec d) (t : ℝ) :
    quadForm P (fun i => y i + t * v i) =
      quadForm P y + 2 * t * dsBilin P y v + t ^ 2 * quadForm P v := by
  unfold quadForm dsBilin
  have hterm : ∀ i j : Fin d,
      (y i + t * v i) * P i j * (y j + t * v j) =
        y i * P i j * y j + t * (v i * P i j * y j) + t * (y i * P i j * v j)
          + t ^ 2 * (v i * P i j * v j) := by
    intro i j
    ring
  have hL : (∑ i : Fin d, ∑ j : Fin d,
        (y i + t * v i) * P i j * (y j + t * v j)) =
      (∑ i : Fin d, ∑ j : Fin d, y i * P i j * y j)
        + t * (∑ i : Fin d, ∑ j : Fin d, v i * P i j * y j)
        + t * (∑ i : Fin d, ∑ j : Fin d, y i * P i j * v j)
        + t ^ 2 * (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) := by
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hS : (∑ i : Fin d, ∑ j : Fin d, v i * P i j * y j) =
      (∑ i : Fin d, ∑ j : Fin d, y i * P i j * v j) := dsBilin_comm P hs v y
  rw [hL, hS]
  ring

lemma dsHasDerivAt_quad_poly (A B C t : ℝ) :
    HasDerivAt (fun s : ℝ => A + 2 * s * B + s ^ 2 * C) (2 * B + 2 * t * C) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * B) B t := by
    simpa using (hasDerivAt_id t).mul_const B
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * C) (2 * t * C) t := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact hsq.mul_const C
  have hsum : HasDerivAt (fun s : ℝ => (A + 2 * (s * B)) + s ^ 2 * C) (2 * B + 2 * t * C) t :=
    ((h1.const_mul 2).const_add A).add h2
  have hfun : (fun s : ℝ => A + 2 * s * B + s ^ 2 * C)
      = fun s : ℝ => (A + 2 * (s * B)) + s ^ 2 * C := by
    funext s
    ring
  rw [hfun]
  exact hsum

lemma dsHasDerivAt_exp_quadForm_seg {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i)
    (y v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + s * v i)))
      (Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + t * v i)) *
        (-(dsBilin P (fun i => y i + t * v i) v))) t := by
  have hqfun : (fun s : ℝ => quadForm P (fun i => y i + s * v i)) =
      fun s : ℝ => quadForm P y + 2 * s * dsBilin P y v + s ^ 2 * quadForm P v := by
    funext s
    exact dsQuadForm_add_smul P hs y v s
  have hinner : HasDerivAt
      (fun s : ℝ => -(1 / 2 : ℝ) * (quadForm P y + 2 * s * dsBilin P y v + s ^ 2 * quadForm P v))
      (-(dsBilin P y v + t * quadForm P v)) t := by
    have h0 := dsHasDerivAt_quad_poly (quadForm P y) (dsBilin P y v) (quadForm P v) t
    have h1 := h0.const_mul (-(1 / 2 : ℝ))
    convert h1 using 1
    ring
  have hexp := hinner.exp
  have heq : (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + s * v i)))
      = fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (quadForm P y + 2 * s * dsBilin P y v + s ^ 2 * quadForm P v)) := by
    funext s
    rw [congrFun hqfun s]
  have hbil : dsBilin P (fun i => y i + t * v i) v = dsBilin P y v + t * quadForm P v := by
    unfold dsBilin quadForm
    have hterm : ∀ i j : Fin d,
        (y i + t * v i) * P i j * v j =
          y i * P i j * v j + t * (v i * P i j * v j) := by
      intro i j
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hderiv_eq : Real.exp (-(1 / 2 : ℝ) * (quadForm P y + 2 * t * dsBilin P y v + t ^ 2 * quadForm P v)) *
      (-(dsBilin P y v + t * quadForm P v)) =
      Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + t * v i)) *
        (-(dsBilin P (fun i => y i + t * v i) v)) := by
    rw [congrFun hqfun t, hbil]
  rw [heq, ← hderiv_eq]
  exact hexp

lemma gmmDensity_seg_hasDerivAt {d k : ℕ} (M : EqualWeightGMM d k)
    (a v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gmmDensity M (fun j => a j + s * v j))
      (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
        ∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin k,
      Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j)))
      (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hy : (fun s : ℝ => quadForm (M.prec i).mat (fun j => a j + s * v j - M.mean i j))
        = fun s : ℝ => quadForm (M.prec i).mat (fun j => (a j - M.mean i j) + s * v j) := by
      funext s
      congr 1
      funext j
      ring
    have hbase := dsHasDerivAt_exp_quadForm_seg (M.prec i).mat (M.prec i).symm
      (fun j : Fin d => a j - M.mean i j) v t
    have hfun : (fun s : ℝ => Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j)))
        = fun s : ℝ => Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => (a j - M.mean i j) + s * v j)) := by
      funext s
      rw [congrFun hy s]
    rw [hfun]
    exact hbase.const_mul (Real.sqrt ((M.prec i).mat.det))
  have hfun2 : (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) =
      fun s : ℝ => (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
        ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j => a j + s * v j - M.mean i j)) := by
    funext s
    rfl
  rw [hfun2]
  exact hsum.const_mul (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹)

noncomputable def dsVecNorm {d : ℕ} (v : Vec d) : ℝ := Real.sqrt (distSq v 0)

noncomputable def dsMatAbsSum {d : ℕ} (P : Mat d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |P i j|

lemma dsMatAbsSum_nonneg {d : ℕ} (P : Mat d) : 0 ≤ dsMatAbsSum P := by
  unfold dsMatAbsSum
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact abs_nonneg _

lemma dsVecNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ dsVecNorm v := Real.sqrt_nonneg _

lemma dsAbs_coord_le_vecNorm {d : ℕ} (v : Vec d) (i : Fin d) :
    |v i| ≤ dsVecNorm v := by
  unfold dsVecNorm
  have hsq : (|v i|) ^ 2 ≤ distSq v 0 := by
    have hterm : (|v i|) ^ 2 = (v i - 0) ^ 2 := by rw [sq_abs]; simp
    rw [hterm]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j - 0)) (Finset.mem_univ i)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg (v i))] at h

lemma dsVecNorm_le_of_distSq_le_sq {d : ℕ} (v : Vec d) {R : ℝ}
    (hv : distSq v 0 ≤ R ^ 2) (hR : 0 ≤ R) : dsVecNorm v ≤ R := by
  unfold dsVecNorm
  calc Real.sqrt (distSq v 0) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hv
    _ = R := Real.sqrt_sq hR

lemma dsQuadForm_nonneg {d : ℕ} (P : PosDefMat d) (v : Vec d) :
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

lemma dsAbs_coord_sub_le {d : ℕ} (x μ : Vec d) (R : ℝ) (i : Fin d)
    (hx : distSq x 0 ≤ R ^ 2) (hR : 0 ≤ R) :
    |x i - μ i| ≤ R + dsVecNorm μ := by
  have hxi : |x i| ≤ R := (dsAbs_coord_le_vecNorm x i).trans (dsVecNorm_le_of_distSq_le_sq x hx hR)
  have hμi : |μ i| ≤ dsVecNorm μ := dsAbs_coord_le_vecNorm μ i
  calc |x i - μ i| = |x i + (-μ i)| := by ring_nf
    _ ≤ |x i| + |-μ i| := abs_add_le _ _
    _ = |x i| + |μ i| := by rw [abs_neg]
    _ ≤ R + dsVecNorm μ := add_le_add hxi hμi

lemma dsAbs_bilin_le {d : ℕ} (P : Mat d) (x μ v : Vec d) (R : ℝ)
    (hx : distSq x 0 ≤ R ^ 2) (hR : 0 ≤ R) :
    |dsBilin P (fun i => x i - μ i) v| ≤ dsMatAbsSum P * (R + dsVecNorm μ) * dsVecNorm v := by
  unfold dsBilin dsMatAbsSum
  have hw : ∀ i : Fin d, |x i - μ i| ≤ R + dsVecNorm μ :=
    fun i => dsAbs_coord_sub_le x μ R i hx hR
  have hv : ∀ j : Fin d, |v j| ≤ dsVecNorm v := fun j => dsAbs_coord_le_vecNorm v j
  have hstep1 : |∑ i : Fin d, ∑ j : Fin d, (x i - μ i) * P i j * v j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |(x i - μ i) * P i j * v j| :=
    (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin d))).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hstep2 : ∑ i : Fin d, ∑ j : Fin d, |(x i - μ i) * P i j * v j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (R + dsVecNorm μ) * |P i j| * dsVecNorm v := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul]
    have hP : 0 ≤ |P i j| := abs_nonneg _
    have hwpos : 0 ≤ R + dsVecNorm μ := add_nonneg hR (dsVecNorm_nonneg μ)
    have hprod1 : |x i - μ i| * (|P i j| * |v j|) ≤ (R + dsVecNorm μ) * (|P i j| * |v j|) :=
      mul_le_mul_of_nonneg_right (hw i) (mul_nonneg hP (abs_nonneg _))
    have hprod2 : (R + dsVecNorm μ) * (|P i j| * |v j|) ≤ (R + dsVecNorm μ) * (|P i j| * dsVecNorm v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv j) hP) hwpos
    calc |x i - μ i| * |P i j| * |v j|
        = |x i - μ i| * (|P i j| * |v j|) := by ring
      _ ≤ (R + dsVecNorm μ) * (|P i j| * dsVecNorm v) := hprod1.trans hprod2
      _ = (R + dsVecNorm μ) * |P i j| * dsVecNorm v := by ring
  have hsumfactor : (∑ i : Fin d, ∑ j : Fin d, (R + dsVecNorm μ) * |P i j| * dsVecNorm v)
      = (∑ i : Fin d, ∑ j : Fin d, |P i j|) * (R + dsVecNorm μ) * dsVecNorm v := by
    rw [show (∑ i : Fin d, ∑ j : Fin d, |P i j|) * (R + dsVecNorm μ) * dsVecNorm v
        = (∑ i : Fin d, ∑ j : Fin d, |P i j|) * ((R + dsVecNorm μ) * dsVecNorm v) by ring]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hsumfactor]
  exact hstep1.trans hstep2

noncomputable def dsSegDerivBound {d k : ℕ} (M : EqualWeightGMM d k) (R : ℝ) : ℝ :=
  (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
    ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
      (R + dsVecNorm (M.mean i))

lemma dsSegDerivBound_nonneg {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ dsSegDerivBound M R := by
  unfold dsSegDerivBound
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hCpos : (0 : ℝ) < ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := by
    have hsqrt : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) :=
      Real.sqrt_pos.mpr (pow_pos h2pi d)
    exact inv_pos.mpr (mul_pos hkR hsqrt)
  apply mul_nonneg hCpos.le
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · apply mul_nonneg (Real.sqrt_pos.mpr (M.prec i).det_pos).le (dsMatAbsSum_nonneg _)
  · exact add_nonneg hR (dsVecNorm_nonneg _)

lemma gmmDensity_seg_deriv_bound2 {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (a v : Vec d) (R : ℝ) (hR : 0 ≤ R) (t : ℝ)
    (hx : distSq (fun j => a j + t * v j) 0 ≤ R ^ 2) :
    |deriv (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) t| ≤
      dsSegDerivBound M R * dsVecNorm v := by
  have hder := gmmDensity_seg_hasDerivAt M a v t
  rw [hder.deriv]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hCpos : (0 : ℝ) < ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := by
    have hsqrt : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) :=
      Real.sqrt_pos.mpr (pow_pos h2pi d)
    exact inv_pos.mpr (mul_pos hkR hsqrt)
  rw [abs_mul, abs_of_nonneg hCpos.le]
  have hterm : ∀ i : Fin k,
      |Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))| ≤
      Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
        (R + dsVecNorm (M.mean i)) * dsVecNorm v := by
    intro i
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((M.prec i).mat.det) :=
      (Real.sqrt_pos.mpr (M.prec i).det_pos).le
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
        (fun j : Fin d => (a j - M.mean i j) + t * v j)) := Real.exp_pos _
    have hQ : 0 ≤ quadForm (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) :=
      dsQuadForm_nonneg (M.prec i) _
    have hExpLe : Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
        (fun j : Fin d => (a j - M.mean i j) + t * v j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hbil_i : |dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v| ≤
        dsMatAbsSum (M.prec i).mat * (R + dsVecNorm (M.mean i)) * dsVecNorm v := by
      have hfun : (fun j : Fin d => (a j - M.mean i j) + t * v j)
          = (fun j : Fin d => (a j + t * v j) - M.mean i j) := by
        funext j
        ring
      rw [hfun]
      exact dsAbs_bilin_le (M.prec i).mat (fun j => a j + t * v j) (M.mean i) v R hx hR
    calc |Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))|
        = Real.sqrt ((M.prec i).mat.det) *
            (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
              |dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v|) := by
          rw [abs_mul, abs_of_nonneg hsqrt_nonneg, abs_mul, abs_of_pos hexp_pos, abs_neg]
      _ ≤ Real.sqrt ((M.prec i).mat.det) *
            (1 * (dsMatAbsSum (M.prec i).mat * (R + dsVecNorm (M.mean i)) * dsVecNorm v)) := by
          apply mul_le_mul_of_nonneg_left _ hsqrt_nonneg
          apply mul_le_mul hExpLe hbil_i (abs_nonneg _) (by linarith)
      _ = Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
            (R + dsVecNorm (M.mean i)) * dsVecNorm v := by ring
  have hsum_bound : |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
      ≤ ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
        (R + dsVecNorm (M.mean i)) * dsVecNorm v := by
    calc |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
        ≤ ∑ i : Fin k, |Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hfactor : (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
        (R + dsVecNorm (M.mean i)) * dsVecNorm v)
      = (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
          (R + dsVecNorm (M.mean i))) * dsVecNorm v := by
    rw [Finset.sum_mul]
  calc (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
        |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(dsBilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
      ≤ (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
          (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * dsMatAbsSum (M.prec i).mat *
            (R + dsVecNorm (M.mean i)) * dsVecNorm v) :=
        mul_le_mul_of_nonneg_left hsum_bound hCpos.le
    _ = dsSegDerivBound M R * dsVecNorm v := by
        unfold dsSegDerivBound
        rw [hfactor]
        ring

end GmmDirectSum
