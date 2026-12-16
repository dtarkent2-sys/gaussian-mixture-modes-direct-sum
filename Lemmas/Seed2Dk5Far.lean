module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Seed2Dk5

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GmmDirectSum

/-! ## Exponential helpers -/

lemma k5f_exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg]
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have h1 := Real.add_one_le_exp 1
    linarith
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
  simpa [one_div] using hinv

lemma k5f_exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h1]
  exact pow_le_pow_left₀ (Real.exp_pos _).le k5f_exp_neg_one_le n

lemma k5f_exp_le_half_pow_of {q : ℝ} {n : ℕ} (hq : (n : ℝ) ≤ q) :
    Real.exp (-q) ≤ (1 / 2 : ℝ) ^ n := by
  calc Real.exp (-q) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1 / 2 : ℝ) ^ n := k5f_exp_neg_nat_le n

lemma k5f_exp_le_half_pow_neg {q : ℝ} {n : ℕ} (hq : (n : ℝ) ≤ -q) :
    Real.exp q ≤ (1 / 2 : ℝ) ^ n := by
  have h := k5f_exp_le_half_pow_of (q := -q) (n := n) (by linarith)
  simpa using h

lemma k5f_exp_neg_ge_one_sub (t : ℝ) : 1 - t ≤ Real.exp (-t) := by
  have h := Real.add_one_le_exp (-t)
  linarith

lemma k5f_exp_neg_le_one {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith

/-! ## Coordinate evaluations -/

lemma k5f_mean5_zero_0 : mean5 (0 : Fin 5) 0 = 313 / 200 := by
  unfold mean5
  rw [n5_0, t5_0, cos_ang5_0, sin_ang5_0]
  unfold r5 s5
  norm_num

lemma k5f_mean5_zero_1 : mean5 (0 : Fin 5) 1 = 30 := by
  unfold mean5
  rw [n5_1, t5_1, sin_ang5_0, cos_ang5_0]
  unfold r5 s5
  norm_num

lemma k5f_dot2_n5_zero (x : Vec 2) : dot2 (n5 0) x = x 0 := by
  unfold dot2
  rw [n5_0, n5_1, cos_ang5_0, sin_ang5_0]
  norm_num

lemma k5f_dot2_t5_zero (x : Vec 2) : dot2 (t5 0) x = x 1 := by
  unfold dot2
  rw [t5_0, t5_1, sin_ang5_0, cos_ang5_0]
  norm_num

lemma k5f_dot2_n5_eq (j : Fin 5) (x : Vec 2) :
    dot2 (n5 j) x = Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1 := by
  unfold dot2
  rw [n5_0, n5_1]

lemma k5f_dot2_t5_eq (j : Fin 5) (x : Vec 2) :
    dot2 (t5 j) x = -Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1 := by
  unfold dot2
  rw [t5_0, t5_1]

lemma k5f_distSq_zero2 (w : Vec 2) : distSq w (0 : Vec 2) = (w 0) ^ 2 + (w 1) ^ 2 := by
  unfold distSq
  rw [Fin.sum_univ_two]
  simp

lemma k5f_distSq_mean0 (x : Vec 2) :
    distSq x (mean5 (0 : Fin 5)) = (x 0 - 313 / 200) ^ 2 + (x 1 - 30) ^ 2 := by
  unfold distSq
  rw [Fin.sum_univ_two, k5f_mean5_zero_0, k5f_mean5_zero_1]

lemma k5f_abs_sub_of_distSq {x : Vec 2}
    (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    |x 0 - 313 / 200| ≤ 1 / 2 ∧ |x 1 - 30| ≤ 1 / 2 := by
  rw [k5f_distSq_mean0] at hx
  constructor
  · have h1 : (x 0 - 313 / 200) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 1 - 30)]
    simpa using (sq_le_sq.mp h1)
  · have h1 : (x 1 - 30) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - 313 / 200)]
    simpa using (sq_le_sq.mp h1)

lemma k5f_c1v_bounds : (-0.81 : ℝ) ≤ c1v ∧ c1v ≤ 0.31 := by
  obtain ⟨hlo, hhi⟩ := sqrt5_bounds
  unfold c1v
  constructor <;> nlinarith

lemma k5f_c2v_bounds : (-0.81 : ℝ) ≤ c2v ∧ c2v ≤ 0.31 := by
  obtain ⟨hlo, hhi⟩ := sqrt5_bounds
  unfold c2v
  constructor <;> nlinarith

lemma k5f_cos_bounds (j : Fin 5) (hj : j ≠ 0) :
    (-0.81 : ℝ) ≤ Real.cos (ang5 j) ∧ Real.cos (ang5 j) ≤ 0.31 := by
  fin_cases j
  · exact absurd rfl hj
  · simpa [cos_ang5_1] using k5f_c1v_bounds
  · simpa [cos_ang5_2] using k5f_c2v_bounds
  · simpa [cos_ang5_3] using k5f_c2v_bounds
  · simpa [cos_ang5_4] using k5f_c1v_bounds

lemma k5f_cos_sq_le (j : Fin 5) (hj : j ≠ 0) :
    (Real.cos (ang5 j)) ^ 2 ≤ 0.81 ^ 2 := by
  have hc := k5f_cos_bounds j hj
  have h := mul_nonneg (by linarith [hc.2] : (0 : ℝ) ≤ 0.81 - Real.cos (ang5 j))
    (by linarith [hc.1] : (0 : ℝ) ≤ 0.81 + Real.cos (ang5 j))
  nlinarith

lemma k5f_sin_sq_ge (j : Fin 5) (hj : j ≠ 0) :
    (0.58 : ℝ) ^ 2 ≤ (Real.sin (ang5 j)) ^ 2 := by
  have hc2 := k5f_cos_sq_le j hj
  have hs := sin_ang5_sq j
  nlinarith

lemma k5f_abs_sin_ge (j : Fin 5) (hj : j ≠ 0) :
    (0.58 : ℝ) ≤ |Real.sin (ang5 j)| := by
  have hsq := k5f_sin_sq_ge j hj
  have h := (sq_le_sq (a := (0.58 : ℝ)) (b := Real.sin (ang5 j))).mp hsq
  simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.58)] using h

/-! ## Absolute-value and dot-product bounds -/

lemma k5f_dot_n_abs_le (j : Fin 5) (v : Vec 2) :
    |dot2 (n5 j) v| ≤ |v 0| + |v 1| := by
  rw [k5f_dot2_n5_eq]
  calc |Real.cos (ang5 j) * v 0 + Real.sin (ang5 j) * v 1|
      ≤ |Real.cos (ang5 j) * v 0| + |Real.sin (ang5 j) * v 1| := abs_add_le _ _
    _ = |Real.cos (ang5 j)| * |v 0| + |Real.sin (ang5 j)| * |v 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |v 0| + 1 * |v 1| := by
        have h1 : |Real.cos (ang5 j)| * |v 0| ≤ 1 * |v 0| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        have h2 : |Real.sin (ang5 j)| * |v 1| ≤ 1 * |v 1| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        linarith
    _ = |v 0| + |v 1| := by ring

lemma k5f_dot_t_abs_le (j : Fin 5) (v : Vec 2) :
    |dot2 (t5 j) v| ≤ |v 0| + |v 1| := by
  rw [k5f_dot2_t5_eq]
  calc |-Real.sin (ang5 j) * v 0 + Real.cos (ang5 j) * v 1|
      ≤ |-Real.sin (ang5 j) * v 0| + |Real.cos (ang5 j) * v 1| := abs_add_le _ _
    _ = |Real.sin (ang5 j)| * |v 0| + |Real.cos (ang5 j)| * |v 1| := by
        rw [abs_mul, abs_mul, abs_neg]
    _ ≤ 1 * |v 0| + 1 * |v 1| := by
        have h1 : |Real.sin (ang5 j)| * |v 0| ≤ 1 * |v 0| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        have h2 : |Real.cos (ang5 j)| * |v 1| ≤ 1 * |v 1| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        linarith
    _ = |v 0| + |v 1| := by ring

lemma k5f_dot_n_sq_le (j : Fin 5) (w : Vec 2) :
    (dot2 (n5 j) w) ^ 2 ≤ distSq w (0 : Vec 2) := by
  rw [k5f_distSq_zero2, k5f_dot2_n5_eq]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  nlinarith [sq_nonneg (Real.cos (ang5 j) * w 1 - Real.sin (ang5 j) * w 0)]

lemma k5f_dot_t_sq_le (j : Fin 5) (w : Vec 2) :
    (dot2 (t5 j) w) ^ 2 ≤ distSq w (0 : Vec 2) := by
  rw [k5f_distSq_zero2, k5f_dot2_t5_eq]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  nlinarith [sq_nonneg (Real.cos (ang5 j) * w 0 + Real.sin (ang5 j) * w 1)]

lemma k5f_x_abs_bounds {x : Vec 2} (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    |x 0| ≤ 2.1 ∧ |x 1| ≤ 30.5 := by
  obtain ⟨h0, h1⟩ := k5f_abs_sub_of_distSq hx
  constructor
  · have heq : |x 0| = |(x 0 - 313 / 200) + 313 / 200| := by
      congr 1
      ring
    rw [heq]
    have h313 : |(313 / 200 : ℝ)| = 313 / 200 := abs_of_nonneg (by norm_num)
    calc |(x 0 - 313 / 200) + 313 / 200| ≤ |x 0 - 313 / 200| + |313 / 200| := abs_add_le _ _
      _ ≤ 1 / 2 + 313 / 200 := by linarith [h0, h313]
      _ ≤ 2.1 := by norm_num
  · have heq : |x 1| = |(x 1 - 30) + 30| := by
      congr 1
      ring
    rw [heq]
    have h30 : |(30 : ℝ)| = 30 := abs_of_nonneg (by norm_num)
    calc |(x 1 - 30) + 30| ≤ |x 1 - 30| + |30| := abs_add_le _ _
      _ ≤ 1 / 2 + 30 := by linarith [h1, h30]
      _ ≤ 30.5 := by norm_num

lemma k5f_u_abs_le (j : Fin 5) (x : Vec 2)
    (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    |dot2 (n5 j) x - r5| ≤ 64 := by
  obtain ⟨hx0, hx1⟩ := k5f_x_abs_bounds hx
  have hdot := k5f_dot_n_abs_le j x
  have hr : |r5| = 313 / 200 := by
    unfold r5
    exact abs_of_nonneg (by norm_num)
  have h1 : |dot2 (n5 j) x - r5| ≤ |dot2 (n5 j) x| + |r5| := by
    have := abs_add_le (dot2 (n5 j) x) (-r5)
    simpa [sub_eq_add_neg] using this
  rw [hr] at h1
  have hdot2 : |dot2 (n5 j) x| ≤ 2.1 + 30.5 := by linarith
  linarith

lemma k5f_z_abs_le (j : Fin 5) (x : Vec 2)
    (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    |dot2 (t5 j) x - s5| ≤ 64 := by
  obtain ⟨hx0, hx1⟩ := k5f_x_abs_bounds hx
  have hdot := k5f_dot_t_abs_le j x
  have hs : |s5| = 30 := by
    unfold s5
    exact abs_of_nonneg (by norm_num)
  have h1 : |dot2 (t5 j) x - s5| ≤ |dot2 (t5 j) x| + |s5| := by
    have := abs_add_le (dot2 (t5 j) x) (-s5)
    simpa [sub_eq_add_neg] using this
  rw [hs] at h1
  have hdot2 : |dot2 (t5 j) x| ≤ 2.1 + 30.5 := by linarith
  linarith

lemma k5f_abs_le_half_of_sq_le {u : ℝ} (h : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2) : |u| ≤ 1 / 2 := by
  have h1 := sq_le_sq.mp h
  simpa using h1

lemma k5f_abs_mul_le (a b : ℝ) : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  have h1 : |a| ^ 2 = a ^ 2 := sq_abs a
  have h2 : |b| ^ 2 = b ^ 2 := sq_abs b
  nlinarith [sq_nonneg (|a| - |b|)]

lemma k5f_abs_sum_sq_le (w : Vec 2) :
    (|w 0| + |w 1|) ^ 2 ≤ 2 * distSq w (0 : Vec 2) := by
  rw [k5f_distSq_zero2]
  have h1 : |w 0| ^ 2 = (w 0) ^ 2 := sq_abs (w 0)
  have h2 : |w 1| ^ 2 = (w 1) ^ 2 := sq_abs (w 1)
  nlinarith [sq_nonneg (|w 0| - |w 1|)]

/-! ## The far orbit: j ≠ 0 terms are tiny -/

lemma k5f_u_abs_ge (j : Fin 5) (hj : j ≠ 0) (x : Vec 2)
    (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    (13 : ℝ) ≤ |dot2 (n5 j) x - r5| := by
  have hc := k5f_cos_bounds j hj
  have hδ := k5f_abs_sub_of_distSq hx
  have hcabs : |Real.cos (ang5 j)| ≤ 0.81 := abs_le.mpr ⟨hc.1, by linarith [hc.2]⟩
  have hδ0 : |x 0 - 313 / 200| ≤ 1 / 2 := hδ.1
  have hδ1 : |x 1 - 30| ≤ 1 / 2 := hδ.2
  have hP : |Real.cos (ang5 j) * (x 0 - 313 / 200) + Real.sin (ang5 j) * (x 1 - 30)| ≤ 0.905 := by
    calc |Real.cos (ang5 j) * (x 0 - 313 / 200) + Real.sin (ang5 j) * (x 1 - 30)|
        ≤ |Real.cos (ang5 j) * (x 0 - 313 / 200)| + |Real.sin (ang5 j) * (x 1 - 30)| := abs_add_le _ _
      _ = |Real.cos (ang5 j)| * |x 0 - 313 / 200| + |Real.sin (ang5 j)| * |x 1 - 30| := by
            rw [abs_mul, abs_mul]
      _ ≤ 0.81 * (1 / 2) + 1 * (1 / 2) := by
            have h1 : |Real.cos (ang5 j)| * |x 0 - 313 / 200| ≤ 0.81 * (1 / 2) :=
              mul_le_mul hcabs hδ0 (abs_nonneg _) (by norm_num)
            have h2 : |Real.sin (ang5 j)| * |x 1 - 30| ≤ 1 * (1 / 2) :=
              mul_le_mul (Real.abs_sin_le_one _) hδ1 (abs_nonneg _) (by norm_num)
            linarith
      _ = 0.905 := by norm_num
  have hPlo : -(0.905 : ℝ) ≤ Real.cos (ang5 j) * (x 0 - 313 / 200) + Real.sin (ang5 j) * (x 1 - 30) :=
    (abs_le.mp hP).1
  have hPhi : Real.cos (ang5 j) * (x 0 - 313 / 200) + Real.sin (ang5 j) * (x 1 - 30) ≤ 0.905 :=
    (abs_le.mp hP).2
  have hu_eq : dot2 (n5 j) x - r5 =
      (Real.cos (ang5 j) * (x 0 - 313 / 200) + Real.sin (ang5 j) * (x 1 - 30))
        + (r5 * Real.cos (ang5 j) + s5 * Real.sin (ang5 j) - r5) := by
    rw [k5f_dot2_n5_eq]
    unfold r5 s5
    ring
  have hsge := k5f_abs_sin_ge j hj
  rcases le_total 0 (Real.sin (ang5 j)) with hpos | hneg
  · have hs : (0.58 : ℝ) ≤ Real.sin (ang5 j) := by
      rw [abs_of_nonneg hpos] at hsge
      exact hsge
    have hM : (14.5 : ℝ) ≤ r5 * Real.cos (ang5 j) + s5 * Real.sin (ang5 j) - r5 := by
      unfold r5 s5
      nlinarith [hc.1, hs]
    have hu : (13 : ℝ) ≤ dot2 (n5 j) x - r5 := by linarith [hu_eq, hM, hPlo]
    rw [abs_of_nonneg (by linarith)]
    exact hu
  · have hs : Real.sin (ang5 j) ≤ -0.58 := by
      rw [abs_of_nonpos hneg] at hsge
      linarith
    have hM : r5 * Real.cos (ang5 j) + s5 * Real.sin (ang5 j) - r5 ≤ -18 := by
      unfold r5 s5
      nlinarith [hc.2, hs]
    have hu : dot2 (n5 j) x - r5 ≤ -13 := by linarith [hu_eq, hM, hPhi]
    rw [abs_of_nonpos (by linarith)]
    linarith

lemma k5f_lineA_le (j : Fin 5) (w : Vec 2) :
    lineA j eps5 w ≤ 2 * distSq w (0 : Vec 2) := by
  unfold lineA
  have h1 := k5f_dot_n_sq_le j w
  have h2 := k5f_dot_t_sq_le j w
  have he : eps5 ≤ 1 := by norm_num [eps5]
  have he0 : 0 ≤ eps5 := eps5_pos.le
  have h3 : eps5 * (dot2 (t5 j) w) ^ 2 ≤ (dot2 (t5 j) w) ^ 2 := by
    have := mul_le_mul_of_nonneg_right he (sq_nonneg (dot2 (t5 j) w))
    simpa using this
  linarith

lemma k5f_lineB_abs_le_aux (j : Fin 5) (x w : Vec 2)
    (hu : |dot2 (n5 j) x - r5| ≤ 64) (hz : |dot2 (t5 j) x - s5| ≤ 64) :
    |lineB j eps5 x w| ≤ 128 * (|w 0| + |w 1|) := by
  unfold lineB
  have hA := k5f_dot_n_abs_le j w
  have hT := k5f_dot_t_abs_le j w
  have he1 : eps5 ≤ 1 := by norm_num [eps5]
  have he0 : 0 ≤ eps5 := eps5_pos.le
  have hterm1 : |(dot2 (n5 j) x - r5) * (dot2 (n5 j) w)| ≤ 64 * (|w 0| + |w 1|) := by
    rw [abs_mul]
    exact mul_le_mul hu hA (abs_nonneg _) (by norm_num)
  have hterm2 : |eps5 * (dot2 (t5 j) x - s5) * (dot2 (t5 j) w)| ≤ 64 * (|w 0| + |w 1|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg he0]
    have hz64 : eps5 * |dot2 (t5 j) x - s5| ≤ 64 := by
      have h := mul_le_mul_of_nonneg_left hz he0
      have h2 : eps5 * 64 ≤ 64 := by nlinarith [he1, he0]
      linarith
    exact mul_le_mul hz64 hT (abs_nonneg _) (by norm_num)
  calc |(dot2 (n5 j) x - r5) * (dot2 (n5 j) w) + eps5 * (dot2 (t5 j) x - s5) * (dot2 (t5 j) w)|
      ≤ |(dot2 (n5 j) x - r5) * (dot2 (n5 j) w)| + |eps5 * (dot2 (t5 j) x - s5) * (dot2 (t5 j) w)| := abs_add_le _ _
    _ ≤ 64 * (|w 0| + |w 1|) + 64 * (|w 0| + |w 1|) := by linarith
    _ = 128 * (|w 0| + |w 1|) := by ring

lemma k5f_lineB_sq_le_aux (j : Fin 5) (x w : Vec 2)
    (hu : |dot2 (n5 j) x - r5| ≤ 64) (hz : |dot2 (t5 j) x - s5| ≤ 64) :
    (lineB j eps5 x w) ^ 2 ≤ 32768 * distSq w (0 : Vec 2) := by
  have hB := k5f_lineB_abs_le_aux j x w hu hz
  have hS : 0 ≤ |w 0| + |w 1| := by positivity
  have hsq : (lineB j eps5 x w) ^ 2 ≤ (128 * (|w 0| + |w 1|)) ^ 2 := by
    have h1 : |lineB j eps5 x w| ≤ |128 * (|w 0| + |w 1|)| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 128 * (|w 0| + |w 1|))]
      exact hB
    exact sq_le_sq.mpr h1
  have h2 : (128 * (|w 0| + |w 1|)) ^ 2 ≤ 32768 * distSq w (0 : Vec 2) := by
    have h := k5f_abs_sum_sq_le w
    nlinarith
  linarith

lemma k5f_small_term_le (j : Fin 5) (hj : j ≠ 0) (x w : Vec 2)
    (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) * ((lineB j eps5 x w) ^ 2 - lineA j eps5 w)
      ≤ 32768 * (1 / 2 : ℝ) ^ 84 * distSq w (0 : Vec 2) := by
  have hu := k5f_u_abs_ge j hj x hx
  have huc := k5f_u_abs_le j x hx
  have hzc := k5f_z_abs_le j x hx
  have hu2 : (169 : ℝ) ≤ (dot2 (n5 j) x - r5) ^ 2 := by
    have h1 : (13 : ℝ) ^ 2 ≤ |dot2 (n5 j) x - r5| ^ 2 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) hu 2
    rw [sq_abs] at h1
    norm_num at h1
    exact h1
  have hCge : (169 : ℝ) ≤ lineC j eps5 x := by
    unfold lineC
    have he0 : 0 ≤ eps5 := eps5_pos.le
    have hterm : 0 ≤ eps5 * (dot2 (t5 j) x - s5) ^ 2 := mul_nonneg he0 (sq_nonneg _)
    linarith
  have hE : Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) ≤ (1 / 2 : ℝ) ^ 84 := by
    apply k5f_exp_le_half_pow_neg (q := -(1 / 2 : ℝ) * lineC j eps5 x) (n := 84)
    linarith
  have hEpos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) := (Real.exp_pos _).le
  have hBsq := k5f_lineB_sq_le_aux j x w huc hzc
  have hA0 : 0 ≤ lineA j eps5 w := by
    unfold lineA
    have he0 : 0 ≤ eps5 := eps5_pos.le
    have ht : 0 ≤ eps5 * (dot2 (t5 j) w) ^ 2 := mul_nonneg he0 (sq_nonneg _)
    nlinarith [sq_nonneg (dot2 (n5 j) w)]
  have hD0 : 0 ≤ distSq w (0 : Vec 2) := distSq_nonneg w 0
  have hdiff : (lineB j eps5 x w) ^ 2 - lineA j eps5 w ≤ 32768 * distSq w (0 : Vec 2) := by
    linarith
  have step1 : Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) * ((lineB j eps5 x w) ^ 2 - lineA j eps5 w)
      ≤ Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) * (32768 * distSq w (0 : Vec 2)) :=
    mul_le_mul_of_nonneg_left hdiff hEpos
  have step2 : Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) * (32768 * distSq w (0 : Vec 2))
      ≤ (1 / 2 : ℝ) ^ 84 * (32768 * distSq w (0 : Vec 2)) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  have step3 : (1 / 2 : ℝ) ^ 84 * (32768 * distSq w (0 : Vec 2))
      = 32768 * (1 / 2 : ℝ) ^ 84 * distSq w (0 : Vec 2) := by ring
  linarith

lemma k5f_term0_le (x w : Vec 2) (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    Real.exp (-(1 / 2 : ℝ) * lineC 0 eps5 x) * ((lineB 0 eps5 x w) ^ 2 - lineA 0 eps5 w)
      ≤ -(9 / 16 : ℝ) * (w 0) ^ 2 + (eps5 / 4) * ((w 0) ^ 2 + (w 1) ^ 2)
        + (3 / 4 : ℝ) * (eps5 ^ 2 / 4 - eps5) * (w 1) ^ 2 := by
  have hx0 : |x 0 - 313 / 200| ≤ 1 / 2 := (k5f_abs_sub_of_distSq hx).1
  have hx1 : |x 1 - 30| ≤ 1 / 2 := (k5f_abs_sub_of_distSq hx).2
  have hdist : (x 0 - 313 / 200) ^ 2 + (x 1 - 30) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← k5f_distSq_mean0]
    exact hx
  have hu2 : (x 0 - 313 / 200) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hdist, sq_nonneg (x 1 - 30)]
  have hz2 : (x 1 - 30) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hdist, sq_nonneg (x 0 - 313 / 200)]
  have hC0 : lineC 0 eps5 x = (x 0 - 313 / 200) ^ 2 + eps5 * (x 1 - 30) ^ 2 := by
    unfold lineC r5 s5
    rw [k5f_dot2_n5_zero, k5f_dot2_t5_zero]
  have hB0 : lineB 0 eps5 x w = (x 0 - 313 / 200) * (w 0) + eps5 * (x 1 - 30) * (w 1) := by
    unfold lineB r5 s5
    rw [k5f_dot2_n5_zero x, k5f_dot2_n5_zero w, k5f_dot2_t5_zero x, k5f_dot2_t5_zero w]
  have hA0 : lineA 0 eps5 w = (w 0) ^ 2 + eps5 * (w 1) ^ 2 := by
    unfold lineA
    rw [k5f_dot2_n5_zero, k5f_dot2_t5_zero]
  set u : ℝ := x 0 - 313 / 200 with hu
  set z : ℝ := x 1 - 30 with hz
  set a : ℝ := w 0 with ha
  set b : ℝ := w 1 with hb
  set E : ℝ := Real.exp (-(1 / 2 : ℝ) * lineC 0 eps5 x) with hE
  have he0 : 0 ≤ eps5 := eps5_pos.le
  have he1 : eps5 ≤ 1 := by norm_num [eps5]
  have hEpos : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hCsq_nonneg : 0 ≤ u ^ 2 + eps5 * z ^ 2 :=
    add_nonneg (sq_nonneg u) (mul_nonneg he0 (sq_nonneg z))
  have hC0_le : u ^ 2 + eps5 * z ^ 2 ≤ 1 / 2 := by
    have hzz : eps5 * z ^ 2 ≤ 1 / 4 := by
      have h1 : eps5 * z ^ 2 ≤ eps5 * (1 / 4) := by
        have h := mul_le_mul_of_nonneg_left hz2 he0
        linarith [h]
      have h2 : eps5 * (1 / 4) ≤ 1 / 4 := by
        have h := mul_le_mul_of_nonneg_right he1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        simpa using h
      linarith
    linarith [hu2, hzz]
  have hE_le : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    rw [hC0]
    linarith [hCsq_nonneg]
  have hE_ge : (3 / 4 : ℝ) ≤ E := by
    rw [hE]
    have h1 : -(1 / 4 : ℝ) ≤ -(1 / 2 : ℝ) * lineC 0 eps5 x := by
      rw [hC0]
      linarith [hC0_le]
    have h2 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * lineC 0 eps5 x) :=
      Real.exp_le_exp.mpr h1
    have h3 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := k5f_exp_neg_ge_one_sub (1 / 4 : ℝ)
      linarith
    linarith
  have hexpand : (u * a + eps5 * z * b) ^ 2 - (a ^ 2 + eps5 * b ^ 2)
      = (u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2 := by
    ring
  have hterm1 : E * ((u ^ 2 - 1) * a ^ 2) ≤ -(9 / 16 : ℝ) * a ^ 2 := by
    have hu2le : u ^ 2 - 1 ≤ -(3 / 4) := by linarith [hu2]
    have hX : (u ^ 2 - 1) * a ^ 2 ≤ 0 := by
      have h := mul_le_mul_of_nonneg_right hu2le (sq_nonneg a)
      nlinarith [h, sq_nonneg a]
    have hupper : (3 / 4 : ℝ) * ((u ^ 2 - 1) * a ^ 2) ≤ -(9 / 16 : ℝ) * a ^ 2 := by
      have h3 : (3 / 4 : ℝ) * (u ^ 2 - 1) ≤ (3 / 4 : ℝ) * (-(3 / 4)) := by
        have h := mul_le_mul_of_nonneg_left hu2le (by norm_num : (0 : ℝ) ≤ 3 / 4)
        linarith
      have h4 : (3 / 4 : ℝ) * (u ^ 2 - 1) * a ^ 2 ≤ (3 / 4 : ℝ) * (-(3 / 4)) * a ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
      linarith
    have hEX : E * ((u ^ 2 - 1) * a ^ 2) ≤ (3 / 4 : ℝ) * ((u ^ 2 - 1) * a ^ 2) := by
      have hprod : (E - 3 / 4) * ((u ^ 2 - 1) * a ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hX
      linarith
    linarith
  have hcross : E * (2 * u * eps5 * z * a * b) ≤ (eps5 / 4) * (a ^ 2 + b ^ 2) := by
    have huabs : |u| ≤ 1 / 2 := hx0
    have hzabs : |z| ≤ 1 / 2 := hx1
    have hcross_abs : |2 * u * eps5 * z * a * b| ≤ (eps5 / 4) * (a ^ 2 + b ^ 2) := by
      have habs : |2 * u * eps5 * z * a * b| = 2 * |u| * eps5 * |z| * |a| * |b| := by
        repeat rw [abs_mul]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg he0]
      rw [habs]
      have huz : |u| * |z| ≤ 1 / 4 := by
        have h := mul_le_mul huabs hzabs (abs_nonneg z) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have hstep2 : (2 * eps5) * (|u| * |z|) ≤ (2 * eps5) * (1 / 4) :=
        mul_le_mul_of_nonneg_left huz (by positivity)
      have hstep3 : 2 * |u| * eps5 * |z| * |a| * |b| = ((2 * eps5) * (|u| * |z|)) * (|a| * |b|) := by ring
      rw [hstep3]
      have hbound2 : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
        have h := k5f_abs_mul_le a b
        rw [abs_mul] at h
        exact h
      have hstep4 : ((2 * eps5) * (|u| * |z|)) * (|a| * |b|)
          ≤ ((2 * eps5) * (1 / 4)) * ((a ^ 2 + b ^ 2) / 2) := by
        have h1n : 0 ≤ |a| * |b| := by positivity
        exact mul_le_mul hstep2 hbound2 h1n (by positivity)
      have hstep5 : ((2 * eps5) * (1 / 4)) * ((a ^ 2 + b ^ 2) / 2) = (eps5 / 4) * (a ^ 2 + b ^ 2) := by ring
      linarith
    have hE_mul_abs : E * (2 * u * eps5 * z * a * b) ≤ E * |2 * u * eps5 * z * a * b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hEpos
    have hE1 : E * |2 * u * eps5 * z * a * b| ≤ |2 * u * eps5 * z * a * b| := by
      have h := mul_le_mul_of_nonneg_right hE_le (abs_nonneg (2 * u * eps5 * z * a * b))
      simpa using h
    linarith
  have hterm3 : E * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
      ≤ (3 / 4 : ℝ) * (eps5 ^ 2 / 4 - eps5) * b ^ 2 := by
    have hY : (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2 ≤ 0 := by
      have hsqle : eps5 ^ 2 ≤ eps5 := by norm_num [eps5]
      have hzle : z ^ 2 ≤ 1 / 4 := by linarith [hz2]
      have hA : eps5 ^ 2 * z ^ 2 ≤ eps5 := by
        have h1 : eps5 ^ 2 * z ^ 2 ≤ eps5 ^ 2 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hzle (sq_nonneg eps5)
        have h2 : eps5 ^ 2 * (1 / 4) ≤ eps5 := by
          have h := mul_le_mul_of_nonneg_right hsqle (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h3 : eps5 * (1 / 4) ≤ eps5 := by linarith [he0]
          linarith [h, h3]
        linarith
      have hA0 : eps5 ^ 2 * z ^ 2 - eps5 ≤ 0 := by linarith
      have h := mul_le_mul_of_nonneg_right hA0 (sq_nonneg b)
      linarith
    have hYle : (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2 ≤ (eps5 ^ 2 / 4 - eps5) * b ^ 2 := by
      have hzle : z ^ 2 ≤ 1 / 4 := by linarith [hz2]
      have hA : eps5 ^ 2 * z ^ 2 - eps5 ≤ eps5 ^ 2 / 4 - eps5 := by
        have h := mul_le_mul_of_nonneg_left hzle (sq_nonneg eps5)
        linarith [h]
      have h := mul_le_mul_of_nonneg_right hA (sq_nonneg b)
      linarith [h]
    have hEY : E * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
        ≤ (3 / 4 : ℝ) * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) := by
      have hprod : (E - 3 / 4) * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hY
      linarith
    have h3b := mul_le_mul_of_nonneg_left hYle (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  have hLHS : E * ((u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
      = E * ((u ^ 2 - 1) * a ^ 2) + E * (2 * u * eps5 * z * a * b)
        + E * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) := by ring
  rw [hB0, hA0, hexpand]
  rw [hLHS]
  linarith [hterm1, hcross, hterm3]

theorem k5_conc4 (x w : Vec 2) (hx : distSq x (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
      -(1 / 1000000000000 : ℝ) * distSq w (0 : Vec 2) := by
  rw [F5_line_deriv2 eps5 x w]
  rw [Fin.sum_univ_five]
  rw [k5f_distSq_zero2 w]
  have h0 := k5f_term0_le x w hx
  have h1 := k5f_small_term_le (1 : Fin 5) (by decide) x w hx
  have h2 := k5f_small_term_le (2 : Fin 5) (by decide) x w hx
  have h3 := k5f_small_term_le (3 : Fin 5) (by decide) x w hx
  have h4 := k5f_small_term_le (4 : Fin 5) (by decide) x w hx
  rw [k5f_distSq_zero2 w] at h1 h2 h3 h4
  have hK0 : -(9 / 16 : ℝ) + eps5 / 4 + 4 * (32768 * (1 / 2 : ℝ) ^ 84) ≤ -(1 / 1000000000000 : ℝ) := by
    norm_num [eps5]
  have hK1 : eps5 / 4 + (3 / 4 : ℝ) * (eps5 ^ 2 / 4 - eps5) + 4 * (32768 * (1 / 2 : ℝ) ^ 84) ≤ -(1 / 1000000000000 : ℝ) := by
    norm_num [eps5]
  have hprod0 : (-(9 / 16 : ℝ) + eps5 / 4 + 4 * (32768 * (1 / 2 : ℝ) ^ 84)) * (w 0) ^ 2 ≤ -(1 / 1000000000000 : ℝ) * (w 0) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hK0 (sq_nonneg (w 0))
    linarith
  have hprod1 : (eps5 / 4 + (3 / 4 : ℝ) * (eps5 ^ 2 / 4 - eps5) + 4 * (32768 * (1 / 2 : ℝ) ^ 84)) * (w 1) ^ 2 ≤ -(1 / 1000000000000 : ℝ) * (w 1) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hK1 (sq_nonneg (w 1))
    linarith
  nlinarith [h0, h1, h2, h3, h4, hprod0, hprod1, sq_nonneg (w 0), sq_nonneg (w 1)]

/-! ## The gradient at mean5 0 -/

lemma k5f_mean5_mem : distSq (mean5 (0 : Fin 5)) (mean5 (0 : Fin 5)) ≤ (1 / 2 : ℝ) ^ 2 := by
  rw [k5f_distSq_mean0, k5f_mean5_zero_0, k5f_mean5_zero_1]
  norm_num

lemma k5f_coord_lineB_zero (i : Fin 2) :
    lineB 0 eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2)) = 0 := by
  unfold lineB
  have h1 : dot2 (n5 0) (mean5 (0 : Fin 5)) - r5 = 0 := by
    rw [k5f_dot2_n5_zero, k5f_mean5_zero_0]
    unfold r5
    norm_num
  have h2 : dot2 (t5 0) (mean5 (0 : Fin 5)) - s5 = 0 := by
    rw [k5f_dot2_t5_zero, k5f_mean5_zero_1]
    unfold s5
    norm_num
  rw [h1, h2]
  ring

lemma k5f_coord_lineB_bound (j : Fin 5) (i : Fin 2) :
    |lineB j eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2))| ≤ 128 := by
  have hx := k5f_mean5_mem
  have huc := k5f_u_abs_le j (mean5 (0 : Fin 5)) hx
  have hzc := k5f_z_abs_le j (mean5 (0 : Fin 5)) hx
  have hB := k5f_lineB_abs_le_aux j (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2)) huc hzc
  have hsum : |((Pi.single i (1 : ℝ) : Vec 2) 0)| + |((Pi.single i (1 : ℝ) : Vec 2) 1)| = 1 := by
    fin_cases i <;> simp
  rw [hsum] at hB
  linarith

lemma k5f_exp_at_mean_le (j : Fin 5) (hj : j ≠ 0) :
    Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (mean5 (0 : Fin 5))) ≤ (1 / 2 : ℝ) ^ 84 := by
  have hx := k5f_mean5_mem
  have hu := k5f_u_abs_ge j hj (mean5 (0 : Fin 5)) hx
  have hu2 : (169 : ℝ) ≤ (dot2 (n5 j) (mean5 (0 : Fin 5)) - r5) ^ 2 := by
    have h1 : (13 : ℝ) ^ 2 ≤ |dot2 (n5 j) (mean5 (0 : Fin 5)) - r5| ^ 2 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13) hu 2
    rw [sq_abs] at h1
    norm_num at h1
    exact h1
  have hCge : (169 : ℝ) ≤ lineC j eps5 (mean5 (0 : Fin 5)) := by
    unfold lineC
    have he0 : 0 ≤ eps5 := eps5_pos.le
    have hterm : 0 ≤ eps5 * (dot2 (t5 j) (mean5 (0 : Fin 5)) - s5) ^ 2 :=
      mul_nonneg he0 (sq_nonneg _)
    linarith
  apply k5f_exp_le_half_pow_neg (q := -(1 / 2 : ℝ) * lineC j eps5 (mean5 (0 : Fin 5))) (n := 84)
  linarith

lemma k5f_grad_coord_abs (i : Fin 2) :
    |deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      (mean5 (0 : Fin 5)) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0|
      ≤ 512 * (1 / 2 : ℝ) ^ 84 := by
  rw [F5_line_deriv1 eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2))]
  let f : Fin 5 → ℝ := fun j =>
    Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (mean5 (0 : Fin 5))) *
      (-(lineB j eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2))))
  change |∑ j : Fin 5, f j| ≤ 512 * (1 / 2 : ℝ) ^ 84
  have habs : |∑ j : Fin 5, f j| ≤ ∑ j : Fin 5, |f j| := by
    simpa using Finset.abs_sum_le_sum_abs f Finset.univ
  have habs2 : (∑ j : Fin 5, |f j|) = |f 0| + |f 1| + |f 2| + |f 3| + |f 4| :=
    Fin.sum_univ_five (fun j => |f j|)
  rw [habs2] at habs
  have hf0 : |f 0| = 0 := by
    change |Real.exp (-(1 / 2 : ℝ) * lineC 0 eps5 (mean5 (0 : Fin 5))) *
      (-(lineB 0 eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2))))| = 0
    rw [k5f_coord_lineB_zero i]
    simp
  have hbound : ∀ j : Fin 5, j ≠ 0 → |f j| ≤ 128 * (1 / 2 : ℝ) ^ 84 := by
    intro j hj
    change |Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (mean5 (0 : Fin 5))) *
      (-(lineB j eps5 (mean5 (0 : Fin 5)) ((Pi.single i (1 : ℝ) : Vec 2))))|
        ≤ 128 * (1 / 2 : ℝ) ^ 84
    have hE := k5f_exp_at_mean_le j hj
    have hB := k5f_coord_lineB_bound j i
    have hEpos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (mean5 (0 : Fin 5))) :=
      (Real.exp_pos _).le
    rw [abs_mul, abs_neg, abs_of_nonneg hEpos]
    have hmul := mul_le_mul hE hB (abs_nonneg _) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 84)
    linarith
  have h1 := hbound 1 (by decide)
  have h2 := hbound 2 (by decide)
  have h3 := hbound 3 (by decide)
  have h4 := hbound 4 (by decide)
  rw [hf0] at habs
  linarith

theorem k5_grad4 :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      (mean5 (0 : Fin 5)) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 1000000000000 : ℝ) * (1 / 2) / 6 := by
  rw [Fin.sum_univ_two]
  set d0 : ℝ := deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      (mean5 (0 : Fin 5)) j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 with hd0
  set d1 : ℝ := deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      (mean5 (0 : Fin 5)) j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 with hd1
  set M : ℝ := 512 * (1 / 2 : ℝ) ^ 84 with hM
  have hMpos : 0 ≤ M := by rw [hM]; positivity
  have h0 : |d0| ≤ M := by
    rw [hd0, hM]
    exact k5f_grad_coord_abs (0 : Fin 2)
  have h1 : |d1| ≤ M := by
    rw [hd1, hM]
    exact k5f_grad_coord_abs (1 : Fin 2)
  have h0sq : d0 ^ 2 ≤ M ^ 2 := by
    have h : |d0| ≤ |M| := by rw [abs_of_nonneg hMpos]; exact h0
    exact sq_le_sq.mpr h
  have h1sq : d1 ^ 2 ≤ M ^ 2 := by
    have h : |d1| ≤ |M| := by rw [abs_of_nonneg hMpos]; exact h1
    exact sq_le_sq.mpr h
  have hsum : d0 ^ 2 + d1 ^ 2 ≤ 2 * M ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (d0 ^ 2 + d1 ^ 2) ≤ Real.sqrt (2 * M ^ 2) := Real.sqrt_le_sqrt hsum
  have hsqrt2M : Real.sqrt (2 * M ^ 2) ≤ 2 * M := by
    have hle : 2 * M ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [hMpos]
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * M)] at h
  have hsmall : 2 * M < (1 / 1000000000000 : ℝ) * (1 / 2) / 6 := by
    rw [hM]
    norm_num
  exact lt_of_le_of_lt (le_trans hsqrt_le hsqrt2M) hsmall

end GmmDirectSum
