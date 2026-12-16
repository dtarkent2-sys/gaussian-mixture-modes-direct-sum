module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Seed2Dk5

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

noncomputable def k5cgU (X : ℝ) (j : Fin 5) : ℝ := X * Real.cos (ang5 j) - r5
noncomputable def k5cgZ (X : ℝ) (j : Fin 5) : ℝ := -(X * Real.sin (ang5 j)) - s5

lemma k5cg_dot_n_axis (X : ℝ) (j : Fin 5) :
    dot2 (n5 j) (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
      = X * Real.cos (ang5 j) := by
  unfold dot2
  rw [n5_0, n5_1]
  simp
  ring

lemma k5cg_dot_t_axis (X : ℝ) (j : Fin 5) :
    dot2 (t5 j) (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
      = -(X * Real.sin (ang5 j)) := by
  unfold dot2
  rw [t5_0, t5_1]
  simp
  ring

lemma k5cg_dot_n_s0 (j : Fin 5) :
    dot2 (n5 j) ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2)) = Real.cos (ang5 j) := by
  unfold dot2
  rw [n5_0, n5_1]
  simp

lemma k5cg_dot_t_s0 (j : Fin 5) :
    dot2 (t5 j) ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2)) = -Real.sin (ang5 j) := by
  unfold dot2
  rw [t5_0, t5_1]
  simp

lemma k5cg_dot_n_s1 (j : Fin 5) :
    dot2 (n5 j) ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2)) = Real.sin (ang5 j) := by
  unfold dot2
  rw [n5_0, n5_1]
  simp

lemma k5cg_dot_t_s1 (j : Fin 5) :
    dot2 (t5 j) ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2)) = Real.cos (ang5 j) := by
  unfold dot2
  rw [t5_0, t5_1]
  simp

noncomputable def k5cgGX (X : ℝ) : ℝ :=
  deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
    (if j = (0 : Fin 2) then X else 0) + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0

noncomputable def k5cgGY (X : ℝ) : ℝ :=
  deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
    (if j = (0 : Fin 2) then X else 0) + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0

lemma k5cg_gradx (X : ℝ) :
    k5cgGX X = -∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
      (k5cgU X j * Real.cos (ang5 j) - eps5 * k5cgZ X j * Real.sin (ang5 j)) := by
  unfold k5cgGX
  rw [F5_line_deriv1 eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
    ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hexp :
      Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0))
        = k5g (k5cgU X j) * k5h (k5cgZ X j) := by
    rw [show lineC j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
        = (k5cgU X j) ^ 2 + eps5 * (k5cgZ X j) ^ 2 by
      unfold lineC k5cgU k5cgZ
      rw [k5cg_dot_n_axis, k5cg_dot_t_axis]]
    exact k5_exp_prod _ _
  have hlinB :
      lineB j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
          ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2))
        = k5cgU X j * Real.cos (ang5 j) - eps5 * k5cgZ X j * Real.sin (ang5 j) := by
    unfold lineB k5cgU k5cgZ
    rw [k5cg_dot_n_axis, k5cg_dot_t_axis, k5cg_dot_n_s0, k5cg_dot_t_s0]
    ring
  rw [hexp, hlinB]
  ring

lemma k5cg_grady (X : ℝ) :
    k5cgGY X = -∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
      (k5cgU X j * Real.sin (ang5 j) + eps5 * k5cgZ X j * Real.cos (ang5 j)) := by
  unfold k5cgGY
  rw [F5_line_deriv1 eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
    ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hexp :
      Real.exp (-(1 / 2 : ℝ) * lineC j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0))
        = k5g (k5cgU X j) * k5h (k5cgZ X j) := by
    rw [show lineC j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
        = (k5cgU X j) ^ 2 + eps5 * (k5cgZ X j) ^ 2 by
      unfold lineC k5cgU k5cgZ
      rw [k5cg_dot_n_axis, k5cg_dot_t_axis]]
    exact k5_exp_prod _ _
  have hlinB :
      lineB j eps5 (fun i : Fin 2 => if i = (0 : Fin 2) then X else 0)
          ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2))
        = k5cgU X j * Real.sin (ang5 j) + eps5 * k5cgZ X j * Real.cos (ang5 j) := by
    unfold lineB k5cgU k5cgZ
    rw [k5cg_dot_n_axis, k5cg_dot_t_axis, k5cg_dot_n_s1, k5cg_dot_t_s1]
  rw [hexp, hlinB]
  ring

/-! ## Generic helpers -/

lemma k5cg_eps_nonneg : (0 : ℝ) ≤ eps5 := eps5_pos.le

lemma k5cg_eps_half_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * eps5 := by
  have := eps5_pos; linarith

lemma k5cg_abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

lemma k5cg_h_sub_one_abs (z : ℝ) :
    |k5h z - 1| ≤ (1 / 2 : ℝ) * eps5 * z ^ 2 := by
  have h1 := k5_h_le_one z
  have h2 := k5_h_ge_sub z
  have hnn : 0 ≤ (1 / 2 : ℝ) * eps5 * z ^ 2 := by
    have := eps5_pos; positivity
  rw [abs_le]
  constructor <;> linarith

lemma k5cg_h_diff_abs (z1 z2 : ℝ) :
    |k5h z1 - k5h z2| ≤ (1 / 2 : ℝ) * eps5 * (z1 ^ 2 + z2 ^ 2) := by
  have h1 := k5cg_h_sub_one_abs z1
  have h2 := k5cg_h_sub_one_abs z2
  have hnn : 0 ≤ (1 / 2 : ℝ) * eps5 := by
    have := eps5_pos; positivity
  have hza : 0 ≤ z1 ^ 2 := sq_nonneg z1
  have hzb : 0 ≤ z2 ^ 2 := sq_nonneg z2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma k5cg_exp_bracket (q qlo qhi elo ehi : ℝ) (hq1 : qlo ≤ q) (hq2 : q ≤ qhi)
    (hq0 : 0 ≤ qlo) (hT1 : elo ≤ T5 30 qhi) (hT2 : T5 29 qlo ≤ ehi) :
    elo ≤ Real.exp (-q) ∧ Real.exp (-q) ≤ ehi := by
  have h1 : T5 30 qhi ≤ Real.exp (-qhi) := (T5_bounds qhi (by linarith) 14).1
  have h2 : Real.exp (-qhi) ≤ Real.exp (-q) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-q) ≤ Real.exp (-qlo) := Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-qlo) ≤ T5 29 qlo := (T5_bounds qlo hq0 14).2
  constructor <;> linarith

lemma k5cg_exp_neg_le_inv_pow100 (q : ℝ) (hq : 0 ≤ q) :
    Real.exp (-q) ≤ ((1 + q / 100) ^ 100)⁻¹ := by
  have hq' : 0 ≤ q / 100 := by positivity
  have h1 : 1 + q / 100 ≤ Real.exp (q / 100) := by
    have := Real.add_one_le_exp (q / 100); linarith
  have h2 : (1 + q / 100) ^ 100 ≤ Real.exp (q / 100) ^ 100 :=
    pow_le_pow_left₀ (by positivity) h1 100
  have h3 : Real.exp (q / 100) ^ 100 = Real.exp q := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h4 : Real.exp (-q) = (Real.exp q)⁻¹ := Real.exp_neg q
  rw [h4]
  have hpos : (0 : ℝ) < (1 + q / 100) ^ 100 := by positivity
  have hle : (1 + q / 100) ^ 100 ≤ Real.exp q := by rw [← h3]; exact h2
  exact inv_anti₀ hpos hle

lemma k5cg_sq_bounds_neg {u lo hi : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (hhi : hi ≤ 0) :
    hi ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ lo ^ 2 := by
  constructor
  · have h := mul_nonneg_of_nonpos_of_nonpos (show u - hi ≤ 0 by linarith) (show u + hi ≤ 0 by linarith)
    nlinarith
  · have h : 0 ≤ (u - lo) * (-(u + lo)) := by
      apply mul_nonneg (by linarith)
      linarith
    nlinarith

lemma k5cg_sq_bounds_pos {u lo hi : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (hlo : 0 ≤ lo) :
    lo ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ hi ^ 2 := by
  constructor
  · have h : 0 ≤ (u - lo) * (u + lo) := by
      apply mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have h : 0 ≤ (hi - u) * (hi + u) := by
      apply mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma k5cg_mul_bnd_np (a b alo ahi blo bhi : ℝ)
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi)
    (hahi : ahi ≤ 0) (hblo : 0 ≤ blo) :
    alo * bhi ≤ a * b ∧ a * b ≤ ahi * blo := by
  have ha0 : a ≤ 0 := le_trans ha2 hahi
  have hal : alo ≤ 0 := le_trans ha1 ha0
  constructor
  · have hA : 0 ≤ (a - alo) * b := mul_nonneg (by linarith) (le_trans hblo hb1)
    have hB : 0 ≤ alo * (b - bhi) := mul_nonneg_of_nonpos_of_nonpos hal (by linarith)
    nlinarith
  · have hA : 0 ≤ (ahi - a) * blo := mul_nonneg (by linarith) hblo
    have hB : 0 ≤ a * (blo - b) := mul_nonneg_of_nonpos_of_nonpos ha0 (by linarith)
    nlinarith

lemma k5cg_mul_bnd_pp (a b alo ahi blo bhi : ℝ)
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi)
    (halo : 0 ≤ alo) (hblo : 0 ≤ blo) :
    alo * blo ≤ a * b ∧ a * b ≤ ahi * bhi := by
  have ha0 : 0 ≤ a := le_trans halo ha1
  have hb0 : 0 ≤ b := le_trans hblo hb1
  constructor
  · have hA : 0 ≤ (a - alo) * b := mul_nonneg (by linarith) hb0
    have hB : 0 ≤ alo * (b - blo) := mul_nonneg halo (by linarith)
    nlinarith
  · have hA : 0 ≤ (ahi - a) * bhi := mul_nonneg (by linarith) (le_trans hblo (le_trans hb1 hb2))
    have hB : 0 ≤ a * (bhi - b) := mul_nonneg ha0 (by linarith)
    nlinarith

lemma k5cg_mul_bnd_nn (a b alo ahi blo bhi : ℝ)
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi)
    (hahi : ahi ≤ 0) (hbhi : bhi ≤ 0) :
    ahi * bhi ≤ a * b ∧ a * b ≤ alo * blo := by
  have hna : -ahi ≤ -a := by linarith
  have hna' : -a ≤ -alo := by linarith
  have hnb : -bhi ≤ -b := by linarith
  have hnb' : -b ≤ -blo := by linarith
  constructor
  · have h := mul_le_mul hna hnb (by linarith) (by linarith)
    nlinarith
  · have h := mul_le_mul hna' hnb' (by linarith) (by linarith)
    nlinarith

lemma k5cg_mul_bnd_pn (a b alo ahi blo bhi : ℝ)
    (ha1 : alo ≤ a) (ha2 : a ≤ ahi) (hb1 : blo ≤ b) (hb2 : b ≤ bhi)
    (halo : 0 ≤ alo) (hbhi : bhi ≤ 0) :
    ahi * blo ≤ a * b ∧ a * b ≤ alo * bhi := by
  have ha0 : 0 ≤ a := le_trans halo ha1
  have hb0 : b ≤ 0 := le_trans hb2 hbhi
  have hahi0 : 0 ≤ ahi := le_trans ha0 ha2
  constructor
  · have hA : 0 ≤ (ahi - a) * (-b) := mul_nonneg (by linarith) (by linarith)
    have hB : 0 ≤ ahi * (b - blo) := mul_nonneg hahi0 (by linarith)
    nlinarith
  · have hA : 0 ≤ (a - alo) * (-b) := mul_nonneg (by linarith) (by linarith)
    have hB : 0 ≤ alo * (bhi - b) := mul_nonneg halo (by linarith)
    nlinarith

/-! ## Splitting the x-gradient into main term and remainder -/

noncomputable def k5cgSumX (X : ℝ) : ℝ :=
  ∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
    (k5cgU X j * Real.cos (ang5 j) - eps5 * k5cgZ X j * Real.sin (ang5 j))

noncomputable def k5cgPX (X : ℝ) : ℝ :=
  k5g (k5cgU X 0) * k5h (k5cgZ X 0) * k5cgU X 0
  + k5g (k5cgU X 1) * (k5h (k5cgZ X 1) * (k5cgU X 1 * Real.cos (ang5 1) - eps5 * k5cgZ X 1 * Real.sin (ang5 1))
      + k5h (k5cgZ X 4) * (k5cgU X 1 * Real.cos (ang5 1) + eps5 * k5cgZ X 4 * Real.sin (ang5 1)))
  + k5g (k5cgU X 2) * (k5h (k5cgZ X 2) * (k5cgU X 2 * Real.cos (ang5 2) - eps5 * k5cgZ X 2 * Real.sin (ang5 2))
      + k5h (k5cgZ X 3) * (k5cgU X 2 * Real.cos (ang5 2) + eps5 * k5cgZ X 3 * Real.sin (ang5 2)))

lemma k5cg_sumX_eq (X : ℝ) : k5cgSumX X = k5cgPX X := by
  unfold k5cgSumX k5cgPX
  rw [Fin.sum_univ_five]
  have h4 : k5cgU X 4 = k5cgU X 1 := by unfold k5cgU; rw [cos_ang5_4, cos_ang5_1]
  have h3 : k5cgU X 3 = k5cgU X 2 := by unfold k5cgU; rw [cos_ang5_3, cos_ang5_2]
  rw [h4, h3, cos_ang5_0, sin_ang5_0, cos_ang5_4, ← cos_ang5_1, sin_ang5_4,
    cos_ang5_3, ← cos_ang5_2, sin_ang5_3]
  ring

noncomputable def k5cgImain (X : ℝ) : ℝ :=
  -(k5cgU X 0 * k5g (k5cgU X 0) + 2 * Real.cos (ang5 1) * k5cgU X 1 * k5g (k5cgU X 1)
      + 2 * Real.cos (ang5 2) * k5cgU X 2 * k5g (k5cgU X 2))

noncomputable def k5cgRx (X : ℝ) : ℝ :=
  -(k5g (k5cgU X 0) * (k5h (k5cgZ X 0) - 1) * k5cgU X 0
    + k5g (k5cgU X 1) * (k5cgU X 1 * Real.cos (ang5 1) * (k5h (k5cgZ X 1) + k5h (k5cgZ X 4) - 2)
        + eps5 * Real.sin (ang5 1) * (k5cgZ X 4 * k5h (k5cgZ X 4) - k5cgZ X 1 * k5h (k5cgZ X 1)))
    + k5g (k5cgU X 2) * (k5cgU X 2 * Real.cos (ang5 2) * (k5h (k5cgZ X 2) + k5h (k5cgZ X 3) - 2)
        + eps5 * Real.sin (ang5 2) * (k5cgZ X 3 * k5h (k5cgZ X 3) - k5cgZ X 2 * k5h (k5cgZ X 2))))

lemma k5cg_gradx_decomp (X : ℝ) : k5cgGX X = k5cgImain X + k5cgRx X := by
  rw [k5cg_gradx X]
  have hsum : (∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
      (k5cgU X j * Real.cos (ang5 j) - eps5 * k5cgZ X j * Real.sin (ang5 j))) = k5cgPX X :=
    (k5cg_sumX_eq X)
  rw [hsum]
  unfold k5cgImain k5cgRx k5cgPX
  ring

/-! ## Remainder bound for the x-gradient -/

noncomputable def k5cgRA (X : ℝ) : ℝ :=
  k5g (k5cgU X 0) * (k5h (k5cgZ X 0) - 1) * k5cgU X 0

noncomputable def k5cgRB (X : ℝ) : ℝ :=
  k5g (k5cgU X 1) * (k5cgU X 1 * Real.cos (ang5 1) * (k5h (k5cgZ X 1) + k5h (k5cgZ X 4) - 2)
      + eps5 * Real.sin (ang5 1) * (k5cgZ X 4 * k5h (k5cgZ X 4) - k5cgZ X 1 * k5h (k5cgZ X 1)))

noncomputable def k5cgRC (X : ℝ) : ℝ :=
  k5g (k5cgU X 2) * (k5cgU X 2 * Real.cos (ang5 2) * (k5h (k5cgZ X 2) + k5h (k5cgZ X 3) - 2)
      + eps5 * Real.sin (ang5 2) * (k5cgZ X 3 * k5h (k5cgZ X 3) - k5cgZ X 2 * k5h (k5cgZ X 2)))

lemma k5cg_abs_g_le (u : ℝ) : |k5g u| ≤ 1 := by
  rw [abs_of_nonneg (k5_g_pos u).le]; exact k5_g_le_one u

lemma k5cg_abs_cos_le_one (j : Fin 5) : |Real.cos (ang5 j)| ≤ 1 := Real.abs_cos_le_one (ang5 j)
lemma k5cg_abs_sin_le_one (j : Fin 5) : |Real.sin (ang5 j)| ≤ 1 := Real.abs_sin_le_one (ang5 j)

lemma k5cg_abs_u_le (X : ℝ) (hX : |X| ≤ 6) (j : Fin 5) : |k5cgU X j| ≤ 8 := by
  have hc : |X * Real.cos (ang5 j)| ≤ 6 := by
    rw [abs_mul]
    calc |X| * |Real.cos (ang5 j)| ≤ 6 * 1 :=
          mul_le_mul hX (k5cg_abs_cos_le_one j) (abs_nonneg _) (by norm_num)
      _ = 6 := by ring
  have hc' := abs_le.mp hc
  unfold k5cgU r5
  rw [abs_le]
  constructor <;> linarith [hc'.1, hc'.2]

lemma k5cg_abs_z_le (X : ℝ) (hX : |X| ≤ 6) (j : Fin 5) : |k5cgZ X j| ≤ 36 := by
  have hc : |X * Real.sin (ang5 j)| ≤ 6 := by
    rw [abs_mul]
    calc |X| * |Real.sin (ang5 j)| ≤ 6 * 1 :=
          mul_le_mul hX (k5cg_abs_sin_le_one j) (abs_nonneg _) (by norm_num)
      _ = 6 := by ring
  have hc' := abs_le.mp hc
  unfold k5cgZ s5
  rw [abs_le]
  constructor <;> linarith [hc'.1, hc'.2]

lemma k5cg_pair_hsum_bound (X : ℝ) (hX : |X| ≤ 6) (i j : Fin 5) :
    |k5h (k5cgZ X i) + k5h (k5cgZ X j) - 2| ≤ 1296 * eps5 := by
  have hzi : (k5cgZ X i) ^ 2 ≤ 36 ^ 2 := k5_sq_le_abs _ 36 (k5cg_abs_z_le X hX i)
  have hzj : (k5cgZ X j) ^ 2 ≤ 36 ^ 2 := k5_sq_le_abs _ 36 (k5cg_abs_z_le X hX j)
  have hi := k5cg_h_sub_one_abs (k5cgZ X i)
  have hj := k5cg_h_sub_one_abs (k5cgZ X j)
  have htri : |k5h (k5cgZ X i) + k5h (k5cgZ X j) - 2| ≤
      |k5h (k5cgZ X i) - 1| + |k5h (k5cgZ X j) - 1| := by
    have heq : k5h (k5cgZ X i) + k5h (k5cgZ X j) - 2 =
        (k5h (k5cgZ X i) - 1) + (k5h (k5cgZ X j) - 1) := by ring
    rw [heq]
    exact abs_add_le _ _
  have ha := mul_le_mul_of_nonneg_left hzi k5cg_eps_half_nonneg
  have hb := mul_le_mul_of_nonneg_left hzj k5cg_eps_half_nonneg
  have hc : (1 / 2 : ℝ) * eps5 * 36 ^ 2 + (1 / 2 : ℝ) * eps5 * 36 ^ 2 = 1296 * eps5 := by ring
  linarith

lemma k5cg_pair_hdiff_bound (X : ℝ) (hX : |X| ≤ 6) (i j : Fin 5) :
    |k5cgZ X j * k5h (k5cgZ X j) - k5cgZ X i * k5h (k5cgZ X i)| ≤ 72 := by
  have hzi := k5cg_abs_z_le X hX i
  have hzj := k5cg_abs_z_le X hX j
  have hbi : |k5cgZ X i * k5h (k5cgZ X i)| ≤ 36 := by
    rw [abs_mul, abs_of_nonneg (k5_h_pos _).le]
    calc |k5cgZ X i| * k5h (k5cgZ X i) ≤ 36 * 1 :=
          mul_le_mul hzi (k5_h_le_one _) (k5_h_pos _).le (by norm_num)
      _ = 36 := by ring
  have hbj : |k5cgZ X j * k5h (k5cgZ X j)| ≤ 36 := by
    rw [abs_mul, abs_of_nonneg (k5_h_pos _).le]
    calc |k5cgZ X j| * k5h (k5cgZ X j) ≤ 36 * 1 :=
          mul_le_mul hzj (k5_h_le_one _) (k5_h_pos _).le (by norm_num)
      _ = 36 := by ring
  have h := k5cg_abs_sub_le_add (k5cgZ X j * k5h (k5cgZ X j)) (k5cgZ X i * k5h (k5cgZ X i))
  linarith

lemma k5cg_RA_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgRA X| ≤ 5184 * eps5 := by
  have hh : |k5h (k5cgZ X 0) - 1| ≤ 648 * eps5 := by
    have h := k5cg_h_sub_one_abs (k5cgZ X 0)
    have hzsq : (k5cgZ X 0) ^ 2 ≤ 36 ^ 2 := k5_sq_le_abs _ 36 (k5cg_abs_z_le X hX 0)
    have h3 := mul_le_mul_of_nonneg_left hzsq k5cg_eps_half_nonneg
    have h4 : (1 / 2 : ℝ) * eps5 * 36 ^ 2 = 648 * eps5 := by ring
    linarith
  have hu := k5cg_abs_u_le X hX 0
  have h1 : |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0) - 1| ≤ 648 * eps5 := by
    have h2 := mul_le_mul (k5cg_abs_g_le (k5cgU X 0)) hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have h3 : |k5cgRA X| = |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0) - 1| * |k5cgU X 0| := by
    unfold k5cgRA; rw [abs_mul, abs_mul]
  rw [h3]
  have hb : (0 : ℝ) ≤ 648 * eps5 := mul_nonneg (by norm_num) k5cg_eps_nonneg
  calc |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0) - 1| * |k5cgU X 0|
      ≤ (648 * eps5) * 8 := mul_le_mul h1 hu (abs_nonneg _) hb
    _ = 5184 * eps5 := by ring

lemma k5cg_pair_term_bound (X : ℝ) (hX : |X| ≤ 6) (j1 j2 : Fin 5) (c s : ℝ)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    |k5g (k5cgU X j1) * (k5cgU X j1 * c * (k5h (k5cgZ X j1) + k5h (k5cgZ X j2) - 2)
        + eps5 * s * (k5cgZ X j2 * k5h (k5cgZ X j2) - k5cgZ X j1 * k5h (k5cgZ X j1)))| ≤ 10440 * eps5 := by
  have heps : (0 : ℝ) ≤ eps5 := k5cg_eps_nonneg
  have hsum := k5cg_pair_hsum_bound X hX j1 j2
  have hzdiff := k5cg_pair_hdiff_bound X hX j1 j2
  have hu := k5cg_abs_u_le X hX j1
  have hpa : |k5cgU X j1 * c * (k5h (k5cgZ X j1) + k5h (k5cgZ X j2) - 2)| ≤ 10368 * eps5 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hu hc (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := mul_le_mul h1 hsum (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8 * 1)
    have h3 : 8 * 1 * (1296 * eps5) = 10368 * eps5 := by ring
    linarith
  have hpb : |eps5 * s * (k5cgZ X j2 * k5h (k5cgZ X j2) - k5cgZ X j1 * k5h (k5cgZ X j1))| ≤ 72 * eps5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg heps]
    have h1 := mul_le_mul_of_nonneg_left hs heps
    have h2 := mul_le_mul h1 hzdiff (abs_nonneg _) (mul_nonneg heps (by norm_num : (0 : ℝ) ≤ 1))
    have h3 : eps5 * 1 * 72 = 72 * eps5 := by ring
    linarith
  have hinner : |k5cgU X j1 * c * (k5h (k5cgZ X j1) + k5h (k5cgZ X j2) - 2)
      + eps5 * s * (k5cgZ X j2 * k5h (k5cgZ X j2) - k5cgZ X j1 * k5h (k5cgZ X j1))| ≤ 10440 * eps5 := by
    have h := abs_add_le (k5cgU X j1 * c * (k5h (k5cgZ X j1) + k5h (k5cgZ X j2) - 2))
      (eps5 * s * (k5cgZ X j2 * k5h (k5cgZ X j2) - k5cgZ X j1 * k5h (k5cgZ X j1)))
    linarith
  have hg := k5cg_abs_g_le (k5cgU X j1)
  rw [abs_mul]
  have h := mul_le_mul hg hinner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 : 1 * (10440 * eps5) = 10440 * eps5 := by ring
  linarith

lemma k5cg_RB_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgRB X| ≤ 10440 * eps5 := by
  unfold k5cgRB
  exact k5cg_pair_term_bound X hX 1 4 (Real.cos (ang5 1)) (Real.sin (ang5 1))
    (k5cg_abs_cos_le_one 1) (k5cg_abs_sin_le_one 1)

lemma k5cg_RC_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgRC X| ≤ 10440 * eps5 := by
  unfold k5cgRC
  exact k5cg_pair_term_bound X hX 2 3 (Real.cos (ang5 2)) (Real.sin (ang5 2))
    (k5cg_abs_cos_le_one 2) (k5cg_abs_sin_le_one 2)

lemma k5cg_rx_eq (X : ℝ) : k5cgRx X = -(k5cgRA X + k5cgRB X + k5cgRC X) := by
  unfold k5cgRx k5cgRA k5cgRB k5cgRC
  rfl

lemma k5cg_rx_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgRx X| ≤ (1 / 5000000 : ℝ) := by
  rw [k5cg_rx_eq X, abs_neg]
  have h1 := abs_add_le (k5cgRA X + k5cgRB X) (k5cgRC X)
  have h2 := abs_add_le (k5cgRA X) (k5cgRB X)
  have hA := k5cg_RA_bound X hX
  have hB := k5cg_RB_bound X hX
  have hC := k5cg_RC_bound X hX
  have hfin : (5184 + 10440 + 10440 : ℝ) * eps5 ≤ 1 / 5000000 := by
    unfold eps5; norm_num
  linarith

/-! ## Gradient in the y-direction -/

noncomputable def k5cgGYsum (X : ℝ) : ℝ :=
  ∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
    (k5cgU X j * Real.sin (ang5 j) + eps5 * k5cgZ X j * Real.cos (ang5 j))

noncomputable def k5cgPY (X : ℝ) : ℝ :=
  k5g (k5cgU X 0) * k5h (k5cgZ X 0) * (eps5 * k5cgZ X 0)
  + k5g (k5cgU X 1) * (k5cgU X 1 * Real.sin (ang5 1) * (k5h (k5cgZ X 1) - k5h (k5cgZ X 4))
      + eps5 * Real.cos (ang5 1) * (k5cgZ X 1 * k5h (k5cgZ X 1) + k5cgZ X 4 * k5h (k5cgZ X 4)))
  + k5g (k5cgU X 2) * (k5cgU X 2 * Real.sin (ang5 2) * (k5h (k5cgZ X 2) - k5h (k5cgZ X 3))
      + eps5 * Real.cos (ang5 2) * (k5cgZ X 2 * k5h (k5cgZ X 2) + k5cgZ X 3 * k5h (k5cgZ X 3)))

lemma k5cg_sumY_eq (X : ℝ) : k5cgGYsum X = k5cgPY X := by
  unfold k5cgGYsum k5cgPY
  rw [Fin.sum_univ_five]
  have h4 : k5cgU X 4 = k5cgU X 1 := by unfold k5cgU; rw [cos_ang5_4, cos_ang5_1]
  have h3 : k5cgU X 3 = k5cgU X 2 := by unfold k5cgU; rw [cos_ang5_3, cos_ang5_2]
  rw [h4, h3, cos_ang5_0, sin_ang5_0, cos_ang5_4, ← cos_ang5_1, sin_ang5_4,
    cos_ang5_3, ← cos_ang5_2, sin_ang5_3]
  ring

noncomputable def k5cgP0 (X : ℝ) : ℝ := k5g (k5cgU X 0) * k5h (k5cgZ X 0) * (eps5 * k5cgZ X 0)
noncomputable def k5cgP1 (X : ℝ) : ℝ :=
  k5g (k5cgU X 1) * (k5cgU X 1 * Real.sin (ang5 1) * (k5h (k5cgZ X 1) - k5h (k5cgZ X 4))
      + eps5 * Real.cos (ang5 1) * (k5cgZ X 1 * k5h (k5cgZ X 1) + k5cgZ X 4 * k5h (k5cgZ X 4)))
noncomputable def k5cgP2 (X : ℝ) : ℝ :=
  k5g (k5cgU X 2) * (k5cgU X 2 * Real.sin (ang5 2) * (k5h (k5cgZ X 2) - k5h (k5cgZ X 3))
      + eps5 * Real.cos (ang5 2) * (k5cgZ X 2 * k5h (k5cgZ X 2) + k5cgZ X 3 * k5h (k5cgZ X 3)))

lemma k5cg_PY_eq (X : ℝ) : k5cgPY X = k5cgP0 X + k5cgP1 X + k5cgP2 X := by
  unfold k5cgPY k5cgP0 k5cgP1 k5cgP2
  rfl

lemma k5cg_h_diff_le (X : ℝ) (hX : |X| ≤ 6) (i j : Fin 5) :
    |k5h (k5cgZ X i) - k5h (k5cgZ X j)| ≤ 1296 * eps5 := by
  have h := k5cg_h_diff_abs (k5cgZ X i) (k5cgZ X j)
  have hzi : (k5cgZ X i) ^ 2 ≤ 36 ^ 2 := k5_sq_le_abs _ 36 (k5cg_abs_z_le X hX i)
  have hzj : (k5cgZ X j) ^ 2 ≤ 36 ^ 2 := k5_sq_le_abs _ 36 (k5cg_abs_z_le X hX j)
  have h3 : (k5cgZ X i) ^ 2 + (k5cgZ X j) ^ 2 ≤ 36 ^ 2 + 36 ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 k5cg_eps_half_nonneg
  have h5 : (1 / 2 : ℝ) * eps5 * (36 ^ 2 + 36 ^ 2) = 1296 * eps5 := by ring
  linarith

lemma k5cg_zh_abs_le (X : ℝ) (hX : |X| ≤ 6) (j : Fin 5) :
    |k5cgZ X j * k5h (k5cgZ X j)| ≤ 36 := by
  have hz := k5cg_abs_z_le X hX j
  rw [abs_mul, abs_of_nonneg (k5_h_pos _).le]
  calc |k5cgZ X j| * k5h (k5cgZ X j) ≤ 36 * 1 :=
        mul_le_mul hz (k5_h_le_one _) (k5_h_pos _).le (by norm_num)
    _ = 36 := by ring

lemma k5cg_zh_add_bound (X : ℝ) (hX : |X| ≤ 6) (i j : Fin 5) :
    |k5cgZ X i * k5h (k5cgZ X i) + k5cgZ X j * k5h (k5cgZ X j)| ≤ 72 := by
  have hi := k5cg_zh_abs_le X hX i
  have hj := k5cg_zh_abs_le X hX j
  have h := abs_add_le (k5cgZ X i * k5h (k5cgZ X i)) (k5cgZ X j * k5h (k5cgZ X j))
  linarith

lemma k5cg_P0_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgP0 X| ≤ 36 * eps5 := by
  have hz := k5cg_abs_z_le X hX 0
  have hh : |k5h (k5cgZ X 0)| ≤ 1 := by
    rw [abs_of_nonneg (k5_h_pos _).le]; exact k5_h_le_one _
  have hg := k5cg_abs_g_le (k5cgU X 0)
  unfold k5cgP0
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg k5cg_eps_nonneg]
  have hb1 : |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0)| ≤ 1 := by
    calc |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0)| ≤ 1 * 1 :=
          mul_le_mul hg hh (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hb2 : eps5 * |k5cgZ X 0| ≤ eps5 * 36 := mul_le_mul_of_nonneg_left hz k5cg_eps_nonneg
  calc |k5g (k5cgU X 0)| * |k5h (k5cgZ X 0)| * (eps5 * |k5cgZ X 0|)
      ≤ 1 * (eps5 * 36) :=
        mul_le_mul hb1 hb2 (mul_nonneg k5cg_eps_nonneg (abs_nonneg _)) (by norm_num)
    _ = 36 * eps5 := by ring

lemma k5cg_py_pair_bound (X : ℝ) (hX : |X| ≤ 6) (j1 j2 : Fin 5) (s c : ℝ)
    (hs : |s| ≤ 1) (hc : |c| ≤ 1) :
    |k5g (k5cgU X j1) * (k5cgU X j1 * s * (k5h (k5cgZ X j1) - k5h (k5cgZ X j2))
        + eps5 * c * (k5cgZ X j1 * k5h (k5cgZ X j1) + k5cgZ X j2 * k5h (k5cgZ X j2)))| ≤ 10440 * eps5 := by
  have hdiff := k5cg_h_diff_le X hX j1 j2
  have hzsum := k5cg_zh_add_bound X hX j1 j2
  have hu := k5cg_abs_u_le X hX j1
  have hpa : |k5cgU X j1 * s * (k5h (k5cgZ X j1) - k5h (k5cgZ X j2))| ≤ 10368 * eps5 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hu hs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := mul_le_mul h1 hdiff (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 8 * 1)
    have h3 : 8 * 1 * (1296 * eps5) = 10368 * eps5 := by ring
    linarith
  have hpb : |eps5 * c * (k5cgZ X j1 * k5h (k5cgZ X j1) + k5cgZ X j2 * k5h (k5cgZ X j2))| ≤ 72 * eps5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg k5cg_eps_nonneg]
    have h1 := mul_le_mul_of_nonneg_left hc k5cg_eps_nonneg
    have h2 := mul_le_mul h1 hzsum (abs_nonneg _) (mul_nonneg k5cg_eps_nonneg (by norm_num : (0 : ℝ) ≤ 1))
    have h3 : eps5 * 1 * 72 = 72 * eps5 := by ring
    linarith
  have hinner : |k5cgU X j1 * s * (k5h (k5cgZ X j1) - k5h (k5cgZ X j2))
      + eps5 * c * (k5cgZ X j1 * k5h (k5cgZ X j1) + k5cgZ X j2 * k5h (k5cgZ X j2))| ≤ 10440 * eps5 := by
    have h := abs_add_le (k5cgU X j1 * s * (k5h (k5cgZ X j1) - k5h (k5cgZ X j2)))
      (eps5 * c * (k5cgZ X j1 * k5h (k5cgZ X j1) + k5cgZ X j2 * k5h (k5cgZ X j2)))
    linarith
  have hg := k5cg_abs_g_le (k5cgU X j1)
  rw [abs_mul]
  have h := mul_le_mul hg hinner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 : 1 * (10440 * eps5) = 10440 * eps5 := by ring
  linarith

lemma k5cg_P1_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgP1 X| ≤ 10440 * eps5 := by
  unfold k5cgP1
  exact k5cg_py_pair_bound X hX 1 4 (Real.sin (ang5 1)) (Real.cos (ang5 1))
    (k5cg_abs_sin_le_one 1) (k5cg_abs_cos_le_one 1)

lemma k5cg_P2_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgP2 X| ≤ 10440 * eps5 := by
  unfold k5cgP2
  exact k5cg_py_pair_bound X hX 2 3 (Real.sin (ang5 2)) (Real.cos (ang5 2))
    (k5cg_abs_sin_le_one 2) (k5cg_abs_cos_le_one 2)

lemma k5cg_gy_bound (X : ℝ) (hX : |X| ≤ 6) : |k5cgGY X| ≤ (1 / 10000000 : ℝ) := by
  rw [k5cg_grady X]
  have hsum : (∑ j : Fin 5, k5g (k5cgU X j) * k5h (k5cgZ X j) *
      (k5cgU X j * Real.sin (ang5 j) + eps5 * k5cgZ X j * Real.cos (ang5 j))) = k5cgPY X :=
    k5cg_sumY_eq X
  rw [hsum, abs_neg, k5cg_PY_eq X]
  have h0 := k5cg_P0_bound X hX
  have h1 := k5cg_P1_bound X hX
  have h2 := k5cg_P2_bound X hX
  have ht1 := abs_add_le (k5cgP0 X + k5cgP1 X) (k5cgP2 X)
  have ht2 := abs_add_le (k5cgP0 X) (k5cgP1 X)
  have hfin : (36 + 10440 + 10440 : ℝ) * eps5 ≤ 1 / 10000000 := by
    unfold eps5; norm_num
  linarith

/-! ## Term bounds used for the numeric anchor estimates -/

lemma k5cg_triA_bound (c u e cl ch ulo uhi el eh : ℝ)
    (hc1 : cl ≤ c) (hc2 : c ≤ ch) (hu1 : ulo ≤ u) (hu2 : u ≤ uhi)
    (he1 : el ≤ e) (he2 : e ≤ eh) (hcl : 0 ≤ cl) (huhi : uhi ≤ 0) (hel : 0 ≤ el) :
    2 * ch * ulo * eh ≤ 2 * c * u * e ∧ 2 * c * u * e ≤ 2 * cl * uhi * el := by
  have hcu := k5cg_mul_bnd_pn c u cl ch ulo uhi hc1 hc2 hu1 hu2 hcl huhi
  have hneg : cl * uhi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcl huhi
  have hw := k5cg_mul_bnd_np (c * u) e (ch * ulo) (cl * uhi) el eh hcu.1 hcu.2 he1 he2 hneg hel
  constructor
  · calc 2 * ch * ulo * eh = 2 * ((ch * ulo) * eh) := by ring
      _ ≤ 2 * ((c * u) * e) := by linarith [hw.1]
      _ = 2 * c * u * e := by ring
  · calc 2 * c * u * e = 2 * ((c * u) * e) := by ring
      _ ≤ 2 * ((cl * uhi) * el) := by linarith [hw.2]
      _ = 2 * cl * uhi * el := by ring

lemma k5cg_triB_bound (c u e cl ch ulo uhi el eh : ℝ)
    (hc1 : cl ≤ c) (hc2 : c ≤ ch) (hu1 : ulo ≤ u) (hu2 : u ≤ uhi)
    (he1 : el ≤ e) (he2 : e ≤ eh) (hch : ch ≤ 0) (huhi : uhi ≤ 0) (hel : 0 ≤ el) :
    2 * ch * uhi * el ≤ 2 * c * u * e ∧ 2 * c * u * e ≤ 2 * cl * ulo * eh := by
  have hcu := k5cg_mul_bnd_nn c u cl ch ulo uhi hc1 hc2 hu1 hu2 hch huhi
  have hpos : 0 ≤ ch * uhi := mul_nonneg_of_nonpos_of_nonpos hch huhi
  have hw := k5cg_mul_bnd_pp (c * u) e (ch * uhi) (cl * ulo) el eh hcu.1 hcu.2 he1 he2 hpos hel
  constructor
  · calc 2 * ch * uhi * el = 2 * ((ch * uhi) * el) := by ring
      _ ≤ 2 * ((c * u) * e) := by linarith [hw.1]
      _ = 2 * c * u * e := by ring
  · calc 2 * c * u * e = 2 * ((c * u) * e) := by ring
      _ ≤ 2 * ((cl * ulo) * eh) := by linarith [hw.2]
      _ = 2 * cl * ulo * eh := by ring

/-! ## Numeric estimate at anchor a1 -/

private lemma k5cg_imain_a1 : |k5cgImain a1x| ≤ (1 / 50000000 : ℝ) := by
  have hc1lo := k5e_c1_lo
  have hc1hi := k5e_c1_hi
  have hc2lo := k5e_c2_lo
  have hc2hi := k5e_c2_hi
  have hu0 : (-3790461 / 1119400 : ℝ) ≤ k5cgU (-10193 / 5597) 0 ∧
      k5cgU (-10193 / 5597) 0 ≤ (-3790461 / 1119400 : ℝ) := by
    have h : k5cgU (-10193 / 5597) 0 = -3790461 / 1119400 := by
      unfold k5cgU r5; rw [cos_ang5_0]; norm_num
    rw [h]; exact ⟨le_rfl, le_rfl⟩
  have hu0eq : k5cgU (-10193 / 5597) 0 = (-3790461 / 1119400 : ℝ) := le_antisymm hu0.2 hu0.1
  have hu1 : (-531941899 / 250000000 : ℝ) ≤ k5cgU (-10193 / 5597) 1 ∧
      k5cgU (-10193 / 5597) 1 ≤ (-2127767593 / 1000000000 : ℝ) := by
    have h : k5cgU (-10193 / 5597) 1 = (-10193 / 5597) * c1v - r5 := by
      unfold k5cgU; rw [cos_ang5_1]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have hu2 : (-5728457 / 62500000 : ℝ) ≤ k5cgU (-10193 / 5597) 2 ∧
      k5cgU (-10193 / 5597) 2 ≤ (-91655309 / 1000000000 : ℝ) := by
    have h : k5cgU (-10193 / 5597) 2 = (-10193 / 5597) * c2v - r5 := by
      unfold k5cgU; rw [cos_ang5_2]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have he0 : (1618642677483 / 500000000000000 : ℝ) ≤ k5g (k5cgU (-10193 / 5597) 0) ∧
      k5g (k5cgU (-10193 / 5597) 0) ≤ (101165202131 / 31250000000000 : ℝ) := by
    have hkg : k5g (k5cgU (-10193 / 5597) 0) =
        Real.exp (-((k5cgU (-10193 / 5597) 0) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    refine k5cg_exp_bracket (q := (k5cgU (-10193 / 5597) 0) ^ 2 / 2)
      (qlo := 2866510049181 / 500000000000) (qhi := 5733020098363 / 1000000000000)
      (elo := 1618642677483 / 500000000000000) (ehi := 101165202131 / 31250000000000)
      ?_ ?_ ?_ ?_ ?_
    · rw [hu0eq]; norm_num
    · rw [hu0eq]; norm_num
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he1 : (51982682128809 / 500000000000000 : ℝ) ≤ k5g (k5cgU (-10193 / 5597) 1) ∧
      k5g (k5cgU (-10193 / 5597) 1) ≤ (51982682460667 / 500000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (-10193 / 5597) 1) =
        Real.exp (-((k5cgU (-10193 / 5597) 1) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    have hsq := k5cg_sq_bounds_neg hu1.1 hu1.2 (by norm_num : (-2127767593 / 1000000000 : ℝ) ≤ 0)
    refine k5cg_exp_bracket (q := (k5cgU (-10193 / 5597) 1) ^ 2 / 2)
      (qlo := 226369746491 / 100000000000) (qhi := 1131848735647 / 500000000000)
      (elo := 51982682128809 / 500000000000000) (ehi := 51982682460667 / 500000000000000)
      ?_ ?_ ?_ ?_ ?_
    · have hq : (226369746491 / 100000000000 : ℝ) ≤
          ((-2127767593 / 1000000000 : ℝ)) ^ 2 / 2 := by norm_num
      nlinarith [hsq.1]
    · have hq : ((-531941899 / 250000000 : ℝ)) ^ 2 / 2 ≤
          (1131848735647 / 500000000000 : ℝ) := by norm_num
      nlinarith [hsq.2]
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he2 : (497904230507503 / 500000000000000 : ℝ) ≤ k5g (k5cgU (-10193 / 5597) 2) ∧
      k5g (k5cgU (-10193 / 5597) 2) ≤ (19916169225797 / 20000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (-10193 / 5597) 2) =
        Real.exp (-((k5cgU (-10193 / 5597) 2) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    have hsq := k5cg_sq_bounds_neg hu2.1 hu2.2 (by norm_num : (-91655309 / 1000000000 : ℝ) ≤ 0)
    refine k5cg_exp_bracket (q := (k5cgU (-10193 / 5597) 2) ^ 2 / 2)
      (qlo := 4200347833 / 1000000000000) (qhi := 4200348109 / 1000000000000)
      (elo := 497904230507503 / 500000000000000) (ehi := 19916169225797 / 20000000000000)
      ?_ ?_ ?_ ?_ ?_
    · have hq : (4200347833 / 1000000000000 : ℝ) ≤
          ((-91655309 / 1000000000 : ℝ)) ^ 2 / 2 := by norm_num
      nlinarith [hsq.1]
    · have hq : ((-5728457 / 62500000 : ℝ)) ^ 2 / 2 ≤
          (4200348109 / 1000000000000 : ℝ) := by norm_num
      nlinarith [hsq.2]
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have hA : (-5480975569 / 500000000000 : ℝ) ≤
      k5cgU (-10193 / 5597) 0 * k5g (k5cgU (-10193 / 5597) 0) := by
    have h := (k5cg_mul_bnd_np (k5cgU (-10193 / 5597) 0) (k5g (k5cgU (-10193 / 5597) 0))
      (-3790461 / 1119400) (-3790461 / 1119400)
      (1618642677483 / 500000000000000) (101165202131 / 31250000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (-3790461 / 1119400 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 1618642677483 / 500000000000000)).1
    have hrat : (-5480975569 / 500000000000 : ℝ) ≤
        (-3790461 / 1119400 : ℝ) * (101165202131 / 31250000000000) := by norm_num
    linarith
  have hA' : k5cgU (-10193 / 5597) 0 * k5g (k5cgU (-10193 / 5597) 0) ≤
      (-1370243421 / 125000000000 : ℝ) := by
    have h := (k5cg_mul_bnd_np (k5cgU (-10193 / 5597) 0) (k5g (k5cgU (-10193 / 5597) 0))
      (-3790461 / 1119400) (-3790461 / 1119400)
      (1618642677483 / 500000000000000) (101165202131 / 31250000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (-3790461 / 1119400 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 1618642677483 / 500000000000000)).2
    have hrat : (-3790461 / 1119400 : ℝ) * (1618642677483 / 500000000000000) ≤
        (-1370243421 / 125000000000 : ℝ) := by norm_num
    linarith
  have hB : (-136717854243 / 1000000000000 : ℝ) ≤
      2 * c1v * k5cgU (-10193 / 5597) 1 * k5g (k5cgU (-10193 / 5597) 1) := by
    have h := (k5cg_triA_bound c1v (k5cgU (-10193 / 5597) 1) (k5g (k5cgU (-10193 / 5597) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-531941899 / 250000000) (-2127767593 / 1000000000)
      (51982682128809 / 500000000000000) (51982682460667 / 500000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-2127767593 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 51982682128809 / 500000000000000)).1
    have hrat : (-136717854243 / 1000000000000 : ℝ) ≤
        2 * (309016995 / 1000000000) * (-531941899 / 250000000) * (51982682460667 / 500000000000000) := by norm_num
    linarith
  have hB' : 2 * c1v * k5cgU (-10193 / 5597) 1 * k5g (k5cgU (-10193 / 5597) 1) ≤
      (-68358926367 / 500000000000 : ℝ) := by
    have h := (k5cg_triA_bound c1v (k5cgU (-10193 / 5597) 1) (k5g (k5cgU (-10193 / 5597) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-531941899 / 250000000) (-2127767593 / 1000000000)
      (51982682128809 / 500000000000000) (51982682460667 / 500000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-2127767593 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 51982682128809 / 500000000000000)).2
    have hrat : 2 * (309016994 / 1000000000) * (-2127767593 / 1000000000) * (51982682128809 / 500000000000000) ≤
        (-68358926367 / 500000000000 : ℝ) := by norm_num
    linarith
  have hC : (147679794021 / 1000000000000 : ℝ) ≤
      2 * c2v * k5cgU (-10193 / 5597) 2 * k5g (k5cgU (-10193 / 5597) 2) := by
    have h := (k5cg_triB_bound c2v (k5cgU (-10193 / 5597) 2) (k5g (k5cgU (-10193 / 5597) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-5728457 / 62500000) (-91655309 / 1000000000)
      (497904230507503 / 500000000000000) (19916169225797 / 20000000000000)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-91655309 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 497904230507503 / 500000000000000)).1
    have hrat : (147679794021 / 1000000000000 : ℝ) ≤
        2 * (-809016994 / 1000000000) * (-91655309 / 1000000000) * (497904230507503 / 500000000000000) := by norm_num
    linarith
  have hC' : 2 * c2v * k5cgU (-10193 / 5597) 2 * k5g (k5cgU (-10193 / 5597) 2) ≤
      (147679799079 / 1000000000000 : ℝ) := by
    have h := (k5cg_triB_bound c2v (k5cgU (-10193 / 5597) 2) (k5g (k5cgU (-10193 / 5597) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-5728457 / 62500000) (-91655309 / 1000000000)
      (497904230507503 / 500000000000000) (19916169225797 / 20000000000000)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-91655309 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 497904230507503 / 500000000000000)).2
    have hrat : 2 * (-809016995 / 1000000000) * (-5728457 / 62500000) * (19916169225797 / 20000000000000) ≤
        (147679799079 / 1000000000000 : ℝ) := by norm_num
    linarith
  unfold k5cgImain a1x
  rw [cos_ang5_1, cos_ang5_2, abs_neg]
  have hsumlo : (-1 / 50000000 : ℝ) ≤
      (-5480975569 / 500000000000) + (-136717854243 / 1000000000000) + (147679794021 / 1000000000000) := by norm_num
  have hsumhi : (-1370243421 / 125000000000) + (-68358926367 / 500000000000) + (147679799079 / 1000000000000) ≤
      (1 / 50000000 : ℝ) := by norm_num
  exact abs_le.mpr ⟨by linarith [hA, hA', hB, hB', hC, hC', hsumlo],
    by linarith [hA, hA', hB, hB', hC, hC', hsumhi]⟩

private lemma k5cg_gx_bound_a1 : |k5cgGX a1x| ≤ (11 / 50000000 : ℝ) := by
  rw [k5cg_gradx_decomp a1x]
  have hI := k5cg_imain_a1
  have hR := k5cg_rx_bound a1x (by norm_num [a1x])
  exact le_trans (abs_add_le _ _) (by linarith)

/-! ## Numeric estimate at anchor a3 -/

private lemma k5cg_imain_a3 : |k5cgImain a3x| ≤ (1 / 50000000 : ℝ) := by
  have hc1lo := k5e_c1_lo
  have hc1hi := k5e_c1_hi
  have hc2lo := k5e_c2_lo
  have hc2hi := k5e_c2_hi
  have hu0 : (192811 / 538600 : ℝ) ≤ k5cgU (25893 / 13465) 0 ∧
      k5cgU (25893 / 13465) 0 ≤ (192811 / 538600 : ℝ) := by
    have h : k5cgU (25893 / 13465) 0 = 192811 / 538600 := by
      unfold k5cgU r5; rw [cos_ang5_0]; norm_num
    rw [h]; exact ⟨le_rfl, le_rfl⟩
  have hu0eq : k5cgU (25893 / 13465) 0 = (192811 / 538600 : ℝ) := le_antisymm hu0.2 hu0.1
  have hu1 : (-242691199 / 250000000 : ℝ) ≤ k5cgU (25893 / 13465) 1 ∧
      k5cgU (25893 / 13465) 1 ≤ (-970764793 / 1000000000 : ℝ) := by
    have h : k5cgU (25893 / 13465) 1 = (25893 / 13465) * c1v - r5 := by
      unfold k5cgU; rw [cos_ang5_1]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have hu2 : (-1560363983 / 500000000 : ℝ) ≤ k5cgU (25893 / 13465) 2 ∧
      k5cgU (25893 / 13465) 2 ≤ (-3120727963 / 1000000000 : ℝ) := by
    have h : k5cgU (25893 / 13465) 2 = (25893 / 13465) * c2v - r5 := by
      unfold k5cgU; rw [cos_ang5_2]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have he0 : (7327601163479 / 7812500000000 : ℝ) ≤ k5g (k5cgU (25893 / 13465) 0) ∧
      k5g (k5cgU (25893 / 13465) 0) ≤ (937932948926251 / 1000000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (25893 / 13465) 0) =
        Real.exp (-((k5cgU (25893 / 13465) 0) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    refine k5cg_exp_bracket (q := (k5cgU (25893 / 13465) 0) ^ 2 / 2)
      (qlo := 1001200243 / 15625000000) (qhi := 64076815553 / 1000000000000)
      (elo := 7327601163479 / 7812500000000) (ehi := 937932948926251 / 1000000000000000)
      ?_ ?_ ?_ ?_ ?_
    · rw [hu0eq]; norm_num
    · rw [hu0eq]; norm_num
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he1 : (312128809585423 / 500000000000000 : ℝ) ≤ k5g (k5cgU (25893 / 13465) 1) ∧
      k5g (k5cgU (25893 / 13465) 1) ≤ (62425762098931 / 100000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (25893 / 13465) 1) =
        Real.exp (-((k5cgU (25893 / 13465) 1) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    have hsq := k5cg_sq_bounds_neg hu1.1 hu1.2 (by norm_num : (-970764793 / 1000000000 : ℝ) ≤ 0)
    refine k5cg_exp_bracket (q := (k5cgU (25893 / 13465) 1) ^ 2 / 2)
      (qlo := 14724754427 / 31250000000) (qhi := 471192144577 / 1000000000000)
      (elo := 312128809585423 / 500000000000000) (ehi := 62425762098931 / 100000000000000)
      ?_ ?_ ?_ ?_ ?_
    · have hq : (14724754427 / 31250000000 : ℝ) ≤
          ((-970764793 / 1000000000 : ℝ)) ^ 2 / 2 := by norm_num
      nlinarith [hsq.1]
    · have hq : ((-242691199 / 250000000 : ℝ)) ^ 2 / 2 ≤
          (471192144577 / 1000000000000 : ℝ) := by norm_num
      nlinarith [hsq.2]
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he2 : (959677698361 / 125000000000000 : ℝ) ≤ k5g (k5cgU (25893 / 13465) 2) ∧
      k5g (k5cgU (25893 / 13465) 2) ≤ (1535484333711 / 200000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (25893 / 13465) 2) =
        Real.exp (-((k5cgU (25893 / 13465) 2) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    have hsq := k5cg_sq_bounds_neg hu2.1 hu2.2 (by norm_num : (-3120727963 / 1000000000 : ℝ) ≤ 0)
    refine k5cg_exp_bracket (q := (k5cgU (25893 / 13465) 2) ^ 2 / 2)
      (qlo := 194778860381 / 40000000000) (qhi := 608683939861 / 125000000000)
      (elo := 959677698361 / 125000000000000) (ehi := 1535484333711 / 200000000000000)
      ?_ ?_ ?_ ?_ ?_
    · have hq : (194778860381 / 40000000000 : ℝ) ≤
          ((-3120727963 / 1000000000 : ℝ)) ^ 2 / 2 := by norm_num
      nlinarith [hsq.1]
    · have hq : ((-1560363983 / 500000000 : ℝ)) ^ 2 / 2 ≤
          (608683939861 / 125000000000 : ℝ) := by norm_num
      nlinarith [hsq.2]
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have hA : (335766412579 / 1000000000000 : ℝ) ≤
      k5cgU (25893 / 13465) 0 * k5g (k5cgU (25893 / 13465) 0) := by
    have h := (k5cg_mul_bnd_pp (k5cgU (25893 / 13465) 0) (k5g (k5cgU (25893 / 13465) 0))
      (192811 / 538600) (192811 / 538600)
      (7327601163479 / 7812500000000) (937932948926251 / 1000000000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (0 : ℝ) ≤ 192811 / 538600)
      (by norm_num : (0 : ℝ) ≤ 7327601163479 / 7812500000000)).1
    have hrat : (335766412579 / 1000000000000 : ℝ) ≤
        (192811 / 538600 : ℝ) * (7327601163479 / 7812500000000) := by norm_num
    linarith
  have hA' : k5cgU (25893 / 13465) 0 * k5g (k5cgU (25893 / 13465) 0) ≤
      (16788320629 / 50000000000 : ℝ) := by
    have h := (k5cg_mul_bnd_pp (k5cgU (25893 / 13465) 0) (k5g (k5cgU (25893 / 13465) 0))
      (192811 / 538600) (192811 / 538600)
      (7327601163479 / 7812500000000) (937932948926251 / 1000000000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (0 : ℝ) ≤ 192811 / 538600)
      (by norm_num : (0 : ℝ) ≤ 7327601163479 / 7812500000000)).2
    have hrat : (192811 / 538600 : ℝ) * (937932948926251 / 1000000000000000) ≤
        (16788320629 / 50000000000 : ℝ) := by norm_num
    linarith
  have hB : (-187266561621 / 500000000000 : ℝ) ≤
      2 * c1v * k5cgU (25893 / 13465) 1 * k5g (k5cgU (25893 / 13465) 1) := by
    have h := (k5cg_triA_bound c1v (k5cgU (25893 / 13465) 1) (k5g (k5cgU (25893 / 13465) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-242691199 / 250000000) (-970764793 / 1000000000)
      (312128809585423 / 500000000000000) (62425762098931 / 100000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-970764793 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 312128809585423 / 500000000000000)).1
    have hrat : (-187266561621 / 500000000000 : ℝ) ≤
        2 * (309016995 / 1000000000) * (-242691199 / 250000000) * (62425762098931 / 100000000000000) := by norm_num
    linarith
  have hB' : 2 * c1v * k5cgU (25893 / 13465) 1 * k5g (k5cgU (25893 / 13465) 1) ≤
      (-18726655989 / 50000000000 : ℝ) := by
    have h := (k5cg_triA_bound c1v (k5cgU (25893 / 13465) 1) (k5g (k5cgU (25893 / 13465) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-242691199 / 250000000) (-970764793 / 1000000000)
      (312128809585423 / 500000000000000) (62425762098931 / 100000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-970764793 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 312128809585423 / 500000000000000)).2
    have hrat : 2 * (309016994 / 1000000000) * (-970764793 / 1000000000) * (312128809585423 / 500000000000000) ≤
        (-18726655989 / 50000000000 : ℝ) := by norm_num
    linarith
  have hC : (38766709687 / 1000000000000 : ℝ) ≤
      2 * c2v * k5cgU (25893 / 13465) 2 * k5g (k5cgU (25893 / 13465) 2) := by
    have h := (k5cg_triB_bound c2v (k5cgU (25893 / 13465) 2) (k5g (k5cgU (25893 / 13465) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-1560363983 / 500000000) (-3120727963 / 1000000000)
      (959677698361 / 125000000000000) (1535484333711 / 200000000000000)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-3120727963 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 959677698361 / 125000000000000)).1
    have hrat : (38766709687 / 1000000000000 : ℝ) ≤
        2 * (-809016994 / 1000000000) * (-3120727963 / 1000000000) * (959677698361 / 125000000000000) := by norm_num
    linarith
  have hC' : 2 * c2v * k5cgU (25893 / 13465) 2 * k5g (k5cgU (25893 / 13465) 2) ≤
      (7753342037 / 200000000000 : ℝ) := by
    have h := (k5cg_triB_bound c2v (k5cgU (25893 / 13465) 2) (k5g (k5cgU (25893 / 13465) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-1560363983 / 500000000) (-3120727963 / 1000000000)
      (959677698361 / 125000000000000) (1535484333711 / 200000000000000)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-3120727963 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 959677698361 / 125000000000000)).2
    have hrat : 2 * (-809016995 / 1000000000) * (-1560363983 / 500000000) * (1535484333711 / 200000000000000) ≤
        (7753342037 / 200000000000 : ℝ) := by norm_num
    linarith
  unfold k5cgImain a3x
  rw [cos_ang5_1, cos_ang5_2, abs_neg]
  have hsumlo : (-1 / 50000000 : ℝ) ≤
      (335766412579 / 1000000000000) + (-187266561621 / 500000000000) + (38766709687 / 1000000000000) := by norm_num
  have hsumhi : (16788320629 / 50000000000) + (-18726655989 / 50000000000) + (7753342037 / 200000000000) ≤
      (1 / 50000000 : ℝ) := by norm_num
  exact abs_le.mpr ⟨by linarith [hA, hA', hB, hB', hC, hC', hsumlo],
    by linarith [hA, hA', hB, hB', hC, hC', hsumhi]⟩

private lemma k5cg_gx_bound_a3 : |k5cgGX a3x| ≤ (11 / 50000000 : ℝ) := by
  rw [k5cg_gradx_decomp a3x]
  have hI := k5cg_imain_a3
  have hR := k5cg_rx_bound a3x (by norm_num [a3x])
  exact le_trans (abs_add_le _ _) (by linarith)

theorem k5_grad1 :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a1v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 150 : ℝ) * (1 / 1000) / 6 := by
  rw [Fin.sum_univ_two]
  have h0 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a1v j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGX a1x := rfl
  have h1 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a1v j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGY a1x := rfl
  rw [h0, h1]
  have hx : |k5cgGX a1x| ≤ (11 / 50000000 : ℝ) := k5cg_gx_bound_a1
  have hy : |k5cgGY a1x| ≤ (1 / 10000000 : ℝ) := k5cg_gy_bound a1x (by norm_num [a1x])
  have hx2 : (k5cgGX a1x) ^ 2 ≤ (11 / 50000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hx
  have hy2 : (k5cgGY a1x) ^ 2 ≤ (1 / 10000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hy
  have hsum : (k5cgGX a1x) ^ 2 + (k5cgGY a1x) ^ 2 ≤
      (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by linarith
  have hlt : (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 <
      ((1 / 150 : ℝ) * (1 / 1000) / 6) ^ 2 := by norm_num
  have hnn : (0 : ℝ) ≤ (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by positivity
  have hsq := Real.sqrt_lt_sqrt hnn hlt
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 150 : ℝ) * (1 / 1000) / 6)] at hsq
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsum) hsq

theorem k5_grad3 :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a3v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 150 : ℝ) * (1 / 1000) / 6 := by
  rw [Fin.sum_univ_two]
  have h0 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a3v j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGX a3x := rfl
  have h1 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a3v j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGY a3x := rfl
  rw [h0, h1]
  have hx : |k5cgGX a3x| ≤ (11 / 50000000 : ℝ) := k5cg_gx_bound_a3
  have hy : |k5cgGY a3x| ≤ (1 / 10000000 : ℝ) := k5cg_gy_bound a3x (by norm_num [a3x])
  have hx2 : (k5cgGX a3x) ^ 2 ≤ (11 / 50000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hx
  have hy2 : (k5cgGY a3x) ^ 2 ≤ (1 / 10000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hy
  have hsum : (k5cgGX a3x) ^ 2 + (k5cgGY a3x) ^ 2 ≤
      (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by linarith
  have hlt : (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 <
      ((1 / 150 : ℝ) * (1 / 1000) / 6) ^ 2 := by norm_num
  have hnn : (0 : ℝ) ≤ (11 / 50000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by positivity
  have hsq := Real.sqrt_lt_sqrt hnn hlt
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 150 : ℝ) * (1 / 1000) / 6)] at hsq
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsum) hsq

/-! ## Numeric estimate at anchor a2 -/

private lemma k5cg_imain_a2 : |k5cgImain a2x| ≤ (1 / 100000 : ℝ) := by
  have hc1lo := k5e_c1_lo
  have hc1hi := k5e_c1_hi
  have hc2lo := k5e_c2_lo
  have hc2hi := k5e_c2_hi
  have hu0 : (2341717 / 678200 : ℝ) ≤ k5cgU (34031 / 6782) 0 ∧
      k5cgU (34031 / 6782) 0 ≤ (2341717 / 678200 : ℝ) := by
    have h : k5cgU (34031 / 6782) 0 = 2341717 / 678200 := by
      unfold k5cgU r5; rw [cos_ang5_0]; norm_num
    rw [h]; exact ⟨le_rfl, le_rfl⟩
  have hu0eq : k5cgU (34031 / 6782) 0 = (2341717 / 678200 : ℝ) := le_antisymm hu0.2 hu0.1
  have hu1 : (-1800219 / 125000000 : ℝ) ≤ k5cgU (34031 / 6782) 1 ∧
      k5cgU (34031 / 6782) 1 ≤ (-7200873 / 500000000 : ℝ) := by
    have h : k5cgU (34031 / 6782) 1 = (34031 / 6782) * c1v - r5 := by
      unfold k5cgU; rw [cos_ang5_1]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have hu2 : (-5624518927 / 1000000000 : ℝ) ≤ k5cgU (34031 / 6782) 2 ∧
      k5cgU (34031 / 6782) 2 ≤ (-5624518921 / 1000000000 : ℝ) := by
    have h : k5cgU (34031 / 6782) 2 = (34031 / 6782) * c2v - r5 := by
      unfold k5cgU; rw [cos_ang5_2]
    rw [h]; unfold r5
    constructor <;> nlinarith
  have he0 : (2577186706371 / 1000000000000000 : ℝ) ≤ k5g (k5cgU (34031 / 6782) 0) ∧
      k5g (k5cgU (34031 / 6782) 0) ≤ (515438031301 / 200000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (34031 / 6782) 0) =
        Real.exp (-((k5cgU (34031 / 6782) 0) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    refine k5cg_exp_bracket (q := (k5cgU (34031 / 6782) 0) ^ 2 / 2)
      (qlo := 5961056675959 / 1000000000000) (qhi := 149026416899 / 25000000000)
      (elo := 2577186706371 / 1000000000000000) (ehi := 515438031301 / 200000000000000)
      ?_ ?_ ?_ ?_ ?_
    · rw [hu0eq]; norm_num
    · rw [hu0eq]; norm_num
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he1 : (999896300146201 / 1000000000000000 : ℝ) ≤ k5g (k5cgU (34031 / 6782) 1) ∧
      k5g (k5cgU (34031 / 6782) 1) ≤ (999896300234193 / 1000000000000000 : ℝ) := by
    have hkg : k5g (k5cgU (34031 / 6782) 1) =
        Real.exp (-((k5cgU (34031 / 6782) 1) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    rw [hkg]
    have hsq := k5cg_sq_bounds_neg hu1.1 hu1.2 (by norm_num : (-7200873 / 500000000 : ℝ) ≤ 0)
    refine k5cg_exp_bracket (q := (k5cgU (34031 / 6782) 1) ^ 2 / 2)
      (qlo := 103705143 / 1000000000000) (qhi := 103705231 / 1000000000000)
      (elo := 999896300146201 / 1000000000000000) (ehi := 999896300234193 / 1000000000000000)
      ?_ ?_ ?_ ?_ ?_
    · have hq : (103705143 / 1000000000000 : ℝ) ≤
          ((-7200873 / 500000000 : ℝ)) ^ 2 / 2 := by norm_num
      nlinarith [hsq.1]
    · have hq : ((-1800219 / 125000000 : ℝ)) ^ 2 / 2 ≤
          (103705231 / 1000000000000 : ℝ) := by norm_num
      nlinarith [hsq.2]
    · norm_num
    · norm_num [T5]
    · norm_num [T5]
  have he2 : 0 ≤ k5g (k5cgU (34031 / 6782) 2) ∧
      k5g (k5cgU (34031 / 6782) 2) ≤ (1 / 2000000 : ℝ) := by
    have hkg : k5g (k5cgU (34031 / 6782) 2) =
        Real.exp (-((k5cgU (34031 / 6782) 2) ^ 2 / 2)) := by
      unfold k5g; congr 1; ring
    have hsq := k5cg_sq_bounds_neg hu2.1 hu2.2 (by norm_num : (-5624518921 / 1000000000 : ℝ) ≤ 0)
    have hq : (79 / 5 : ℝ) ≤ (k5cgU (34031 / 6782) 2) ^ 2 / 2 := by
      have h1 : ((-5624518921 / 1000000000 : ℝ)) ^ 2 / 2 ≤
          (k5cgU (34031 / 6782) 2) ^ 2 / 2 := by linarith [hsq.1]
      have h2 : (79 / 5 : ℝ) ≤ ((-5624518921 / 1000000000 : ℝ)) ^ 2 / 2 := by norm_num
      linarith
    have h158 := k5cg_exp_neg_le_inv_pow100 (79 / 5) (by norm_num : (0 : ℝ) ≤ 79 / 5)
    constructor
    · rw [hkg]; exact (Real.exp_pos _).le
    · rw [hkg]
      have hstep : Real.exp (-((k5cgU (34031 / 6782) 2) ^ 2 / 2)) ≤ Real.exp (-(79 / 5 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : ((1 + (79 / 5 : ℝ) / 100) ^ 100)⁻¹ ≤ (1 / 2000000 : ℝ) := by norm_num
      exact le_trans (le_trans hstep h158) h3
  have hA : (2224654203 / 250000000000 : ℝ) ≤
      k5cgU (34031 / 6782) 0 * k5g (k5cgU (34031 / 6782) 0) := by
    have h := (k5cg_mul_bnd_pp (k5cgU (34031 / 6782) 0) (k5g (k5cgU (34031 / 6782) 0))
      (2341717 / 678200) (2341717 / 678200)
      (2577186706371 / 1000000000000000) (515438031301 / 200000000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (0 : ℝ) ≤ 2341717 / 678200)
      (by norm_num : (0 : ℝ) ≤ 2577186706371 / 1000000000000000)).1
    have hrat : (2224654203 / 250000000000 : ℝ) ≤
        (2341717 / 678200 : ℝ) * (2577186706371 / 1000000000000000) := by norm_num
    linarith
  have hA' : k5cgU (34031 / 6782) 0 * k5g (k5cgU (34031 / 6782) 0) ≤
      (4449314363 / 500000000000 : ℝ) := by
    have h := (k5cg_mul_bnd_pp (k5cgU (34031 / 6782) 0) (k5g (k5cgU (34031 / 6782) 0))
      (2341717 / 678200) (2341717 / 678200)
      (2577186706371 / 1000000000000000) (515438031301 / 200000000000000)
      hu0.1 hu0.2 he0.1 he0.2
      (by norm_num : (0 : ℝ) ≤ 2341717 / 678200)
      (by norm_num : (0 : ℝ) ≤ 2577186706371 / 1000000000000000)).2
    have hrat : (2341717 / 678200 : ℝ) * (515438031301 / 200000000000000) ≤
        (4449314363 / 500000000000 : ℝ) := by norm_num
    linarith
  have hB : (-2224962311 / 250000000000 : ℝ) ≤
      2 * c1v * k5cgU (34031 / 6782) 1 * k5g (k5cgU (34031 / 6782) 1) := by
    have h := (k5cg_triA_bound c1v (k5cgU (34031 / 6782) 1) (k5g (k5cgU (34031 / 6782) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-1800219 / 125000000) (-7200873 / 500000000)
      (999896300146201 / 1000000000000000) (999896300234193 / 1000000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-7200873 / 500000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 999896300146201 / 1000000000000000)).1
    have hrat : (-2224962311 / 250000000000 : ℝ) ≤
        2 * (309016995 / 1000000000) * (-1800219 / 125000000) * (999896300234193 / 1000000000000000) := by norm_num
    linarith
  have hB' : 2 * c1v * k5cgU (34031 / 6782) 1 * k5g (k5cgU (34031 / 6782) 1) ≤
      (-4449922753 / 500000000000 : ℝ) := by
    have h := (k5cg_triA_bound c1v (k5cgU (34031 / 6782) 1) (k5g (k5cgU (34031 / 6782) 1))
      (309016994 / 1000000000) (309016995 / 1000000000)
      (-1800219 / 125000000) (-7200873 / 500000000)
      (999896300146201 / 1000000000000000) (999896300234193 / 1000000000000000)
      hc1lo hc1hi hu1.1 hu1.2 he1.1 he1.2
      (by norm_num : (0 : ℝ) ≤ 309016994 / 1000000000)
      (by norm_num : (-7200873 / 500000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 999896300146201 / 1000000000000000)).2
    have hrat : 2 * (309016994 / 1000000000) * (-7200873 / 500000000) * (999896300146201 / 1000000000000000) ≤
        (-4449922753 / 500000000000 : ℝ) := by norm_num
    linarith
  have hC : (0 : ℝ) ≤
      2 * c2v * k5cgU (34031 / 6782) 2 * k5g (k5cgU (34031 / 6782) 2) := by
    have h := (k5cg_triB_bound c2v (k5cgU (34031 / 6782) 2) (k5g (k5cgU (34031 / 6782) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-5624518927 / 1000000000) (-5624518921 / 1000000000)
      (0 : ℝ) (1 / 2000000 : ℝ)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-5624518921 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 0)).1
    have hrat : (0 : ℝ) ≤
        2 * (-809016994 / 1000000000) * (-5624518921 / 1000000000) * (0 : ℝ) := by norm_num
    linarith
  have hC' : 2 * c2v * k5cgU (34031 / 6782) 2 * k5g (k5cgU (34031 / 6782) 2) ≤
      (1137583 / 250000000000 : ℝ) := by
    have h := (k5cg_triB_bound c2v (k5cgU (34031 / 6782) 2) (k5g (k5cgU (34031 / 6782) 2))
      (-809016995 / 1000000000) (-809016994 / 1000000000)
      (-5624518927 / 1000000000) (-5624518921 / 1000000000)
      (0 : ℝ) (1 / 2000000 : ℝ)
      hc2lo hc2hi hu2.1 hu2.2 he2.1 he2.2
      (by norm_num : (-809016994 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (-5624518921 / 1000000000 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 0)).2
    have hrat : 2 * (-809016995 / 1000000000) * (-5624518927 / 1000000000) * (1 / 2000000 : ℝ) ≤
        (1137583 / 250000000000 : ℝ) := by norm_num
    linarith
  unfold k5cgImain a2x
  rw [cos_ang5_1, cos_ang5_2, abs_neg]
  have hsumlo : (-1 / 100000 : ℝ) ≤
      (2224654203 / 250000000000) + (-2224962311 / 250000000000) + (0 : ℝ) := by norm_num
  have hsumhi : (4449314363 / 500000000000) + (-4449922753 / 500000000000) + (1137583 / 250000000000 : ℝ) ≤
      (1 / 100000 : ℝ) := by norm_num
  exact abs_le.mpr ⟨by linarith [hA, hA', hB, hB', hC, hC', hsumlo],
    by linarith [hA, hA', hB, hB', hC, hC', hsumhi]⟩

private lemma k5cg_gx_bound_a2 : |k5cgGX a2x| ≤ (21 / 2000000 : ℝ) := by
  rw [k5cg_gradx_decomp a2x]
  have hI := k5cg_imain_a2
  have hR := k5cg_rx_bound a2x (by norm_num [a2x])
  exact le_trans (abs_add_le _ _) (by linarith)

theorem k5_grad2 :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a2v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 25 : ℝ) * (1 / 100) / 6 := by
  rw [Fin.sum_univ_two]
  have h0 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a2v j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGX a2x := rfl
  have h1 : deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
      a2v j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = k5cgGY a2x := rfl
  rw [h0, h1]
  have hx : |k5cgGX a2x| ≤ (21 / 2000000 : ℝ) := k5cg_gx_bound_a2
  have hy : |k5cgGY a2x| ≤ (1 / 10000000 : ℝ) := k5cg_gy_bound a2x (by norm_num [a2x])
  have hx2 : (k5cgGX a2x) ^ 2 ≤ (21 / 2000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hx
  have hy2 : (k5cgGY a2x) ^ 2 ≤ (1 / 10000000 : ℝ) ^ 2 := k5_sq_le_abs _ _ hy
  have hsum : (k5cgGX a2x) ^ 2 + (k5cgGY a2x) ^ 2 ≤
      (21 / 2000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by linarith
  have hlt : (21 / 2000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 <
      ((1 / 25 : ℝ) * (1 / 100) / 6) ^ 2 := by norm_num
  have hnn : (0 : ℝ) ≤ (21 / 2000000 : ℝ) ^ 2 + (1 / 10000000 : ℝ) ^ 2 := by positivity
  have hsq := Real.sqrt_lt_sqrt hnn hlt
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 25 : ℝ) * (1 / 100) / 6)] at hsq
  exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsum) hsq

end GmmDirectSum
