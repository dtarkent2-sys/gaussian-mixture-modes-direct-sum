module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Seed2Dk5

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 50000000

namespace GmmDirectSum

lemma k5c_ball_coords (x : Vec 2) (X R : ℝ) (hR : 0 ≤ R)
    (h : (x 0 - X) ^ 2 + (x 1) ^ 2 ≤ R ^ 2) :
    |x 0 - X| ≤ R ∧ |x 1| ≤ R := by
  constructor
  · apply k5_abs_le_sq _ _ hR
    nlinarith [sq_nonneg (x 1)]
  · apply k5_abs_le_sq _ _ hR
    nlinarith [sq_nonneg (x 0 - X)]

lemma k5c_abs_lb_le (u ua d t : ℝ) (h : |u - ua| ≤ d) (hua : ua ≤ -t) :
    t - d ≤ |u| := by
  have h1 : u - ua ≤ d := (abs_le.mp h).2
  have h2 : u ≤ ua + d := by linarith
  have h3 : -u ≥ t - d := by linarith
  have h4 : -u ≤ |u| := neg_le_abs u
  linarith

lemma k5c_abs_lb_ge (u ua d t : ℝ) (h : |u - ua| ≤ d) (hua : t ≤ ua) :
    t - d ≤ |u| := by
  have h1 : -(d) ≤ u - ua := (abs_le.mp h).1
  have h2 : u ≥ t - d := by linarith
  have h3 : u ≤ |u| := le_abs_self u
  linarith

lemma k5c_abs_ub (u ua d c : ℝ) (h : |u - ua| ≤ d) (hua : |ua| ≤ c) :
    |u| ≤ c + d := by
  have h1 := abs_add_le (u - ua) ua
  have he : (u - ua) + ua = u := by ring
  rw [he] at h1
  linarith

lemma k5c_lb_le_sub (u ua tlo d : ℝ) (h : |u - ua| ≤ d) (hua : ua ≤ -(tlo + d)) :
    tlo ≤ |u| := by
  have := k5c_abs_lb_le u ua d (tlo + d) h hua
  linarith

lemma k5c_lb_ge_sub (u ua tlo d : ℝ) (h : |u - ua| ≤ d) (hua : tlo + d ≤ ua) :
    tlo ≤ |u| := by
  have := k5c_abs_lb_ge u ua d (tlo + d) h hua
  linarith

lemma k5c_ub_sub (u ua tup d : ℝ) (h : |u - ua| ≤ d) (hua : |ua| ≤ tup - d) :
    |u| ≤ tup := by
  have := k5c_abs_ub u ua d (tup - d) h hua
  linarith

lemma k5c_combine {A B D : ℝ} (c cp tgt : ℝ) (hA : A ≤ -c * D) (hB : B ≤ cp * D)
    (hD : 0 ≤ D) (hc : -c + cp ≤ tgt) : A + B ≤ tgt * D := by
  have h1 := mul_le_mul_of_nonneg_right hc hD
  have h2 : -c * D + cp * D = (-c + cp) * D := by ring
  linarith [hA, hB, h1, h2]

lemma k5c_u_perturb (j : Fin 5) (x : Vec 2) (X R : ℝ)
    (h0 : |x 0 - X| ≤ R) (h1 : |x 1| ≤ R) :
    |(dot2 (n5 j) x - r5) - (Real.cos (ang5 j) * X - r5)| ≤ 2 * R := by
  have hR : 0 ≤ R := le_trans (abs_nonneg _) h0
  have hc : |Real.cos (ang5 j)| ≤ 1 := Real.abs_cos_le_one (ang5 j)
  have hs : |Real.sin (ang5 j)| ≤ 1 := Real.abs_sin_le_one (ang5 j)
  unfold dot2
  rw [n5_0, n5_1]
  have heq : Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1 - r5
      - (Real.cos (ang5 j) * X - r5)
      = Real.cos (ang5 j) * (x 0 - X) + Real.sin (ang5 j) * x 1 := by ring
  rw [heq]
  calc |Real.cos (ang5 j) * (x 0 - X) + Real.sin (ang5 j) * x 1|
      ≤ |Real.cos (ang5 j) * (x 0 - X)| + |Real.sin (ang5 j) * x 1| := abs_add_le _ _
    _ = |Real.cos (ang5 j)| * |x 0 - X| + |Real.sin (ang5 j)| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * R + 1 * R := by
        apply add_le_add
        · exact mul_le_mul hc h0 (abs_nonneg _) (by norm_num)
        · exact mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
    _ = 2 * R := by ring

lemma k5c_z_bound (j : Fin 5) (x : Vec 2) (h0 : |x 0| ≤ 6) (h1 : |x 1| ≤ 1) :
    |dot2 (t5 j) x - s5| ≤ 40 := by
  have hc : |Real.cos (ang5 j)| ≤ 1 := Real.abs_cos_le_one (ang5 j)
  have hs : |Real.sin (ang5 j)| ≤ 1 := Real.abs_sin_le_one (ang5 j)
  unfold dot2
  rw [t5_0, t5_1]
  have hA : |-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1| ≤ 7 := by
    calc |-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1|
        ≤ |-Real.sin (ang5 j) * x 0| + |Real.cos (ang5 j) * x 1| := abs_add_le _ _
      _ = |Real.sin (ang5 j)| * |x 0| + |Real.cos (ang5 j)| * |x 1| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ 1 * 6 + 1 * 1 := by
          apply add_le_add
          · exact mul_le_mul hs h0 (abs_nonneg _) (by norm_num)
          · exact mul_le_mul hc h1 (abs_nonneg _) (by norm_num)
      _ = 7 := by norm_num
  have htri := abs_sub_le (-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1) 0 s5
  have hs5 : |s5| = 30 := by unfold s5; norm_num
  have h2 : |(-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1) - s5|
      ≤ |-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1| + 30 := by
    have h3 : |(-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1) - s5|
        ≤ |(-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1) - 0| + |0 - s5| := htri
    have h4 : |(-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1) - 0|
        = |(-Real.sin (ang5 j) * x 0 + Real.cos (ang5 j) * x 1)| := by ring_nf
    have h5 : |(0:ℝ) - s5| = 30 := by rw [zero_sub, abs_neg, hs5]
    linarith
  linarith

lemma k5c_u_bound (j : Fin 5) (x : Vec 2) (h0 : |x 0| ≤ 6) (h1 : |x 1| ≤ 1) :
    |dot2 (n5 j) x - r5| ≤ 10 := by
  have hc : |Real.cos (ang5 j)| ≤ 1 := Real.abs_cos_le_one (ang5 j)
  have hs : |Real.sin (ang5 j)| ≤ 1 := Real.abs_sin_le_one (ang5 j)
  unfold dot2
  rw [n5_0, n5_1]
  have hA : |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1| ≤ 7 := by
    calc |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1|
        ≤ |Real.cos (ang5 j) * x 0| + |Real.sin (ang5 j) * x 1| := abs_add_le _ _
      _ = |Real.cos (ang5 j)| * |x 0| + |Real.sin (ang5 j)| * |x 1| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 6 + 1 * 1 := by
          apply add_le_add
          · exact mul_le_mul hc h0 (abs_nonneg _) (by norm_num)
          · exact mul_le_mul hs h1 (abs_nonneg _) (by norm_num)
      _ = 7 := by norm_num
  have htri := abs_sub_le (Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1) 0 r5
  have hr5 : |r5| = 313 / 200 := by unfold r5; norm_num
  have h3 : |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1 - r5|
      ≤ |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1| + 313/200 := by
    have h4 : |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1 - 0|
        = |Real.cos (ang5 j) * x 0 + Real.sin (ang5 j) * x 1| := by ring_nf
    have h5 : |(0:ℝ) - r5| = 313/200 := by rw [zero_sub, abs_neg, hr5]
    linarith
  linarith

lemma k5c_dot_sq_le (j : Fin 5) (w : Vec 2) :
    (dot2 (n5 j) w) ^ 2 ≤ distSq w (0 : Vec 2) := by
  rw [k5_distSq_zero]
  unfold dot2
  rw [n5_0, n5_1]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  nlinarith [sq_nonneg (Real.sin (ang5 j) * w 0 - Real.cos (ang5 j) * w 1), hcs]

lemma k5c_tdot_sq_le (j : Fin 5) (w : Vec 2) :
    (dot2 (t5 j) w) ^ 2 ≤ distSq w (0 : Vec 2) := by
  rw [k5_distSq_zero]
  unfold dot2
  rw [t5_0, t5_1]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  nlinarith [sq_nonneg (Real.cos (ang5 j) * w 0 + Real.sin (ang5 j) * w 1), hcs]

lemma k5c_ab_le (j : Fin 5) (w : Vec 2) :
    |dot2 (n5 j) w * dot2 (t5 j) w| ≤ distSq w (0 : Vec 2) := by
  have ha := k5c_dot_sq_le j w
  have hb := k5c_tdot_sq_le j w
  have hD : 0 ≤ distSq w (0 : Vec 2) := by
    rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hprod : (dot2 (n5 j) w * dot2 (t5 j) w) ^ 2 ≤ (distSq w (0 : Vec 2)) ^ 2 := by
    have h1 : (dot2 (n5 j) w) ^ 2 * (dot2 (t5 j) w) ^ 2
        ≤ (distSq w (0 : Vec 2)) * (distSq w (0 : Vec 2)) :=
      mul_le_mul ha hb (sq_nonneg _) hD
    nlinarith [h1]
  have h2 := sq_le_sq.mp hprod
  simpa [abs_of_nonneg hD] using h2

lemma k5c_term_eq (j : Fin 5) (x w : Vec 2) :
    Real.exp (-(1 / 2 : ℝ) * lineC j eps5 x) * ((lineB j eps5 x w) ^ 2 - lineA j eps5 w)
      = k5g (dot2 (n5 j) x - r5) * k5h (dot2 (t5 j) x - s5) *
        (((dot2 (n5 j) x - r5) ^ 2 - 1) * (dot2 (n5 j) w) ^ 2
         + 2 * (dot2 (n5 j) x - r5) * eps5 * (dot2 (t5 j) x - s5) * (dot2 (n5 j) w) * (dot2 (t5 j) w)
         + (eps5 ^ 2 * (dot2 (t5 j) x - s5) ^ 2 - eps5) * (dot2 (t5 j) w) ^ 2) := by
  unfold lineA lineB lineC
  rw [k5_exp_prod]
  ring

lemma k5c_frame (w : Vec 2) (L0 L1 L2 : ℝ) :
    L0 * (dot2 (n5 0) w) ^ 2 + L1 * (dot2 (n5 1) w) ^ 2 + L2 * (dot2 (n5 2) w) ^ 2
      + L2 * (dot2 (n5 3) w) ^ 2 + L1 * (dot2 (n5 4) w) ^ 2
      = (L0 + 2 * L1 * c1v ^ 2 + 2 * L2 * c2v ^ 2) * (w 0) ^ 2
        + (2 * L1 * (1 - c1v ^ 2) + 2 * L2 * (1 - c2v ^ 2)) * (w 1) ^ 2 := by
  have h1 : (Real.sin (ang5 1)) ^ 2 = 1 - c1v ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (ang5 1); rw [cos_ang5_1] at h; linarith
  have h2 : (Real.sin (ang5 2)) ^ 2 = 1 - c2v ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (ang5 2); rw [cos_ang5_2] at h; linarith
  simp [dot2, n5, cos_ang5_0, cos_ang5_1, cos_ang5_2, cos_ang5_3, cos_ang5_4,
    sin_ang5_0, sin_ang5_3, sin_ang5_4]
  ring_nf
  rw [h1, h2]
  ring

lemma k5c_bneg (z : ℝ) (hz : |z| ≤ 40) : eps5 ^ 2 * z ^ 2 - eps5 ≤ 0 := by
  have hz2 : z ^ 2 ≤ 1600 := by
    have h40 : (40:ℝ)^2 = 1600 := by norm_num
    have h : |z| ^ 2 ≤ 1600 := by nlinarith [hz, abs_nonneg z]
    simpa [sq_abs] using h
  have h1 : eps5 ^ 2 * z ^ 2 ≤ eps5 ^ 2 * 1600 :=
    mul_le_mul_of_nonneg_left hz2 (sq_nonneg eps5)
  have h2 : eps5 ^ 2 * 1600 ≤ eps5 := by unfold eps5; norm_num
  linarith

lemma k5c_exp_up (tlo B : ℝ) (htlo : 0 ≤ tlo)
    (h : T5 9 ((tlo ^ 2 / 2) / 8) ^ 8 ≤ B) :
    Real.exp (-(tlo ^ 2 / 2)) ≤ B := by
  have hx : 0 ≤ tlo ^ 2 / 2 := by nlinarith [htlo]
  have hb := exp_neg_upper_split (tlo ^ 2 / 2) hx 8 (by norm_num) 4
  linarith

lemma k5c_exp_lo (tup A : ℝ) (ht : 0 ≤ tup)
    (hT : 0 ≤ T5 10 ((tup ^ 2 / 2) / 8))
    (h : A ≤ T5 10 ((tup ^ 2 / 2) / 8) ^ 8) :
    A ≤ Real.exp (-(tup ^ 2 / 2)) := by
  have hx : 0 ≤ tup ^ 2 / 2 := by nlinarith [ht]
  have hb := exp_neg_lower_split (tup ^ 2 / 2) hx 8 (by norm_num) 4 hT
  linarith

lemma k5c_coef_pos_le (u z tlo tup B L : ℝ)
    (ht1 : 1 ≤ tlo) (htlo : tlo ≤ |u|) (htup : |u| ≤ tup)
    (hB : Real.exp (-(tlo ^ 2 / 2)) ≤ B) (hL : B * (tup ^ 2 - 1) ≤ L) :
    k5g u * k5h z * (u ^ 2 - 1) ≤ L := by
  have htlo0 : 0 ≤ tlo := by linarith
  have hu2lo : tlo ^ 2 ≤ u ^ 2 := by
    have h : tlo ^ 2 ≤ |u| ^ 2 := by nlinarith [htlo, htlo0, abs_nonneg u]
    simpa [sq_abs] using h
  have htuple : tlo ≤ tup := le_trans htlo htup
  have htup0 : 0 ≤ tup := le_trans htlo0 htuple
  have hu2hi : u ^ 2 ≤ tup ^ 2 := by
    have h : |u| ^ 2 ≤ tup ^ 2 := by nlinarith [htup, abs_nonneg u, htup0]
    simpa [sq_abs] using h
  have hB0 : 0 ≤ B := le_trans (Real.exp_pos _).le hB
  have hg : k5g u ≤ B := by
    have h1 : k5g u ≤ Real.exp (-(tlo ^ 2 / 2)) := by
      unfold k5g; apply Real.exp_le_exp.mpr; nlinarith
    linarith
  have hcoef1 : k5g u * k5h z * (u ^ 2 - 1) ≤ k5g u * 1 * (u ^ 2 - 1) := by
    apply mul_le_mul_of_nonneg_right _ (by nlinarith [hu2lo, ht1] : 0 ≤ u ^ 2 - 1)
    apply mul_le_mul_of_nonneg_left (k5_h_le_one z) (k5_g_pos u).le
  have hcoef2 : k5g u * 1 * (u ^ 2 - 1) ≤ B * (tup ^ 2 - 1) := by
    have h2' : k5g u * (u ^ 2 - 1) ≤ B * (tup ^ 2 - 1) :=
      mul_le_mul hg (by nlinarith : u ^ 2 - 1 ≤ tup ^ 2 - 1)
        (by nlinarith [hu2lo, ht1] : 0 ≤ u ^ 2 - 1) hB0
    nlinarith [h2']
  linarith

lemma k5c_coef_neg_le (u z Z tup A L : ℝ)
    (hZ0 : 0 ≤ Z) (htup0 : 0 ≤ tup) (ht1 : tup ≤ 1) (hA0 : 0 ≤ A)
    (hA : A ≤ Real.exp (-(tup ^ 2 / 2))) (htup : |u| ≤ tup) (hz : |z| ≤ Z)
    (hlow0 : 0 ≤ 1 - (1 / 2 : ℝ) * eps5 * Z ^ 2)
    (hL : -(A * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) * (1 - tup ^ 2)) ≤ L) :
    k5g u * k5h z * (u ^ 2 - 1) ≤ L := by
  have hZ2 : z ^ 2 ≤ Z ^ 2 := by
    have h : |z| ^ 2 ≤ Z ^ 2 := by nlinarith [hz, hZ0, abs_nonneg z]
    simpa [sq_abs] using h
  have hgt : 1 - (1 / 2 : ℝ) * eps5 * Z ^ 2 ≤ k5h z := by
    have h1 := k5_h_ge_sub z
    have h2 : (1 / 2 : ℝ) * eps5 * z ^ 2 ≤ (1 / 2 : ℝ) * eps5 * Z ^ 2 := by
      have he : 0 < (1 / 2 : ℝ) * eps5 := by have := eps5_pos; positivity
      nlinarith [hZ2]
    linarith
  have hu2le : u ^ 2 ≤ tup ^ 2 := by
    have h : |u| ^ 2 ≤ tup ^ 2 := by nlinarith [htup, htup0, abs_nonneg u]
    simpa [sq_abs] using h
  have hneg : u ^ 2 - 1 ≤ 0 := by nlinarith
  have hlow1 : 1 - u ^ 2 ≥ 1 - tup ^ 2 := by linarith
  have h1u_nonneg : 0 ≤ 1 - tup ^ 2 := by nlinarith [ht1]
  have hg_ge : A ≤ k5g u := by
    have h1 : Real.exp (-(tup ^ 2 / 2)) ≤ k5g u := by
      unfold k5g; apply Real.exp_le_exp.mpr; nlinarith
    linarith
  have hmul : k5h z * (u ^ 2 - 1) ≤ (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) * (u ^ 2 - 1) := by
    have hd : 0 ≤ k5h z - (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) := by linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos hd hneg
    linarith
  have hstep1 : k5g u * k5h z * (u ^ 2 - 1)
      ≤ k5g u * ((1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) * (u ^ 2 - 1)) := by
    have h := mul_le_mul_of_nonneg_left hmul (k5_g_pos u).le
    nlinarith [h]
  have hAZ : 0 ≤ A * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) := mul_nonneg hA0 hlow0
  have hb_nonneg : 0 ≤ k5g u * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) :=
    mul_nonneg (k5_g_pos u).le hlow0
  have hstepA : A * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2)
      ≤ k5g u * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) :=
    mul_le_mul_of_nonneg_right hg_ge hlow0
  have hstepB := mul_le_mul hstepA hlow1 h1u_nonneg hb_nonneg
  have hstep2 : k5g u * ((1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) * (u ^ 2 - 1))
      = -(k5g u * (1 - (1 / 2 : ℝ) * eps5 * Z ^ 2) * (1 - u ^ 2)) := by ring
  linarith [hstep1, hstepB, hstep2, hL]

lemma k5c_cross_le (u z a b U Z D : ℝ) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hu : |u| ≤ U) (hz : |z| ≤ Z) (hab : |a * b| ≤ D) :
    k5g u * k5h z * (2 * u * eps5 * z * a * b) ≤ (2 * U * eps5 * Z) * D := by
  have heps := eps5_pos
  have hD0 : 0 ≤ D := le_trans (abs_nonneg (a * b)) hab
  have hgh0 : 0 ≤ k5g u * k5h z := mul_nonneg (k5_g_pos u).le (k5_h_pos z).le
  have hgh1 : k5g u * k5h z ≤ 1 := by
    have hg := k5_g_le_one u; have hh := k5_h_le_one z
    nlinarith [k5_g_pos u, k5_h_pos z, hg, hh]
  have hX : |2 * u * eps5 * z * (a * b)| ≤ 2 * U * eps5 * Z * D := by
    have h1 : |2 * u * eps5 * z * (a * b)| = 2 * |u| * eps5 * |z| * |a * b| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2, abs_of_pos heps]
    rw [h1]
    have huz : |u| * |z| ≤ U * Z := by
      have hA : |u| * |z| ≤ U * |z| := mul_le_mul_of_nonneg_right hu (abs_nonneg z)
      have hB : U * |z| ≤ U * Z := mul_le_mul_of_nonneg_left hz hU
      linarith
    have hA2 : (2 * eps5) * (|u| * |z|) ≤ (2 * eps5) * (U * Z) :=
      mul_le_mul_of_nonneg_left huz (by linarith [heps])
    have hb_nonneg : 0 ≤ (2 * eps5) * (U * Z) :=
      mul_nonneg (by linarith [heps]) (mul_nonneg hU hZ)
    have hprod := mul_le_mul hA2 hab (abs_nonneg _) hb_nonneg
    have hR : (2 * eps5) * (U * Z) * D = 2 * U * eps5 * Z * D := by ring
    rw [hR] at hprod
    have heq : 2 * |u| * eps5 * |z| * |a * b| = (2 * eps5) * (|u| * |z|) * |a * b| := by ring
    rw [heq]
    exact hprod
  have hle1 : 2 * u * eps5 * z * (a * b) ≤ 2 * U * eps5 * Z * D :=
    le_trans (le_abs_self _) hX
  have hstepA : k5g u * k5h z * (2 * u * eps5 * z * (a * b))
      ≤ k5g u * k5h z * (2 * U * eps5 * Z * D) :=
    mul_le_mul_of_nonneg_left hle1 hgh0
  have hE0 : 0 ≤ 2 * U * eps5 * Z * D := by
    have h1 : 0 ≤ 2 * U := mul_nonneg (by norm_num) hU
    have h2 : 0 ≤ 2 * U * eps5 := mul_nonneg h1 heps.le
    have h3 : 0 ≤ 2 * U * eps5 * Z := mul_nonneg h2 hZ
    exact mul_nonneg h3 hD0
  have hstepB : k5g u * k5h z * (2 * U * eps5 * Z * D)
      ≤ 1 * (2 * U * eps5 * Z * D) :=
    mul_le_mul_of_nonneg_right hgh1 hE0
  nlinarith [hstepA, hstepB]

lemma k5c_term_le (u z a b L E : ℝ)
    (hcoef : k5g u * k5h z * (u ^ 2 - 1) ≤ L)
    (hbneg : eps5 ^ 2 * z ^ 2 - eps5 ≤ 0)
    (hcross : k5g u * k5h z * (2 * u * eps5 * z * a * b) ≤ E) :
    k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b
      + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) ≤ L * a ^ 2 + E := by
  have hgh0 : 0 ≤ k5g u * k5h z := mul_nonneg (k5_g_pos u).le (k5_h_pos z).le
  have hcoefb : (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hbneg (sq_nonneg b)
  have hb2 : k5g u * k5h z * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hgh0 hcoefb
  have h1 : k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2) ≤ L * a ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a)
    nlinarith [h]
  have h4 : k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b
        + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
      = k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2)
        + k5g u * k5h z * (2 * u * eps5 * z * a * b)
        + k5g u * k5h z * ((eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2) := by ring
  linarith [h4, h1, hb2, hcross]

lemma k5c_term_pos (u z a b D tlo tup B L : ℝ)
    (ht1 : 1 ≤ tlo) (htlo : tlo ≤ |u|) (htup : |u| ≤ tup)
    (hu10 : |u| ≤ 10) (hz40 : |z| ≤ 40) (hab : |a * b| ≤ D)
    (hB : Real.exp (-(tlo ^ 2 / 2)) ≤ B) (hL : B * (tup ^ 2 - 1) ≤ L) :
    k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b
      + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
      ≤ L * a ^ 2 + (2 * 10 * eps5 * 40) * D := by
  have hcoef := k5c_coef_pos_le u z tlo tup B L ht1 htlo htup hB hL
  have hbneg : eps5 ^ 2 * z ^ 2 - eps5 ≤ 0 := k5c_bneg z hz40
  have hcross := k5c_cross_le u z a b 10 40 D (by norm_num) (by norm_num) hu10 hz40 hab
  exact k5c_term_le u z a b L ((2 * 10 * eps5 * 40) * D) hcoef hbneg hcross

lemma k5c_term_neg (u z a b D tup A L : ℝ)
    (htup0 : 0 ≤ tup) (ht1 : tup ≤ 1) (hA0 : 0 ≤ A)
    (htup : |u| ≤ tup) (hu10 : |u| ≤ 10) (hz40 : |z| ≤ 40) (hab : |a * b| ≤ D)
    (hA : A ≤ Real.exp (-(tup ^ 2 / 2)))
    (hL : -(A * (1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2) * (1 - tup ^ 2)) ≤ L) :
    k5g u * k5h z * ((u ^ 2 - 1) * a ^ 2 + 2 * u * eps5 * z * a * b
      + (eps5 ^ 2 * z ^ 2 - eps5) * b ^ 2)
      ≤ L * a ^ 2 + (2 * 10 * eps5 * 40) * D := by
  have hlowpos : 0 ≤ 1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2 := by unfold eps5; norm_num
  have hcoef := k5c_coef_neg_le u z 40 tup A L (by norm_num) htup0 ht1 hA0 hA htup hz40 hlowpos hL
  have hbneg : eps5 ^ 2 * z ^ 2 - eps5 ≤ 0 := k5c_bneg z hz40
  have hcross := k5c_cross_le u z a b 10 40 D (by norm_num) (by norm_num) hu10 hz40 hab
  exact k5c_term_le u z a b L ((2 * 10 * eps5 * 40) * D) hcoef hbneg hcross

theorem k5_conc1 (x w : Vec 2) (hx : distSq x a1v ≤ (1 / 1000 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
      -(1 / 150 : ℝ) * distSq w (0 : Vec 2) := by
  rw [F5_line_deriv2 eps5 x w]
  simp_rw [k5c_term_eq]
  rw [Fin.sum_univ_five]
  have hx' : (x 0 - a1x) ^ 2 + (x 1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    rwa [k5_distSq_a1v] at hx
  obtain ⟨h0R, h1R⟩ := k5c_ball_coords x a1x (1 / 1000) (by norm_num) hx'
  have hXa : |a1x| ≤ 5 := by unfold a1x; norm_num
  have hx0abs : |x 0| ≤ 6 := by
    have h := abs_add_le (x 0 - a1x) a1x
    have he : (x 0 - a1x) + a1x = x 0 := by ring
    rw [he] at h
    linarith
  have hx1abs : |x 1| ≤ 1 := by linarith
  have hpert : ∀ j : Fin 5,
      |(dot2 (n5 j) x - r5) - (Real.cos (ang5 j) * a1x - r5)| ≤ (1 : ℝ) / 500 := by
    intro j
    have h := k5c_u_perturb j x a1x (1 / 1000) h0R h1R
    have h2 : (2 : ℝ) * (1 / 1000) = 1 / 500 := by norm_num
    rwa [h2] at h
  have hu10 : ∀ j : Fin 5, |dot2 (n5 j) x - r5| ≤ 10 :=
    fun j => k5c_u_bound j x hx0abs hx1abs
  have hz40 : ∀ j : Fin 5, |dot2 (t5 j) x - s5| ≤ 40 :=
    fun j => k5c_z_bound j x hx0abs hx1abs
  have hab : ∀ j : Fin 5,
      |dot2 (n5 j) w * dot2 (t5 j) w| ≤ distSq w (0 : Vec 2) := fun j => k5c_ab_le j w
  have hua0_lo : Real.cos (ang5 0) * a1x - r5 ≤ -((3384 / 1000 : ℝ) + 1 / 500) := by
    rw [cos_ang5_0]; unfold a1x r5; norm_num
  have hua0_abs : |Real.cos (ang5 0) * a1x - r5| ≤ (3389 / 1000 : ℝ) - 1 / 500 := by
    rw [cos_ang5_0]; unfold a1x r5; norm_num
  have hua1_lo : c1v * a1x - r5 ≤ -((2125 / 1000 : ℝ) + 1 / 500) := by
    unfold a1x r5; nlinarith [k5e_c1_lo, k5e_c1_hi]
  have hua1_abs : |c1v * a1x - r5| ≤ (2130 / 1000 : ℝ) - 1 / 500 := by
    rw [abs_le]; constructor <;> unfold a1x r5 <;> nlinarith [k5e_c1_lo, k5e_c1_hi]
  have hua2_lo : c2v * a1x - r5 ≤ -((89 / 1000 : ℝ) + 1 / 500) := by
    unfold a1x r5; nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hua2_abs : |c2v * a1x - r5| ≤ (94 / 1000 : ℝ) - 1 / 500 := by
    rw [abs_le]; constructor <;> unfold a1x r5 <;> nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hu0lo : (3384 / 1000 : ℝ) ≤ |dot2 (n5 0) x - r5| :=
    k5c_lb_le_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a1x - r5)
      (tlo := 3384 / 1000) (d := 1 / 500) (hpert 0) hua0_lo
  have hu0up : |dot2 (n5 0) x - r5| ≤ (3389 / 1000 : ℝ) :=
    k5c_ub_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a1x - r5)
      (tup := 3389 / 1000) (d := 1 / 500) (hpert 0) hua0_abs
  have hu1lo : (2125 / 1000 : ℝ) ≤ |dot2 (n5 1) x - r5| := by
    have hp := hpert 1
    rw [cos_ang5_1] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 1) x - r5) (ua := c1v * a1x - r5)
      (tlo := 2125 / 1000) (d := 1 / 500) hp hua1_lo
  have hu1up : |dot2 (n5 1) x - r5| ≤ (2130 / 1000 : ℝ) := by
    have hp := hpert 1
    rw [cos_ang5_1] at hp
    exact k5c_ub_sub (u := dot2 (n5 1) x - r5) (ua := c1v * a1x - r5)
      (tup := 2130 / 1000) (d := 1 / 500) hp hua1_abs
  have hu4lo : (2125 / 1000 : ℝ) ≤ |dot2 (n5 4) x - r5| := by
    have hp := hpert 4
    rw [cos_ang5_4] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 4) x - r5) (ua := c1v * a1x - r5)
      (tlo := 2125 / 1000) (d := 1 / 500) hp hua1_lo
  have hu4up : |dot2 (n5 4) x - r5| ≤ (2130 / 1000 : ℝ) := by
    have hp := hpert 4
    rw [cos_ang5_4] at hp
    exact k5c_ub_sub (u := dot2 (n5 4) x - r5) (ua := c1v * a1x - r5)
      (tup := 2130 / 1000) (d := 1 / 500) hp hua1_abs
  have hu2up : |dot2 (n5 2) x - r5| ≤ (94 / 1000 : ℝ) := by
    have hp := hpert 2
    rw [cos_ang5_2] at hp
    exact k5c_ub_sub (u := dot2 (n5 2) x - r5) (ua := c2v * a1x - r5)
      (tup := 94 / 1000) (d := 1 / 500) hp hua2_abs
  have hu3up : |dot2 (n5 3) x - r5| ≤ (94 / 1000 : ℝ) := by
    have hp := hpert 3
    rw [cos_ang5_3] at hp
    exact k5c_ub_sub (u := dot2 (n5 3) x - r5) (ua := c2v * a1x - r5)
      (tup := 94 / 1000) (d := 1 / 500) hp hua2_abs
  have hB0 : Real.exp (-((3384 / 1000 : ℝ) ^ 2 / 2)) ≤ (327 / 100000 : ℝ) := by
    apply k5c_exp_up _ _ (by norm_num)
    norm_num [T5, Finset.sum_range_succ]
  have hL0 : (327 / 100000 : ℝ) * ((3389 / 1000 : ℝ) ^ 2 - 1) ≤ 35 / 1000 := by norm_num
  have ht0 := k5c_term_pos (u := dot2 (n5 0) x - r5) (z := dot2 (t5 0) x - s5)
      (a := dot2 (n5 0) w) (b := dot2 (t5 0) w) (D := distSq w (0 : Vec 2))
      (tlo := 3384 / 1000) (tup := 3389 / 1000) (B := 327 / 100000) (L := 35 / 1000)
      (by norm_num) hu0lo hu0up (hu10 0) (hz40 0) (hab 0) hB0 hL0
  have hB1 : Real.exp (-((2125 / 1000 : ℝ) ^ 2 / 2)) ≤ (1046 / 10000 : ℝ) := by
    apply k5c_exp_up _ _ (by norm_num)
    norm_num [T5, Finset.sum_range_succ]
  have hL1 : (1046 / 10000 : ℝ) * ((2130 / 1000 : ℝ) ^ 2 - 1) ≤ 370 / 1000 := by norm_num
  have htb1 := k5c_term_pos (u := dot2 (n5 1) x - r5) (z := dot2 (t5 1) x - s5)
      (a := dot2 (n5 1) w) (b := dot2 (t5 1) w) (D := distSq w (0 : Vec 2))
      (tlo := 2125 / 1000) (tup := 2130 / 1000) (B := 1046 / 10000) (L := 370 / 1000)
      (by norm_num) hu1lo hu1up (hu10 1) (hz40 1) (hab 1) hB1 hL1
  have htb4 := k5c_term_pos (u := dot2 (n5 4) x - r5) (z := dot2 (t5 4) x - s5)
      (a := dot2 (n5 4) w) (b := dot2 (t5 4) w) (D := distSq w (0 : Vec 2))
      (tlo := 2125 / 1000) (tup := 2130 / 1000) (B := 1046 / 10000) (L := 370 / 1000)
      (by norm_num) hu4lo hu4up (hu10 4) (hz40 4) (hab 4) hB1 hL1
  have hA2 : (9955 / 10000 : ℝ) ≤ Real.exp (-((94 / 1000 : ℝ) ^ 2 / 2)) := by
    apply k5c_exp_lo _ _ (by norm_num)
    · norm_num [T5, Finset.sum_range_succ]
    · norm_num [T5, Finset.sum_range_succ]
  have hL2 : -((9955 / 10000 : ℝ) * (1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2) * (1 - (94 / 1000 : ℝ) ^ 2)) ≤ (-986 / 1000 : ℝ) := by
    unfold eps5; norm_num
  have htb2 := k5c_term_neg (u := dot2 (n5 2) x - r5) (z := dot2 (t5 2) x - s5)
      (a := dot2 (n5 2) w) (b := dot2 (t5 2) w) (D := distSq w (0 : Vec 2))
      (tup := 94 / 1000) (A := 9955 / 10000) (L := -986 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu2up (hu10 2) (hz40 2) (hab 2) hA2 hL2
  have htb3 := k5c_term_neg (u := dot2 (n5 3) x - r5) (z := dot2 (t5 3) x - s5)
      (a := dot2 (n5 3) w) (b := dot2 (t5 3) w) (D := distSq w (0 : Vec 2))
      (tup := 94 / 1000) (A := 9955 / 10000) (L := -986 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu3up (hu10 3) (hz40 3) (hab 3) hA2 hL2
  have hboundL : (35 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (370 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (-986 / 1000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (-986 / 1000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (370 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2 ≤ -(1 / 140 : ℝ) * distSq w (0 : Vec 2) := by
    rw [k5c_frame w (35 / 1000) (370 / 1000) (-986 / 1000)]
    have hM00 : (35 / 1000 : ℝ) + 2 * (370 / 1000) * c1v ^ 2 + 2 * (-986 / 1000) * c2v ^ 2 ≤ -(1 / 140 : ℝ) := by
      have h1 := k5e_c1sq_hi; have h2 := k5e_c2sq_lo
      nlinarith [h1, h2]
    have hM11 : 2 * (370 / 1000) * (1 - c1v ^ 2) + 2 * (-986 / 1000) * (1 - c2v ^ 2) ≤ -(1 / 140 : ℝ) := by
      have h1 := k5e_c1sq_lo; have h2 := k5e_c2sq_hi
      nlinarith [h1, h2]
    have h1 := mul_le_mul_of_nonneg_right hM00 (sq_nonneg (w 0))
    have h2 := mul_le_mul_of_nonneg_right hM11 (sq_nonneg (w 1))
    have h3 : (-1 / 140 : ℝ) * (w 0) ^ 2 + (-1 / 140 : ℝ) * (w 1) ^ 2
        = -(1 / 140 : ℝ) * distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; ring
    linarith [h1, h2, h3]
  have hEcoef : 5 * (2 * 10 * eps5 * 40) ≤ (1 / 2100 : ℝ) := by unfold eps5; norm_num
  have hED : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ (1 / 2100) * distSq w (0 : Vec 2) := by
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h := mul_le_mul_of_nonneg_right hEcoef hD0
    have h' : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2))
        = (5 * (2 * 10 * eps5 * 40)) * distSq w (0 : Vec 2) := by ring
    rw [h']; exact h
  have hfin : (35 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (370 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (-986 / 1000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (-986 / 1000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (370 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2
      + 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ -(1 / 150 : ℝ) * distSq w (0 : Vec 2) := by
    have hc : -(1 / 140 : ℝ) + 1 / 2100 ≤ -(1 / 150 : ℝ) := by norm_num
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact k5c_combine (c := 1 / 140) (cp := 1 / 2100) (tgt := -(1 / 150)) hboundL hED hD0 hc
  linarith [ht0, htb1, htb2, htb3, htb4, hfin]

theorem k5_conc2 (x w : Vec 2) (hx : distSq x a2v ≤ (1 / 100 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
      -(1 / 25 : ℝ) * distSq w (0 : Vec 2) := by
  rw [F5_line_deriv2 eps5 x w]
  simp_rw [k5c_term_eq]
  rw [Fin.sum_univ_five]
  have hx' : (x 0 - a2x) ^ 2 + (x 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    rwa [k5_distSq_a2v] at hx
  obtain ⟨h0R, h1R⟩ := k5c_ball_coords x a2x (1 / 100) (by norm_num) hx'
  have hXa : |a2x| ≤ 11 / 2 := by unfold a2x; norm_num
  have hx0abs : |x 0| ≤ 6 := by
    have h := abs_add_le (x 0 - a2x) a2x
    have he : (x 0 - a2x) + a2x = x 0 := by ring
    rw [he] at h
    linarith
  have hx1abs : |x 1| ≤ 1 := by linarith
  have hpert : ∀ j : Fin 5,
      |(dot2 (n5 j) x - r5) - (Real.cos (ang5 j) * a2x - r5)| ≤ (1 : ℝ) / 50 := by
    intro j
    have h := k5c_u_perturb j x a2x (1 / 100) h0R h1R
    have h2 : (2 : ℝ) * (1 / 100) = 1 / 50 := by norm_num
    rwa [h2] at h
  have hu10 : ∀ j : Fin 5, |dot2 (n5 j) x - r5| ≤ 10 :=
    fun j => k5c_u_bound j x hx0abs hx1abs
  have hz40 : ∀ j : Fin 5, |dot2 (t5 j) x - s5| ≤ 40 :=
    fun j => k5c_z_bound j x hx0abs hx1abs
  have hab : ∀ j : Fin 5,
      |dot2 (n5 j) w * dot2 (t5 j) w| ≤ distSq w (0 : Vec 2) := fun j => k5c_ab_le j w
  have hua0_lo : (3432 / 1000 : ℝ) + 1 / 50 ≤ Real.cos (ang5 0) * a2x - r5 := by
    rw [cos_ang5_0]; unfold a2x r5; norm_num
  have hua0_abs : |Real.cos (ang5 0) * a2x - r5| ≤ (3473 / 1000 : ℝ) - 1 / 50 := by
    rw [cos_ang5_0]; unfold a2x r5; norm_num
  have hua1_abs : |c1v * a2x - r5| ≤ (35 / 1000 : ℝ) - 1 / 50 := by
    rw [abs_le]; constructor <;> unfold a2x r5 <;> nlinarith [k5e_c1_lo, k5e_c1_hi]
  have hua2_lo : c2v * a2x - r5 ≤ -((5604 / 1000 : ℝ) + 1 / 50) := by
    unfold a2x r5; nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hua2_abs : |c2v * a2x - r5| ≤ (5645 / 1000 : ℝ) - 1 / 50 := by
    rw [abs_le]; constructor <;> unfold a2x r5 <;> nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hu0lo : (3432 / 1000 : ℝ) ≤ |dot2 (n5 0) x - r5| :=
    k5c_lb_ge_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a2x - r5)
      (tlo := 3432 / 1000) (d := 1 / 50) (hpert 0) hua0_lo
  have hu0up : |dot2 (n5 0) x - r5| ≤ (3473 / 1000 : ℝ) :=
    k5c_ub_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a2x - r5)
      (tup := 3473 / 1000) (d := 1 / 50) (hpert 0) hua0_abs
  have hu1up : |dot2 (n5 1) x - r5| ≤ (35 / 1000 : ℝ) := by
    have hp := hpert 1
    rw [cos_ang5_1] at hp
    exact k5c_ub_sub (u := dot2 (n5 1) x - r5) (ua := c1v * a2x - r5)
      (tup := 35 / 1000) (d := 1 / 50) hp hua1_abs
  have hu4up : |dot2 (n5 4) x - r5| ≤ (35 / 1000 : ℝ) := by
    have hp := hpert 4
    rw [cos_ang5_4] at hp
    exact k5c_ub_sub (u := dot2 (n5 4) x - r5) (ua := c1v * a2x - r5)
      (tup := 35 / 1000) (d := 1 / 50) hp hua1_abs
  have hu2lo : (5604 / 1000 : ℝ) ≤ |dot2 (n5 2) x - r5| := by
    have hp := hpert 2
    rw [cos_ang5_2] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 2) x - r5) (ua := c2v * a2x - r5)
      (tlo := 5604 / 1000) (d := 1 / 50) hp hua2_lo
  have hu2up : |dot2 (n5 2) x - r5| ≤ (5645 / 1000 : ℝ) := by
    have hp := hpert 2
    rw [cos_ang5_2] at hp
    exact k5c_ub_sub (u := dot2 (n5 2) x - r5) (ua := c2v * a2x - r5)
      (tup := 5645 / 1000) (d := 1 / 50) hp hua2_abs
  have hu3lo : (5604 / 1000 : ℝ) ≤ |dot2 (n5 3) x - r5| := by
    have hp := hpert 3
    rw [cos_ang5_3] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 3) x - r5) (ua := c2v * a2x - r5)
      (tlo := 5604 / 1000) (d := 1 / 50) hp hua2_lo
  have hu3up : |dot2 (n5 3) x - r5| ≤ (5645 / 1000 : ℝ) := by
    have hp := hpert 3
    rw [cos_ang5_3] at hp
    exact k5c_ub_sub (u := dot2 (n5 3) x - r5) (ua := c2v * a2x - r5)
      (tup := 5645 / 1000) (d := 1 / 50) hp hua2_abs
  have hB0 : Real.exp (-((3432 / 1000 : ℝ) ^ 2 / 2)) ≤ (278 / 100000 : ℝ) := by
    apply k5c_exp_up _ _ (by norm_num)
    norm_num [T5, Finset.sum_range_succ]
  have hL0 : (278 / 100000 : ℝ) * ((3473 / 1000 : ℝ) ^ 2 - 1) ≤ 31 / 1000 := by norm_num
  have ht0 := k5c_term_pos (u := dot2 (n5 0) x - r5) (z := dot2 (t5 0) x - s5)
      (a := dot2 (n5 0) w) (b := dot2 (t5 0) w) (D := distSq w (0 : Vec 2))
      (tlo := 3432 / 1000) (tup := 3473 / 1000) (B := 278 / 100000) (L := 31 / 1000)
      (by norm_num) hu0lo hu0up (hu10 0) (hz40 0) (hab 0) hB0 hL0
  have hA1 : (9993 / 10000 : ℝ) ≤ Real.exp (-((35 / 1000 : ℝ) ^ 2 / 2)) := by
    apply k5c_exp_lo _ _ (by norm_num)
    · norm_num [T5, Finset.sum_range_succ]
    · norm_num [T5, Finset.sum_range_succ]
  have hL1 : -((9993 / 10000 : ℝ) * (1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2) * (1 - (35 / 1000 : ℝ) ^ 2)) ≤ (-998 / 1000 : ℝ) := by
    unfold eps5; norm_num
  have htb1 := k5c_term_neg (u := dot2 (n5 1) x - r5) (z := dot2 (t5 1) x - s5)
      (a := dot2 (n5 1) w) (b := dot2 (t5 1) w) (D := distSq w (0 : Vec 2))
      (tup := 35 / 1000) (A := 9993 / 10000) (L := -998 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu1up (hu10 1) (hz40 1) (hab 1) hA1 hL1
  have htb4 := k5c_term_neg (u := dot2 (n5 4) x - r5) (z := dot2 (t5 4) x - s5)
      (a := dot2 (n5 4) w) (b := dot2 (t5 4) w) (D := distSq w (0 : Vec 2))
      (tup := 35 / 1000) (A := 9993 / 10000) (L := -998 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu4up (hu10 4) (hz40 4) (hab 4) hA1 hL1
  have hB2 : Real.exp (-((5604 / 1000 : ℝ) ^ 2 / 2)) ≤ (2 / 10000000 : ℝ) := by
    apply k5c_exp_up _ _ (by norm_num)
    norm_num [T5, Finset.sum_range_succ]
  have hL2 : (2 / 10000000 : ℝ) * ((5645 / 1000 : ℝ) ^ 2 - 1) ≤ 1 / 100000 := by norm_num
  have htb2 := k5c_term_pos (u := dot2 (n5 2) x - r5) (z := dot2 (t5 2) x - s5)
      (a := dot2 (n5 2) w) (b := dot2 (t5 2) w) (D := distSq w (0 : Vec 2))
      (tlo := 5604 / 1000) (tup := 5645 / 1000) (B := 2 / 10000000) (L := 1 / 100000)
      (by norm_num) hu2lo hu2up (hu10 2) (hz40 2) (hab 2) hB2 hL2
  have htb3 := k5c_term_pos (u := dot2 (n5 3) x - r5) (z := dot2 (t5 3) x - s5)
      (a := dot2 (n5 3) w) (b := dot2 (t5 3) w) (D := distSq w (0 : Vec 2))
      (tlo := 5604 / 1000) (tup := 5645 / 1000) (B := 2 / 10000000) (L := 1 / 100000)
      (by norm_num) hu3lo hu3up (hu10 3) (hz40 3) (hab 3) hB2 hL2
  have hboundL : (31 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (-998 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (1 / 100000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (1 / 100000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (-998 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2 ≤ -(1 / 20 : ℝ) * distSq w (0 : Vec 2) := by
    rw [k5c_frame w (31 / 1000) (-998 / 1000) (1 / 100000)]
    have hM00 : (31 / 1000 : ℝ) + 2 * (-998 / 1000) * c1v ^ 2 + 2 * (1 / 100000) * c2v ^ 2 ≤ -(1 / 20 : ℝ) := by
      have h1 := k5e_c1sq_lo; have h2 := k5e_c2sq_hi
      nlinarith [h1, h2]
    have hM11 : 2 * (-998 / 1000) * (1 - c1v ^ 2) + 2 * (1 / 100000) * (1 - c2v ^ 2) ≤ -(1 / 20 : ℝ) := by
      have h1 := k5e_c1sq_hi; have h2 := k5e_c2sq_lo
      nlinarith [h1, h2]
    have h1 := mul_le_mul_of_nonneg_right hM00 (sq_nonneg (w 0))
    have h2 := mul_le_mul_of_nonneg_right hM11 (sq_nonneg (w 1))
    have h3 : (-1 / 20 : ℝ) * (w 0) ^ 2 + (-1 / 20 : ℝ) * (w 1) ^ 2
        = -(1 / 20 : ℝ) * distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; ring
    linarith [h1, h2, h3]
  have hEcoef : 5 * (2 * 10 * eps5 * 40) ≤ (1 / 2100 : ℝ) := by unfold eps5; norm_num
  have hED : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ (1 / 2100) * distSq w (0 : Vec 2) := by
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h := mul_le_mul_of_nonneg_right hEcoef hD0
    have h' : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2))
        = (5 * (2 * 10 * eps5 * 40)) * distSq w (0 : Vec 2) := by ring
    rw [h']; exact h
  have hfin : (31 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (-998 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (1 / 100000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (1 / 100000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (-998 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2
      + 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ -(1 / 25 : ℝ) * distSq w (0 : Vec 2) := by
    have hc : -(1 / 20 : ℝ) + 1 / 2100 ≤ -(1 / 25 : ℝ) := by norm_num
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact k5c_combine (c := 1 / 20) (cp := 1 / 2100) (tgt := -(1 / 25)) hboundL hED hD0 hc
  linarith [ht0, htb1, htb2, htb3, htb4, hfin]

theorem k5_conc3 (x w : Vec 2) (hx : distSq x a3v ≤ (1 / 1000 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
      -(1 / 150 : ℝ) * distSq w (0 : Vec 2) := by
  rw [F5_line_deriv2 eps5 x w]
  simp_rw [k5c_term_eq]
  rw [Fin.sum_univ_five]
  have hx' : (x 0 - a3x) ^ 2 + (x 1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    rwa [k5_distSq_a3v] at hx
  obtain ⟨h0R, h1R⟩ := k5c_ball_coords x a3x (1 / 1000) (by norm_num) hx'
  have hXa : |a3x| ≤ 5 := by unfold a3x; norm_num
  have hx0abs : |x 0| ≤ 6 := by
    have h := abs_add_le (x 0 - a3x) a3x
    have he : (x 0 - a3x) + a3x = x 0 := by ring
    rw [he] at h
    linarith
  have hx1abs : |x 1| ≤ 1 := by linarith
  have hpert : ∀ j : Fin 5,
      |(dot2 (n5 j) x - r5) - (Real.cos (ang5 j) * a3x - r5)| ≤ (1 : ℝ) / 500 := by
    intro j
    have h := k5c_u_perturb j x a3x (1 / 1000) h0R h1R
    have h2 : (2 : ℝ) * (1 / 1000) = 1 / 500 := by norm_num
    rwa [h2] at h
  have hu10 : ∀ j : Fin 5, |dot2 (n5 j) x - r5| ≤ 10 :=
    fun j => k5c_u_bound j x hx0abs hx1abs
  have hz40 : ∀ j : Fin 5, |dot2 (t5 j) x - s5| ≤ 40 :=
    fun j => k5c_z_bound j x hx0abs hx1abs
  have hab : ∀ j : Fin 5,
      |dot2 (n5 j) w * dot2 (t5 j) w| ≤ distSq w (0 : Vec 2) := fun j => k5c_ab_le j w
  have hua0_lo : (355 / 1000 : ℝ) + 1 / 500 ≤ Real.cos (ang5 0) * a3x - r5 := by
    rw [cos_ang5_0]; unfold a3x r5; norm_num
  have hua0_abs : |Real.cos (ang5 0) * a3x - r5| ≤ (360 / 1000 : ℝ) - 1 / 500 := by
    rw [cos_ang5_0]; unfold a3x r5; norm_num
  have hua1_lo : c1v * a3x - r5 ≤ -((968 / 1000 : ℝ) + 1 / 500) := by
    unfold a3x r5; nlinarith [k5e_c1_lo, k5e_c1_hi]
  have hua1_abs : |c1v * a3x - r5| ≤ (973 / 1000 : ℝ) - 1 / 500 := by
    rw [abs_le]; constructor <;> unfold a3x r5 <;> nlinarith [k5e_c1_lo, k5e_c1_hi]
  have hua2_lo : c2v * a3x - r5 ≤ -((3118 / 1000 : ℝ) + 1 / 500) := by
    unfold a3x r5; nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hua2_abs : |c2v * a3x - r5| ≤ (3123 / 1000 : ℝ) - 1 / 500 := by
    rw [abs_le]; constructor <;> unfold a3x r5 <;> nlinarith [k5e_c2_lo, k5e_c2_hi]
  have hu0lo : (355 / 1000 : ℝ) ≤ |dot2 (n5 0) x - r5| :=
    k5c_lb_ge_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a3x - r5)
      (tlo := 355 / 1000) (d := 1 / 500) (hpert 0) hua0_lo
  have hu0up : |dot2 (n5 0) x - r5| ≤ (360 / 1000 : ℝ) :=
    k5c_ub_sub (u := dot2 (n5 0) x - r5) (ua := Real.cos (ang5 0) * a3x - r5)
      (tup := 360 / 1000) (d := 1 / 500) (hpert 0) hua0_abs
  have hu1up : |dot2 (n5 1) x - r5| ≤ (973 / 1000 : ℝ) := by
    have hp := hpert 1
    rw [cos_ang5_1] at hp
    exact k5c_ub_sub (u := dot2 (n5 1) x - r5) (ua := c1v * a3x - r5)
      (tup := 973 / 1000) (d := 1 / 500) hp hua1_abs
  have hu4up : |dot2 (n5 4) x - r5| ≤ (973 / 1000 : ℝ) := by
    have hp := hpert 4
    rw [cos_ang5_4] at hp
    exact k5c_ub_sub (u := dot2 (n5 4) x - r5) (ua := c1v * a3x - r5)
      (tup := 973 / 1000) (d := 1 / 500) hp hua1_abs
  have hu2lo : (3118 / 1000 : ℝ) ≤ |dot2 (n5 2) x - r5| := by
    have hp := hpert 2
    rw [cos_ang5_2] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 2) x - r5) (ua := c2v * a3x - r5)
      (tlo := 3118 / 1000) (d := 1 / 500) hp hua2_lo
  have hu2up : |dot2 (n5 2) x - r5| ≤ (3123 / 1000 : ℝ) := by
    have hp := hpert 2
    rw [cos_ang5_2] at hp
    exact k5c_ub_sub (u := dot2 (n5 2) x - r5) (ua := c2v * a3x - r5)
      (tup := 3123 / 1000) (d := 1 / 500) hp hua2_abs
  have hu3lo : (3118 / 1000 : ℝ) ≤ |dot2 (n5 3) x - r5| := by
    have hp := hpert 3
    rw [cos_ang5_3] at hp
    exact k5c_lb_le_sub (u := dot2 (n5 3) x - r5) (ua := c2v * a3x - r5)
      (tlo := 3118 / 1000) (d := 1 / 500) hp hua2_lo
  have hu3up : |dot2 (n5 3) x - r5| ≤ (3123 / 1000 : ℝ) := by
    have hp := hpert 3
    rw [cos_ang5_3] at hp
    exact k5c_ub_sub (u := dot2 (n5 3) x - r5) (ua := c2v * a3x - r5)
      (tup := 3123 / 1000) (d := 1 / 500) hp hua2_abs
  have hA0 : (937 / 1000 : ℝ) ≤ Real.exp (-((360 / 1000 : ℝ) ^ 2 / 2)) := by
    apply k5c_exp_lo _ _ (by norm_num)
    · norm_num [T5, Finset.sum_range_succ]
    · norm_num [T5, Finset.sum_range_succ]
  have hL0 : -((937 / 1000 : ℝ) * (1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2) * (1 - (360 / 1000 : ℝ) ^ 2)) ≤ (-815 / 1000 : ℝ) := by
    unfold eps5; norm_num
  have ht0 := k5c_term_neg (u := dot2 (n5 0) x - r5) (z := dot2 (t5 0) x - s5)
      (a := dot2 (n5 0) w) (b := dot2 (t5 0) w) (D := distSq w (0 : Vec 2))
      (tup := 360 / 1000) (A := 937 / 1000) (L := -815 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu0up (hu10 0) (hz40 0) (hab 0) hA0 hL0
  have hA1 : (6228 / 10000 : ℝ) ≤ Real.exp (-((973 / 1000 : ℝ) ^ 2 / 2)) := by
    apply k5c_exp_lo _ _ (by norm_num)
    · norm_num [T5, Finset.sum_range_succ]
    · norm_num [T5, Finset.sum_range_succ]
  have hL1 : -((6228 / 10000 : ℝ) * (1 - (1 / 2 : ℝ) * eps5 * (40 : ℝ) ^ 2) * (1 - (973 / 1000 : ℝ) ^ 2)) ≤ (-33 / 1000 : ℝ) := by
    unfold eps5; norm_num
  have htb1 := k5c_term_neg (u := dot2 (n5 1) x - r5) (z := dot2 (t5 1) x - s5)
      (a := dot2 (n5 1) w) (b := dot2 (t5 1) w) (D := distSq w (0 : Vec 2))
      (tup := 973 / 1000) (A := 6228 / 10000) (L := -33 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu1up (hu10 1) (hz40 1) (hab 1) hA1 hL1
  have htb4 := k5c_term_neg (u := dot2 (n5 4) x - r5) (z := dot2 (t5 4) x - s5)
      (a := dot2 (n5 4) w) (b := dot2 (t5 4) w) (D := distSq w (0 : Vec 2))
      (tup := 973 / 1000) (A := 6228 / 10000) (L := -33 / 1000)
      (by norm_num) (by norm_num) (by norm_num) hu4up (hu10 4) (hz40 4) (hab 4) hA1 hL1
  have hB2 : Real.exp (-((3118 / 1000 : ℝ) ^ 2 / 2)) ≤ (775 / 100000 : ℝ) := by
    apply k5c_exp_up _ _ (by norm_num)
    norm_num [T5, Finset.sum_range_succ]
  have hL2 : (775 / 100000 : ℝ) * ((3123 / 1000 : ℝ) ^ 2 - 1) ≤ 68 / 1000 := by norm_num
  have htb2 := k5c_term_pos (u := dot2 (n5 2) x - r5) (z := dot2 (t5 2) x - s5)
      (a := dot2 (n5 2) w) (b := dot2 (t5 2) w) (D := distSq w (0 : Vec 2))
      (tlo := 3118 / 1000) (tup := 3123 / 1000) (B := 775 / 100000) (L := 68 / 1000)
      (by norm_num) hu2lo hu2up (hu10 2) (hz40 2) (hab 2) hB2 hL2
  have htb3 := k5c_term_pos (u := dot2 (n5 3) x - r5) (z := dot2 (t5 3) x - s5)
      (a := dot2 (n5 3) w) (b := dot2 (t5 3) w) (D := distSq w (0 : Vec 2))
      (tlo := 3118 / 1000) (tup := 3123 / 1000) (B := 775 / 100000) (L := 68 / 1000)
      (by norm_num) hu3lo hu3up (hu10 3) (hz40 3) (hab 3) hB2 hL2
  have hboundL : (-815 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (-33 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (68 / 1000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (68 / 1000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (-33 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2 ≤ -(1 / 140 : ℝ) * distSq w (0 : Vec 2) := by
    rw [k5c_frame w (-815 / 1000) (-33 / 1000) (68 / 1000)]
    have hM00 : (-815 / 1000 : ℝ) + 2 * (-33 / 1000) * c1v ^ 2 + 2 * (68 / 1000) * c2v ^ 2 ≤ -(1 / 140 : ℝ) := by
      have h1 := k5e_c1sq_lo; have h2 := k5e_c2sq_hi
      nlinarith [h1, h2]
    have hM11 : 2 * (-33 / 1000) * (1 - c1v ^ 2) + 2 * (68 / 1000) * (1 - c2v ^ 2) ≤ -(1 / 140 : ℝ) := by
      have h1 := k5e_c1sq_hi; have h2 := k5e_c2sq_lo
      nlinarith [h1, h2]
    have h1 := mul_le_mul_of_nonneg_right hM00 (sq_nonneg (w 0))
    have h2 := mul_le_mul_of_nonneg_right hM11 (sq_nonneg (w 1))
    have h3 : (-1 / 140 : ℝ) * (w 0) ^ 2 + (-1 / 140 : ℝ) * (w 1) ^ 2
        = -(1 / 140 : ℝ) * distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; ring
    linarith [h1, h2, h3]
  have hEcoef : 5 * (2 * 10 * eps5 * 40) ≤ (1 / 2100 : ℝ) := by unfold eps5; norm_num
  have hED : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ (1 / 2100) * distSq w (0 : Vec 2) := by
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h := mul_le_mul_of_nonneg_right hEcoef hD0
    have h' : 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2))
        = (5 * (2 * 10 * eps5 * 40)) * distSq w (0 : Vec 2) := by ring
    rw [h']; exact h
  have hfin : (-815 / 1000 : ℝ) * (dot2 (n5 0) w) ^ 2 + (-33 / 1000 : ℝ) * (dot2 (n5 1) w) ^ 2
      + (68 / 1000 : ℝ) * (dot2 (n5 2) w) ^ 2 + (68 / 1000 : ℝ) * (dot2 (n5 3) w) ^ 2
      + (-33 / 1000 : ℝ) * (dot2 (n5 4) w) ^ 2
      + 5 * ((2 * 10 * eps5 * 40) * distSq w (0 : Vec 2)) ≤ -(1 / 150 : ℝ) * distSq w (0 : Vec 2) := by
    have hc : -(1 / 140 : ℝ) + 1 / 2100 ≤ -(1 / 150 : ℝ) := by norm_num
    have hD0 : 0 ≤ distSq w (0 : Vec 2) := by rw [k5_distSq_zero]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact k5c_combine (c := 1 / 140) (cp := 1 / 2100) (tgt := -(1 / 150)) hboundL hED hD0 hc
  linarith [ht0, htb1, htb2, htb3, htb4, hfin]

end GmmDirectSum
