module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Certify2D
public import Lemmas.RidgeEngine

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

lemma sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_bounds :
    2236067977 / 1000000000 < Real.sqrt 5 ∧
      Real.sqrt 5 < 2236067978 / 1000000000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2236067977 / 1000000000)]
    norm_num
  · rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2236067978 / 1000000000)]
    norm_num
noncomputable def ang5 (j : Fin 5) : ℝ := 2 * Real.pi * (j : ℕ) / 5
noncomputable def c1v : ℝ := (Real.sqrt 5 - 1) / 4
noncomputable def c2v : ℝ := (-(Real.sqrt 5) - 1) / 4
lemma cos_ang5_0 : Real.cos (ang5 0) = 1 := by simp [ang5]
lemma cos_ang5_1 : Real.cos (ang5 1) = c1v := by
  have h1 : ang5 1 = 2 * (Real.pi / 5) := by simp [ang5]; ring
  rw [h1, Real.cos_two_mul]
  have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  rw [hc]
  simp [c1v]
  nlinarith [sqrt5_sq]
lemma cos_ang5_2 : Real.cos (ang5 2) = c2v := by
  have h1 : ang5 2 = Real.pi - Real.pi / 5 := by simp [ang5]; ring
  rw [h1, Real.cos_pi_sub]
  have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  rw [hc]
  simp [c2v]
  ring
lemma cos_ang5_3 : Real.cos (ang5 3) = c2v := by
  have h1 : ang5 3 = 2 * Real.pi - ang5 2 := by simp [ang5]; ring
  rw [h1, Real.cos_two_pi_sub, cos_ang5_2]
lemma cos_ang5_4 : Real.cos (ang5 4) = c1v := by
  have h1 : ang5 4 = 2 * Real.pi - ang5 1 := by simp [ang5]; ring
  rw [h1, Real.cos_two_pi_sub, cos_ang5_1]
lemma sin_ang5_sq (j : Fin 5) :
    (Real.sin (ang5 j)) ^ 2 = 1 - (Real.cos (ang5 j)) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (ang5 j)
  linarith
lemma sin_ang5_0 : Real.sin (ang5 0) = 0 := by simp [ang5]
lemma sin_ang5_3 : Real.sin (ang5 3) = -Real.sin (ang5 2) := by
  have h1 : ang5 3 = 2 * Real.pi - ang5 2 := by simp [ang5]; ring
  rw [h1, Real.sin_two_pi_sub]
lemma sin_ang5_4 : Real.sin (ang5 4) = -Real.sin (ang5 1) := by
  have h1 : ang5 4 = 2 * Real.pi - ang5 1 := by simp [ang5]; ring
  rw [h1, Real.sin_two_pi_sub]
noncomputable def dot2 (x y : Vec 2) : ℝ := x 0 * y 0 + x 1 * y 1
noncomputable def n5 (j : Fin 5) : Vec 2 :=
  fun i => if i = (0 : Fin 2) then Real.cos (ang5 j) else Real.sin (ang5 j)
noncomputable def t5 (j : Fin 5) : Vec 2 :=
  fun i => if i = (0 : Fin 2) then -Real.sin (ang5 j) else Real.cos (ang5 j)
lemma n5_0 (j : Fin 5) : n5 j 0 = Real.cos (ang5 j) := by simp [n5]
lemma n5_1 (j : Fin 5) : n5 j 1 = Real.sin (ang5 j) := by simp [n5]
lemma t5_0 (j : Fin 5) : t5 j 0 = -Real.sin (ang5 j) := by simp [t5]
lemma t5_1 (j : Fin 5) : t5 j 1 = Real.cos (ang5 j) := by simp [t5]
lemma n5_dot_n5 (j : Fin 5) : dot2 (n5 j) (n5 j) = 1 := by
  unfold dot2
  rw [n5_0, n5_1]
  have h := Real.cos_sq_add_sin_sq (ang5 j)
  linarith
lemma t5_dot_t5 (j : Fin 5) : dot2 (t5 j) (t5 j) = 1 := by
  unfold dot2
  rw [t5_0, t5_1]
  have h := Real.cos_sq_add_sin_sq (ang5 j)
  nlinarith
lemma n5_dot_t5 (j : Fin 5) : dot2 (n5 j) (t5 j) = 0 := by
  unfold dot2
  rw [n5_0, n5_1, t5_0, t5_1]
  ring
lemma n5_dot_t5' (j : Fin 5) : dot2 (t5 j) (n5 j) = 0 := by
  unfold dot2
  rw [n5_0, n5_1, t5_0, t5_1]
  ring
noncomputable def eps5 : ℝ := 1 / 250000000000
lemma eps5_pos : 0 < eps5 := by norm_num [eps5]
noncomputable def pmat5 (j : Fin 5) : Mat 2 :=
  fun a b => n5 j a * n5 j b + eps5 * t5 j a * t5 j b
lemma pmat5_symm (j : Fin 5) (a b : Fin 2) : pmat5 j a b = pmat5 j b a := by
  unfold pmat5
  ring
lemma pmat5_quad (j : Fin 5) (v : Vec 2) :
    quadForm (pmat5 j) v = (dot2 (n5 j) v) ^ 2 + eps5 * (dot2 (t5 j) v) ^ 2 := by
  unfold quadForm dot2 pmat5
  rw [Fin.sum_univ_two]
  simp [n5_0, n5_1, t5_0, t5_1]
  ring
lemma dots_zero_vec_zero (j : Fin 5) (v : Vec 2)
    (hA : dot2 (n5 j) v = 0) (hB : dot2 (t5 j) v = 0) : v = 0 := by
  unfold dot2 at hA hB
  rw [n5_0, n5_1] at hA
  rw [t5_0, t5_1] at hB
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  have hv0 : v 0 = 0 := by
    have hid : Real.cos (ang5 j) * (Real.cos (ang5 j) * v 0 + Real.sin (ang5 j) * v 1)
        - Real.sin (ang5 j) * (-Real.sin (ang5 j) * v 0 + Real.cos (ang5 j) * v 1) = v 0 := by
      calc
        Real.cos (ang5 j) * (Real.cos (ang5 j) * v 0 + Real.sin (ang5 j) * v 1)
            - Real.sin (ang5 j) * (-Real.sin (ang5 j) * v 0 + Real.cos (ang5 j) * v 1)
            = (Real.cos (ang5 j) ^ 2 + Real.sin (ang5 j) ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hcs]; ring
    rw [hA, hB] at hid
    linarith
  have hv1 : v 1 = 0 := by
    have hid : Real.sin (ang5 j) * (Real.cos (ang5 j) * v 0 + Real.sin (ang5 j) * v 1)
        + Real.cos (ang5 j) * (-Real.sin (ang5 j) * v 0 + Real.cos (ang5 j) * v 1) = v 1 := by
      calc
        Real.sin (ang5 j) * (Real.cos (ang5 j) * v 0 + Real.sin (ang5 j) * v 1)
            + Real.cos (ang5 j) * (-Real.sin (ang5 j) * v 0 + Real.cos (ang5 j) * v 1)
            = (Real.cos (ang5 j) ^ 2 + Real.sin (ang5 j) ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hcs]; ring
    rw [hA, hB] at hid
    linarith
  funext i
  fin_cases i <;> simp [hv0, hv1]
lemma pmat5_pos (j : Fin 5) (v : Vec 2) (hv : ∃ i, v i ≠ 0) :
    0 < quadForm (pmat5 j) v := by
  rw [pmat5_quad]
  set A := dot2 (n5 j) v
  set B := dot2 (t5 j) v
  have hA_B : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    rw [not_or] at h
    obtain ⟨hA0, hB0⟩ := h
    have hAeq : A = 0 := by by_contra hne; exact hA0 hne
    have hBeq : B = 0 := by by_contra hne; exact hB0 hne
    have hzero := dots_zero_vec_zero j v hAeq hBeq
    obtain ⟨i, hi⟩ := hv
    exact hi (by rw [hzero]; rfl)
  rcases hA_B with hA | hB
  · have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have he : 0 ≤ eps5 * B ^ 2 := mul_nonneg eps5_pos.le hB2
    nlinarith
  · have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    have he : 0 < eps5 * B ^ 2 := mul_pos eps5_pos hB2
    nlinarith
lemma pmat5_det (j : Fin 5) : (pmat5 j).det = eps5 := by
  rw [Matrix.det_fin_two]
  unfold pmat5
  rw [n5_0, n5_1, t5_0, t5_1]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  have hid : (Real.cos (ang5 j) * Real.cos (ang5 j) + eps5 * -Real.sin (ang5 j) * -Real.sin (ang5 j)) *
        (Real.sin (ang5 j) * Real.sin (ang5 j) + eps5 * Real.cos (ang5 j) * Real.cos (ang5 j)) -
      (Real.cos (ang5 j) * Real.sin (ang5 j) + eps5 * -Real.sin (ang5 j) * Real.cos (ang5 j)) *
        (Real.sin (ang5 j) * Real.cos (ang5 j) + eps5 * Real.cos (ang5 j) * -Real.sin (ang5 j))
      = eps5 * (Real.cos (ang5 j) ^ 2 + Real.sin (ang5 j) ^ 2) ^ 2 := by ring
  rw [hid, hcs]
  ring
noncomputable def pdef5 (j : Fin 5) : PosDefMat 2 :=
  { mat := pmat5 j
    symm := pmat5_symm j
    pos := pmat5_pos j
    det_pos := by rw [pmat5_det j]; exact eps5_pos }
noncomputable def r5 : ℝ := 313 / 200
noncomputable def s5 : ℝ := 30
noncomputable def mean5 (j : Fin 5) : Vec 2 :=
  fun i => r5 * n5 j i + s5 * t5 j i
noncomputable def seedK5M : EqualWeightGMM 2 5 :=
  { mean := mean5
    prec := pdef5 }
lemma sqrt_det5 (j : Fin 5) : Real.sqrt (pdef5 j).mat.det = 1 / 500000 := by
  change Real.sqrt (pmat5 j).det = 1 / 500000
  rw [pmat5_det]
  have h : eps5 = (1 / 500000 : ℝ) ^ 2 := by norm_num [eps5]
  rw [h, Real.sqrt_sq (by norm_num)]
lemma mean5_dot_n (j : Fin 5) : dot2 (n5 j) (mean5 j) = r5 := by
  unfold mean5 dot2
  simp only [n5_0, n5_1, t5_0, t5_1]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  calc
    Real.cos (ang5 j) * (r5 * Real.cos (ang5 j) + s5 * -Real.sin (ang5 j)) +
        Real.sin (ang5 j) * (r5 * Real.sin (ang5 j) + s5 * Real.cos (ang5 j))
        = r5 * (Real.cos (ang5 j) ^ 2 + Real.sin (ang5 j) ^ 2) := by ring
    _ = r5 := by rw [hcs]; ring
lemma mean5_dot_t (j : Fin 5) : dot2 (t5 j) (mean5 j) = s5 := by
  unfold mean5 dot2
  simp only [n5_0, n5_1, t5_0, t5_1]
  have hcs := Real.cos_sq_add_sin_sq (ang5 j)
  calc
    -Real.sin (ang5 j) * (r5 * Real.cos (ang5 j) + s5 * -Real.sin (ang5 j)) +
        Real.cos (ang5 j) * (r5 * Real.sin (ang5 j) + s5 * Real.cos (ang5 j))
        = s5 * (Real.cos (ang5 j) ^ 2 + Real.sin (ang5 j) ^ 2) := by ring
    _ = s5 := by rw [hcs]; ring
lemma dot2_sub_right (j : Fin 5) (x : Vec 2) :
    dot2 (n5 j) (fun i => x i - mean5 j i) = dot2 (n5 j) x - r5 := by
  have h := mean5_dot_n j
  unfold dot2 at h ⊢
  rw [show n5 j 0 * (x 0 - mean5 j 0) + n5 j 1 * (x 1 - mean5 j 1) =
        (n5 j 0 * x 0 + n5 j 1 * x 1) - (n5 j 0 * mean5 j 0 + n5 j 1 * mean5 j 1) by ring]
  rw [h]
lemma dot2_sub_right_t (j : Fin 5) (x : Vec 2) :
    dot2 (t5 j) (fun i => x i - mean5 j i) = dot2 (t5 j) x - s5 := by
  have h := mean5_dot_t j
  unfold dot2 at h ⊢
  rw [show t5 j 0 * (x 0 - mean5 j 0) + t5 j 1 * (x 1 - mean5 j 1) =
        (t5 j 0 * x 0 + t5 j 1 * x 1) - (t5 j 0 * mean5 j 0 + t5 j 1 * mean5 j 1) by ring]
  rw [h]
noncomputable def F5 (e : ℝ) (x : Vec 2) : ℝ :=
  ∑ j : Fin 5,
    Real.exp (-(1 / 2 : ℝ) *
      ((dot2 (n5 j) x - r5) ^ 2 + e * (dot2 (t5 j) x - s5) ^ 2))
lemma seedK5_density (x : Vec 2) :
    gmmDensity seedK5M x = (1 / (10 * Real.pi * 500000)) * F5 eps5 x := by
  unfold gmmDensity F5
  have hpi : Real.sqrt ((2 * Real.pi) ^ 2) = 2 * Real.pi := by
    rw [Real.sqrt_sq (by positivity)]
  rw [hpi]
  have hterm : ∀ j : Fin 5,
      Real.sqrt (seedK5M.prec j).mat.det *
          Real.exp (-(1 / 2 : ℝ) * quadForm (seedK5M.prec j).mat (fun i => x i - seedK5M.mean j i))
        = (1 / 500000) *
          Real.exp (-(1 / 2 : ℝ) *
            ((dot2 (n5 j) x - r5) ^ 2 + eps5 * (dot2 (t5 j) x - s5) ^ 2)) := by
    intro j
    have hs : Real.sqrt (seedK5M.prec j).mat.det = 1 / 500000 := by
      change Real.sqrt (pmat5 j).det = 1 / 500000
      rw [pmat5_det]
      have h : eps5 = (1 / 500000 : ℝ) ^ 2 := by norm_num [eps5]
      rw [h, Real.sqrt_sq (by norm_num)]
    have hq : quadForm (seedK5M.prec j).mat (fun i => x i - seedK5M.mean j i)
        = (dot2 (n5 j) x - r5) ^ 2 + eps5 * (dot2 (t5 j) x - s5) ^ 2 := by
      change quadForm (pmat5 j) (fun i => x i - mean5 j i) =
        (dot2 (n5 j) x - r5) ^ 2 + eps5 * (dot2 (t5 j) x - s5) ^ 2
      rw [pmat5_quad, dot2_sub_right, dot2_sub_right_t]
    rw [hs, hq]
  have hsum : (∑ j : Fin 5,
      Real.sqrt (seedK5M.prec j).mat.det *
          Real.exp (-(1 / 2 : ℝ) * quadForm (seedK5M.prec j).mat (fun i => x i - seedK5M.mean j i)))
      = ∑ j : Fin 5, (1 / 500000) *
          Real.exp (-(1 / 2 : ℝ) *
            ((dot2 (n5 j) x - r5) ^ 2 + eps5 * (dot2 (t5 j) x - s5) ^ 2)) :=
    Finset.sum_congr rfl (fun j _ => hterm j)
  rw [hsum, ← Finset.mul_sum]
  field_simp [Real.pi_ne_zero]
  ring
noncomputable def lineA (j : Fin 5) (e : ℝ) (w : Vec 2) : ℝ :=
  (dot2 (n5 j) w) ^ 2 + e * (dot2 (t5 j) w) ^ 2
noncomputable def lineB (j : Fin 5) (e : ℝ) (x w : Vec 2) : ℝ :=
  (dot2 (n5 j) x - r5) * (dot2 (n5 j) w)
    + e * (dot2 (t5 j) x - s5) * (dot2 (t5 j) w)
noncomputable def lineC (j : Fin 5) (e : ℝ) (x : Vec 2) : ℝ :=
  (dot2 (n5 j) x - r5) ^ 2 + e * (dot2 (t5 j) x - s5) ^ 2
lemma F5_eq_lineC (e : ℝ) (x : Vec 2) :
    F5 e x = ∑ j : Fin 5, Real.exp (-(1 / 2 : ℝ) * lineC j e x) := by
  unfold F5 lineC
  rfl
lemma lineC_affine (j : Fin 5) (e : ℝ) (x w : Vec 2) (t : ℝ) :
    lineC j e (fun i => x i + t * w i) =
      lineA j e w * t ^ 2 + 2 * lineB j e x w * t + lineC j e x := by
  unfold lineC lineA lineB dot2
  simp only
  ring
lemma exp_quad_deriv1' (A B C : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (A * t ^ 2 + 2 * B * t + C))) 0 =
      Real.exp (-(1 / 2 : ℝ) * C) * (-B) := by
  have hpoly : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (A * t ^ 2 + 2 * B * t + C))
      (-(1 / 2 : ℝ) * (2 * B)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => A * t ^ 2) (0 : ℝ) 0 := by
      have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul A
      simpa using hp
    have h2 : HasDerivAt (fun t : ℝ => 2 * B * t) (2 * B) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * B)
    have h3 : HasDerivAt (fun t : ℝ => A * t ^ 2 + 2 * B * t + C) (2 * B) 0 := by
      have hp := (h1.add h2).add_const C
      simpa using hp
    have hp := h3.const_mul (-(1 / 2 : ℝ))
    convert hp using 1
  have hcomp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (A * (0 : ℝ) ^ 2 + 2 * B * (0 : ℝ) + C))).comp (0 : ℝ) hpoly
  have hcomp' : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (A * t ^ 2 + 2 * B * t + C)))
      (Real.exp (-(1 / 2 : ℝ) * C) * (-(1 / 2 : ℝ) * (2 * B))) 0 := by
    convert hcomp using 1
    · ext s
      rfl
    · ring
  rw [hcomp'.deriv]
  ring
lemma term_line_deriv1 (j : Fin 5) (e : ℝ) (x w : Vec 2) :
    deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i))) 0 =
      Real.exp (-(1 / 2 : ℝ) * lineC j e x) * (-(lineB j e x w)) := by
  have hfun : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i)))
      = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
          (lineA j e w * t ^ 2 + 2 * lineB j e x w * t + lineC j e x)) := by
    funext t
    rw [lineC_affine]
  rw [hfun, exp_quad_deriv1']
lemma term_line_deriv2 (j : Fin 5) (e : ℝ) (x w : Vec 2) :
    deriv (deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i)))) 0 =
      Real.exp (-(1 / 2 : ℝ) * lineC j e x) * ((lineB j e x w) ^ 2 - lineA j e w) := by
  have hfun : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i)))
      = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
          (lineA j e w * t ^ 2 + 2 * lineB j e x w * t + lineC j e x)) := by
    funext t
    rw [lineC_affine]
  rw [hfun, exp_quad_deriv2]
  ring
lemma F5_line_deriv1 (e : ℝ) (x w : Vec 2) :
    deriv (fun t : ℝ => F5 e (fun i => x i + t * w i)) 0 =
      ∑ j : Fin 5, Real.exp (-(1 / 2 : ℝ) * lineC j e x) * (-(lineB j e x w)) := by
  have hfun : (fun t : ℝ => F5 e (fun i => x i + t * w i)) =
      ∑ j : Fin 5, fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i)) := by
    funext t
    rw [F5_eq_lineC]
    simp
  rw [hfun, deriv_sum]
  · refine Finset.sum_congr rfl (fun j _ => term_line_deriv1 j e x w)
  · intro j _
    have hfunj : (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + t * w i)))
        = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
            (lineA j e w * t ^ 2 + 2 * lineB j e x w * t + lineC j e x)) := by
      funext t
      rw [lineC_affine]
    rw [hfunj]
    fun_prop
lemma F5_line_deriv_fun (e : ℝ) (x w : Vec 2) :
    deriv (fun t : ℝ => F5 e (fun i => x i + t * w i)) =
      fun t : ℝ => ∑ j : Fin 5,
        deriv (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i))) t := by
  funext t
  have hfun : (fun s : ℝ => F5 e (fun i => x i + s * w i)) =
      ∑ j : Fin 5, fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i)) := by
    funext s
    rw [F5_eq_lineC]
    simp
  rw [hfun, deriv_sum]
  intro j _
  have hfunj : (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i)))
      = fun s : ℝ => Real.exp (-(1 / 2 : ℝ) *
          (lineA j e w * s ^ 2 + 2 * lineB j e x w * s + lineC j e x)) := by
    funext s
    rw [lineC_affine]
  rw [hfunj]
  fun_prop
lemma F5_line_deriv2 (e : ℝ) (x w : Vec 2) :
    deriv (deriv (fun t : ℝ => F5 e (fun i => x i + t * w i))) 0 =
      ∑ j : Fin 5, Real.exp (-(1 / 2 : ℝ) * lineC j e x) *
        ((lineB j e x w) ^ 2 - lineA j e w) := by
  rw [F5_line_deriv_fun]
  have hfun2 : (fun t : ℝ => ∑ j : Fin 5,
      deriv (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i))) t) =
      ∑ j : Fin 5, fun t : ℝ =>
        deriv (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i))) t := by
    funext t
    simp
  rw [hfun2, deriv_sum]
  · refine Finset.sum_congr rfl (fun j _ => term_line_deriv2 j e x w)
  · intro j _
    have hC : ContDiff ℝ 2 (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i))) := by
      have hfunj : (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * lineC j e (fun i => x i + s * w i)))
          = fun s : ℝ => Real.exp (-(1 / 2 : ℝ) *
              (lineA j e w * s ^ 2 + 2 * lineB j e x w * s + lineC j e x)) := by
        funext s
        rw [lineC_affine]
      rw [hfunj]
      fun_prop
    exact (ContDiff.differentiable_deriv_two hC) 0
noncomputable def F5H (e : ℝ) (x w : Vec 2) : ℝ :=
  deriv (deriv (fun t : ℝ => F5 e (fun i => x i + t * w i))) 0
noncomputable def F5G (e : ℝ) (x w : Vec 2) : ℝ :=
  deriv (fun t : ℝ => F5 e (fun i => x i + t * w i)) 0
lemma F5_contDiff (e : ℝ) : ContDiff ℝ 2 (F5 e) := by
  rw [show F5 e = fun x : Vec 2 => ∑ j : Fin 5, Real.exp (-(1 / 2 : ℝ) * lineC j e x) by
    funext x; rw [F5_eq_lineC]]
  refine ContDiff.sum ?_
  intro j _
  unfold lineC dot2
  fun_prop
noncomputable def T5 (N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (-x) ^ j / ((Nat.factorial j : ℕ) : ℝ)
lemma T5_bounds (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    T5 (2 * m + 2) x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ T5 (2 * m + 1) x := by
  simpa [T5] using exp_taylor_bounds x hx m
lemma exp_neg_lower_split (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : 0 < q) (m : ℕ)
    (hT : 0 ≤ T5 (2 * m + 2) (x / q)) :
    T5 (2 * m + 2) (x / q) ^ q ≤ Real.exp (-x) := by
  have hxq : 0 ≤ x / q := div_nonneg hx (Nat.cast_nonneg q)
  have hb := (T5_bounds (x / q) hxq m).1
  have hsplit : Real.exp (-x) = Real.exp (-(x / q)) ^ q := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    have harg : (q : ℝ) * (-(x / q)) = -x := by field_simp [hqR]
    rw [← harg, Real.exp_nat_mul]
  rw [hsplit]
  exact pow_le_pow_left₀ hT hb q
lemma exp_neg_upper_split (x : ℝ) (hx : 0 ≤ x) (q : ℕ) (hq : 0 < q) (m : ℕ) :
    Real.exp (-x) ≤ T5 (2 * m + 1) (x / q) ^ q := by
  have hxq : 0 ≤ x / q := div_nonneg hx (Nat.cast_nonneg q)
  have hb := (T5_bounds (x / q) hxq m).2
  have hsplit : Real.exp (-x) = Real.exp (-(x / q)) ^ q := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    have harg : (q : ℝ) * (-(x / q)) = -x := by field_simp [hqR]
    rw [← harg, Real.exp_nat_mul]
  rw [hsplit]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hb q
lemma exp_neg_bracket (x tlo thi alo bhi : ℝ)
    (hxlo : tlo ≤ x) (hxhi : x ≤ thi) (htlo : 0 ≤ tlo) (hthi : 0 ≤ thi)
    (q : ℕ) (hq : 0 < q)
    (hT_hi : 0 ≤ T5 10 (thi / q)) (_hT_lo : 0 ≤ T5 10 (tlo / q))
    (hlow : alo ≤ T5 10 (thi / q) ^ q) (hup : T5 9 (tlo / q) ^ q ≤ bhi) :
    alo ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ bhi := by
  have h_hi : T5 10 (thi / q) ^ q ≤ Real.exp (-thi) :=
    exp_neg_lower_split thi hthi q hq 4 hT_hi
  have h_lo : Real.exp (-tlo) ≤ T5 9 (tlo / q) ^ q :=
    exp_neg_upper_split tlo htlo q hq 4
  constructor
  · exact le_trans hlow (le_trans h_hi (Real.exp_le_exp.mpr (by linarith)))
  · exact le_trans (Real.exp_le_exp.mpr (by linarith)) (le_trans h_lo hup)
noncomputable def a1x : ℝ := -10193 / 5597
noncomputable def a2x : ℝ := 34031 / 6782
noncomputable def a3x : ℝ := 25893 / 13465

noncomputable def a1v : Vec 2 := fun i => if i = (0 : Fin 2) then a1x else 0
noncomputable def a2v : Vec 2 := fun i => if i = (0 : Fin 2) then a2x else 0
noncomputable def a3v : Vec 2 := fun i => if i = (0 : Fin 2) then a3x else 0

lemma k5_distSq_zero (x : Vec 2) : distSq x (0 : Vec 2) = (x 0) ^ 2 + (x 1) ^ 2 := by
  unfold distSq; rw [Fin.sum_univ_two]; simp
lemma k5_distSq_a1v (x : Vec 2) : distSq x a1v = (x 0 - a1x) ^ 2 + (x 1) ^ 2 := by
  unfold distSq a1v; rw [Fin.sum_univ_two]; simp
lemma k5_distSq_a2v (x : Vec 2) : distSq x a2v = (x 0 - a2x) ^ 2 + (x 1) ^ 2 := by
  unfold distSq a2v; rw [Fin.sum_univ_two]; simp
lemma k5_distSq_a3v (x : Vec 2) : distSq x a3v = (x 0 - a3x) ^ 2 + (x 1) ^ 2 := by
  unfold distSq a3v; rw [Fin.sum_univ_two]; simp

noncomputable def k5g (u : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * u ^ 2)
noncomputable def k5h (z : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * eps5 * z ^ 2)

lemma k5_exp_prod (u z : ℝ) :
    Real.exp (-(1 / 2 : ℝ) * (u ^ 2 + eps5 * z ^ 2)) = k5g u * k5h z := by
  unfold k5g k5h
  rw [← Real.exp_add]
  congr 1
  ring

lemma k5_g_pos (u : ℝ) : 0 < k5g u := by unfold k5g; exact Real.exp_pos _
lemma k5_h_pos (z : ℝ) : 0 < k5h z := by unfold k5h; exact Real.exp_pos _
lemma k5_g_le_one (u : ℝ) : k5g u ≤ 1 := by
  unfold k5g; apply Real.exp_le_one_iff.mpr; nlinarith [sq_nonneg u]
lemma k5_h_le_one (z : ℝ) : k5h z ≤ 1 := by
  unfold k5h; apply Real.exp_le_one_iff.mpr
  have hz : 0 ≤ (1 / 2 : ℝ) * eps5 * z ^ 2 := by
    have := eps5_pos; positivity
  nlinarith
lemma k5_h_ge_sub (z : ℝ) : 1 - (1 / 2 : ℝ) * eps5 * z ^ 2 ≤ k5h z := by
  unfold k5h
  have h := Real.add_one_le_exp (-((1 / 2 : ℝ) * eps5 * z ^ 2))
  have h' : 1 - (1 / 2 : ℝ) * eps5 * z ^ 2 ≤
      Real.exp (-((1 / 2 : ℝ) * eps5 * z ^ 2)) := by linarith
  convert h' using 1
  ring

lemma k5_abs_le_sq (a r : ℝ) (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := by
  have h' := sq_le_sq.mp h; simpa [abs_of_nonneg hr] using h'
lemma k5_sq_le_abs (a b : ℝ) (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans (abs_nonneg a) h
  have h' : |a| ≤ |b| := by simpa [abs_of_nonneg hb] using h
  exact sq_le_sq.mpr h'

lemma k5e_c1_lo : (309016994 : ℝ) / 1000000000 ≤ c1v := by
  unfold c1v; have h := sqrt5_bounds.1; linarith
lemma k5e_c1_hi : c1v ≤ (309016995 : ℝ) / 1000000000 := by
  unfold c1v; have h := sqrt5_bounds.2; linarith
lemma k5e_c2eq : c2v = -c1v - 1 / 2 := by unfold c2v c1v; ring
lemma k5e_c2_lo : (-809016995 : ℝ) / 1000000000 ≤ c2v := by
  rw [k5e_c2eq]; have h := k5e_c1_hi; linarith
lemma k5e_c2_hi : c2v ≤ (-809016994 : ℝ) / 1000000000 := by
  rw [k5e_c2eq]; have h := k5e_c1_lo; linarith
lemma k5e_c1sq_lo : (954915 : ℝ) / 10000000 ≤ c1v ^ 2 := by
  have h1 := k5e_c1_lo
  have h2 : (0 : ℝ) ≤ (309016994 : ℝ) / 1000000000 := by norm_num
  nlinarith [h1, h2]
lemma k5e_c1sq_hi : c1v ^ 2 ≤ (954916 : ℝ) / 10000000 := by
  have h1 := k5e_c1_hi; have h0 := k5e_c1_lo
  nlinarith [h1, h0]
lemma k5e_c2sq_lo : (6545084 : ℝ) / 10000000 ≤ c2v ^ 2 := by
  have h1 := k5e_c2_hi; have h0 := k5e_c2_lo
  nlinarith [h1, h0]
lemma k5e_c2sq_hi : c2v ^ 2 ≤ (6545085 : ℝ) / 10000000 := by
  have h1 := k5e_c2_lo; have h0 := k5e_c2_hi
  nlinarith [h1, h0]
lemma k5e_s1sq : (Real.sin (ang5 1)) ^ 2 = 1 - c1v ^ 2 := by
  rw [sin_ang5_sq 1, cos_ang5_1]
lemma k5e_s2sq : (Real.sin (ang5 2)) ^ 2 = 1 - c2v ^ 2 := by
  rw [sin_ang5_sq 2, cos_ang5_2]
lemma k5e_s1_pos : 0 < Real.sin (ang5 1) := by
  have h1 : ang5 1 = 2 * Real.pi / 5 := by unfold ang5; norm_num
  rw [h1]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · have := Real.pi_pos; nlinarith
lemma k5e_s2_pos : 0 < Real.sin (ang5 2) := by
  have h1 : ang5 2 = 4 * Real.pi / 5 := by unfold ang5; norm_num; ring
  rw [h1]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · have := Real.pi_pos; nlinarith
lemma k5e_s1_lo : (951056 : ℝ) / 1000000 ≤ Real.sin (ang5 1) := by
  have h : ((951056 : ℝ) / 1000000) ^ 2 ≤ (Real.sin (ang5 1)) ^ 2 := by
    rw [k5e_s1sq]; have := k5e_c1sq_hi; linarith
  have h2 := sq_le_sq.mp h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (951056 : ℝ) / 1000000), abs_of_pos k5e_s1_pos] at h2
  exact h2
lemma k5e_s1_hi : Real.sin (ang5 1) ≤ (951057 : ℝ) / 1000000 := by
  have h : (Real.sin (ang5 1)) ^ 2 ≤ ((951057 : ℝ) / 1000000) ^ 2 := by
    rw [k5e_s1sq]; have := k5e_c1sq_lo; linarith
  have h2 := sq_le_sq.mp h
  rw [abs_of_pos k5e_s1_pos, abs_of_pos (by norm_num : (0 : ℝ) < (951057 : ℝ) / 1000000)] at h2
  exact h2
lemma k5e_s2_lo : (587785 : ℝ) / 1000000 ≤ Real.sin (ang5 2) := by
  have h : ((587785 : ℝ) / 1000000) ^ 2 ≤ (Real.sin (ang5 2)) ^ 2 := by
    rw [k5e_s2sq]; have := k5e_c2sq_hi; linarith
  have h2 := sq_le_sq.mp h
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (587785 : ℝ) / 1000000), abs_of_pos k5e_s2_pos] at h2
  exact h2
lemma k5e_s2_hi : Real.sin (ang5 2) ≤ (587786 : ℝ) / 1000000 := by
  have h : (Real.sin (ang5 2)) ^ 2 ≤ ((587786 : ℝ) / 1000000) ^ 2 := by
    rw [k5e_s2sq]; have := k5e_c2sq_lo; linarith
  have h2 := sq_le_sq.mp h
  rw [abs_of_pos k5e_s2_pos, abs_of_pos (by norm_num : (0 : ℝ) < (587786 : ℝ) / 1000000)] at h2
  exact h2

end GmmDirectSum
