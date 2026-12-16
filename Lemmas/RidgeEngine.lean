module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.BasicGeometry
public import Lemmas.StrongConcavity
public import Lemmas.StrongMax
public import Lemmas.Certify2D

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private lemma distSq_comm_re {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma distSq_self_re {d : ℕ} (x : Vec d) : distSq x x = 0 := by
  unfold distSq
  simp

private lemma distSq_eq_zero_iff_re {d : ℕ} (x y : Vec d) : distSq x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold distSq at h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), (x i - y i) ^ 2 = 0 := by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => (x i - y i) ^ 2) ?_).mp h
      · exact h'
      · intro i _
        exact sq_nonneg _
    funext i
    have hi := hterm i (Finset.mem_univ i)
    have hsub : x i - y i = 0 := sq_eq_zero_iff.mp hi
    linarith
  · intro h
    subst h
    exact distSq_self_re x

private lemma distSq_pos_of_ne_re {d : ℕ} (x y : Vec d) (hne : x ≠ y) : 0 < distSq x y := by
  have h0 := distSq_nonneg x y
  have hne0 : distSq x y ≠ 0 := by
    intro h
    exact hne ((distSq_eq_zero_iff_re x y).mp h)
  exact lt_of_le_of_ne h0 (Ne.symm hne0)

private lemma distSq_le_two_mul_add_re {d : ℕ} (y p a : Vec d) :
    distSq y a ≤ 2 * distSq y p + 2 * distSq p a := by
  unfold distSq
  calc
    (∑ i : Fin d, (y i - a i) ^ 2)
        = ∑ i : Fin d, ((y i - p i) + (p i - a i)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ ≤ ∑ i : Fin d, (2 * (y i - p i) ^ 2 + 2 * (p i - a i) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro i _
            nlinarith [sq_nonneg ((y i - p i) - (p i - a i))]
    _ = 2 * (∑ i : Fin d, (y i - p i) ^ 2) + 2 * (∑ i : Fin d, (p i - a i) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma distSq_affine_re {d : ℕ} (x₀ x y : Vec d) (t : ℝ) :
    distSq (fun i => x i + t * (y i - x i)) x₀ =
      (1 - t) * distSq x x₀ + t * distSq y x₀ - t * (1 - t) * distSq x y := by
  unfold distSq
  have hsum :
      (1 - t) * (∑ i : Fin d, (x i - x₀ i) ^ 2) + t * (∑ i : Fin d, (y i - x₀ i) ^ 2)
        - t * (1 - t) * (∑ i : Fin d, (x i - y i) ^ 2) =
      ∑ i : Fin d, ((1 - t) * (x i - x₀ i) ^ 2 + t * (y i - x₀ i) ^ 2
        - t * (1 - t) * (x i - y i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem stronglyConcave_of_line_deriv2_2d (f : Vec 2 → ℝ) (hf : ContDiff ℝ 2 f) (a : Vec 2) (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c) (hconc : ∀ x w : Vec 2, distSq x a ≤ R ^ 2 → deriv (deriv (fun t : ℝ => f (fun i => x i + t * w i))) 0 ≤ -c * distSq w (0 : Vec 2)) : IsStronglyConcaveOnBall f a R c := by
  have _ := hR
  refine stronglyConcave_of_seg_deriv2 f a R c hc ?_
  intro x y hx hy
  set w : Vec 2 := fun i => y i - x i
  set u : ℝ → ℝ := fun t => f (fun i : Fin 2 => x i + t * w i)
  have hLineCont : ContDiff ℝ 2 (fun t : ℝ => (fun i : Fin 2 => x i + t * w i)) := by
    have heq : (fun t : ℝ => (fun i : Fin 2 => x i + t * w i)) = fun t : ℝ => x + t • w := by
      funext t i
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have huc : ContDiff ℝ 2 u := by
    have hcomp := hf.comp hLineCont
    simpa [u, Function.comp_def] using hcomp
  have hcont : Continuous u := huc.continuous
  have hdiff : Differentiable ℝ u := huc.differentiable (by norm_num)
  have hderivdiff : Differentiable ℝ (deriv u) := ContDiff.differentiable_deriv_two huc
  refine ⟨hcont.continuousOn, hdiff.differentiableOn, hderivdiff.differentiableOn, ?_⟩
  intro t ht
  set xt : Vec 2 := fun i => x i + t * w i
  have hxt_ball : distSq xt a ≤ R ^ 2 := by
    have hxt_eq : distSq xt a = (1 - t) * distSq x a + t * distSq y a - t * (1 - t) * distSq x y := by
      simpa [xt, w] using distSq_affine_re a x y t
    rw [hxt_eq]
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    have h1 : (1 - t) * distSq x a ≤ (1 - t) * R ^ 2 :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have h2 : t * distSq y a ≤ t * R ^ 2 :=
      mul_le_mul_of_nonneg_left hy ht0
    have hnonneg : 0 ≤ t * (1 - t) * distSq x y :=
      mul_nonneg (mul_nonneg ht0 (by linarith)) (distSq_nonneg x y)
    nlinarith
  have hb := hconc xt w hxt_ball
  have hfun_eq : (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i)) = fun s : ℝ => u (s + t) := by
    funext s
    dsimp [u]
    congr 1
    funext i
    dsimp [xt, w]
    ring
  have hderiv1 : deriv (fun s : ℝ => u (s + t)) = fun s : ℝ => deriv u (s + t) := by
    funext s
    exact deriv_comp_add_const u t s
  have h2shift : deriv (deriv u) t =
      deriv (deriv (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i))) 0 := by
    rw [hfun_eq, hderiv1]
    have h := deriv_comp_add_const (deriv u) t 0
    simpa using h.symm
  rw [h2shift]
  calc
    deriv (deriv (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i))) 0
        ≤ -c * distSq w 0 := hb
    _ = -c * distSq x y := by
        congr 1
        unfold distSq
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp [w]
        ring

theorem certify_mode_ball_2d_closed (f : Vec 2 → ℝ) (hf : ContDiff ℝ 2 f) (a : Vec 2) (R c : ℝ) (hR : 0 < R) (hc : 0 < c) (hconc : ∀ x w : Vec 2, distSq x a ≤ R ^ 2 → deriv (deriv (fun t : ℝ => f (fun i => x i + t * w i))) 0 ≤ -c * distSq w (0 : Vec 2)) (hgrad : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => f (fun j => a j + t * ((Pi.single i (1:ℝ) : Vec 2) j))) 0) ^ 2) < c * R / 6) : ∃ p : Vec 2, distSq p a < (R / 3) ^ 2 ∧ IsStronglyConcaveOnBall f p (R / 2) c ∧ (∀ y : Vec 2, y ≠ p → distSq y p ≤ (R / 2) ^ 2 → f y < f p) := by
  obtain ⟨p, hp_dist, hp_strict⟩ :=
    certify_mode_ball_2d f hf a R c hR hc hconc hgrad
  have hRpos : 0 < R := hR
  have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have hp_le : distSq p a ≤ (R / 3) ^ 2 := le_of_lt hp_dist
  have hball_sub : ∀ x : Vec 2, distSq x p ≤ (R / 2) ^ 2 → distSq x a < R ^ 2 := by
    intro x hx
    have h2 := distSq_le_two_mul_add_re x p a
    have hsmall : 2 * (R / 2) ^ 2 + 2 * (R / 3) ^ 2 < R ^ 2 := by
      nlinarith [hR2pos]
    have h1 : 2 * distSq x p ≤ 2 * (R / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hx (by norm_num)
    have h3 : 2 * distSq p a ≤ 2 * (R / 3) ^ 2 :=
      mul_le_mul_of_nonneg_left hp_le (by norm_num)
    linarith
  have hconc_p : ∀ x w : Vec 2, distSq x p ≤ (R / 2) ^ 2 →
      deriv (deriv (fun t : ℝ => f (fun i => x i + t * w i))) 0 ≤ -c * distSq w (0 : Vec 2) := by
    intro x w hx
    exact hconc x w (le_of_lt (hball_sub x hx))
  have hsc_p : IsStronglyConcaveOnBall f p (R / 2) c :=
    stronglyConcave_of_line_deriv2_2d f hf p (R / 2) c (by positivity) hc hconc_p
  refine ⟨p, hp_dist, hsc_p, ?_⟩
  intro y hyne hy
  let m : Vec 2 := fun i => (1 / 2 : ℝ) * p i + (1 / 2 : ℝ) * y i
  have hm_eq : distSq m p = (1 / 4 : ℝ) * distSq y p := by
    unfold distSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [m]
    ring
  have hdy : 0 < distSq y p := distSq_pos_of_ne_re y p hyne
  have hm_ne : m ≠ p := by
    intro hEq
    have hzero : distSq m p = 0 := by rw [hEq]; exact distSq_self_re p
    rw [hm_eq] at hzero
    nlinarith
  have hb_pos : 0 < (R / 2) ^ 2 := sq_pos_of_pos (by positivity : (0 : ℝ) < R / 2)
  have hm_lt : distSq m p < (R / 2) ^ 2 := by
    rw [hm_eq]
    have hle : (1 / 4 : ℝ) * distSq y p ≤ (1 / 4 : ℝ) * (R / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hy (by norm_num)
    nlinarith
  have hm_strict : f m < f p := hp_strict m hm_lt hm_ne
  have hp_mem : distSq p p ≤ (R / 2) ^ 2 := by
    rw [distSq_self_re]
    positivity
  have hmid := hsc_p.2 p y hp_mem hy (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hRHS : f (fun i : Fin 2 => (1 - (1 / 2 : ℝ)) * p i + (1 / 2 : ℝ) * y i) = f m := by
    congr 1
    funext i
    dsimp [m]
    ring
  rw [hRHS] at hmid
  have hcoeff : (1 - (1 / 2 : ℝ)) * f p + (1 / 2 : ℝ) * f y
      + (c / 2) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * distSq p y
      = (1 / 2 : ℝ) * f p + (1 / 2 : ℝ) * f y + (c / 8) * distSq p y := by ring
  rw [hcoeff] at hmid
  have hpy : distSq p y = distSq y p := distSq_comm_re p y
  have hpos_term : 0 < (c / 8) * distSq y p := by
    have : 0 < c / 8 := by positivity
    exact mul_pos this hdy
  rw [hpy] at hmid
  nlinarith [hmid, hm_strict, hpos_term]

theorem posDefMat_diag2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ∃ P : PosDefMat 2, P.mat 0 0 = a ∧ P.mat 0 1 = 0 ∧ P.mat 1 0 = 0 ∧ P.mat 1 1 = b ∧ P.mat.det = a * b ∧ (∀ v : Vec 2, quadForm P.mat v = a * (v 0) ^ 2 + b * (v 1) ^ 2) := by
  let m : Mat 2 := fun i j => if i = j then (if i = (0 : Fin 2) then a else b) else 0
  have h00 : m 0 0 = a := by simp [m]
  have h01 : m 0 1 = 0 := by simp [m]
  have h10 : m 1 0 = 0 := by simp [m]
  have h11 : m 1 1 = b := by simp [m]
  have hsymm : ∀ i j, m i j = m j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m]
  have hquad : ∀ v : Vec 2, quadForm m v = a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
    intro v
    unfold quadForm
    simp [Fin.sum_univ_two, m]
    ring
  have hpos : ∀ v : Vec 2, (∃ i, v i ≠ 0) → 0 < quadForm m v := by
    intro v hv
    rw [hquad v]
    obtain ⟨i, hi⟩ := hv
    fin_cases i
    · have h0 : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (v 1)]
    · have h1 : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (v 0)]
  have hdet : m.det = a * b := by
    rw [Matrix.det_fin_two]
    simp [h00, h01, h10, h11]
  have hdetpos : 0 < m.det := by rw [hdet]; positivity
  refine ⟨⟨m, hsymm, hpos, hdetpos⟩, h00, h01, h10, h11, hdet, hquad⟩

theorem exp_quad_deriv2 (a b c : ℝ) : deriv (deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c)))) 0 = Real.exp (-(1 / 2 : ℝ) * c) * (((-(1 / 2 : ℝ) * b) ^ 2) + (-(1 / 2 : ℝ) * (2 * a))) := by
  let F : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))
  have hpoly : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * (a * s ^ 2 + b * s + c)) (-(1 / 2 : ℝ) * (2 * a * t + b)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => a * s ^ 2) (2 * a * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul a
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => b * s) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have h3 : HasDerivAt (fun s : ℝ => a * s ^ 2 + b * s + c) (2 * a * t + b) t := by
      have hp := (h1.add h2).add_const c
      convert hp using 1
    have hp := h3.const_mul (-(1 / 2 : ℝ))
    convert hp using 1
  have hFirst : ∀ t : ℝ, HasDerivAt F (F t * (-(1 / 2 : ℝ) * (2 * a * t + b))) t := by
    intro t
    have hcomp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))).comp t (hpoly t)
    have hcomp' : HasDerivAt (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * s ^ 2 + b * s + c)))
        (Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c)) * (-(1 / 2 : ℝ) * (2 * a * t + b))) t := by
      convert hcomp using 1
      · ext s
        rfl
    simpa [F] using hcomp'
  have hderiv_eq : deriv F = fun s : ℝ => F s * (-(1 / 2 : ℝ) * (2 * a * s + b)) := by
    funext s
    exact (hFirst s).deriv
  have hlin : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * (2 * a * s + b)) (-(1 / 2 : ℝ) * (2 * a)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * a * s) (2 * a) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * a)
    have h2 : HasDerivAt (fun s : ℝ => 2 * a * s + b) (2 * a) 0 := by
      simpa using h1.add_const b
    have hp := h2.const_mul (-(1 / 2 : ℝ))
    convert hp using 1
  have hprod : HasDerivAt (fun s : ℝ => F s * (-(1 / 2 : ℝ) * (2 * a * s + b)))
      (F 0 * (-(1 / 2 : ℝ) * (2 * a * 0 + b)) * (-(1 / 2 : ℝ) * (2 * a * 0 + b))
        + F 0 * (-(1 / 2 : ℝ) * (2 * a))) 0 := by
    have hp := (hFirst 0).mul hlin
    convert hp using 1
  have hsecond : deriv (deriv F) 0 =
      (F 0 * (-(1 / 2 : ℝ) * (2 * a * 0 + b))) * (-(1 / 2 : ℝ) * (2 * a * 0 + b))
        + F 0 * (-(1 / 2 : ℝ) * (2 * a)) := by
    rw [hderiv_eq]
    exact hprod.deriv
  rw [hsecond]
  simp [F]
  ring

end GmmDirectSum
