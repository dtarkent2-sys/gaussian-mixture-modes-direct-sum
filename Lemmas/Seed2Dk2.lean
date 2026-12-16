module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Certify2D
public import Lemmas.BasicGeometry
public import Lemmas.StrongConcavity
public import Lemmas.StrongMax
public import Lemmas.RidgeEngine

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

noncomputable def k2P0 : PosDefMat 2 := (posDefMat_diag2 1 (1 / 1000000) (by norm_num) (by norm_num)).choose
noncomputable def k2P1 : PosDefMat 2 := (posDefMat_diag2 (1 / 1000000) 1 (by norm_num) (by norm_num)).choose
lemma k2P0_quad (v : Vec 2) : quadForm k2P0.mat v = (v 0) ^ 2 + (1 / 1000000) * (v 1) ^ 2 := by
  have h := (posDefMat_diag2 1 (1 / 1000000) (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, _, hquad⟩
  simpa [k2P0] using hquad v
lemma k2P1_quad (v : Vec 2) : quadForm k2P1.mat v = (1 / 1000000) * (v 0) ^ 2 + (v 1) ^ 2 := by
  have h := (posDefMat_diag2 (1 / 1000000) 1 (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, _, hquad⟩
  simpa [k2P1] using hquad v
lemma k2P0_det : k2P0.mat.det = 1 / 1000000 := by
  have h := (posDefMat_diag2 1 (1 / 1000000) (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, hdet, _⟩
  simpa [k2P0] using hdet
lemma k2P1_det : k2P1.mat.det = 1 / 1000000 := by
  have h := (posDefMat_diag2 (1 / 1000000) 1 (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, hdet, _⟩
  simpa [k2P1] using hdet
lemma k2P0_sqrt_det : Real.sqrt k2P0.mat.det = 1 / 1000 := by
  rw [k2P0_det]
  have h : (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
lemma k2P1_sqrt_det : Real.sqrt k2P1.mat.det = 1 / 1000 := by
  rw [k2P1_det]
  have h : (1 / 1000000 : ℝ) = (1 / 1000) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

noncomputable def k2Mu0 : Vec 2 := fun i => if i = (0 : Fin 2) then 0 else 20
noncomputable def k2Mu1 : Vec 2 := fun i => if i = (0 : Fin 2) then 20 else 0
noncomputable def k2A1 : Vec 2 := fun i => if i = (0 : Fin 2) then 0 else 20
noncomputable def k2A2 : Vec 2 := fun i => if i = (0 : Fin 2) then 20 else 0

noncomputable def seedK2M : EqualWeightGMM 2 2 :=
  { mean := fun i => if i = (0 : Fin 2) then k2Mu0 else k2Mu1
    prec := fun i => if i = (0 : Fin 2) then k2P0 else k2P1 }

noncomputable def k2F (x : Vec 2) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) +
  Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2))

lemma seedK2_density (x : Vec 2) :
    gmmDensity seedK2M x = (1 / (4000 * Real.pi)) * k2F x := by
  unfold gmmDensity k2F
  rw [Fin.sum_univ_two]
  simp [seedK2M, k2Mu0, k2Mu1, k2P0_sqrt_det, k2P1_sqrt_det, k2P0_quad, k2P1_quad,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  field_simp [Real.pi_ne_zero]
  ring

lemma k2F_contDiff : ContDiff ℝ 2 k2F := by
  unfold k2F
  fun_prop

private lemma exp_quad_deriv1 (a b c : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))) 0 =
      Real.exp (-(1 / 2 : ℝ) * c) * (-(1 / 2 : ℝ) * b) := by
  let F : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))
  have hpoly : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * (a * s ^ 2 + b * s + c)) (-(1 / 2 : ℝ) * b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => a * s ^ 2) (0 : ℝ) 0 := by
      have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul a
      simpa using hp
    have h2 : HasDerivAt (fun s : ℝ => b * s) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    have h3 : HasDerivAt (fun s : ℝ => a * s ^ 2 + b * s + c) b 0 := by
      have hp := (h1.add h2).add_const c
      simpa using hp
    have hp := h3.const_mul (-(1 / 2 : ℝ))
    convert hp using 1
  have hcomp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (a * (0 : ℝ) ^ 2 + b * (0 : ℝ) + c))).comp (0 : ℝ) hpoly
  have hcomp' : HasDerivAt F (Real.exp (-(1 / 2 : ℝ) * c) * (-(1 / 2 : ℝ) * b)) 0 := by
    convert hcomp using 1
    · ext s
      rfl
    · simp
  exact hcomp'.deriv

private lemma deriv2_add (f g : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (deriv f)) (hdg : Differentiable ℝ (deriv g)) (t : ℝ) :
    deriv (deriv (fun s => f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have h1 : deriv (fun s => f s + g s) = fun s => deriv f s + deriv g s := by
    funext s
    exact deriv_add (hf s) (hg s)
  rw [h1]
  exact deriv_add (hdf t) (hdg t)

private lemma k2F_deriv_line (x w : Vec 2) :
    deriv (fun t : ℝ => k2F (fun i => x i + t * w i)) 0 =
      -(Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) *
          (x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1) +
        Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) *
          ((1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * ((x 0 + t * w 0) ^ 2 + (1 / 1000000) * (x 1 + t * w 1 - 20) ^ 2))
  let g : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 + t * w 0 - 20) ^ 2 + (x 1 + t * w 1) ^ 2))
  have hF : (fun t : ℝ => k2F (fun i => x i + t * w i)) = fun t => f t + g t := by
    funext t
    simp [k2F, f, g]
  have hfC : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hgC : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hfD : Differentiable ℝ f := hfC.differentiable (by norm_num)
  have hgD : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hfd : deriv f 0 + deriv g 0 = deriv (fun s => f s + g s) 0 :=
    (deriv_add (hfD 0) (hgD 0)).symm
  rw [hF, ← hfd]
  have hf1 : deriv f 0 = Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) *
      (-(1 / 2 : ℝ) * (2 * x 0 * w 0 + 2 * (1 / 1000000) * (x 1 - 20) * w 1)) := by
    have heq : f = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
        ((w 0 ^ 2 + (1 / 1000000) * w 1 ^ 2) * t ^ 2 +
          (2 * x 0 * w 0 + 2 * (1 / 1000000) * (x 1 - 20) * w 1) * t +
          ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2))) := by
      funext t; simp only [f]; congr 1; ring
    rw [heq, exp_quad_deriv1]
  have hg1 : deriv g 0 = Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) *
      (-(1 / 2 : ℝ) * (2 * (1 / 1000000) * (x 0 - 20) * w 0 + 2 * x 1 * w 1)) := by
    have heq : g = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
        (((1 / 1000000) * w 0 ^ 2 + w 1 ^ 2) * t ^ 2 +
          (2 * (1 / 1000000) * (x 0 - 20) * w 0 + 2 * x 1 * w 1) * t +
          ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2))) := by
      funext t; simp only [g]; congr 1; ring
    rw [heq, exp_quad_deriv1]
  rw [hf1, hg1]
  ring

private lemma k2F_second_deriv_line (x w : Vec 2) :
    deriv (deriv (fun t : ℝ => k2F (fun i => x i + t * w i))) 0 =
      Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) *
        (((x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1) ^ 2) -
          ((w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2)) +
      Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) *
        ((((1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1) ^ 2) -
          ((1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * ((x 0 + t * w 0) ^ 2 + (1 / 1000000) * (x 1 + t * w 1 - 20) ^ 2))
  let g : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 + t * w 0 - 20) ^ 2 + (x 1 + t * w 1) ^ 2))
  have hF : (fun t : ℝ => k2F (fun i => x i + t * w i)) = fun t => f t + g t := by
    funext t; simp [k2F, f, g]
  have hfC : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hgC : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hfD : Differentiable ℝ f := hfC.differentiable (by norm_num)
  have hgD : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hfd : Differentiable ℝ (deriv f) := ContDiff.differentiable_deriv_two hfC
  have hgd : Differentiable ℝ (deriv g) := ContDiff.differentiable_deriv_two hgC
  have h2 := deriv2_add f g hfD hgD hfd hgd 0
  rw [hF, h2]
  have hf2 : deriv (deriv f) 0 = Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) *
      ((-(1 / 2 : ℝ) * (2 * x 0 * w 0 + 2 * (1 / 1000000) * (x 1 - 20) * w 1)) ^ 2 +
        (-(1 / 2 : ℝ) * (2 * (w 0 ^ 2 + (1 / 1000000) * w 1 ^ 2)))) := by
    have heq : f = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
        ((w 0 ^ 2 + (1 / 1000000) * w 1 ^ 2) * t ^ 2 +
          (2 * x 0 * w 0 + 2 * (1 / 1000000) * (x 1 - 20) * w 1) * t +
          ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2))) := by
      funext t; simp only [f]; congr 1; ring
    rw [heq, exp_quad_deriv2]
  have hg2 : deriv (deriv g) 0 = Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) *
      ((-(1 / 2 : ℝ) * (2 * (1 / 1000000) * (x 0 - 20) * w 0 + 2 * x 1 * w 1)) ^ 2 +
        (-(1 / 2 : ℝ) * (2 * ((1 / 1000000) * w 0 ^ 2 + w 1 ^ 2)))) := by
    have heq : g = fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
        (((1 / 1000000) * w 0 ^ 2 + w 1 ^ 2) * t ^ 2 +
          (2 * (1 / 1000000) * (x 0 - 20) * w 0 + 2 * x 1 * w 1) * t +
          ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2))) := by
      funext t; simp only [g]; congr 1; ring
    rw [heq, exp_quad_deriv2]
  rw [hf2, hg2]
  ring

private lemma distSq_zero2 (x : Vec 2) : distSq x (0 : Vec 2) = (x 0) ^ 2 + (x 1) ^ 2 := by
  unfold distSq; rw [Fin.sum_univ_two]; simp
private lemma distSq_k2A1 (x : Vec 2) : distSq x k2A1 = (x 0) ^ 2 + (x 1 - 20) ^ 2 := by
  unfold distSq k2A1; rw [Fin.sum_univ_two]; simp
private lemma distSq_k2A2 (x : Vec 2) : distSq x k2A2 = (x 0 - 20) ^ 2 + (x 1) ^ 2 := by
  unfold distSq k2A2; rw [Fin.sum_univ_two]; simp

private lemma k2_cauchy0 (x w : Vec 2) :
    (x 0 * w 0 + (1 / 1000000 : ℝ) * (x 1 - 20) * w 1) ^ 2 ≤
      ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2) * ((w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2) := by
  have hid : ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2) * ((w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2)
      - (x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1) ^ 2
      = (1 / 1000000 : ℝ) * (x 0 * w 1 - (x 1 - 20) * w 0) ^ 2 := by ring
  have hnonneg : 0 ≤ (1 / 1000000 : ℝ) * (x 0 * w 1 - (x 1 - 20) * w 0) ^ 2 := by positivity
  nlinarith
private lemma k2_cauchy1 (x w : Vec 2) :
    ((1 / 1000000 : ℝ) * (x 0 - 20) * w 0 + x 1 * w 1) ^ 2 ≤
      ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2) * ((1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2) := by
  have hid : ((1 / 1000000 : ℝ) * (x 0 - 20) ^ 2 + (x 1) ^ 2) * ((1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2)
      - ((1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1) ^ 2
      = (1 / 1000000) * ((x 0 - 20) * w 1 - x 1 * w 0) ^ 2 := by ring
  have hnonneg : 0 ≤ (1 / 1000000 : ℝ) * ((x 0 - 20) * w 1 - x 1 * w 0) ^ 2 := by positivity
  nlinarith

private lemma exp_neg_half_mul_sub_bound (q A B : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) (hA : 0 ≤ A)
    (hB : B ^ 2 ≤ q * A) :
    Real.exp (-(1 / 2 : ℝ) * q) * (B ^ 2 - A) ≤ -(21 / 32 : ℝ) * A := by
  have _ := hq0
  have hEge : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * q) := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * q)
    nlinarith
  have hsub : B ^ 2 - A ≤ (q - 1) * A := by nlinarith
  have hqneg : q - 1 ≤ -(3 / 4 : ℝ) := by linarith
  have hmul : (q - 1) * A ≤ (-(3 / 4) : ℝ) * A := mul_le_mul_of_nonneg_right hqneg hA
  have hneg : B ^ 2 - A ≤ 0 := by nlinarith
  have hstep : Real.exp (-(1 / 2 : ℝ) * q) * (B ^ 2 - A) ≤ (7 / 8) * (B ^ 2 - A) := by
    have h := mul_le_mul_of_nonpos_left hEge hneg
    nlinarith
  have hstep2 : (7 / 8 : ℝ) * (B ^ 2 - A) ≤ (7 / 8) * ((-(3 / 4) : ℝ) * A) :=
    mul_le_mul_of_nonneg_left (by linarith [hsub, hmul]) (by norm_num)
  nlinarith

private lemma abs_le_of_sq_le_const (a b : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b :=
  abs_le_of_sq_le_sq h hb
private lemma sq_le_of_abs_le_const (a b : ℝ) (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans (abs_nonneg a) h
  have h' : |a| ≤ |b| := by rwa [abs_of_nonneg hb]
  exact sq_le_sq.mpr h'

private lemma k2_q_small (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1 / 16) :
    (0 ≤ a ^ 2 + (1 / 1000000) * (b - 20) ^ 2 ∧ a ^ 2 + (1 / 1000000) * (b - 20) ^ 2 ≤ 1 / 4) ∧
    (0 ≤ (1 / 1000000) * (a - 20) ^ 2 + b ^ 2 ∧ (1 / 1000000) * (a - 20) ^ 2 + b ^ 2 ≤ 1 / 4) := by
  have ha2 : a ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg a]
  have ha2' : a ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]; exact ha2
  have hb2' : b ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]; exact hb2
  have habs : |a| ≤ 1 / 4 := abs_le_of_sq_le_const a (1 / 4) (by norm_num) ha2'
  have hbabs : |b| ≤ 1 / 4 := abs_le_of_sq_le_const b (1 / 4) (by norm_num) hb2'
  have hbound_sq : ∀ z : ℝ, |z| ≤ 1 / 4 → (z - 20) ^ 2 ≤ (81 / 4) ^ 2 := by
    intro z hz
    have hz' := abs_le.mp hz
    have hzabs2 : |z - 20| ≤ 81 / 4 := by
      rw [abs_le]; constructor <;> nlinarith
    exact sq_le_of_abs_le_const (z - 20) (81 / 4) hzabs2
  have h1 := hbound_sq a habs
  have h2 := hbound_sq b hbabs
  have heps_nonneg : (0 : ℝ) ≤ 1 / 1000000 := by norm_num
  have h1m := mul_le_mul_of_nonneg_left h1 heps_nonneg
  have h2m := mul_le_mul_of_nonneg_left h2 heps_nonneg
  have hcnst : (1 / 16 : ℝ) + (81 / 4) ^ 2 * (1 / 1000000) ≤ 1 / 4 := by norm_num
  constructor
  · constructor
    · nlinarith [sq_nonneg a, sq_nonneg (b - 20), mul_nonneg heps_nonneg (sq_nonneg (b - 20))]
    · linarith [ha2, h1m, hcnst]
  · constructor
    · nlinarith [sq_nonneg b, sq_nonneg (a - 20), mul_nonneg heps_nonneg (sq_nonneg (a - 20))]
    · linarith [hb2, h2m, hcnst]

private lemma k2_ball1_aux (x : Vec 2) (hx : distSq x k2A1 ≤ (1 / 2 : ℝ) ^ 2) :
    (0 ≤ (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ∧
      (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ≤ 1 / 4) ∧
    (380 ≤ (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ∧
      (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ≤ 421) := by
  have hx' : (x 0) ^ 2 + (x 1 - 20) ^ 2 ≤ 1 / 4 := by
    have hdist := distSq_k2A1 x
    rw [hdist] at hx; norm_num at hx; exact hx
  have hx0sq : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1 - 20)]
  have hdsq : (x 1 - 20) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 0)]
  have hx0sq' : (x 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; exact hx0sq
  have hdsq' : (x 1 - 20) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; exact hdsq
  have hx0abs : |x 0| ≤ 1 / 2 := abs_le_of_sq_le_const (x 0) (1 / 2) (by norm_num) hx0sq'
  have hdabs : |x 1 - 20| ≤ 1 / 2 := abs_le_of_sq_le_const (x 1 - 20) (1 / 2) (by norm_num) hdsq'
  have heps_nonneg : (0 : ℝ) ≤ 1 / 1000000 := by norm_num
  have hq0_nonneg : 0 ≤ (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 :=
    by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 20),
      mul_nonneg heps_nonneg (sq_nonneg (x 1 - 20))]
  have hq0_le : (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ≤ 1 / 4 := by
    have hle : (1 / 1000000 : ℝ) * (x 1 - 20) ^ 2 ≤ (x 1 - 20) ^ 2 := by
      nlinarith [sq_nonneg (x 1 - 20)]
    linarith
  have hd_bounds := abs_le.mp hdabs
  have hx0_bounds := abs_le.mp hx0abs
  have hx1_ge : (39 / 2 : ℝ) ≤ x 1 := by linarith [hd_bounds.1]
  have hx1_le : x 1 ≤ (41 / 2 : ℝ) := by linarith [hd_bounds.2]
  have hx1_sq_ge : ((39 / 2 : ℝ)) ^ 2 ≤ (x 1) ^ 2 := by nlinarith [hx1_ge]
  have hx1_abs : |x 1| ≤ 41 / 2 := by rw [abs_le]; constructor <;> linarith
  have hx1_sq_le : (x 1) ^ 2 ≤ ((41 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le_const (x 1) (41 / 2) hx1_abs
  have hq1_nonneg_term : 0 ≤ (1 / 1000000) * (x 0 - 20) ^ 2 :=
    mul_nonneg heps_nonneg (sq_nonneg _)
  have hq1_ge : 380 ≤ (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 := by
    have hconst : (380 : ℝ) ≤ ((39 / 2 : ℝ)) ^ 2 := by norm_num
    linarith [hx1_sq_ge, hq1_nonneg_term, hconst]
  have hx0_20_abs : |x 0 - 20| ≤ 41 / 2 := by rw [abs_le]; constructor <;> linarith
  have hx0_20_sq : (x 0 - 20) ^ 2 ≤ ((41 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le_const (x 0 - 20) (41 / 2) hx0_20_abs
  have hmul := mul_le_mul_of_nonneg_left hx0_20_sq heps_nonneg
  have hq1_le : (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ≤ 421 := by
    have hconst : (1 / 1000000 : ℝ) * ((41 / 2 : ℝ)) ^ 2 + ((41 / 2 : ℝ)) ^ 2 ≤ 421 := by norm_num
    linarith [hmul, hx1_sq_le, hconst]
  exact ⟨⟨hq0_nonneg, hq0_le⟩, ⟨hq1_ge, hq1_le⟩⟩

private lemma k2_ball2_aux (x : Vec 2) (hx : distSq x k2A2 ≤ (1 / 2 : ℝ) ^ 2) :
    (380 ≤ (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ∧
      (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ≤ 421) ∧
    (0 ≤ (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ∧
      (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ≤ 1 / 4) := by
  have hx' : (x 0 - 20) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 := by
    have hdist := distSq_k2A2 x
    rw [hdist] at hx; norm_num at hx; exact hx
  have h1 : (x 0 - 20) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1)]
  have h2 : (x 1) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (x 0 - 20)]
  have h1' : (x 0 - 20) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; exact h1
  have h2' : (x 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; exact h2
  have habs : |x 0 - 20| ≤ 1 / 2 := abs_le_of_sq_le_const (x 0 - 20) (1 / 2) (by norm_num) h1'
  have hbabs : |x 1| ≤ 1 / 2 := abs_le_of_sq_le_const (x 1) (1 / 2) (by norm_num) h2'
  have hb := abs_le.mp hbabs
  have ha := abs_le.mp habs
  have hx0_ge : (39 / 2 : ℝ) ≤ x 0 := by linarith [ha.1]
  have hx0_le : x 0 ≤ (41 / 2 : ℝ) := by linarith [ha.2]
  have hx0_abs : |x 0| ≤ 41 / 2 := by rw [abs_le]; constructor <;> linarith
  have hx0_sq_le : (x 0) ^ 2 ≤ ((41 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le_const (x 0) (41 / 2) hx0_abs
  have hx0_sq_ge : ((39 / 2 : ℝ)) ^ 2 ≤ (x 0) ^ 2 := by nlinarith [hx0_ge]
  have heps_nonneg : (0 : ℝ) ≤ 1 / 1000000 := by norm_num
  have hq0_ge : 380 ≤ (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 := by
    have hconst : (380 : ℝ) ≤ ((39 / 2 : ℝ)) ^ 2 := by norm_num
    have hterm : 0 ≤ (1 / 1000000) * (x 1 - 20) ^ 2 := mul_nonneg heps_nonneg (sq_nonneg _)
    linarith [hx0_sq_ge, hterm, hconst]
  have hx1_abs : |x 1 - 20| ≤ 41 / 2 := by rw [abs_le]; constructor <;> linarith
  have hx1_sq_le : (x 1 - 20) ^ 2 ≤ ((41 / 2 : ℝ)) ^ 2 := sq_le_of_abs_le_const (x 1 - 20) (41 / 2) hx1_abs
  have hmul := mul_le_mul_of_nonneg_left hx1_sq_le heps_nonneg
  have hq0_le : (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2 ≤ 421 := by
    have hconst : ((41 / 2 : ℝ)) ^ 2 + (1 / 1000000 : ℝ) * ((41 / 2 : ℝ)) ^ 2 ≤ 421 := by norm_num
    linarith [hx0_sq_le, hmul, hconst]
  have hq1_nonneg : 0 ≤ (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 :=
    by nlinarith [sq_nonneg (x 1), mul_nonneg heps_nonneg (sq_nonneg (x 0 - 20))]
  have hq1_le : (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 := by
    have hle : (1 / 1000000 : ℝ) * (x 0 - 20) ^ 2 ≤ (x 0 - 20) ^ 2 := by nlinarith [sq_nonneg (x 0 - 20)]
    linarith
  exact ⟨⟨hq0_ge, hq0_le⟩, ⟨hq1_nonneg, hq1_le⟩⟩

private lemma exp_neg_le_half_pow (n : ℕ) :
    Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hhalf : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
    have hmul : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
    have hle := mul_le_mul_of_nonneg_left h2 hpos
    nlinarith
  have hn : Real.exp (-(n : ℝ)) = (Real.exp (-1 : ℝ)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hn]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hhalf n

private lemma k2F_hconc0 :
    ∀ x w : Vec 2, distSq x (0 : Vec 2) ≤ (1 / 4 : ℝ) ^ 2 →
      deriv (deriv (fun t : ℝ => k2F (fun i => x i + t * w i))) 0 ≤
        -(1 / 2 : ℝ) * distSq w (0 : Vec 2) := by
  intro x w hx
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 16 := by
    have hdist := distSq_zero2 x
    rw [hdist] at hx; norm_num at hx; exact hx
  have hq := k2_q_small (x 0) (x 1) hx'
  obtain ⟨⟨hq0_nonneg, hq0_le⟩, ⟨hq1_nonneg, hq1_le⟩⟩ := hq
  let q0 := (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2
  let A0 := (w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2
  let B0 := x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1
  let q1 := (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2
  let A1 := (1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2
  let B1 := (1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1
  have hA0_nonneg : 0 ≤ A0 := by dsimp [A0]; positivity
  have hA1_nonneg : 0 ≤ A1 := by dsimp [A1]; positivity
  have hterm0 : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) ≤ -(21 / 32 : ℝ) * A0 :=
    exp_neg_half_mul_sub_bound q0 A0 B0 hq0_nonneg hq0_le hA0_nonneg (k2_cauchy0 x w)
  have hterm1 : Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤ -(21 / 32 : ℝ) * A1 :=
    exp_neg_half_mul_sub_bound q1 A1 B1 hq1_nonneg hq1_le hA1_nonneg (k2_cauchy1 x w)
  rw [k2F_second_deriv_line]
  change Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤
    -(1 / 2 : ℝ) * distSq w (0 : Vec 2)
  have hdist : distSq w (0 : Vec 2) = (w 0) ^ 2 + (w 1) ^ 2 := distSq_zero2 w
  rw [hdist]
  have hsum : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤ -(21 / 32 : ℝ) * (A0 + A1) := by linarith
  have hS_nonneg : 0 ≤ (w 0) ^ 2 + (w 1) ^ 2 := by positivity
  have hA : A0 + A1 = (1 + 1 / 1000000) * ((w 0) ^ 2 + (w 1) ^ 2) := by dsimp [A0, A1]; ring
  have hc : (1 / 2 : ℝ) ≤ (21 / 32) * (1 + 1 / 1000000) := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hc hS_nonneg
  have hfinal : -(21 / 32 : ℝ) * (A0 + A1) ≤ -(1 / 2 : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) := by
    rw [hA]; nlinarith [hmul]
  linarith

private lemma k2F_hconc1 :
    ∀ x w : Vec 2, distSq x k2A1 ≤ (1 / 2 : ℝ) ^ 2 →
      deriv (deriv (fun t : ℝ => k2F (fun i => x i + t * w i))) 0 ≤
        -(1 / (4 * 1000000) : ℝ) * distSq w (0 : Vec 2) := by
  intro x w hx
  have hq := k2_ball1_aux x hx
  obtain ⟨⟨hq0_nonneg, hq0_le⟩, ⟨hq1_ge, hq1_le⟩⟩ := hq
  let q0 := (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2
  let A0 := (w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2
  let B0 := x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1
  let q1 := (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2
  let A1 := (1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2
  let B1 := (1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1
  have hA0_nonneg : 0 ≤ A0 := by dsimp [A0]; positivity
  have hA1_nonneg : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA1_nonneg_raw : 0 ≤ (1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2 := by positivity
  have hq1_ge_q : (380 : ℝ) ≤ q1 := by dsimp [q1]; exact hq1_ge
  have hq1_le_q : q1 ≤ 421 := by dsimp [q1]; exact hq1_le
  have hterm0 : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) ≤ -(21 / 32 : ℝ) * A0 :=
    exp_neg_half_mul_sub_bound q0 A0 B0 hq0_nonneg hq0_le hA0_nonneg (k2_cauchy0 x w)
  have hE1_le : Real.exp (-(1 / 2 : ℝ) * q1) ≤ (1 / 2 : ℝ) ^ 190 := by
    have harg : -(1 / 2 : ℝ) * q1 ≤ -(190 : ℝ) := by linarith
    have h1 : Real.exp (-(1 / 2 : ℝ) * q1) ≤ Real.exp (-(190 : ℝ)) := Real.exp_le_exp.mpr harg
    have h2 : Real.exp (-(190 : ℝ)) ≤ (1 / 2 : ℝ) ^ 190 := by
      have := exp_neg_le_half_pow 190
      simpa using this
    exact le_trans h1 h2
  have hE1_pos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * q1) := (Real.exp_pos _).le
  have hq1_nonneg : 0 ≤ q1 := by linarith
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 190 := by positivity
  have hmulE := mul_le_mul hE1_le hq1_le_q hq1_nonneg hpow_nonneg
  have hnum : ((1 / 2 : ℝ) ^ 190) * 421 ≤ 1 / 100000000 := by norm_num
  have hcoef1 : Real.exp (-(1 / 2 : ℝ) * q1) * q1 ≤ 1 / 100000000 := by linarith
  have hB1 := k2_cauchy1 x w
  have hdiff1 : B1 ^ 2 - A1 ≤ q1 * A1 := by
    dsimp only [B1, A1, q1]
    nlinarith [hB1, hA1_nonneg_raw]
  have hterm1 : Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤ (1 / 100000000 : ℝ) * A1 := by
    have hs1 := mul_le_mul_of_nonneg_left hdiff1 hE1_pos
    have hs2 : Real.exp (-(1 / 2 : ℝ) * q1) * (q1 * A1) =
        (Real.exp (-(1 / 2 : ℝ) * q1) * q1) * A1 := by ring
    have hs3 := mul_le_mul_of_nonneg_right hcoef1 hA1_nonneg
    linarith
  rw [k2F_second_deriv_line]
  change Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤
    -(1 / (4 * 1000000) : ℝ) * distSq w (0 : Vec 2)
  have hdist : distSq w (0 : Vec 2) = (w 0) ^ 2 + (w 1) ^ 2 := distSq_zero2 w
  rw [hdist]
  have hfinal : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤
      -(1 / (4 * 1000000) : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) := by
    have hc0 : (-(21 / 32 : ℝ) + (1 / 1000000) * (1 / 100000000) + 1 / (4 * 1000000)) < 0 := by norm_num
    have hc1 : (-(21 / 32 : ℝ) * (1 / 1000000) + 1 / 100000000 + 1 / (4 * 1000000)) < 0 := by norm_num
    dsimp only [A0, A1, q0, q1] at hterm0 hterm1 ⊢
    nlinarith [hterm0, hterm1, hc0, hc1, sq_nonneg (w 0), sq_nonneg (w 1)]
  exact hfinal

private lemma k2F_hconc2 :
    ∀ x w : Vec 2, distSq x k2A2 ≤ (1 / 2 : ℝ) ^ 2 →
      deriv (deriv (fun t : ℝ => k2F (fun i => x i + t * w i))) 0 ≤
        -(1 / (4 * 1000000) : ℝ) * distSq w (0 : Vec 2) := by
  intro x w hx
  have hq := k2_ball2_aux x hx
  obtain ⟨⟨hq0_ge, hq0_le⟩, ⟨hq1_nonneg, hq1_le⟩⟩ := hq
  let q0 := (x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2
  let A0 := (w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2
  let B0 := x 0 * w 0 + (1 / 1000000) * (x 1 - 20) * w 1
  let q1 := (1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2
  let A1 := (1 / 1000000) * (w 0) ^ 2 + (w 1) ^ 2
  let B1 := (1 / 1000000) * (x 0 - 20) * w 0 + x 1 * w 1
  have hA0_nonneg : 0 ≤ A0 := by dsimp [A0]; positivity
  have hA1_nonneg : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA0_nonneg_raw : 0 ≤ (w 0) ^ 2 + (1 / 1000000) * (w 1) ^ 2 := by positivity
  have hq0_ge_q : (380 : ℝ) ≤ q0 := by dsimp [q0]; exact hq0_ge
  have hq0_le_q : q0 ≤ 421 := by dsimp [q0]; exact hq0_le
  have hq1_nonneg_q : 0 ≤ q1 := by dsimp [q1]; exact hq1_nonneg
  have hq1_le_q : q1 ≤ 1 / 4 := by dsimp [q1]; exact hq1_le
  have hterm1 : Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤ -(21 / 32 : ℝ) * A1 :=
    exp_neg_half_mul_sub_bound q1 A1 B1 hq1_nonneg_q hq1_le_q hA1_nonneg (k2_cauchy1 x w)
  have hE0_le : Real.exp (-(1 / 2 : ℝ) * q0) ≤ (1 / 2 : ℝ) ^ 190 := by
    have harg : -(1 / 2 : ℝ) * q0 ≤ -(190 : ℝ) := by linarith
    have h1 : Real.exp (-(1 / 2 : ℝ) * q0) ≤ Real.exp (-(190 : ℝ)) := Real.exp_le_exp.mpr harg
    have h2 : Real.exp (-(190 : ℝ)) ≤ (1 / 2 : ℝ) ^ 190 := by
      have := exp_neg_le_half_pow 190
      simpa using this
    exact le_trans h1 h2
  have hE0_pos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * q0) := (Real.exp_pos _).le
  have hq0_nonneg_q : 0 ≤ q0 := by linarith [hq0_ge_q]
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 190 := by positivity
  have hmulE := mul_le_mul hE0_le hq0_le_q hq0_nonneg_q hpow_nonneg
  have hnum : ((1 / 2 : ℝ) ^ 190) * 421 ≤ 1 / 100000000 := by norm_num
  have hcoef0 : Real.exp (-(1 / 2 : ℝ) * q0) * q0 ≤ 1 / 100000000 := by linarith
  have hB0 := k2_cauchy0 x w
  have hdiff0 : B0 ^ 2 - A0 ≤ q0 * A0 := by
    dsimp only [B0, A0, q0]
    nlinarith [hB0, hA0_nonneg_raw]
  have hterm0 : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) ≤ (1 / 100000000 : ℝ) * A0 := by
    have hs1 := mul_le_mul_of_nonneg_left hdiff0 hE0_pos
    have hs2 : Real.exp (-(1 / 2 : ℝ) * q0) * (q0 * A0) =
        (Real.exp (-(1 / 2 : ℝ) * q0) * q0) * A0 := by ring
    have hs3 := mul_le_mul_of_nonneg_right hcoef0 hA0_nonneg
    linarith
  rw [k2F_second_deriv_line]
  change Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤
    -(1 / (4 * 1000000) : ℝ) * distSq w (0 : Vec 2)
  have hdist : distSq w (0 : Vec 2) = (w 0) ^ 2 + (w 1) ^ 2 := distSq_zero2 w
  rw [hdist]
  have hfinal : Real.exp (-(1 / 2 : ℝ) * q0) * (B0 ^ 2 - A0) +
      Real.exp (-(1 / 2 : ℝ) * q1) * (B1 ^ 2 - A1) ≤
      -(1 / (4 * 1000000) : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) := by
    have hc0 : (-(21 / 32 : ℝ) + (1 / 1000000) * (1 / 100000000) + 1 / (4 * 1000000)) < 0 := by norm_num
    have hc1 : (-(21 / 32 : ℝ) * (1 / 1000000) + 1 / 100000000 + 1 / (4 * 1000000)) < 0 := by norm_num
    dsimp only [A0, A1, q0, q1] at hterm0 hterm1 ⊢
    nlinarith [hterm0, hterm1, hc0, hc1, sq_nonneg (w 0), sq_nonneg (w 1)]
  exact hfinal

private lemma distSq_comm_k2 {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma sq_coord_le_distSq_k2 {d : ℕ} (x y : Vec d) (i : Fin d) :
    (x i - y i) ^ 2 ≤ distSq x y := by
  unfold distSq
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)

private lemma abs_lt_of_distSq_lt_k2 {d : ℕ} (x y : Vec d) (i : Fin d) {ρ : ℝ}
    (hρ : 0 < ρ) (h : distSq x y < ρ ^ 2) : |x i - y i| < ρ := by
  have h1 : (x i - y i) ^ 2 ≤ distSq x y := sq_coord_le_distSq_k2 x y i
  have h2 : (x i - y i) ^ 2 < ρ ^ 2 := lt_of_le_of_lt h1 h
  have h3 : Real.sqrt ((x i - y i) ^ 2) < ρ := by
    rw [Real.sqrt_lt (sq_nonneg _) (le_of_lt hρ)]
    exact h2
  rwa [Real.sqrt_sq_eq_abs] at h3

private lemma stronglyConcave_scale_k2 {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c C : ℝ)
    (hC : 0 < C) (h : IsStronglyConcaveOnBall f x₀ r c) :
    IsStronglyConcaveOnBall (fun z => C * f z) x₀ r (C * c) := by
  obtain ⟨hcpos, hconc⟩ := h
  refine ⟨mul_pos hC hcpos, ?_⟩
  intro x y hx hy t ht0 ht1
  have hm := mul_le_mul_of_nonneg_left (hconc x y hx hy t ht0 ht1) (le_of_lt hC)
  calc
    (1 - t) * (C * f x) + t * (C * f y) + ((C * c) / 2) * t * (1 - t) * distSq x y
        = C * ((1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y) := by ring
    _ ≤ C * f (fun i => (1 - t) * x i + t * y i) := hm

private lemma k2F_line_deriv_coord0 (x : Vec 2) :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => x i + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      -(Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) * x 0 +
        Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) *
          ((1 / 1000000) * (x 0 - 20))) := by
  have h := k2F_deriv_line x ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2))
  have hw0 : ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) 0) = 1 := by simp
  have hw1 : ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) 1) = 0 := by simp
  simpa [hw0, hw1] using h

private lemma k2F_line_deriv_coord1 (x : Vec 2) :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => x i + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      -(Real.exp (-(1 / 2 : ℝ) * ((x 0) ^ 2 + (1 / 1000000) * (x 1 - 20) ^ 2)) *
          ((1 / 1000000) * (x 1 - 20)) +
        Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (x 0 - 20) ^ 2 + (x 1) ^ 2)) * x 1) := by
  have h := k2F_deriv_line x ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2))
  have hw0 : ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) 0) = 0 := by simp
  have hw1 : ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) 1) = 1 := by simp
  simpa [hw0, hw1] using h

private lemma k2F_deriv_coord0_zero :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => (0 : Vec 2) i + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (20 / 1000000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
  rw [k2F_line_deriv_coord0 (0 : Vec 2)]
  simp only [Pi.zero_apply]
  have hexp0 : Real.exp (-(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2)) =
      Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
    congr 1; ring
  have hexp1 : Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (0 : ℝ) ^ 2)) =
      Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
    congr 1; ring
  rw [hexp0, hexp1]
  ring

private lemma k2F_deriv_coord1_zero :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => (0 : Vec 2) i + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (20 / 1000000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
  rw [k2F_line_deriv_coord1 (0 : Vec 2)]
  simp only [Pi.zero_apply]
  have hexp0 : Real.exp (-(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2)) =
      Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
    congr 1; ring
  have hexp1 : Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (0 : ℝ) ^ 2)) =
      Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2)) := by
    congr 1; ring
  rw [hexp0, hexp1]
  ring

private lemma k2F_deriv_coord0_A1 :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => k2A1 i + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (20 / 1000000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (20 : ℝ) ^ 2)) := by
  have hk0 : k2A1 0 = 0 := by simp [k2A1]
  have hk1 : k2A1 1 = 20 := by simp [k2A1]
  rw [k2F_line_deriv_coord0 k2A1, hk0, hk1]
  have hz : -(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (1 / 1000000) * ((20 : ℝ) - 20) ^ 2) = 0 := by ring
  rw [hz, Real.exp_zero]
  ring

private lemma k2F_deriv_coord1_A1 :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => k2A1 i + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (-20 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (20 : ℝ) ^ 2)) := by
  have hk0 : k2A1 0 = 0 := by simp [k2A1]
  have hk1 : k2A1 1 = 20 := by simp [k2A1]
  rw [k2F_line_deriv_coord1 k2A1, hk0, hk1]
  have hz : -(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 + (1 / 1000000) * ((20 : ℝ) - 20) ^ 2) = 0 := by ring
  rw [hz, Real.exp_zero]
  ring

private lemma k2F_deriv_coord0_A2 :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => k2A2 i + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (-20 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((20 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2)) := by
  have hk0 : k2A2 0 = 20 := by simp [k2A2]
  have hk1 : k2A2 1 = 0 := by simp [k2A2]
  rw [k2F_line_deriv_coord0 k2A2, hk0, hk1]
  have hz : -(1 / 2 : ℝ) * ((1 / 1000000) * ((20 : ℝ) - 20) ^ 2 + (0 : ℝ) ^ 2) = 0 := by ring
  rw [hz, Real.exp_zero]
  ring

private lemma k2F_deriv_coord1_A2 :
    deriv (fun t : ℝ => k2F (fun i : Fin 2 => k2A2 i + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) i))) 0 =
      (20 / 1000000 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((20 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2)) := by
  have hk0 : k2A2 0 = 20 := by simp [k2A2]
  have hk1 : k2A2 1 = 0 := by simp [k2A2]
  rw [k2F_line_deriv_coord1 k2A2, hk0, hk1]
  have hz : -(1 / 2 : ℝ) * ((1 / 1000000) * ((20 : ℝ) - 20) ^ 2 + (0 : ℝ) ^ 2) = 0 := by ring
  rw [hz, Real.exp_zero]
  ring

private lemma k2F_grad0_lt :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k2F (fun j : Fin 2 => (0 : Vec 2) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 2 : ℝ) * (1 / 4) / 6 := by
  rw [Fin.sum_univ_two]
  rw [k2F_deriv_coord0_zero, k2F_deriv_coord1_zero]
  set E : ℝ := Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * (20 : ℝ) ^ 2))
  have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hEsq : E ^ 2 ≤ 1 := by nlinarith [hE_nonneg, hE_le]
  have hsum : ((20 / 1000000 : ℝ) * E) ^ 2 + ((20 / 1000000 : ℝ) * E) ^ 2 < (1 / 48 : ℝ) ^ 2 := by
    nlinarith [hEsq]
  have hA_nonneg : 0 ≤ ((20 / 1000000 : ℝ) * E) ^ 2 + ((20 / 1000000 : ℝ) * E) ^ 2 := by positivity
  have hsqrt := Real.sqrt_lt_sqrt hA_nonneg hsum
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 48))] at hsqrt
  calc Real.sqrt (((20 / 1000000 : ℝ) * E) ^ 2 + ((20 / 1000000 : ℝ) * E) ^ 2) < (1 / 48 : ℝ) := hsqrt
    _ = (1 / 2 : ℝ) * (1 / 4) / 6 := by norm_num

private lemma k2F_grad1_lt :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k2F (fun j : Fin 2 => k2A1 j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by
  rw [Fin.sum_univ_two]
  rw [k2F_deriv_coord0_A1, k2F_deriv_coord1_A1]
  set E : ℝ := Real.exp (-(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (20 : ℝ) ^ 2))
  have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
  have harg : -(1 / 2 : ℝ) * ((1 / 1000000) * ((0 : ℝ) - 20) ^ 2 + (20 : ℝ) ^ 2) ≤ -(190 : ℝ) := by norm_num
  have hE_le : E ≤ (1 / 2 : ℝ) ^ 190 := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp (-(190 : ℝ)) ≤ (1 / 2 : ℝ) ^ 190 := by
      simpa using exp_neg_le_half_pow 190
    exact le_trans h1 h2
  have hsum_le : ((20 / 1000000 : ℝ) * E) ^ 2 + ((-20 : ℝ) * E) ^ 2 ≤ (21 * E) ^ 2 := by
    nlinarith [sq_nonneg E]
  have hsqrt_le : Real.sqrt (((20 / 1000000 : ℝ) * E) ^ 2 + ((-20 : ℝ) * E) ^ 2) ≤ 21 * E := by
    have h := Real.sqrt_le_sqrt hsum_le
    rwa [Real.sqrt_sq (mul_nonneg (by norm_num) hE_nonneg)] at h
  have h21 : 21 * E < (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by
    have hm : 21 * E ≤ 21 * (1 / 2 : ℝ) ^ 190 := by
      exact mul_le_mul_of_nonneg_left hE_le (by norm_num)
    have hnum : 21 * (1 / 2 : ℝ) ^ 190 < (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by norm_num
    linarith
  exact lt_of_le_of_lt hsqrt_le h21

private lemma k2F_grad2_lt :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k2F (fun j : Fin 2 => k2A2 j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by
  rw [Fin.sum_univ_two]
  rw [k2F_deriv_coord0_A2, k2F_deriv_coord1_A2]
  set E : ℝ := Real.exp (-(1 / 2 : ℝ) * ((20 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2))
  have hE_nonneg : 0 ≤ E := le_of_lt (Real.exp_pos _)
  have harg : -(1 / 2 : ℝ) * ((20 : ℝ) ^ 2 + (1 / 1000000) * ((0 : ℝ) - 20) ^ 2) ≤ -(190 : ℝ) := by norm_num
  have hE_le : E ≤ (1 / 2 : ℝ) ^ 190 := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp (-(190 : ℝ)) ≤ (1 / 2 : ℝ) ^ 190 := by
      simpa using exp_neg_le_half_pow 190
    exact le_trans h1 h2
  have hsum_le : ((-20 : ℝ) * E) ^ 2 + ((20 / 1000000 : ℝ) * E) ^ 2 ≤ (21 * E) ^ 2 := by
    nlinarith [sq_nonneg E]
  have hsqrt_le : Real.sqrt (((-20 : ℝ) * E) ^ 2 + ((20 / 1000000 : ℝ) * E) ^ 2) ≤ 21 * E := by
    have h := Real.sqrt_le_sqrt hsum_le
    rwa [Real.sqrt_sq (mul_nonneg (by norm_num) hE_nonneg)] at h
  have h21 : 21 * E < (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by
    have hm : 21 * E ≤ 21 * (1 / 2 : ℝ) ^ 190 := by
      exact mul_le_mul_of_nonneg_left hE_le (by norm_num)
    have hnum : 21 * (1 / 2 : ℝ) ^ 190 < (1 / (4 * 1000000) : ℝ) * (1 / 2) / 6 := by norm_num
    linarith
  exact lt_of_le_of_lt hsqrt_le h21

theorem seed_2d_k2_core : HasCertifiedModes 2 2 3 := by
  classical
  have hCpos : (0 : ℝ) < 1 / (4000 * Real.pi) := by positivity
  have hgd : gmmDensity seedK2M = fun z : Vec 2 => (1 / (4000 * Real.pi)) * k2F z := by
    funext z
    exact seedK2_density z
  have hcert0 := certify_mode_ball_2d_closed k2F k2F_contDiff (0 : Vec 2) (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) k2F_hconc0 k2F_grad0_lt
  obtain ⟨p0, hp0_dist, hp0_sc, hp0_strict⟩ := hcert0
  have hcert1 := certify_mode_ball_2d_closed k2F k2F_contDiff k2A1 (1 / 2) (1 / (4 * 1000000))
    (by norm_num) (by norm_num) k2F_hconc1 k2F_grad1_lt
  obtain ⟨p1, hp1_dist, hp1_sc, hp1_strict⟩ := hcert1
  have hcert2 := certify_mode_ball_2d_closed k2F k2F_contDiff k2A2 (1 / 2) (1 / (4 * 1000000))
    (by norm_num) (by norm_num) k2F_hconc2 k2F_grad2_lt
  obtain ⟨p2, hp2_dist, hp2_sc, hp2_strict⟩ := hcert2
  have hsc0D : IsStronglyConcaveOnBall (gmmDensity seedK2M) p0 ((1 / 4 : ℝ) / 2)
      ((1 / (4000 * Real.pi)) * (1 / 2)) := by
    rw [hgd]
    exact stronglyConcave_scale_k2 k2F p0 ((1 / 4 : ℝ) / 2) (1 / 2)
      (1 / (4000 * Real.pi)) hCpos hp0_sc
  have hsc1D : IsStronglyConcaveOnBall (gmmDensity seedK2M) p1 ((1 / 2 : ℝ) / 2)
      ((1 / (4000 * Real.pi)) * (1 / (4 * 1000000))) := by
    rw [hgd]
    exact stronglyConcave_scale_k2 k2F p1 ((1 / 2 : ℝ) / 2) (1 / (4 * 1000000))
      (1 / (4000 * Real.pi)) hCpos hp1_sc
  have hsc2D : IsStronglyConcaveOnBall (gmmDensity seedK2M) p2 ((1 / 2 : ℝ) / 2)
      ((1 / (4000 * Real.pi)) * (1 / (4 * 1000000))) := by
    rw [hgd]
    exact stronglyConcave_scale_k2 k2F p2 ((1 / 2 : ℝ) / 2) (1 / (4 * 1000000))
      (1 / (4000 * Real.pi)) hCpos hp2_sc
  have hmax0D : ∀ y : Vec 2, y ≠ p0 → distSq y p0 ≤ ((1 / 4 : ℝ) / 2) ^ 2 →
      gmmDensity seedK2M y < gmmDensity seedK2M p0 := by
    intro y hy hle
    rw [hgd]
    exact mul_lt_mul_of_pos_left (hp0_strict y hy hle) hCpos
  have hmax1D : ∀ y : Vec 2, y ≠ p1 → distSq y p1 ≤ ((1 / 2 : ℝ) / 2) ^ 2 →
      gmmDensity seedK2M y < gmmDensity seedK2M p1 := by
    intro y hy hle
    rw [hgd]
    exact mul_lt_mul_of_pos_left (hp1_strict y hy hle) hCpos
  have hmax2D : ∀ y : Vec 2, y ≠ p2 → distSq y p2 ≤ ((1 / 2 : ℝ) / 2) ^ 2 →
      gmmDensity seedK2M y < gmmDensity seedK2M p2 := by
    intro y hy hle
    rw [hgd]
    exact mul_lt_mul_of_pos_left (hp2_strict y hy hle) hCpos
  have hp0_dist12 : distSq p0 (0 : Vec 2) < (1 / 12 : ℝ) ^ 2 := by
    have h := hp0_dist
    norm_num at h ⊢
    exact h
  have hp1_dist6 : distSq p1 k2A1 < (1 / 6 : ℝ) ^ 2 := by
    have h := hp1_dist
    norm_num at h ⊢
    exact h
  have hp2_dist6 : distSq p2 k2A2 < (1 / 6 : ℝ) ^ 2 := by
    have h := hp2_dist
    norm_num at h ⊢
    exact h
  have hp0_x_abs : |p0 0| < (1 / 12 : ℝ) := by
    have h := abs_lt_of_distSq_lt_k2 p0 (0 : Vec 2) 0 (by norm_num) hp0_dist12
    simpa using h
  have hp0_y_abs : |p0 1| < (1 / 12 : ℝ) := by
    have h := abs_lt_of_distSq_lt_k2 p0 (0 : Vec 2) 1 (by norm_num) hp0_dist12
    simpa using h
  have hp1_x_abs : |p1 0| < (1 / 6 : ℝ) := by
    have h := abs_lt_of_distSq_lt_k2 p1 k2A1 0 (by norm_num) hp1_dist6
    simpa [k2A1] using h
  have hp1_y_abs : |p1 1 - 20| < (1 / 6 : ℝ) := by
    have h := abs_lt_of_distSq_lt_k2 p1 k2A1 1 (by norm_num) hp1_dist6
    simpa [k2A1] using h
  have hp2_x_abs : |p2 0 - 20| < (1 / 6 : ℝ) := by
    have h := abs_lt_of_distSq_lt_k2 p2 k2A2 0 (by norm_num) hp2_dist6
    simpa [k2A2] using h
  have hp0_x_lt : p0 0 < (1 / 12 : ℝ) := (abs_lt.mp hp0_x_abs).2
  have hp0_y_lt : p0 1 < (1 / 12 : ℝ) := (abs_lt.mp hp0_y_abs).2
  have hp1_x_lt : p1 0 < (1 / 6 : ℝ) := (abs_lt.mp hp1_x_abs).2
  have hp1_y_gt : (119 / 6 : ℝ) < p1 1 := by
    have h := (abs_lt.mp hp1_y_abs).1
    linarith
  have hp2_x_gt : (119 / 6 : ℝ) < p2 0 := by
    have h := (abs_lt.mp hp2_x_abs).1
    linarith
  have h01 : (9 / 64 : ℝ) < distSq p0 p1 := by
    have hcoord : (p0 1 - p1 1) ^ 2 ≤ distSq p0 p1 := sq_coord_le_distSq_k2 p0 p1 1
    have hdiff : (79 / 4 : ℝ) < p1 1 - p0 1 := by linarith
    have h1 : 0 < (p1 1 - p0 1) - (79 / 4 : ℝ) := by linarith
    have h2 : 0 < (p1 1 - p0 1) + (79 / 4 : ℝ) := by linarith
    have hprod := mul_pos h1 h2
    have hsq : (79 / 4 : ℝ) ^ 2 < (p0 1 - p1 1) ^ 2 := by nlinarith [hprod]
    have hL : (9 / 64 : ℝ) < (79 / 4 : ℝ) ^ 2 := by norm_num
    linarith
  have h02 : (9 / 64 : ℝ) < distSq p0 p2 := by
    have hcoord : (p0 0 - p2 0) ^ 2 ≤ distSq p0 p2 := sq_coord_le_distSq_k2 p0 p2 0
    have hdiff : (79 / 4 : ℝ) < p2 0 - p0 0 := by linarith
    have h1 : 0 < (p2 0 - p0 0) - (79 / 4 : ℝ) := by linarith
    have h2 : 0 < (p2 0 - p0 0) + (79 / 4 : ℝ) := by linarith
    have hprod := mul_pos h1 h2
    have hsq : (79 / 4 : ℝ) ^ 2 < (p0 0 - p2 0) ^ 2 := by nlinarith [hprod]
    have hL : (9 / 64 : ℝ) < (79 / 4 : ℝ) ^ 2 := by norm_num
    linarith
  have h12 : (1 / 4 : ℝ) < distSq p1 p2 := by
    have hcoord : (p1 0 - p2 0) ^ 2 ≤ distSq p1 p2 := sq_coord_le_distSq_k2 p1 p2 0
    have hdiff : (59 / 3 : ℝ) < p2 0 - p1 0 := by linarith
    have h1 : 0 < (p2 0 - p1 0) - (59 / 3 : ℝ) := by linarith
    have h2 : 0 < (p2 0 - p1 0) + (59 / 3 : ℝ) := by linarith
    have hprod := mul_pos h1 h2
    have hsq : (59 / 3 : ℝ) ^ 2 < (p1 0 - p2 0) ^ 2 := by nlinarith [hprod]
    have hL : (1 / 4 : ℝ) < (59 / 3 : ℝ) ^ 2 := by norm_num
    linarith
  let p : Fin 3 → Vec 2 := fun j => if j = 0 then p0 else if j = 1 then p1 else p2
  let r : Fin 3 → ℝ := fun j => if j = 0 then (1 / 4 : ℝ) / 2 else (1 / 2 : ℝ) / 2
  let c : Fin 3 → ℝ := fun j => if j = 0 then (1 / (4000 * Real.pi)) * (1 / 2)
    else (1 / (4000 * Real.pi)) * (1 / (4 * 1000000))
  have hrpos : ∀ j : Fin 3, 0 < r j := by
    intro j
    fin_cases j <;> simp [r] <;> norm_num
  have hdisj : ∀ j1 j2 : Fin 3, j1 ≠ j2 → (r j1 + r j2) ^ 2 < distSq (p j1) (p j2) := by
    intro j1 j2 hne
    fin_cases j1 <;> fin_cases j2 <;> simp [p, r] at hne ⊢
    · norm_num
      exact h01
    · norm_num
      exact h02
    · rw [distSq_comm_k2]
      norm_num
      exact h01
    · norm_num
      exact h12
    · rw [distSq_comm_k2]
      norm_num
      exact h02
    · rw [distSq_comm_k2]
      norm_num
      exact h12
  have hscAll : ∀ j : Fin 3, IsStronglyConcaveOnBall (gmmDensity seedK2M) (p j) (r j) (c j) := by
    intro j
    fin_cases j
    · dsimp only [p, r, c]
      exact hsc0D
    · dsimp only [p, r, c]
      exact hsc1D
    · dsimp only [p, r, c]
      exact hsc2D
  have hmaxAll : ∀ j : Fin 3, ∀ y : Vec 2, y ≠ p j → distSq y (p j) ≤ (r j) ^ 2 →
      gmmDensity seedK2M y < gmmDensity seedK2M (p j) := by
    intro j
    fin_cases j
    · dsimp only [p, r]
      exact hmax0D
    · dsimp only [p, r]
      exact hmax1D
    · dsimp only [p, r]
      exact hmax2D
  exact ⟨seedK2M, p, r, c, hrpos, hdisj, hscAll, hmaxAll⟩

end GmmDirectSum
