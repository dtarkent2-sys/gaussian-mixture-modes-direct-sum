module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Certify2D
public import Lemmas.RidgeEngine

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

namespace GmmDirectSum

noncomputable def k3s3 : ℝ := Real.sqrt 3
lemma k3s3_sq : k3s3 ^ 2 = 3 := by unfold k3s3; rw [Real.sq_sqrt]; norm_num
lemma k3s3_pos : 0 < k3s3 := by unfold k3s3; exact Real.sqrt_pos.mpr (by norm_num)
lemma k3s3_lb : (17 / 10 : ℝ) ≤ k3s3 := by
  unfold k3s3
  rw [show (17 / 10 : ℝ) = Real.sqrt ((17 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)
lemma k3s3_ub : k3s3 ≤ (9 / 5 : ℝ) := by
  unfold k3s3
  rw [show (9 / 5 : ℝ) = Real.sqrt ((9 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)
noncomputable def k3n0 : Vec 2 := fun i => if i = (0 : Fin 2) then k3s3 / 2 else 1 / 2
noncomputable def k3n1 : Vec 2 := fun i => if i = (0 : Fin 2) then -(k3s3 / 2) else 1 / 2
noncomputable def k3n2 : Vec 2 := fun i => if i = (0 : Fin 2) then 0 else -1
noncomputable def k3t0 : Vec 2 := fun i => if i = (0 : Fin 2) then -(1 / 2) else k3s3 / 2
noncomputable def k3t1 : Vec 2 := fun i => if i = (0 : Fin 2) then -(1 / 2) else -(k3s3 / 2)
noncomputable def k3t2 : Vec 2 := fun i => if i = (0 : Fin 2) then 1 else 0
noncomputable def k3dot (n x : Vec 2) : ℝ := n 0 * x 0 + n 1 * x 1
noncomputable def k3mu0 : Vec 2 := fun i => (9 / 10 : ℝ) * k3n0 i + 30 * k3t0 i
noncomputable def k3mu1 : Vec 2 := fun i => (9 / 10 : ℝ) * k3n1 i + 30 * k3t1 i
noncomputable def k3mu2 : Vec 2 := fun i => (9 / 10 : ℝ) * k3n2 i + 30 * k3t2 i
noncomputable def k3PrecMat (n t : Vec 2) : Mat 2 :=
  fun i j => n i * n j + (1 / 100000000 : ℝ) * t i * t j
lemma k3PrecMat_symm (n t : Vec 2) : ∀ i j, k3PrecMat n t i j = k3PrecMat n t j i := by
  intro i j; unfold k3PrecMat; ring
lemma k3PrecMat_quad (n t : Vec 2) (v : Vec 2) :
    quadForm (k3PrecMat n t) v =
      (n 0 * v 0 + n 1 * v 1) ^ 2 + (1 / 100000000 : ℝ) * (t 0 * v 0 + t 1 * v 1) ^ 2 := by
  unfold quadForm k3PrecMat
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  ring
lemma k3PrecMat_det0 : (k3PrecMat k3n0 k3t0).det = 1 / 100000000 := by
  rw [Matrix.det_fin_two]; simp [k3PrecMat, k3n0, k3t0]; have h3 := k3s3_sq; nlinarith [h3]
lemma k3PrecMat_det1 : (k3PrecMat k3n1 k3t1).det = 1 / 100000000 := by
  rw [Matrix.det_fin_two]; simp [k3PrecMat, k3n1, k3t1]; have h3 := k3s3_sq; nlinarith [h3]
lemma k3PrecMat_pos0 : ∀ v : Vec 2, (∃ i, v i ≠ 0) → 0 < quadForm (k3PrecMat k3n0 k3t0) v := by
  intro v hv
  rw [k3PrecMat_quad]; unfold k3n0 k3t0; simp
  have h3 := k3s3_sq
  have hident : (k3s3 / 2 * v 0 + 1 / 2 * v 1) ^ 2 + (-(1 / 2) * v 0 + k3s3 / 2 * v 1) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 := by nlinarith [h3]
  obtain ⟨i, hi⟩ := hv
  have hsum_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    fin_cases i
    · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi; nlinarith [sq_nonneg (v 1)]
    · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi; nlinarith [sq_nonneg (v 0)]
  have hwpos : 0 < (k3s3 / 2 * v 0 + 1 / 2 * v 1) ^ 2 + (-(1 / 2) * v 0 + k3s3 / 2 * v 1) ^ 2 := by linarith
  nlinarith [sq_nonneg (k3s3 / 2 * v 0 + 1 / 2 * v 1), sq_nonneg (-(1 / 2) * v 0 + k3s3 / 2 * v 1), hwpos]
lemma k3PrecMat_pos1 : ∀ v : Vec 2, (∃ i, v i ≠ 0) → 0 < quadForm (k3PrecMat k3n1 k3t1) v := by
  intro v hv
  rw [k3PrecMat_quad]; unfold k3n1 k3t1; simp
  have h3 := k3s3_sq
  have hident : (-(k3s3 / 2) * v 0 + 1 / 2 * v 1) ^ 2 + (-(1 / 2) * v 0 + -(k3s3 / 2) * v 1) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 := by nlinarith [h3]
  obtain ⟨i, hi⟩ := hv
  have hsum_pos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    fin_cases i
    · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi; nlinarith [sq_nonneg (v 1)]
    · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi; nlinarith [sq_nonneg (v 0)]
  have hwpos : 0 < (-(k3s3 / 2) * v 0 + 1 / 2 * v 1) ^ 2 + (-(1 / 2) * v 0 + -(k3s3 / 2) * v 1) ^ 2 := by linarith
  nlinarith [sq_nonneg (-(k3s3 / 2) * v 0 + 1 / 2 * v 1), sq_nonneg (-(1 / 2) * v 0 + -(k3s3 / 2) * v 1), hwpos]
noncomputable def k3P0 : PosDefMat 2 :=
  ⟨k3PrecMat k3n0 k3t0, k3PrecMat_symm _ _,
    by simpa using k3PrecMat_pos0, by rw [k3PrecMat_det0]; norm_num⟩
noncomputable def k3P1 : PosDefMat 2 :=
  ⟨k3PrecMat k3n1 k3t1, k3PrecMat_symm _ _,
    by simpa using k3PrecMat_pos1, by rw [k3PrecMat_det1]; norm_num⟩
noncomputable def k3P2 : PosDefMat 2 :=
  (posDefMat_diag2 (1 / 100000000) 1 (by norm_num) (by norm_num)).choose
lemma k3P2_quad (v : Vec 2) :
    quadForm k3P2.mat v = (1 / 100000000 : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 := by
  have h := (posDefMat_diag2 (1 / 100000000 : ℝ) 1 (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, _, hquad⟩
  simpa [k3P2] using hquad v
lemma k3P2_det : k3P2.mat.det = 1 / 100000000 := by
  have h := (posDefMat_diag2 (1 / 100000000 : ℝ) 1 (by norm_num) (by norm_num)).choose_spec
  rcases h with ⟨_, _, _, _, hdet, _⟩
  simpa [k3P2] using hdet
lemma k3P2_sqrt_det : Real.sqrt k3P2.mat.det = 1 / 10000 := by
  rw [k3P2_det]
  have h : (1 / 100000000 : ℝ) = (1 / 10000) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
lemma k3P0_sqrt_det : Real.sqrt k3P0.mat.det = 1 / 10000 := by
  have hdet : k3P0.mat.det = 1 / 100000000 := k3PrecMat_det0
  rw [hdet]
  have h : (1 / 100000000 : ℝ) = (1 / 10000) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
lemma k3P1_sqrt_det : Real.sqrt k3P1.mat.det = 1 / 10000 := by
  have hdet : k3P1.mat.det = 1 / 100000000 := k3PrecMat_det1
  rw [hdet]
  have h : (1 / 100000000 : ℝ) = (1 / 10000) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
noncomputable def k3GMM : EqualWeightGMM 2 3 :=
  { mean := fun i : Fin 3 => if i = (0 : Fin 3) then k3mu0 else if i = (1 : Fin 3) then k3mu1 else k3mu2
    prec := fun i : Fin 3 => if i = (0 : Fin 3) then k3P0 else if i = (1 : Fin 3) then k3P1 else k3P2 }
lemma k3dot_sub (n x y : Vec 2) : k3dot n (fun i => x i - y i) = k3dot n x - k3dot n y := by unfold k3dot; ring
lemma k3dot_n0_mu0 : k3dot k3n0 k3mu0 = 9 / 10 := by unfold k3dot k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3dot_t0_mu0 : k3dot k3t0 k3mu0 = 30 := by unfold k3dot k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3dot_n1_mu1 : k3dot k3n1 k3mu1 = 9 / 10 := by unfold k3dot k3mu1 k3n1 k3t1; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3dot_t1_mu1 : k3dot k3t1 k3mu1 = 30 := by unfold k3dot k3mu1 k3n1 k3t1; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3dot_n2_mu2 : k3dot k3n2 k3mu2 = 9 / 10 := by unfold k3dot k3mu2 k3n2 k3t2; simp
lemma k3dot_t2_mu2 : k3dot k3t2 k3mu2 = 30 := by unfold k3dot k3mu2 k3n2 k3t2; simp
noncomputable def k3g (u : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * u ^ 2)
noncomputable def k3h (z : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2)
noncomputable def k3T (n t : Vec 2) (x : Vec 2) : ℝ := k3g (k3dot n x - 9 / 10) * k3h (k3dot t x - 30)
noncomputable def k3F (x : Vec 2) : ℝ := k3T k3n0 k3t0 x + k3T k3n1 k3t1 x + k3T k3n2 k3t2 x
lemma k3_exp_product (u z : ℝ) : Real.exp (-(1 / 2 : ℝ) * (u ^ 2 + (1 / 100000000 : ℝ) * z ^ 2)) = k3g u * k3h z := by
  unfold k3g k3h; rw [← Real.exp_add]; congr 1; ring
lemma k3_term0_rewrite (x : Vec 2) :
    Real.sqrt k3P0.mat.det * Real.exp (-(1 / 2 : ℝ) * quadForm k3P0.mat (fun j => x j - k3mu0 j)) =
      (1 / 10000 : ℝ) * k3T k3n0 k3t0 x := by
  rw [k3P0_sqrt_det]
  have hq : quadForm k3P0.mat (fun j => x j - k3mu0 j) =
      (k3dot k3n0 x - 9 / 10) ^ 2 + (1 / 100000000 : ℝ) * (k3dot k3t0 x - 30) ^ 2 := by
    change quadForm (k3PrecMat k3n0 k3t0) (fun j => x j - k3mu0 j) = _
    rw [k3PrecMat_quad]
    have h1 : k3n0 0 * (x 0 - k3mu0 0) + k3n0 1 * (x 1 - k3mu0 1) = k3dot k3n0 x - 9 / 10 := by
      change k3dot k3n0 (fun j => x j - k3mu0 j) = _; rw [k3dot_sub, k3dot_n0_mu0]
    have h2 : k3t0 0 * (x 0 - k3mu0 0) + k3t0 1 * (x 1 - k3mu0 1) = k3dot k3t0 x - 30 := by
      change k3dot k3t0 (fun j => x j - k3mu0 j) = _; rw [k3dot_sub, k3dot_t0_mu0]
    rw [h1, h2]
  rw [hq]
  have hExp := k3_exp_product (k3dot k3n0 x - 9 / 10) (k3dot k3t0 x - 30)
  rw [hExp]; unfold k3T; ring
lemma k3_term1_rewrite (x : Vec 2) :
    Real.sqrt k3P1.mat.det * Real.exp (-(1 / 2 : ℝ) * quadForm k3P1.mat (fun j => x j - k3mu1 j)) =
      (1 / 10000 : ℝ) * k3T k3n1 k3t1 x := by
  rw [k3P1_sqrt_det]
  have hq : quadForm k3P1.mat (fun j => x j - k3mu1 j) =
      (k3dot k3n1 x - 9 / 10) ^ 2 + (1 / 100000000 : ℝ) * (k3dot k3t1 x - 30) ^ 2 := by
    change quadForm (k3PrecMat k3n1 k3t1) (fun j => x j - k3mu1 j) = _
    rw [k3PrecMat_quad]
    have h1 : k3n1 0 * (x 0 - k3mu1 0) + k3n1 1 * (x 1 - k3mu1 1) = k3dot k3n1 x - 9 / 10 := by
      change k3dot k3n1 (fun j => x j - k3mu1 j) = _; rw [k3dot_sub, k3dot_n1_mu1]
    have h2 : k3t1 0 * (x 0 - k3mu1 0) + k3t1 1 * (x 1 - k3mu1 1) = k3dot k3t1 x - 30 := by
      change k3dot k3t1 (fun j => x j - k3mu1 j) = _; rw [k3dot_sub, k3dot_t1_mu1]
    rw [h1, h2]
  rw [hq]
  have hExp := k3_exp_product (k3dot k3n1 x - 9 / 10) (k3dot k3t1 x - 30)
  rw [hExp]; unfold k3T; ring
lemma k3_term2_rewrite (x : Vec 2) :
    Real.sqrt k3P2.mat.det * Real.exp (-(1 / 2 : ℝ) * quadForm k3P2.mat (fun j => x j - k3mu2 j)) =
      (1 / 10000 : ℝ) * k3T k3n2 k3t2 x := by
  rw [k3P2_sqrt_det]
  have hq : quadForm k3P2.mat (fun j => x j - k3mu2 j) =
      (k3dot k3n2 x - 9 / 10) ^ 2 + (1 / 100000000 : ℝ) * (k3dot k3t2 x - 30) ^ 2 := by
    rw [k3P2_quad]; unfold k3dot k3mu2 k3n2 k3t2; simp; ring
  rw [hq]
  have hExp := k3_exp_product (k3dot k3n2 x - 9 / 10) (k3dot k3t2 x - 30)
  rw [hExp]; unfold k3T; ring
lemma k3GMM_density (x : Vec 2) : gmmDensity k3GMM x = (1 / (60000 * Real.pi)) * k3F x := by
  unfold gmmDensity k3F; rw [Fin.sum_univ_three]; simp only [k3GMM]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [h10, h20, h21, ite_false, ite_true]
  rw [k3_term0_rewrite, k3_term1_rewrite, k3_term2_rewrite]
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ 2) = 2 * Real.pi := by rw [Real.sqrt_sq (by positivity)]
  rw [hsqrt]; field_simp [Real.pi_ne_zero]; ring
lemma k3_e0_lo : (33 / 50 : ℝ) ≤ Real.exp (-(81 / 200)) := by
  have h := (exp_taylor_bounds (81 / 200) (by norm_num) 1).1
  have hnum : (33 / 50 : ℝ) ≤ ∑ j ∈ Finset.range 4, (-(81 / 200 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith
lemma k3_e1_lo : (0.99280000 : ℝ) ≤ Real.exp (-(9 / 1250)) := by
  have h := (exp_taylor_bounds (9 / 1250) (by norm_num) 0).1
  have hnum : (0.99280000 : ℝ) ≤ ∑ j ∈ Finset.range 2, (-(9 / 1250 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith
lemma k3_e1_hi : Real.exp (-(9 / 1250)) ≤ (0.99282592 : ℝ) := by
  have h := (exp_taylor_bounds (9 / 1250) (by norm_num) 1).2
  have hnum : ∑ j ∈ Finset.range 3, (-(9 / 1250 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ) ≤ (0.99282592 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith
lemma k3_e3_lo : (0.0485168 : ℝ) ≤ Real.exp (-(15129 / 5000)) := by
  have hy0 : (0 : ℝ) ≤ 15129 / 40000 := by norm_num
  have h := (exp_taylor_bounds (15129 / 40000) hy0 2).1
  set S : ℝ := ∑ j ∈ Finset.range 6, (-(15129 / 40000 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ)
  have hSnonneg : 0 ≤ S := by dsimp [S]; norm_num [Finset.sum_range_succ]
  have hpow : S ^ 8 ≤ (Real.exp (-(15129 / 40000))) ^ 8 := pow_le_pow_left₀ hSnonneg h 8
  have hEq : (Real.exp (-(15129 / 40000))) ^ 8 = Real.exp (-(15129 / 5000)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [← hEq]
  have hnum : (0.0485168 : ℝ) ≤ S ^ 8 := by dsimp [S]; norm_num [Finset.sum_range_succ]
  exact hnum.trans hpow
lemma k3_e3_hi : Real.exp (-(15129 / 5000)) ≤ (0.0485190 : ℝ) := by
  have hy0 : (0 : ℝ) ≤ 15129 / 40000 := by norm_num
  have h := (exp_taylor_bounds (15129 / 40000) hy0 4).2
  set S : ℝ := ∑ j ∈ Finset.range 9, (-(15129 / 40000 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ)
  have hSnonneg : 0 ≤ S := by dsimp [S]; norm_num [Finset.sum_range_succ]
  have hpow : (Real.exp (-(15129 / 40000))) ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
  have hEq : (Real.exp (-(15129 / 40000))) ^ 8 = Real.exp (-(15129 / 5000)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [← hEq]
  have hnum : S ^ 8 ≤ (0.0485190 : ℝ) := by dsimp [S]; norm_num [Finset.sum_range_succ]
  exact hpow.trans hnum
lemma k3_exp_quad_deriv1 (a b c : ℝ) :
    deriv (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))) 0 =
      Real.exp (-(1 / 2 : ℝ) * c) * (-(1 / 2 : ℝ) * b) := by
  let F : ℝ → ℝ := fun t => Real.exp (-(1 / 2 : ℝ) * (a * t ^ 2 + b * t + c))
  have hpoly : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * (a * s ^ 2 + b * s + c)) (-(1 / 2 : ℝ) * b) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => a * s ^ 2) (0 : ℝ) 0 := by
      have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul a; simpa using hp
    have h2 : HasDerivAt (fun s : ℝ => b * s) b 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    have h3 : HasDerivAt (fun s : ℝ => a * s ^ 2 + b * s + c) b 0 := by
      have hp := (h1.add h2).add_const c; simpa using hp
    have hp := h3.const_mul (-(1 / 2 : ℝ)); convert hp using 1
  have hcomp := (Real.hasDerivAt_exp (-(1 / 2 : ℝ) * (a * (0 : ℝ) ^ 2 + b * (0 : ℝ) + c))).comp (0 : ℝ) hpoly
  have hcomp' : HasDerivAt F (Real.exp (-(1 / 2 : ℝ) * c) * (-(1 / 2 : ℝ) * b)) 0 := by
    convert hcomp using 1
    · ext s; rfl
    · simp
  exact hcomp'.deriv
lemma k3_deriv2_mul (f h : ℝ → ℝ) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hdf : Differentiable ℝ (deriv f)) (hdh : Differentiable ℝ (deriv h)) (t : ℝ) :
    deriv (deriv (fun s => f s * h s)) t =
      deriv (deriv f) t * h t + 2 * deriv f t * deriv h t + f t * deriv (deriv h) t := by
  have h1 : deriv (fun s => f s * h s) = fun s => deriv f s * h s + f s * deriv h s := by
    funext s; exact deriv_mul (hf s) (hh s)
  have hA : DifferentiableAt ℝ (fun s => deriv f s * h s) t := (hdf t).mul (hh t)
  have hB : DifferentiableAt ℝ (fun s => f s * deriv h s) t := (hf t).mul (hdh t)
  have hsumderiv : deriv (fun s => deriv f s * h s + f s * deriv h s) t =
      deriv (fun s => deriv f s * h s) t + deriv (fun s => f s * deriv h s) t := by
    simpa [Pi.add_def] using deriv_add hA hB
  have h2 : deriv (fun s => deriv f s * h s) t = deriv (deriv f) t * h t + deriv f t * deriv h t := by
    change deriv ((deriv f) * h) t = _; exact deriv_mul (hdf t) (hh t)
  have h3 : deriv (fun s => f s * deriv h s) t = deriv f t * deriv h t + f t * deriv (deriv h) t := by
    change deriv (f * deriv h) t = _; exact deriv_mul (hf t) (hdh t)
  rw [h1, hsumderiv, h2, h3]; ring
lemma k3_dot_line (n x w : Vec 2) (s : ℝ) : k3dot n (fun i => x i + s * w i) = k3dot n x + s * k3dot n w := by unfold k3dot; ring
lemma k3_T_contDiff (n t : Vec 2) : ContDiff ℝ 2 (k3T n t) := by unfold k3T k3g k3h k3dot; fun_prop
lemma k3_F_contDiff : ContDiff ℝ 2 k3F := by
  unfold k3F; exact ((k3_T_contDiff k3n0 k3t0).add (k3_T_contDiff k3n1 k3t1)).add (k3_T_contDiff k3n2 k3t2)
lemma k3_T_line_deriv1 (n t x w : Vec 2) :
    deriv (fun s : ℝ => k3T n t (fun i => x i + s * w i)) 0 =
      k3g (k3dot n x - 9 / 10) * k3h (k3dot t x - 30) *
        (-((k3dot n x - 9 / 10) * k3dot n w + (1 / 100000000 : ℝ) * (k3dot t x - 30) * k3dot t w)) := by
  let u := k3dot n x - 9 / 10; let a := k3dot n w; let z := k3dot t x - 30; let b := k3dot t w; let ep := (1 / 100000000 : ℝ)
  let f : ℝ → ℝ := fun s => Real.exp (-(1 / 2 : ℝ) * (a ^ 2 * s ^ 2 + (2 * u * a) * s + u ^ 2))
  let hh : ℝ → ℝ := fun s => Real.exp (-(1 / 2 : ℝ) * (ep * b ^ 2 * s ^ 2 + (2 * ep * z * b) * s + ep * z ^ 2))
  have hfun : (fun s : ℝ => k3T n t (fun i => x i + s * w i)) = fun s => f s * hh s := by
    funext s; unfold k3T f hh k3g k3h; rw [k3_dot_line, k3_dot_line]; congr 1
    · congr 1; ring
    · congr 1; ring
  have hfD : Differentiable ℝ f := by
    have hc : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
    exact hc.differentiable (by norm_num)
  have hhD : Differentiable ℝ hh := by
    have hc : ContDiff ℝ 2 hh := by dsimp [hh]; fun_prop
    exact hc.differentiable (by norm_num)
  have hdm : deriv (fun s : ℝ => f s * hh s) 0 = deriv f 0 * hh 0 + f 0 * deriv hh 0 := by
    change deriv (f * hh) 0 = _; exact deriv_mul (hfD 0) (hhD 0)
  rw [hfun, hdm]
  have hf0 : f 0 = k3g u := by dsimp [f]; unfold k3g; congr 1; ring
  have hh0 : hh 0 = k3h z := by dsimp [hh]; unfold k3h; congr 1; ring
  have hf1 : deriv f 0 = k3g u * (-(1 / 2 : ℝ) * (2 * u * a)) := by
    dsimp [f]; rw [k3_exp_quad_deriv1 (a ^ 2) (2 * u * a) (u ^ 2)]
    have harg : -(1 / 2 : ℝ) * (u ^ 2) = -(1 / 2 : ℝ) * u ^ 2 := by ring
    rw [harg]; unfold k3g; rfl
  have hh1 : deriv hh 0 = k3h z * (-(1 / 2 : ℝ) * (2 * ep * z * b)) := by
    dsimp [hh]; rw [k3_exp_quad_deriv1 (ep * b ^ 2) (2 * ep * z * b) (ep * z ^ 2)]
    have harg : -(1 / 2 : ℝ) * (ep * z ^ 2) = -(1 / 2 : ℝ) * ep * z ^ 2 := by ring
    rw [harg]; unfold k3h; rfl
  rw [hf0, hh0, hf1, hh1]; dsimp [u, a, z, b, ep]; ring_nf
lemma k3_T_line_deriv2 (n t x w : Vec 2) :
    deriv (deriv (fun s : ℝ => k3T n t (fun i => x i + s * w i))) 0 =
      k3g (k3dot n x - 9 / 10) * k3h (k3dot t x - 30) *
        (((k3dot n x - 9 / 10) ^ 2 - 1) * (k3dot n w) ^ 2
          + 2 * (k3dot n x - 9 / 10) * (1 / 100000000 : ℝ) * (k3dot t x - 30) * (k3dot n w) * (k3dot t w)
          + ((1 / 100000000 : ℝ) ^ 2 * (k3dot t x - 30) ^ 2 - (1 / 100000000 : ℝ)) * (k3dot t w) ^ 2) := by
  let u := k3dot n x - 9 / 10; let a := k3dot n w; let z := k3dot t x - 30; let b := k3dot t w; let ep := (1 / 100000000 : ℝ)
  let f : ℝ → ℝ := fun s => Real.exp (-(1 / 2 : ℝ) * (a ^ 2 * s ^ 2 + (2 * u * a) * s + u ^ 2))
  let hh : ℝ → ℝ := fun s => Real.exp (-(1 / 2 : ℝ) * (ep * b ^ 2 * s ^ 2 + (2 * ep * z * b) * s + ep * z ^ 2))
  have hfun : (fun s : ℝ => k3T n t (fun i => x i + s * w i)) = fun s => f s * hh s := by
    funext s; unfold k3T f hh k3g k3h; rw [k3_dot_line, k3_dot_line]; congr 1
    · congr 1; ring
    · congr 1; ring
  have hfC : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
  have hhC : ContDiff ℝ 2 hh := by dsimp [hh]; fun_prop
  have hfD : Differentiable ℝ f := hfC.differentiable (by norm_num)
  have hhD : Differentiable ℝ hh := hhC.differentiable (by norm_num)
  have hfd : Differentiable ℝ (deriv f) := ContDiff.differentiable_deriv_two hfC
  have hhd : Differentiable ℝ (deriv hh) := ContDiff.differentiable_deriv_two hhC
  rw [hfun, k3_deriv2_mul f hh hfD hhD hfd hhd 0]
  have hf0 : f 0 = k3g u := by dsimp [f]; unfold k3g; congr 1; ring
  have hh0 : hh 0 = k3h z := by dsimp [hh]; unfold k3h; congr 1; ring
  have hf1 : deriv f 0 = k3g u * (-(1 / 2 : ℝ) * (2 * u * a)) := by
    dsimp [f]; rw [k3_exp_quad_deriv1 (a ^ 2) (2 * u * a) (u ^ 2)]
    have harg : -(1 / 2 : ℝ) * (u ^ 2) = -(1 / 2 : ℝ) * u ^ 2 := by ring
    rw [harg]; unfold k3g; rfl
  have hh1 : deriv hh 0 = k3h z * (-(1 / 2 : ℝ) * (2 * ep * z * b)) := by
    dsimp [hh]; rw [k3_exp_quad_deriv1 (ep * b ^ 2) (2 * ep * z * b) (ep * z ^ 2)]
    have harg : -(1 / 2 : ℝ) * (ep * z ^ 2) = -(1 / 2 : ℝ) * ep * z ^ 2 := by ring
    rw [harg]; unfold k3h; rfl
  have hf2 : deriv (deriv f) 0 = k3g u * (((-(1 / 2 : ℝ) * (2 * u * a)) ^ 2) + (-(1 / 2 : ℝ) * (2 * a ^ 2))) := by
    dsimp [f]; rw [exp_quad_deriv2 (a ^ 2) (2 * u * a) (u ^ 2)]
    have harg : -(1 / 2 : ℝ) * (u ^ 2) = -(1 / 2 : ℝ) * u ^ 2 := by ring
    rw [harg]; unfold k3g; rfl
  have hh2 : deriv (deriv hh) 0 = k3h z * (((-(1 / 2 : ℝ) * (2 * ep * z * b)) ^ 2) + (-(1 / 2 : ℝ) * (2 * ep * b ^ 2))) := by
    dsimp [hh]; rw [exp_quad_deriv2 (ep * b ^ 2) (2 * ep * z * b) (ep * z ^ 2)]
    have harg : -(1 / 2 : ℝ) * (ep * z ^ 2) = -(1 / 2 : ℝ) * ep * z ^ 2 := by ring
    rw [harg]; unfold k3h; dsimp [ep]; ring_nf
  rw [hf0, hh0, hf1, hh1, hf2, hh2]; dsimp [u, a, z, b, ep]; ring_nf
lemma k3_T_line_contDiff (n t x w : Vec 2) :
    ContDiff ℝ 2 (fun s : ℝ => k3T n t (fun i => x i + s * w i)) := by
  have hlin : ContDiff ℝ 2 (fun s : ℝ => (fun i : Fin 2 => x i + s * w i)) := by
    have heq : (fun s : ℝ => (fun i : Fin 2 => x i + s * w i)) = fun s : ℝ => x + s • w := by
      funext s i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (k3_T_contDiff n t).comp hlin
lemma k3_deriv2_add (f g : ℝ → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (deriv f)) (hdg : Differentiable ℝ (deriv g)) (t : ℝ) :
    deriv (deriv (fun s => f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have h1 : deriv (fun s => f s + g s) = fun s => deriv f s + deriv g s := by
    funext s; exact deriv_add (hf s) (hg s)
  rw [h1]; simpa [Pi.add_def] using deriv_add (hdf t) (hdg t)
lemma k3_F_line_deriv1 (x w : Vec 2) :
    deriv (fun s : ℝ => k3F (fun i => x i + s * w i)) 0 =
      deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i)) 0 +
      deriv (fun s : ℝ => k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 +
      deriv (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i)) 0 := by
  unfold k3F
  have d0 : DifferentiableAt ℝ (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i)) 0 :=
    (k3_T_line_contDiff k3n0 k3t0 x w).differentiable (by norm_num) 0
  have d1 : DifferentiableAt ℝ (fun s : ℝ => k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 :=
    (k3_T_line_contDiff k3n1 k3t1 x w).differentiable (by norm_num) 0
  have d2 : DifferentiableAt ℝ (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i)) 0 :=
    (k3_T_line_contDiff k3n2 k3t2 x w).differentiable (by norm_num) 0
  have hAB : deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
      k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 =
      deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i)) 0 +
      deriv (fun s : ℝ => k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 := by
    simpa [Pi.add_def] using deriv_add d0 d1
  have hABd : DifferentiableAt ℝ (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
      k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 := d0.add d1
  have hABC : deriv (fun s : ℝ =>
      (k3T k3n0 k3t0 (fun i => x i + s * w i) + k3T k3n1 k3t1 (fun i => x i + s * w i)) +
      k3T k3n2 k3t2 (fun i => x i + s * w i)) 0 =
      deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
        k3T k3n1 k3t1 (fun i => x i + s * w i)) 0 +
      deriv (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i)) 0 := by
    simpa [Pi.add_def] using deriv_add hABd d2
  calc
    deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
        k3T k3n1 k3t1 (fun i => x i + s * w i) + k3T k3n2 k3t2 (fun i => x i + s * w i)) 0
        = deriv (fun s : ℝ => (k3T k3n0 k3t0 (fun i => x i + s * w i) +
            k3T k3n1 k3t1 (fun i => x i + s * w i)) +
            k3T k3n2 k3t2 (fun i => x i + s * w i)) 0 := rfl
    _ = _ := hABC
    _ = _ := by rw [hAB]
lemma k3_F_line_deriv2 (x w : Vec 2) :
    deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 =
      deriv (deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i))) 0 +
      deriv (deriv (fun s : ℝ => k3T k3n1 k3t1 (fun i => x i + s * w i))) 0 +
      deriv (deriv (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i))) 0 := by
  unfold k3F
  have c0 := k3_T_line_contDiff k3n0 k3t0 x w
  have c1 := k3_T_line_contDiff k3n1 k3t1 x w
  have c2 := k3_T_line_contDiff k3n2 k3t2 x w
  have d0 := c0.differentiable (by norm_num)
  have d1 := c1.differentiable (by norm_num)
  have d2 := c2.differentiable (by norm_num)
  have dd0 := ContDiff.differentiable_deriv_two c0
  have dd1 := ContDiff.differentiable_deriv_two c1
  have dd2 := ContDiff.differentiable_deriv_two c2
  have hAB := k3_deriv2_add
    (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i))
    (fun s : ℝ => k3T k3n1 k3t1 (fun i => x i + s * w i)) d0 d1 dd0 dd1 0
  have hABdiff : Differentiable ℝ (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
      k3T k3n1 k3t1 (fun i => x i + s * w i)) := d0.add d1
  have hABddiff : Differentiable ℝ (deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
      k3T k3n1 k3t1 (fun i => x i + s * w i))) :=
    (ContDiff.differentiable_deriv_two (c0.add c1))
  have hABC := k3_deriv2_add
    (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
      k3T k3n1 k3t1 (fun i => x i + s * w i))
    (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i))
    hABdiff d2 hABddiff dd2 0
  calc
    deriv (deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
        k3T k3n1 k3t1 (fun i => x i + s * w i) + k3T k3n2 k3t2 (fun i => x i + s * w i))) 0
        = deriv (deriv (fun s : ℝ => (k3T k3n0 k3t0 (fun i => x i + s * w i) +
            k3T k3n1 k3t1 (fun i => x i + s * w i)) +
            k3T k3n2 k3t2 (fun i => x i + s * w i))) 0 := rfl
    _ = deriv (deriv (fun s : ℝ => k3T k3n0 k3t0 (fun i => x i + s * w i) +
          k3T k3n1 k3t1 (fun i => x i + s * w i))) 0 +
        deriv (deriv (fun s : ℝ => k3T k3n2 k3t2 (fun i => x i + s * w i))) 0 := hABC
    _ = _ := by rw [hAB]
lemma k3_distSq_zero (x : Vec 2) : distSq x (0 : Vec 2) = (x 0) ^ 2 + (x 1) ^ 2 := by
  unfold distSq; rw [Fin.sum_univ_two]; simp
lemma k3_tight_a (w : Vec 2) :
    (k3dot k3n0 w) ^ 2 + (k3dot k3n1 w) ^ 2 + (k3dot k3n2 w) ^ 2 =
      (3 / 2 : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) := by
  unfold k3dot k3n0 k3n1 k3n2; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_tight_b (w : Vec 2) :
    (k3dot k3t0 w) ^ 2 + (k3dot k3t1 w) ^ 2 + (k3dot k3t2 w) ^ 2 =
      (3 / 2 : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2) := by
  unfold k3dot k3t0 k3t1 k3t2; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_a2_sq (w : Vec 2) : (k3dot k3n2 w) ^ 2 = (w 1) ^ 2 := by unfold k3dot k3n2; simp
lemma k3_b2_sq (w : Vec 2) : (k3dot k3t2 w) ^ 2 = (w 0) ^ 2 := by unfold k3dot k3t2; simp
lemma k3_h_pos (z : ℝ) : 0 < k3h z := by unfold k3h; exact Real.exp_pos _
lemma k3_h_le_one (z : ℝ) : k3h z ≤ 1 := by
  unfold k3h
  apply Real.exp_le_one_iff.mpr
  have hz : 0 ≤ (1 / 100000000 : ℝ) * z ^ 2 := by positivity
  nlinarith
lemma k3_h_ge_sub (z : ℝ) :
    1 - (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 ≤ k3h z := by
  unfold k3h
  have h := Real.add_one_le_exp (-((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2))
  have h' : 1 - (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 ≤
      Real.exp (-((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2)) := by linarith
  convert h' using 1; ring
lemma k3_g_pos (u : ℝ) : 0 < k3g u := by unfold k3g; exact Real.exp_pos _
lemma k3_g_le_one (u : ℝ) : k3g u ≤ 1 := by
  unfold k3g; apply Real.exp_le_one_iff.mpr; nlinarith [sq_nonneg u]
lemma k3_phi_neg_le (u A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 - 1 ≤ -A) (hg : B ≤ k3g u) : (u ^ 2 - 1) * k3g u ≤ -A * B := by
  have hneg : u ^ 2 - 1 ≤ 0 := by linarith
  have h1 : (u ^ 2 - 1) * k3g u ≤ (u ^ 2 - 1) * B := mul_le_mul_of_nonpos_left hg hneg
  have h2 : (u ^ 2 - 1) * B ≤ -A * B := mul_le_mul_of_nonneg_right (by linarith) hB
  exact le_trans h1 h2
lemma k3_cross_le (C a b : ℝ) (hC : 0 ≤ C) : 2 * C * a * b ≤ C * (a ^ 2 + b ^ 2) := by
  have h : 0 ≤ C * (a - b) ^ 2 := mul_nonneg hC (sq_nonneg _); nlinarith [h]
lemma k3_exp_ge_064 : (16 / 25 : ℝ) ≤ Real.exp (-(4418 / 10000)) := by
  have h := (exp_taylor_bounds (4418 / 10000) (by norm_num) 1).1
  have hnum : (16 / 25 : ℝ) ≤
      ∑ j ∈ Finset.range 4, (-(4418 / 10000 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith
lemma k3_exp_ge_098 : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50)) := by
  have h := Real.add_one_le_exp (-(1 / 50 : ℝ)); norm_num at h ⊢; linarith
lemma k3_exp_le_006 : Real.exp (-(290405 / 100000)) ≤ (3 / 50 : ℝ) := by
  have h := (exp_taylor_bounds (290405 / 100000) (by norm_num) 5).2
  have hnum :
      ∑ j ∈ Finset.range 11, (-(290405 / 100000 : ℝ)) ^ j / ((Nat.factorial j : ℕ) : ℝ) ≤
        (3 / 50 : ℝ) := by norm_num [Finset.sum_range_succ]
  linarith
lemma k3_abs_le_sq (a r : ℝ) (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := by
  have h' := sq_le_sq.mp h; simpa [abs_of_nonneg hr] using h'
lemma k3_sq_le_abs (a b : ℝ) (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := le_trans (abs_nonneg a) h
  have h' : |a| ≤ |b| := by simpa [abs_of_nonneg hb] using h
  exact sq_le_sq.mpr h'
lemma k3_cauchy2 (a b x0 x1 : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (a * x0 + b * x1) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 := by
  have h := sq_nonneg (a * x1 - b * x0); nlinarith [h, hab]
lemma k3_unit_n0 : (k3n0 0) ^ 2 + (k3n0 1) ^ 2 = 1 := by
  unfold k3n0; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_unit_n1 : (k3n1 0) ^ 2 + (k3n1 1) ^ 2 = 1 := by
  unfold k3n1; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_unit_n2 : (k3n2 0) ^ 2 + (k3n2 1) ^ 2 = 1 := by unfold k3n2; simp
lemma k3_unit_t0 : (k3t0 0) ^ 2 + (k3t0 1) ^ 2 = 1 := by
  unfold k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_unit_t1 : (k3t1 0) ^ 2 + (k3t1 1) ^ 2 = 1 := by
  unfold k3t1; simp; have h3 := k3s3_sq; nlinarith [h3]
lemma k3_unit_t2 : (k3t2 0) ^ 2 + (k3t2 1) ^ 2 = 1 := by unfold k3t2; simp
lemma k3_dot_sq_n0 (x : Vec 2) : (k3dot k3n0 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3n0 0) (k3n0 1) (x 0) (x 1) k3_unit_n0; simpa [k3dot] using this
lemma k3_dot_sq_n1 (x : Vec 2) : (k3dot k3n1 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3n1 0) (k3n1 1) (x 0) (x 1) k3_unit_n1; simpa [k3dot] using this
lemma k3_dot_sq_n2 (x : Vec 2) : (k3dot k3n2 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3n2 0) (k3n2 1) (x 0) (x 1) k3_unit_n2; simpa [k3dot] using this
lemma k3_dot_sq_t0 (x : Vec 2) : (k3dot k3t0 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3t0 0) (k3t0 1) (x 0) (x 1) k3_unit_t0; simpa [k3dot] using this
lemma k3_dot_sq_t1 (x : Vec 2) : (k3dot k3t1 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3t1 0) (k3t1 1) (x 0) (x 1) k3_unit_t1; simpa [k3dot] using this
lemma k3_dot_sq_t2 (x : Vec 2) : (k3dot k3t2 x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
  have := k3_cauchy2 (k3t2 0) (k3t2 1) (x 0) (x 1) k3_unit_t2; simpa [k3dot] using this
lemma k3_term_bound_neg (u z a b A B U Z : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hZsmall : (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2 ≤ 1)
    (huz : 0 ≤ u * z) (hu : |u| ≤ U) (hz : |z| ≤ Z)
    (hphi : u ^ 2 - 1 ≤ -A) (hg : B ≤ k3g u) :
    k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b
        + ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2))
    ≤ (-A * B + A * B * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2)
        + (1 / 100000000 : ℝ) * U * Z) * a ^ 2
      + ((1 / 100000000 : ℝ) * U * Z + (1 / 100000000 : ℝ) ^ 2 * Z ^ 2) * b ^ 2 := by
  let e : ℝ := 1 / 100000000; let G := k3g u; let H := k3h z; let t : ℝ := (1 / 2 : ℝ) * e * Z ^ 2
  have he : 0 ≤ e := by norm_num [e]
  have hGpos : 0 < G := k3_g_pos u
  have hHpos : 0 < H := k3_h_pos z
  have hGle : G ≤ 1 := k3_g_le_one u
  have hHle : H ≤ 1 := k3_h_le_one z
  have hz_sq : z ^ 2 ≤ Z ^ 2 := k3_sq_le_abs z Z hz
  have hHge : 1 - e * z ^ 2 / 2 ≤ H := by have := k3_h_ge_sub z; dsimp [e, H]; nlinarith
  have htZ : e * z ^ 2 / 2 ≤ t := by dsimp [t]; nlinarith [hz_sq, hZ]
  have ht_nonneg : 0 ≤ 1 - t := by dsimp [t, e]; linarith [hZsmall]
  have hHgeZ : 1 - t ≤ H := by linarith
  have hGH_nonneg : 0 ≤ G * H := mul_nonneg hGpos.le hHpos.le
  have hGH_le : G * H ≤ 1 := by nlinarith [hGle, hHle, hGpos, hHpos]
  have hGH_lower : B * (1 - t) ≤ G * H := by
    have h1 : B * (1 - t) ≤ G * (1 - t) := mul_le_mul_of_nonneg_right hg ht_nonneg
    have h2 : G * (1 - t) ≤ G * H := mul_le_mul_of_nonneg_left hHgeZ hGpos.le
    linarith
  have hneg : u ^ 2 - 1 ≤ 0 := by linarith
  have hnegpart : (u ^ 2 - 1) * G * H * a ^ 2 ≤ (-A * B + A * B * t) * a ^ 2 := by
    have h1 : (u ^ 2 - 1) * G * H ≤ (u ^ 2 - 1) * (B * (1 - t)) := by
      have := mul_le_mul_of_nonpos_left hGH_lower hneg; nlinarith [this]
    have h2 : (u ^ 2 - 1) * (B * (1 - t)) ≤ (-A * B + A * B * t) := by
      have hB1 : 0 ≤ B * (1 - t) := mul_nonneg hB ht_nonneg
      have h3 : (u ^ 2 - 1) * (B * (1 - t)) ≤ (-A) * (B * (1 - t)) :=
        mul_le_mul_of_nonneg_right (by linarith) hB1
      nlinarith [h3]
    have hcoef : (u ^ 2 - 1) * G * H ≤ (-A * B + A * B * t) := le_trans h1 h2
    have := mul_le_mul_of_nonneg_right hcoef (sq_nonneg a); nlinarith [this]
  let C : ℝ := e * (u * z) * G * H
  have hCnonneg : 0 ≤ C := by
    dsimp [C]; exact mul_nonneg (mul_nonneg (mul_nonneg he huz) hGpos.le) hHpos.le
  have hCle : C ≤ e * U * Z := by
    have huz_le : u * z ≤ U * Z := by
      have h1 : u * z ≤ |u * z| := le_abs_self _; rw [abs_mul] at h1
      have h2 : |u| * |z| ≤ U * Z := mul_le_mul hu hz (abs_nonneg _) hU; linarith
    have h1 : e * (u * z) ≤ e * (U * Z) := mul_le_mul_of_nonneg_left huz_le he
    have h2 : e * (u * z) * (G * H) ≤ e * (U * Z) * (G * H) :=
      mul_le_mul_of_nonneg_right h1 hGH_nonneg
    have h3 : e * (U * Z) * (G * H) ≤ e * (U * Z) * 1 :=
      mul_le_mul_of_nonneg_left hGH_le (by positivity)
    dsimp [C]; nlinarith [h2, h3]
  have hcross_eq : 2 * u * e * z * G * H * a * b = 2 * C * a * b := by dsimp [C]; ring
  have hcross : 2 * u * e * z * G * H * a * b ≤ e * U * Z * (a ^ 2 + b ^ 2) := by
    rw [hcross_eq]; have h1 := k3_cross_le C a b hCnonneg
    have h2 : C * (a ^ 2 + b ^ 2) ≤ e * U * Z * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_right hCle (by positivity)
    linarith
  have hbterm : (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2 ≤ e ^ 2 * Z ^ 2 * b ^ 2 := by
    have hcoef1 : e ^ 2 * z ^ 2 - e ≤ e ^ 2 * z ^ 2 := by nlinarith [he]
    have hcoef2a : (e ^ 2 * z ^ 2 - e) * G ≤ e ^ 2 * z ^ 2 * G :=
      mul_le_mul_of_nonneg_right hcoef1 hGpos.le
    have hcoef2 : (e ^ 2 * z ^ 2 - e) * G * H ≤ e ^ 2 * z ^ 2 * G * H :=
      mul_le_mul_of_nonneg_right hcoef2a hHpos.le
    have hcoef3 : e ^ 2 * z ^ 2 * G * H ≤ e ^ 2 * Z ^ 2 := by
      have hz2 : e ^ 2 * z ^ 2 ≤ e ^ 2 * Z ^ 2 := mul_le_mul_of_nonneg_left hz_sq (by positivity)
      have h1 : e ^ 2 * z ^ 2 * (G * H) ≤ e ^ 2 * z ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hGH_le (by positivity)
      have h2 : e ^ 2 * z ^ 2 * 1 ≤ e ^ 2 * Z ^ 2 * 1 := mul_le_mul_of_nonneg_right hz2 (by norm_num)
      nlinarith [h1, h2]
    have hcoef := le_trans hcoef2 hcoef3
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg b)
  have hsplit : G * H * (((u ^ 2 - 1) * a ^ 2
        + 2 * u * e * z * a * b
        + (e ^ 2 * z ^ 2 - e) * b ^ 2))
      = (u ^ 2 - 1) * G * H * a ^ 2 + 2 * u * e * z * G * H * a * b
        + (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2 := by ring
  have hsum : (u ^ 2 - 1) * G * H * a ^ 2 + 2 * u * e * z * G * H * a * b
        + (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2
      ≤ (-A * B + A * B * t + e * U * Z) * a ^ 2 + (e * U * Z + e ^ 2 * Z ^ 2) * b ^ 2 := by
    nlinarith [hnegpart, hcross, hbterm]
  dsimp [G, H, e, t] at hsplit hsum ⊢
  rw [hsplit]; linarith
lemma k3_term_bound_pos (u z a b M Gup U Z : ℝ)
    (hM : 0 ≤ M) (hG : 0 ≤ Gup) (hGup1 : Gup ≤ 1) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (huz : 0 ≤ u * z) (hu : |u| ≤ U) (hz : |z| ≤ Z)
    (hphi : u ^ 2 - 1 ≤ M) (hg : k3g u ≤ Gup) :
    k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b
        + ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2))
    ≤ (M * Gup + (1 / 100000000 : ℝ) * U * Z) * a ^ 2
      + ((1 / 100000000 : ℝ) * U * Z + (1 / 100000000 : ℝ) ^ 2 * Z ^ 2) * b ^ 2 := by
  let e : ℝ := 1 / 100000000; let G := k3g u; let H := k3h z
  have he : 0 ≤ e := by norm_num [e]
  have hGpos : 0 < G := k3_g_pos u
  have hHpos : 0 < H := k3_h_pos z
  have hGle1 : G ≤ 1 := k3_g_le_one u
  have hHle : H ≤ 1 := k3_h_le_one z
  have hz_sq : z ^ 2 ≤ Z ^ 2 := k3_sq_le_abs z Z hz
  have hGH_nonneg : 0 ≤ G * H := mul_nonneg hGpos.le hHpos.le
  have hGH_le1 : G * H ≤ 1 := by nlinarith [hGle1, hHle, hGpos, hHpos]
  have hGH_leG : G * H ≤ Gup := by
    have h1 : G * H ≤ G * 1 := mul_le_mul_of_nonneg_left hHle hGpos.le
    nlinarith [h1, hg]
  have haterm : (u ^ 2 - 1) * G * H * a ^ 2 ≤ (M * Gup) * a ^ 2 := by
    have h1 : (u ^ 2 - 1) * G * H ≤ M * Gup := by
      calc
        (u ^ 2 - 1) * G * H = (u ^ 2 - 1) * (G * H) := by ring
        _ ≤ M * (G * H) := mul_le_mul_of_nonneg_right hphi hGH_nonneg
        _ ≤ M * Gup := mul_le_mul_of_nonneg_left hGH_leG hM
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
  let C : ℝ := e * (u * z) * G * H
  have hCnonneg : 0 ≤ C := by
    dsimp [C]; exact mul_nonneg (mul_nonneg (mul_nonneg he huz) hGpos.le) hHpos.le
  have hCle : C ≤ e * U * Z := by
    have huz_le : u * z ≤ U * Z := by
      have h1 : u * z ≤ |u * z| := le_abs_self _; rw [abs_mul] at h1
      have h2 : |u| * |z| ≤ U * Z := mul_le_mul hu hz (abs_nonneg _) hU; linarith
    have h1 : e * (u * z) ≤ e * (U * Z) := mul_le_mul_of_nonneg_left huz_le he
    have h2 : e * (u * z) * (G * H) ≤ e * (U * Z) * (G * H) :=
      mul_le_mul_of_nonneg_right h1 hGH_nonneg
    have h3 : e * (U * Z) * (G * H) ≤ e * (U * Z) * 1 :=
      mul_le_mul_of_nonneg_left hGH_le1 (by positivity)
    dsimp [C]; nlinarith [h2, h3]
  have hcross_eq : 2 * u * e * z * G * H * a * b = 2 * C * a * b := by dsimp [C]; ring
  have hcross : 2 * u * e * z * G * H * a * b ≤ e * U * Z * (a ^ 2 + b ^ 2) := by
    rw [hcross_eq]; have h1 := k3_cross_le C a b hCnonneg
    have h2 : C * (a ^ 2 + b ^ 2) ≤ e * U * Z * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_right hCle (by positivity)
    linarith
  have hbterm : (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2 ≤ e ^ 2 * Z ^ 2 * b ^ 2 := by
    have hcoef1 : e ^ 2 * z ^ 2 - e ≤ e ^ 2 * z ^ 2 := by nlinarith [he]
    have hcoef2 : (e ^ 2 * z ^ 2 - e) * G * H ≤ e ^ 2 * z ^ 2 * G * H := by
      have h1 : (e ^ 2 * z ^ 2 - e) * G ≤ e ^ 2 * z ^ 2 * G :=
        mul_le_mul_of_nonneg_right hcoef1 hGpos.le
      exact mul_le_mul_of_nonneg_right h1 hHpos.le
    have hcoef3 : e ^ 2 * z ^ 2 * G * H ≤ e ^ 2 * Z ^ 2 := by
      have hz2 : e ^ 2 * z ^ 2 ≤ e ^ 2 * Z ^ 2 := mul_le_mul_of_nonneg_left hz_sq (by positivity)
      have h1 : e ^ 2 * z ^ 2 * (G * H) ≤ e ^ 2 * z ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hGH_le1 (by positivity)
      have h2 : e ^ 2 * z ^ 2 * 1 ≤ e ^ 2 * Z ^ 2 * 1 := mul_le_mul_of_nonneg_right hz2 (by norm_num)
      nlinarith [h1, h2]
    have hcoef := le_trans hcoef2 hcoef3
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg b)
  have hsplit : G * H * (((u ^ 2 - 1) * a ^ 2 + 2 * u * e * z * a * b
        + (e ^ 2 * z ^ 2 - e) * b ^ 2))
      = (u ^ 2 - 1) * G * H * a ^ 2 + 2 * u * e * z * G * H * a * b
        + (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2 := by ring
  have hsum : (u ^ 2 - 1) * G * H * a ^ 2 + 2 * u * e * z * G * H * a * b
        + (e ^ 2 * z ^ 2 - e) * G * H * b ^ 2
      ≤ (M * Gup + e * U * Z) * a ^ 2 + (e * U * Z + e ^ 2 * Z ^ 2) * b ^ 2 := by
    nlinarith [haterm, hcross, hbterm]
  dsimp [G, H, e] at hsplit hsum ⊢
  rw [hsplit]; linarith

lemma k3_o0_data (d : ℝ) (hd : d ^ 2 ≤ (1 / 25 : ℝ) ^ 2) :
    |d - 9 / 10| ≤ 47 / 50 ∧ (d - 9 / 10) ^ 2 - 1 ≤ -(291 / 2500) ∧
    (16 / 25 : ℝ) ≤ k3g (d - 9 / 10) ∧ d - 9 / 10 ≤ 0 := by
  have hdabs : |d| ≤ 1 / 25 := k3_abs_le_sq d (1 / 25) (by norm_num) hd
  have hd1 := abs_le.mp hdabs
  have hu_abs : |d - 9 / 10| ≤ 47 / 50 := by rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2]
  have hu_sq : (d - 9 / 10) ^ 2 ≤ (47 / 50) ^ 2 := k3_sq_le_abs (d - 9 / 10) (47 / 50) hu_abs
  have hphi : (d - 9 / 10) ^ 2 - 1 ≤ -(291 / 2500) := by nlinarith [hu_sq]
  have hg : (16 / 25 : ℝ) ≤ k3g (d - 9 / 10) := by
    have harg : -(4418 / 10000 : ℝ) ≤ -(1 / 2 : ℝ) * (d - 9 / 10) ^ 2 := by nlinarith [hu_sq]
    have hE : Real.exp (-(4418 / 10000 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * (d - 9 / 10) ^ 2) :=
      Real.exp_le_exp.mpr harg
    exact le_trans k3_exp_ge_064 (by simpa [k3g] using hE)
  exact ⟨hu_abs, hphi, hg, by linarith [hd1.2]⟩
lemma k3_o0_zdata (d : ℝ) (hd : d ^ 2 ≤ (1 / 25 : ℝ) ^ 2) :
    |d - 30| ≤ 31 ∧ d - 30 ≤ 0 := by
  have hdabs : |d| ≤ 1 / 25 := k3_abs_le_sq d (1 / 25) (by norm_num) hd
  have hd1 := abs_le.mp hdabs
  constructor
  · rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2]
  · linarith [hd1.2]
noncomputable def k3C1 : ℝ :=
  -(291 / 2500) * (16 / 25) + (291 / 2500) * (16 / 25) * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * 31 ^ 2)
    + (1 / 100000000 : ℝ) * (47 / 50) * 31
noncomputable def k3C2 : ℝ :=
  (1 / 100000000 : ℝ) * (47 / 50) * 31 + (1 / 100000000 : ℝ) ^ 2 * 31 ^ 2
lemma k3_o0_term (n t : Vec 2) (x w : Vec 2)
    (hx : (x 0) ^ 2 + (x 1) ^ 2 ≤ (1 / 25) ^ 2)
    (hn : (k3dot n x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2)
    (ht : (k3dot t x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2) :
    k3g (k3dot n x - 9 / 10) * k3h (k3dot t x - 30) *
      (((k3dot n x - 9 / 10) ^ 2 - 1) * (k3dot n w) ^ 2
        + 2 * (k3dot n x - 9 / 10) * (1 / 100000000 : ℝ) * (k3dot t x - 30) * (k3dot n w) * (k3dot t w)
        + ((1 / 100000000 : ℝ) ^ 2 * (k3dot t x - 30) ^ 2 - (1 / 100000000 : ℝ)) * (k3dot t w) ^ 2)
    ≤ k3C1 * (k3dot n w) ^ 2 + k3C2 * (k3dot t w) ^ 2 := by
  have hdu : (k3dot n x) ^ 2 ≤ (1 / 25) ^ 2 := le_trans hn hx
  have hdz : (k3dot t x) ^ 2 ≤ (1 / 25) ^ 2 := le_trans ht hx
  obtain ⟨hu, hphi, hg, hle_u⟩ := k3_o0_data (k3dot n x) hdu
  obtain ⟨hz, hle_z⟩ := k3_o0_zdata (k3dot t x) hdz
  have huz : 0 ≤ (k3dot n x - 9 / 10) * (k3dot t x - 30) := by
    have h1 : 0 ≤ -(k3dot n x - 9 / 10) := by linarith
    have h2 : 0 ≤ -(k3dot t x - 30) := by linarith
    have := mul_nonneg h1 h2; nlinarith [this]
  have h := k3_term_bound_neg (k3dot n x - 9 / 10) (k3dot t x - 30)
    (k3dot n w) (k3dot t w) (291 / 2500) (16 / 25) (47 / 50) 31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) huz hu hz hphi hg
  simpa [k3C1, k3C2] using h
lemma k3_F_conc0 (x w : Vec 2) (hx : distSq x (0 : Vec 2) ≤ (1 / 25 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
      -(9 / 100 : ℝ) * distSq w (0 : Vec 2) := by
  have hxsq : (x 0) ^ 2 + (x 1) ^ 2 ≤ (1 / 25) ^ 2 := by
    have h := k3_distSq_zero x; rw [h] at hx; exact hx
  have h0 := k3_o0_term k3n0 k3t0 x w hxsq (k3_dot_sq_n0 x) (k3_dot_sq_t0 x)
  have h1 := k3_o0_term k3n1 k3t1 x w hxsq (k3_dot_sq_n1 x) (k3_dot_sq_t1 x)
  have h2 := k3_o0_term k3n2 k3t2 x w hxsq (k3_dot_sq_n2 x) (k3_dot_sq_t2 x)
  rw [k3_F_line_deriv2, k3_T_line_deriv2, k3_T_line_deriv2, k3_T_line_deriv2]
  have hta := k3_tight_a w; have htb := k3_tight_b w
  have hrew : k3C1 * ((k3dot k3n0 w) ^ 2 + (k3dot k3n1 w) ^ 2 + (k3dot k3n2 w) ^ 2)
      + k3C2 * ((k3dot k3t0 w) ^ 2 + (k3dot k3t1 w) ^ 2 + (k3dot k3t2 w) ^ 2)
      = ((3 / 2 : ℝ) * k3C1 + (3 / 2 : ℝ) * k3C2) * ((w 0) ^ 2 + (w 1) ^ 2) := by
    rw [hta, htb]; ring
  have hD := k3_distSq_zero w
  have hC : (3 / 2 : ℝ) * k3C1 + (3 / 2 : ℝ) * k3C2 ≤ -(9 / 100 : ℝ) := by
    dsimp [k3C1, k3C2]; norm_num
  have hstep : ((3 / 2 : ℝ) * k3C1 + (3 / 2 : ℝ) * k3C2) * ((w 0) ^ 2 + (w 1) ^ 2) ≤
      -(9 / 100 : ℝ) * distSq w (0 : Vec 2) := by
    rw [hD]; exact mul_le_mul_of_nonneg_right hC (by positivity)
  linarith [h0, h1, h2, hrew, hstep]

noncomputable def k3Av : Vec 2 := fun i => if i = (0 : Fin 2) then 0 else 39 / 25
lemma k3_distSq_av (x : Vec 2) : distSq x k3Av = (x 0) ^ 2 + (x 1 - 39 / 25) ^ 2 := by
  unfold distSq k3Av; rw [Fin.sum_univ_two]; simp
lemma k3_o1_negdata (u : ℝ) (hu : |u| ≤ 1 / 5) (hle : u ≤ 0) :
    |u| ≤ 1 / 5 ∧ u ^ 2 - 1 ≤ -(24 / 25) ∧ (49 / 50 : ℝ) ≤ k3g u ∧ u ≤ 0 := by
  have hu_sq : u ^ 2 ≤ (1 / 5) ^ 2 := k3_sq_le_abs u (1 / 5) hu
  have hphi : u ^ 2 - 1 ≤ -(24 / 25) := by nlinarith [hu_sq]
  have hg : (49 / 50 : ℝ) ≤ k3g u := by
    have harg : -(1 / 50 : ℝ) ≤ -(1 / 2 : ℝ) * u ^ 2 := by nlinarith [hu_sq]
    have hE : Real.exp (-(1 / 50 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := Real.exp_le_exp.mpr harg
    exact le_trans k3_exp_ge_098 (by simpa [k3g] using hE)
  exact ⟨hu, hphi, hg, hle⟩
lemma k3_o1_posdata (u : ℝ) (hlo : u ≤ -(241 / 100)) (hhi : -(251 / 100) ≤ u) :
    |u| ≤ 251 / 100 ∧ u ^ 2 - 1 ≤ 531 / 100 ∧ (241 / 100) ^ 2 ≤ u ^ 2 ∧
    k3g u ≤ 3 / 50 ∧ u ≤ 0 := by
  have hu_abs : |u| ≤ 251 / 100 := by rw [abs_le]; constructor <;> linarith
  have hu_sq_le : u ^ 2 ≤ (251 / 100) ^ 2 := k3_sq_le_abs u (251 / 100) hu_abs
  have hu_sq_ge : (241 / 100) ^ 2 ≤ u ^ 2 := by nlinarith [hlo]
  have hphi : u ^ 2 - 1 ≤ 531 / 100 := by nlinarith [hu_sq_le]
  have hg : k3g u ≤ 3 / 50 := by
    have harg : -(1 / 2 : ℝ) * u ^ 2 ≤ -(290405 / 100000 : ℝ) := by nlinarith [hu_sq_ge]
    have hE : Real.exp (-(1 / 2 : ℝ) * u ^ 2) ≤ Real.exp (-(290405 / 100000 : ℝ)) :=
      Real.exp_le_exp.mpr harg
    exact le_trans (by simpa [k3g] using hE) k3_exp_le_006
  exact ⟨hu_abs, hphi, hu_sq_ge, hg, by linarith⟩
lemma k3_o1_zdata (x t : Vec 2) (hxnorm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 4)
    (ht : (k3dot t x) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2) :
    |k3dot t x - 30| ≤ 32 ∧ k3dot t x - 30 ≤ 0 := by
  have hdsq : (k3dot t x) ^ 2 ≤ 4 := le_trans ht hxnorm
  have hdabs : |k3dot t x| ≤ 2 := by
    apply k3_abs_le_sq _ 2 (by norm_num)
    norm_num; linarith [hdsq]
  have hd1 := abs_le.mp hdabs
  constructor
  · rw [abs_le]; constructor <;> linarith [hd1.1, hd1.2]
  · linarith [hd1.2]
noncomputable def k3O1C1 : ℝ :=
  -(24 / 25) * (49 / 50) + (24 / 25) * (49 / 50) * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * 32 ^ 2)
    + (1 / 100000000 : ℝ) * (1 / 5) * 32
noncomputable def k3O1C2 : ℝ :=
  (1 / 100000000 : ℝ) * (1 / 5) * 32 + (1 / 100000000 : ℝ) ^ 2 * 32 ^ 2
noncomputable def k3O1C3 : ℝ :=
  (531 / 100) * (3 / 50) + (1 / 100000000 : ℝ) * (251 / 100) * 32
noncomputable def k3O1C4 : ℝ :=
  (1 / 100000000 : ℝ) * (251 / 100) * 32 + (1 / 100000000 : ℝ) ^ 2 * 32 ^ 2

lemma k3_o1_term_neg (n t : Vec 2) (x w : Vec 2)
    (hu_abs : |k3dot n x - 9 / 10| ≤ 1 / 5) (hu_le : k3dot n x - 9 / 10 ≤ 0)
    (hz_abs : |k3dot t x - 30| ≤ 32) (hz_le : k3dot t x - 30 ≤ 0) :
    k3g (k3dot n x - 9 / 10) * k3h (k3dot t x - 30) *
      (((k3dot n x - 9 / 10) ^ 2 - 1) * (k3dot n w) ^ 2
        + 2 * (k3dot n x - 9 / 10) * (1 / 100000000 : ℝ) * (k3dot t x - 30) * (k3dot n w) * (k3dot t w)
        + ((1 / 100000000 : ℝ) ^ 2 * (k3dot t x - 30) ^ 2 - (1 / 100000000 : ℝ)) * (k3dot t w) ^ 2)
    ≤ k3O1C1 * (k3dot n w) ^ 2 + k3O1C2 * (k3dot t w) ^ 2 := by
  obtain ⟨hu, hphi, hg, _⟩ := k3_o1_negdata _ hu_abs hu_le
  have huz : 0 ≤ (k3dot n x - 9 / 10) * (k3dot t x - 30) := by
    have h1 : 0 ≤ -(k3dot n x - 9 / 10) := by linarith
    have h2 : 0 ≤ -(k3dot t x - 30) := by linarith
    have := mul_nonneg h1 h2; nlinarith [this]
  have h := k3_term_bound_neg (k3dot n x - 9 / 10) (k3dot t x - 30)
    (k3dot n w) (k3dot t w) (24 / 25) (49 / 50) (1 / 5) 32
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) huz hu hz_abs hphi hg
  simpa [k3O1C1, k3O1C2] using h
lemma k3_o1_term_pos (x w : Vec 2)
    (hlo : k3dot k3n2 x - 9 / 10 ≤ -(241 / 100)) (hhi : -(251 / 100) ≤ k3dot k3n2 x - 9 / 10)
    (hz_abs : |k3dot k3t2 x - 30| ≤ 32) (hz_le : k3dot k3t2 x - 30 ≤ 0) :
    k3g (k3dot k3n2 x - 9 / 10) * k3h (k3dot k3t2 x - 30) *
      (((k3dot k3n2 x - 9 / 10) ^ 2 - 1) * (k3dot k3n2 w) ^ 2
        + 2 * (k3dot k3n2 x - 9 / 10) * (1 / 100000000 : ℝ) * (k3dot k3t2 x - 30) * (k3dot k3n2 w) * (k3dot k3t2 w)
        + ((1 / 100000000 : ℝ) ^ 2 * (k3dot k3t2 x - 30) ^ 2 - (1 / 100000000 : ℝ)) * (k3dot k3t2 w) ^ 2)
    ≤ k3O1C3 * (k3dot k3n2 w) ^ 2 + k3O1C4 * (k3dot k3t2 w) ^ 2 := by
  obtain ⟨hu, hphi, hsq, hg, hle⟩ := k3_o1_posdata _ hlo hhi
  have huz : 0 ≤ (k3dot k3n2 x - 9 / 10) * (k3dot k3t2 x - 30) := by
    have h1 : 0 ≤ -(k3dot k3n2 x - 9 / 10) := by linarith
    have h2 : 0 ≤ -(k3dot k3t2 x - 30) := by linarith
    have := mul_nonneg h1 h2; nlinarith [this]
  have h := k3_term_bound_pos (k3dot k3n2 x - 9 / 10) (k3dot k3t2 x - 30)
    (k3dot k3n2 w) (k3dot k3t2 w) (531 / 100) (3 / 50) (251 / 100) 32 
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) huz hu hz_abs hphi hg
  simpa [k3O1C3, k3O1C4] using h

lemma k3_F_conc1 (x w : Vec 2)
    (hx : distSq x k3Av ≤ (1 / 20 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
      -(1 / 8 : ℝ) * distSq w (0 : Vec 2) := by
  have hball : (x 0) ^ 2 + (x 1 - 39 / 25) ^ 2 ≤ (1 / 20) ^ 2 := by
    have h := k3_distSq_av x; rw [h] at hx; exact hx
  have hx0sq : (x 0) ^ 2 ≤ (1 / 20) ^ 2 := by nlinarith [sq_nonneg (x 1 - 39 / 25)]
  have hx0abs : |x 0| ≤ 1 / 20 := k3_abs_le_sq _ _ (by norm_num) hx0sq
  have hx1dsq : (x 1 - 39 / 25) ^ 2 ≤ (1 / 20) ^ 2 := by nlinarith [sq_nonneg (x 0)]
  have hx1dabs : |x 1 - 39 / 25| ≤ 1 / 20 := k3_abs_le_sq _ _ (by norm_num) hx1dsq
  have hx1b := abs_le.mp hx1dabs
  have hx1_lo : 151 / 100 ≤ x 1 := by linarith [hx1b.1]
  have hx1_hi : x 1 ≤ 161 / 100 := by linarith [hx1b.2]
  have hx1pos : (0 : ℝ) ≤ x 1 := by linarith
  have hx1_abs : |x 1| ≤ 161 / 100 := by rw [abs_of_nonneg hx1pos]; exact hx1_hi
  have hx1_sq_le : (x 1) ^ 2 ≤ (161 / 100) ^ 2 := k3_sq_le_abs (x 1) (161 / 100) hx1_abs
  have hxnorm : (x 0) ^ 2 + (x 1) ^ 2 ≤ 4 := by nlinarith [hx0sq, hx1_sq_le]
  have hk0 : k3dot k3n0 x - 9 / 10 = (k3s3 / 2) * x 0 + (1 / 2) * x 1 - 9 / 10 := by
    unfold k3dot k3n0; simp
  have hk1 : k3dot k3n1 x - 9 / 10 = (-(k3s3 / 2)) * x 0 + (1 / 2) * x 1 - 9 / 10 := by
    unfold k3dot k3n1; simp
  have hk2 : k3dot k3n2 x - 9 / 10 = -(x 1) - 9 / 10 := by unfold k3dot k3n2; simp
  have hs3half_abs : |k3s3 / 2| ≤ 9 / 10 := by
    have hpos : 0 ≤ k3s3 / 2 := by linarith [k3s3_pos]
    rw [abs_of_nonneg hpos]; linarith [k3s3_ub]
  have hprod0 : |(k3s3 / 2) * x 0| ≤ (9 / 10) * (1 / 20) := by
    rw [abs_mul]; exact mul_le_mul hs3half_abs hx0abs (abs_nonneg _) (by norm_num)
  have hprod1 : |(-(k3s3 / 2)) * x 0| ≤ (9 / 10) * (1 / 20) := by
    rw [show (-(k3s3 / 2)) * x 0 = -((k3s3 / 2) * x 0) by ring, abs_neg]; exact hprod0
  have hpr0 := abs_le.mp hprod0
  have hpr1 := abs_le.mp hprod1
  have hu0_b : |k3dot k3n0 x - 9 / 10| ≤ 1 / 5 ∧ k3dot k3n0 x - 9 / 10 ≤ 0 := by
    constructor
    · rw [hk0, abs_le]; constructor <;> linarith [hpr0.1, hpr0.2, hx1_lo, hx1_hi]
    · rw [hk0]; linarith [hpr0.2, hx1_hi]
  have hu1_b : |k3dot k3n1 x - 9 / 10| ≤ 1 / 5 ∧ k3dot k3n1 x - 9 / 10 ≤ 0 := by
    constructor
    · rw [hk1, abs_le]; constructor <;> linarith [hpr1.1, hpr1.2, hx1_lo, hx1_hi]
    · rw [hk1]; linarith [hpr1.2, hx1_hi]
  have hu2_lo : k3dot k3n2 x - 9 / 10 ≤ -(241 / 100) := by rw [hk2]; linarith [hx1_lo]
  have hu2_hi : -(251 / 100) ≤ k3dot k3n2 x - 9 / 10 := by rw [hk2]; linarith [hx1_hi]
  obtain ⟨hz0, hlez0⟩ := k3_o1_zdata x k3t0 hxnorm (k3_dot_sq_t0 x)
  obtain ⟨hz1, hlez1⟩ := k3_o1_zdata x k3t1 hxnorm (k3_dot_sq_t1 x)
  obtain ⟨hz2, hlez2⟩ := k3_o1_zdata x k3t2 hxnorm (k3_dot_sq_t2 x)
  have ht0 := k3_o1_term_neg k3n0 k3t0 x w hu0_b.1 hu0_b.2 hz0 hlez0
  have ht1 := k3_o1_term_neg k3n1 k3t1 x w hu1_b.1 hu1_b.2 hz1 hlez1
  have ht2 := k3_o1_term_pos x w hu2_lo hu2_hi hz2 hlez2
  rw [k3_F_line_deriv2, k3_T_line_deriv2, k3_T_line_deriv2, k3_T_line_deriv2]
  have hta := k3_tight_a w; have htb := k3_tight_b w
  set D : ℝ := (w 0) ^ 2 + (w 1) ^ 2 with hDdef
  have hD : distSq w (0 : Vec 2) = D := by rw [k3_distSq_zero]
  have htaD : (k3dot k3n0 w) ^ 2 + (k3dot k3n1 w) ^ 2 = (3 / 2 : ℝ) * D - (k3dot k3n2 w) ^ 2 := by
    rw [hDdef]; linarith [hta]
  have htbD : (k3dot k3t0 w) ^ 2 + (k3dot k3t1 w) ^ 2 = (3 / 2 : ℝ) * D - (k3dot k3t2 w) ^ 2 := by
    rw [hDdef]; linarith [htb]
  have hquad : k3O1C1 * (k3dot k3n0 w) ^ 2 + k3O1C1 * (k3dot k3n1 w) ^ 2
      + k3O1C2 * (k3dot k3t0 w) ^ 2 + k3O1C2 * (k3dot k3t1 w) ^ 2
      + k3O1C3 * (k3dot k3n2 w) ^ 2 + k3O1C4 * (k3dot k3t2 w) ^ 2
      = ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2) * D
        + (k3O1C3 - k3O1C1) * (k3dot k3n2 w) ^ 2 + (k3O1C4 - k3O1C2) * (k3dot k3t2 w) ^ 2 := by
    calc
      k3O1C1 * (k3dot k3n0 w) ^ 2 + k3O1C1 * (k3dot k3n1 w) ^ 2
          + k3O1C2 * (k3dot k3t0 w) ^ 2 + k3O1C2 * (k3dot k3t1 w) ^ 2
          + k3O1C3 * (k3dot k3n2 w) ^ 2 + k3O1C4 * (k3dot k3t2 w) ^ 2
          = k3O1C1 * ((k3dot k3n0 w) ^ 2 + (k3dot k3n1 w) ^ 2)
            + k3O1C2 * ((k3dot k3t0 w) ^ 2 + (k3dot k3t1 w) ^ 2)
            + k3O1C3 * (k3dot k3n2 w) ^ 2 + k3O1C4 * (k3dot k3t2 w) ^ 2 := by ring
      _ = ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2) * D
        + (k3O1C3 - k3O1C1) * (k3dot k3n2 w) ^ 2 + (k3O1C4 - k3O1C2) * (k3dot k3t2 w) ^ 2 := by
        rw [htaD, htbD]; ring
  have ha2D : (k3dot k3n2 w) ^ 2 ≤ D := by rw [k3_a2_sq]; dsimp [D]; nlinarith [sq_nonneg (w 0)]
  have hb2D : (k3dot k3t2 w) ^ 2 ≤ D := by rw [k3_b2_sq]; dsimp [D]; nlinarith [sq_nonneg (w 1)]
  have hc31 : 0 ≤ k3O1C3 - k3O1C1 := by dsimp [k3O1C3, k3O1C1]; norm_num
  have hc42 : 0 ≤ k3O1C4 - k3O1C2 := by dsimp [k3O1C4, k3O1C2]; norm_num
  have hq1 : (k3O1C3 - k3O1C1) * (k3dot k3n2 w) ^ 2 ≤ (k3O1C3 - k3O1C1) * D :=
    mul_le_mul_of_nonneg_left ha2D hc31
  have hq2 : (k3O1C4 - k3O1C2) * (k3dot k3t2 w) ^ 2 ≤ (k3O1C4 - k3O1C2) * D :=
    mul_le_mul_of_nonneg_left hb2D hc42
  have hcomb : ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2) * D
      + (k3O1C3 - k3O1C1) * (k3dot k3n2 w) ^ 2 + (k3O1C4 - k3O1C2) * (k3dot k3t2 w) ^ 2
      ≤ ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2 + (k3O1C3 - k3O1C1) + (k3O1C4 - k3O1C2)) * D := by
    calc
      ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2) * D
          + (k3O1C3 - k3O1C1) * (k3dot k3n2 w) ^ 2 + (k3O1C4 - k3O1C2) * (k3dot k3t2 w) ^ 2
          ≤ ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2) * D
            + (k3O1C3 - k3O1C1) * D + (k3O1C4 - k3O1C2) * D := by linarith [hq1, hq2]
      _ = ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2 + (k3O1C3 - k3O1C1) + (k3O1C4 - k3O1C2)) * D := by ring
  have hcoef : (3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2 + (k3O1C3 - k3O1C1) + (k3O1C4 - k3O1C2) ≤ -(1 / 8 : ℝ) := by
    dsimp [k3O1C1, k3O1C2, k3O1C3, k3O1C4]; norm_num
  have hDnn : 0 ≤ D := by dsimp [D]; positivity
  have hstep : ((3 / 2 : ℝ) * k3O1C1 + (3 / 2 : ℝ) * k3O1C2 + (k3O1C3 - k3O1C1) + (k3O1C4 - k3O1C2)) * D
      ≤ -(1 / 8 : ℝ) * distSq w (0 : Vec 2) := by
    rw [hD]; exact mul_le_mul_of_nonneg_right hcoef hDnn
  linarith [ht0, ht1, ht2, hquad, hcomb, hstep]

end GmmDirectSum
