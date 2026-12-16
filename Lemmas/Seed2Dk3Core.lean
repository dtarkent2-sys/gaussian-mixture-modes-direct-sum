module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.Seed2Dk3
public import Lemmas.ExpTaylor
public import Lemmas.Seed2Dk3Far

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace GmmDirectSum

noncomputable def k3c_rot3 (x : Vec 2) : Vec 2 :=
  fun i => if i = (0 : Fin 2) then -(1 / 2 : ℝ) * x 0 - (k3s3 / 2) * x 1
           else (k3s3 / 2) * x 0 - (1 / 2 : ℝ) * x 1

lemma k3c_abs_add (u v : ℝ) : |u + v| ≤ |u| + |v| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self u, neg_abs_le u, le_abs_self v, neg_abs_le v]

lemma k3c_abs_triangle (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by
  have h := k3c_abs_add (x - y) (y - z)
  have he : x - z = (x - y) + (y - z) := by ring
  rw [he]
  exact h

lemma k3c_s3_lo : (1732 / 1000 : ℝ) ≤ k3s3 := by
  unfold k3s3
  rw [show (1732 / 1000 : ℝ) = Real.sqrt ((1732 / 1000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma k3c_s3_hi : k3s3 ≤ (1733 / 1000 : ℝ) := by
  unfold k3s3
  rw [show (1733 / 1000 : ℝ) = Real.sqrt ((1733 / 1000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma k3c_s3_half_abs : |k3s3 / 2| ≤ 9 / 10 := by
  rw [abs_of_nonneg (by linarith [k3s3_pos])]
  linarith [k3s3_ub]

lemma k3c_rot3_isometry (x y : Vec 2) : distSq (k3c_rot3 x) (k3c_rot3 y) = distSq x y := by
  unfold distSq
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp [k3c_rot3]
  ring_nf
  rw [k3s3_sq]
  ring

lemma k3c_rot3_id3 (x : Vec 2) : k3c_rot3 (k3c_rot3 (k3c_rot3 x)) = x := by
  funext i
  fin_cases i <;> simp [k3c_rot3] <;> ring_nf <;>
    rw [show k3s3 ^ 3 = k3s3 * k3s3 ^ 2 by ring, k3s3_sq] <;> ring

lemma k3c_dot_n0 (x : Vec 2) : k3dot k3n0 (k3c_rot3 x) = k3dot k3n2 x := by
  unfold k3dot k3n0 k3n2 k3c_rot3
  simp
  ring_nf
  rw [k3s3_sq]
  ring

lemma k3c_dot_n1 (x : Vec 2) : k3dot k3n1 (k3c_rot3 x) = k3dot k3n0 x := by
  unfold k3dot k3n0 k3n1 k3c_rot3
  simp
  ring_nf
  rw [k3s3_sq]
  ring

lemma k3c_dot_n2 (x : Vec 2) : k3dot k3n2 (k3c_rot3 x) = k3dot k3n1 x := by
  unfold k3dot k3n1 k3n2 k3c_rot3
  simp
  ring_nf

lemma k3c_dot_t0 (x : Vec 2) : k3dot k3t0 (k3c_rot3 x) = k3dot k3t2 x := by
  unfold k3dot k3t0 k3t2 k3c_rot3
  simp
  ring_nf
  rw [k3s3_sq]
  ring

lemma k3c_dot_t1 (x : Vec 2) : k3dot k3t1 (k3c_rot3 x) = k3dot k3t0 x := by
  unfold k3dot k3t0 k3t1 k3c_rot3
  simp
  ring_nf
  rw [k3s3_sq]
  ring

lemma k3c_dot_t2 (x : Vec 2) : k3dot k3t2 (k3c_rot3 x) = k3dot k3t1 x := by
  unfold k3dot k3t1 k3t2 k3c_rot3
  simp
  ring_nf

lemma k3c_rot3_F (x : Vec 2) : k3F (k3c_rot3 x) = k3F x := by
  unfold k3F k3T
  rw [k3c_dot_n0, k3c_dot_t0, k3c_dot_n1, k3c_dot_t1, k3c_dot_n2, k3c_dot_t2]
  ring

lemma k3c_rot3_linear (x y : Vec 2) (t : ℝ) :
    k3c_rot3 (fun i => (1 - t) * x i + t * y i) =
      fun i => (1 - t) * k3c_rot3 x i + t * k3c_rot3 y i := by
  funext i
  fin_cases i <;> simp [k3c_rot3] <;> ring

lemma k3c_rot3_zero : k3c_rot3 (0 : Vec 2) = 0 := by
  funext i
  fin_cases i <;> simp [k3c_rot3]

lemma k3c_distSq_comm {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

lemma k3c_sq_coord_le_distSq {d : ℕ} (x y : Vec d) (i : Fin d) :
    (x i - y i) ^ 2 ≤ distSq x y := by
  unfold distSq
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)

lemma k3c_abs_lt_of_distSq_lt {d : ℕ} (x y : Vec d) (i : Fin d) {ρ : ℝ}
    (hρ : 0 < ρ) (h : distSq x y < ρ ^ 2) : |x i - y i| < ρ := by
  have h1 : (x i - y i) ^ 2 ≤ distSq x y := k3c_sq_coord_le_distSq x y i
  have h2 : (x i - y i) ^ 2 < ρ ^ 2 := lt_of_le_of_lt h1 h
  have h3 : Real.sqrt ((x i - y i) ^ 2) < ρ := by
    rw [Real.sqrt_lt (sq_nonneg _) (le_of_lt hρ)]
    exact h2
  rwa [Real.sqrt_sq_eq_abs] at h3

lemma k3c_scale {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c C : ℝ) (hC : 0 < C)
    (h : IsStronglyConcaveOnBall f x₀ r c) :
    IsStronglyConcaveOnBall (fun z => C * f z) x₀ r (C * c) := by
  obtain ⟨hcpos, hconc⟩ := h
  refine ⟨mul_pos hC hcpos, ?_⟩
  intro x y hx hy t ht0 ht1
  have hm := mul_le_mul_of_nonneg_left (hconc x y hx hy t ht0 ht1) (le_of_lt hC)
  calc
    (1 - t) * (C * f x) + t * (C * f y) + ((C * c) / 2) * t * (1 - t) * distSq x y
        = C * ((1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y) := by ring
    _ ≤ C * f (fun i => (1 - t) * x i + t * y i) := hm

lemma k3c_sc_rot (p : Vec 2) (r c : ℝ) (h : IsStronglyConcaveOnBall k3F p r c) :
    IsStronglyConcaveOnBall k3F (k3c_rot3 p) r c := by
  obtain ⟨hc, hconc⟩ := h
  refine ⟨hc, ?_⟩
  intro x y hx hy t ht0 ht1
  set x' : Vec 2 := k3c_rot3 (k3c_rot3 x)
  set y' : Vec 2 := k3c_rot3 (k3c_rot3 y)
  have hx' : distSq x' p ≤ r ^ 2 := by
    have h1 : distSq x' p = distSq x (k3c_rot3 p) := by
      have hstep : distSq x' p = distSq (k3c_rot3 (k3c_rot3 x)) (k3c_rot3 (k3c_rot3 (k3c_rot3 p))) := by
        rw [k3c_rot3_id3 p]
      rw [hstep, k3c_rot3_isometry (k3c_rot3 x) (k3c_rot3 (k3c_rot3 p)),
        k3c_rot3_isometry x (k3c_rot3 p)]
    rw [h1]
    exact hx
  have hy' : distSq y' p ≤ r ^ 2 := by
    have h1 : distSq y' p = distSq y (k3c_rot3 p) := by
      have hstep : distSq y' p = distSq (k3c_rot3 (k3c_rot3 y)) (k3c_rot3 (k3c_rot3 (k3c_rot3 p))) := by
        rw [k3c_rot3_id3 p]
      rw [hstep, k3c_rot3_isometry (k3c_rot3 y) (k3c_rot3 (k3c_rot3 p)),
        k3c_rot3_isometry y (k3c_rot3 p)]
    rw [h1]
    exact hy
  have hmain := hconc x' y' hx' hy' t ht0 ht1
  have hx'' : k3F x' = k3F x := by rw [k3c_rot3_F, k3c_rot3_F]
  have hy'' : k3F y' = k3F y := by rw [k3c_rot3_F, k3c_rot3_F]
  have hdist : distSq x' y' = distSq x y := by
    rw [k3c_rot3_isometry (k3c_rot3 x) (k3c_rot3 y), k3c_rot3_isometry x y]
  have hlin : (fun i => (1 - t) * x' i + t * y' i) =
      k3c_rot3 (k3c_rot3 (fun i => (1 - t) * x i + t * y i)) := by
    rw [k3c_rot3_linear x y t, k3c_rot3_linear (k3c_rot3 x) (k3c_rot3 y) t]
  have hFrhs : k3F (fun i => (1 - t) * x' i + t * y' i) =
      k3F (fun i => (1 - t) * x i + t * y i) := by
    rw [hlin, k3c_rot3_F, k3c_rot3_F]
  rw [hx'', hy'', hdist, hFrhs] at hmain
  exact hmain

lemma k3c_max_rot (p : Vec 2) (r : ℝ)
    (h : ∀ y : Vec 2, y ≠ p → distSq y p ≤ r ^ 2 → k3F y < k3F p) :
    ∀ y : Vec 2, y ≠ k3c_rot3 p → distSq y (k3c_rot3 p) ≤ r ^ 2 → k3F y < k3F (k3c_rot3 p) := by
  intro y hy hd
  set z : Vec 2 := k3c_rot3 (k3c_rot3 y)
  have hyz : y = k3c_rot3 z := by
    have h := k3c_rot3_id3 y
    simpa [z] using h.symm
  have hzne : z ≠ p := by
    intro hzp
    apply hy
    rw [hyz, hzp]
  have hzd : distSq z p ≤ r ^ 2 := by
    have h1 : distSq (k3c_rot3 z) (k3c_rot3 p) = distSq z p := k3c_rot3_isometry z p
    rw [← h1, ← hyz]
    exact hd
  have hlt := h z hzne hzd
  have hyF : k3F y = k3F z := by rw [hyz, k3c_rot3_F]
  have hpF : k3F (k3c_rot3 p) = k3F p := k3c_rot3_F p
  rw [hyF, hpF]
  exact hlt

lemma k3c_rot3_box0 (x : Vec 2) (a b A e f E : ℝ)
    (hx0 : |x 0 - a| ≤ e) (hx1 : |x 1 - b| ≤ f)
    (hc : |-(1 / 2) * a - (k3s3 / 2) * b - A| ≤ E) :
    |(k3c_rot3 x) 0 - A| ≤ E + (1 / 2) * e + (9 / 10) * f := by
  have hrot : (k3c_rot3 x) 0 = -(1 / 2) * x 0 - (k3s3 / 2) * x 1 := by simp [k3c_rot3]
  have hsplit : (k3c_rot3 x) 0 - A =
      (-(1 / 2) * (x 0 - a) - (k3s3 / 2) * (x 1 - b))
        + (-(1 / 2) * a - (k3s3 / 2) * b - A) := by
    rw [hrot]; ring
  have h1 := abs_le.mp hx0
  have h2 := abs_le.mp hx1
  have h3 := abs_le.mp hc
  have h4 := abs_le.mp k3c_s3_half_abs
  have h5 : 0 ≤ f := le_trans (abs_nonneg _) hx1
  have h6 : 0 ≤ e := le_trans (abs_nonneg _) hx0
  rw [hsplit, abs_le]
  constructor <;> nlinarith [h1, h2, h3, h4, h5, h6]

lemma k3c_rot3_box1 (x : Vec 2) (a b A e f E : ℝ)
    (hx0 : |x 0 - a| ≤ e) (hx1 : |x 1 - b| ≤ f)
    (hc : |(k3s3 / 2) * a - (1 / 2) * b - A| ≤ E) :
    |(k3c_rot3 x) 1 - A| ≤ E + (9 / 10) * e + (1 / 2) * f := by
  have hrot : (k3c_rot3 x) 1 = (k3s3 / 2) * x 0 - (1 / 2) * x 1 := by simp [k3c_rot3]
  have hsplit : (k3c_rot3 x) 1 - A =
      ((k3s3 / 2) * (x 0 - a) - (1 / 2) * (x 1 - b))
        + ((k3s3 / 2) * a - (1 / 2) * b - A) := by
    rw [hrot]; ring
  have h1 := abs_le.mp hx0
  have h2 := abs_le.mp hx1
  have h3 := abs_le.mp hc
  have h4 := abs_le.mp k3c_s3_half_abs
  have h5 : 0 ≤ f := le_trans (abs_nonneg _) hx1
  have h6 : 0 ≤ e := le_trans (abs_nonneg _) hx0
  rw [hsplit, abs_le]
  constructor <;> nlinarith [h1, h2, h3, h4, h5, h6]

lemma k3c_gap0 (u v : Vec 2) (a b e f T : ℝ)
    (hu : |u 0 - a| ≤ e) (hv : |v 0 - b| ≤ f)
    (hg : 0 ≤ b - a - e - f)
    (hT : T < (b - a - e - f) ^ 2) :
    T < distSq u v := by
  have hc := k3c_sq_coord_le_distSq u v (0 : Fin 2)
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp hv
  have hd : b - a - e - f ≤ v 0 - u 0 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : (b - a - e - f) ^ 2 ≤ (v 0 - u 0) ^ 2 := pow_le_pow_left₀ hg hd 2
  have heq : (u 0 - v 0) ^ 2 = (v 0 - u 0) ^ 2 := by ring
  linarith

lemma k3c_gap1 (u v : Vec 2) (a b e f T : ℝ)
    (hu : |u 1 - a| ≤ e) (hv : |v 1 - b| ≤ f)
    (hg : 0 ≤ b - a - e - f)
    (hT : T < (b - a - e - f) ^ 2) :
    T < distSq u v := by
  have hc := k3c_sq_coord_le_distSq u v (1 : Fin 2)
  have h1 := abs_le.mp hu
  have h2 := abs_le.mp hv
  have hd : b - a - e - f ≤ v 1 - u 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : (b - a - e - f) ^ 2 ≤ (v 1 - u 1) ^ 2 := pow_le_pow_left₀ hg hd 2
  have heq : (u 1 - v 1) ^ 2 = (v 1 - u 1) ^ 2 := by ring
  linarith

lemma k3c_grad0_lt :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      (0 : Vec 2) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (9 / 100 : ℝ) * (1 / 25) / 6 := by
  have hd0 : deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      (0 : Vec 2) j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = 0 := by
    rw [k3_F_line_deriv1,
      k3_T_line_deriv1 k3n0 k3t0 (0 : Vec 2) ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2)),
      k3_T_line_deriv1 k3n1 k3t1 (0 : Vec 2) ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2)),
      k3_T_line_deriv1 k3n2 k3t2 (0 : Vec 2) ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2))]
    simp [k3dot, k3n0, k3n1, k3n2, k3t0, k3t1, k3t2]
    ring
  have hd1 : deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      (0 : Vec 2) j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = 0 := by
    rw [k3_F_line_deriv1,
      k3_T_line_deriv1 k3n0 k3t0 (0 : Vec 2) ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2)),
      k3_T_line_deriv1 k3n1 k3t1 (0 : Vec 2) ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2)),
      k3_T_line_deriv1 k3n2 k3t2 (0 : Vec 2) ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2))]
    simp [k3dot, k3n0, k3n1, k3n2, k3t0, k3t1, k3t2]
    ring
  have e0 : deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = 0 := by simpa using hd0
  have e1 : deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 = 0 := by simpa using hd1
  have hsum : (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      (0 : Vec 2) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) = 0 := by
    rw [Fin.sum_univ_two]
    simp [e0, e1]
  rw [hsum, Real.sqrt_zero]
  norm_num

theorem k3c_core_of
    (hconc0 : ∀ x w : Vec 2, distSq x (0 : Vec 2) ≤ (1 / 25 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
        -(9 / 100 : ℝ) * distSq w (0 : Vec 2))
    (hgrad0 : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      (0 : Vec 2) j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (9 / 100 : ℝ) * (1 / 25) / 6)
    (hconc1 : ∀ x w : Vec 2, distSq x k3Av ≤ (1 / 20 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
        -(1 / 8 : ℝ) * distSq w (0 : Vec 2))
    (hgrad1 : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (1 / 8 : ℝ) * (1 / 20) / 6)
    (hfarconc : ∀ x w : Vec 2, distSq x k3mu0 ≤ (1 / 2 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
        -(1 / 400000000 : ℝ) * distSq w (0 : Vec 2))
    (hfargrad : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (1 / 400000000 : ℝ) * (1 / 2) / 6) :
    HasCertifiedModes 2 3 7 := by
  classical
  have hCpos : (0 : ℝ) < 1 / (60000 * Real.pi) := by positivity
  have hgd : gmmDensity k3GMM = fun z : Vec 2 => (1 / (60000 * Real.pi)) * k3F z := by
    funext z
    exact k3GMM_density z
  obtain ⟨p0, hp0_dist, hp0_sc, hp0_strict⟩ :=
    certify_mode_ball_2d_closed k3F k3_F_contDiff (0 : Vec 2) (1 / 25) (9 / 100)
      (by norm_num) (by norm_num) hconc0 hgrad0
  obtain ⟨p1, hp1_dist, hp1_sc, hp1_strict⟩ :=
    certify_mode_ball_2d_closed k3F k3_F_contDiff k3Av (1 / 20) (1 / 8)
      (by norm_num) (by norm_num) hconc1 hgrad1
  obtain ⟨p2, hp2_dist, hp2_sc, hp2_strict⟩ :=
    certify_mode_ball_2d_closed k3F k3_F_contDiff k3mu0 (1 / 2) (1 / 400000000)
      (by norm_num) (by norm_num) hfarconc hfargrad
  let q2 : Vec 2 := k3c_rot3 p1
  let q3 : Vec 2 := k3c_rot3 q2
  let q5 : Vec 2 := k3c_rot3 p2
  let q6 : Vec 2 := k3c_rot3 q5
  have hp0_dist' : distSq p0 (0 : Vec 2) < (1 / 75 : ℝ) ^ 2 := by
    have h := hp0_dist
    norm_num at h ⊢
    exact h
  have hp1_dist' : distSq p1 k3Av < (1 / 60 : ℝ) ^ 2 := by
    have h := hp1_dist
    norm_num at h ⊢
    exact h
  have hp2_dist' : distSq p2 k3mu0 < (1 / 6 : ℝ) ^ 2 := by
    have h := hp2_dist
    norm_num at h ⊢
    exact h
  have hp0_0 : |p0 0 - 0| ≤ 1 / 75 := by
    have h := k3c_abs_lt_of_distSq_lt p0 (0 : Vec 2) (0 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 75) hp0_dist'
    simpa using le_of_lt h
  have hp0_1 : |p0 1 - 0| ≤ 1 / 75 := by
    have h := k3c_abs_lt_of_distSq_lt p0 (0 : Vec 2) (1 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 75) hp0_dist'
    simpa using le_of_lt h
  have hp1_0 : |p1 0 - 0| ≤ 1 / 60 := by
    have h := k3c_abs_lt_of_distSq_lt p1 k3Av (0 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 60) hp1_dist'
    simpa [k3Av] using le_of_lt h
  have hp1_1 : |p1 1 - 39 / 25| ≤ 1 / 60 := by
    have h := k3c_abs_lt_of_distSq_lt p1 k3Av (1 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 60) hp1_dist'
    simpa [k3Av] using le_of_lt h
  have hmu0_0 : |k3mu0 0 - (-711 / 50)| ≤ 1 / 500 := by
    have hkk : k3mu0 0 = -15 + 9 * k3s3 / 20 := by unfold k3mu0 k3n0 k3t0; simp; ring
    rw [hkk, abs_le]
    constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
  have hmu0_1 : |k3mu0 1 - 2643 / 100| ≤ 1 / 50 := by
    have hkk : k3mu0 1 = 9 / 20 + 15 * k3s3 := by unfold k3mu0 k3n0 k3t0; simp; ring
    rw [hkk, abs_le]
    constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
  have hp2_0 : |p2 0 - (-711 / 50)| ≤ 253 / 1500 := by
    have h := k3c_abs_lt_of_distSq_lt p2 k3mu0 (0 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 6) hp2_dist'
    have hle : |p2 0 - k3mu0 0| ≤ 1 / 6 := by simpa using le_of_lt h
    have htri := k3c_abs_triangle (p2 0) (k3mu0 0) (-711 / 50)
    linarith
  have hp2_1 : |p2 1 - 2643 / 100| ≤ 14 / 75 := by
    have h := k3c_abs_lt_of_distSq_lt p2 k3mu0 (1 : Fin 2) (by norm_num : (0 : ℝ) < 1 / 6) hp2_dist'
    have hle : |p2 1 - k3mu0 1| ≤ 1 / 6 := by simpa using le_of_lt h
    have htri := k3c_abs_triangle (p2 1) (k3mu0 1) (2643 / 100)
    linarith
  have hq2_0 : |q2 0 - (-27 / 20)| ≤ 1 / 20 := by
    have hc : |-(1 / 2) * (0 : ℝ) - (k3s3 / 2) * (39 / 25) - (-27 / 20)| ≤ 1 / 500 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box0 p1 0 (39 / 25) (-27 / 20) (1 / 60) (1 / 60) (1 / 500) hp1_0 hp1_1 hc
    linarith
  have hq2_1 : |q2 1 - (-39 / 50)| ≤ 1 / 20 := by
    have hc : |(k3s3 / 2) * (0 : ℝ) - (1 / 2) * (39 / 25) - (-39 / 50)| ≤ 0 := by norm_num
    have h := k3c_rot3_box1 p1 0 (39 / 25) (-39 / 50) (1 / 60) (1 / 60) 0 hp1_0 hp1_1 hc
    linarith
  have hq3_0 : |q3 0 - 27 / 20| ≤ 1 / 10 := by
    have hc : |-(1 / 2) * (-27 / 20) - (k3s3 / 2) * (-39 / 50) - 27 / 20| ≤ 1 / 500 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box0 q2 (-27 / 20) (-39 / 50) (27 / 20) (1 / 20) (1 / 20) (1 / 500) hq2_0 hq2_1 hc
    linarith
  have hq3_1 : |q3 1 - (-39 / 50)| ≤ 1 / 10 := by
    have hc : |(k3s3 / 2) * (-27 / 20) - (1 / 2) * (-39 / 50) - (-39 / 50)| ≤ 1 / 500 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box1 q2 (-27 / 20) (-39 / 50) (-39 / 50) (1 / 20) (1 / 20) (1 / 500) hq2_0 hq2_1 hc
    linarith
  have hq5_0 : |q5 0 - (-789 / 50)| ≤ 31 / 100 := by
    have hc : |-(1 / 2) * (-711 / 50) - (k3s3 / 2) * (2643 / 100) - (-789 / 50)| ≤ 1 / 20 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box0 p2 (-711 / 50) (2643 / 100) (-789 / 50) (253 / 1500) (14 / 75) (1 / 20) hp2_0 hp2_1 hc
    linarith
  have hq5_1 : |q5 1 - (-2553 / 100)| ≤ 31 / 100 := by
    have hc : |(k3s3 / 2) * (-711 / 50) - (1 / 2) * (2643 / 100) - (-2553 / 100)| ≤ 1 / 50 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box1 p2 (-711 / 50) (2643 / 100) (-2553 / 100) (253 / 1500) (14 / 75) (1 / 50) hp2_0 hp2_1 hc
    linarith
  have hq6_0 : |q6 0 - 30| ≤ 1 / 2 := by
    have hc : |-(1 / 2) * (-789 / 50) - (k3s3 / 2) * (-2553 / 100) - 30| ≤ 1 / 50 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box0 q5 (-789 / 50) (-2553 / 100) 30 (31 / 100) (31 / 100) (1 / 50) hq5_0 hq5_1 hc
    linarith
  have hq6_1 : |q6 1 - (-9 / 10)| ≤ 1 / 2 := by
    have hc : |(k3s3 / 2) * (-789 / 50) - (1 / 2) * (-2553 / 100) - (-9 / 10)| ≤ 1 / 50 := by
      rw [abs_le]
      constructor <;> linarith [k3c_s3_lo, k3c_s3_hi]
    have h := k3c_rot3_box1 q5 (-789 / 50) (-2553 / 100) (-9 / 10) (31 / 100) (31 / 100) (1 / 50) hq5_0 hq5_1 hc
    linarith
  have h01 : (81 / 40000 : ℝ) < distSq p0 p1 :=
    k3c_gap1 p0 p1 0 (39 / 25) (1 / 75) (1 / 60) (81 / 40000) hp0_1 hp1_1 (by norm_num) (by norm_num)
  have h02 : (81 / 40000 : ℝ) < distSq p0 q2 := by
    rw [k3c_distSq_comm]
    exact k3c_gap0 q2 p0 (-27 / 20) 0 (1 / 20) (1 / 75) (81 / 40000) hq2_0 hp0_0 (by norm_num) (by norm_num)
  have h03 : (81 / 40000 : ℝ) < distSq p0 q3 :=
    k3c_gap0 p0 q3 0 (27 / 20) (1 / 75) (1 / 10) (81 / 40000) hp0_0 hq3_0 (by norm_num) (by norm_num)
  have h04 : (729 / 10000 : ℝ) < distSq p0 p2 :=
    k3c_gap1 p0 p2 0 (2643 / 100) (1 / 75) (14 / 75) (729 / 10000) hp0_1 hp2_1 (by norm_num) (by norm_num)
  have h05 : (729 / 10000 : ℝ) < distSq p0 q5 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q5 p0 (-2553 / 100) 0 (31 / 100) (1 / 75) (729 / 10000) hq5_1 hp0_1 (by norm_num) (by norm_num)
  have h06 : (729 / 10000 : ℝ) < distSq p0 q6 :=
    k3c_gap0 p0 q6 0 30 (1 / 75) (1 / 2) (729 / 10000) hp0_0 hq6_0 (by norm_num) (by norm_num)
  have h12 : (1 / 400 : ℝ) < distSq p1 q2 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q2 p1 (-39 / 50) (39 / 25) (1 / 20) (1 / 60) (1 / 400) hq2_1 hp1_1 (by norm_num) (by norm_num)
  have h13 : (1 / 400 : ℝ) < distSq p1 q3 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q3 p1 (-39 / 50) (39 / 25) (1 / 10) (1 / 60) (1 / 400) hq3_1 hp1_1 (by norm_num) (by norm_num)
  have h14 : (121 / 1600 : ℝ) < distSq p1 p2 :=
    k3c_gap1 p1 p2 (39 / 25) (2643 / 100) (1 / 60) (14 / 75) (121 / 1600) hp1_1 hp2_1 (by norm_num) (by norm_num)
  have h15 : (121 / 1600 : ℝ) < distSq p1 q5 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q5 p1 (-2553 / 100) (39 / 25) (31 / 100) (1 / 60) (121 / 1600) hq5_1 hp1_1 (by norm_num) (by norm_num)
  have h16 : (121 / 1600 : ℝ) < distSq p1 q6 :=
    k3c_gap0 p1 q6 0 30 (1 / 60) (1 / 2) (121 / 1600) hp1_0 hq6_0 (by norm_num) (by norm_num)
  have h23 : (1 / 400 : ℝ) < distSq q2 q3 :=
    k3c_gap0 q2 q3 (-27 / 20) (27 / 20) (1 / 20) (1 / 10) (1 / 400) hq2_0 hq3_0 (by norm_num) (by norm_num)
  have h24 : (121 / 1600 : ℝ) < distSq q2 p2 :=
    k3c_gap1 q2 p2 (-39 / 50) (2643 / 100) (1 / 20) (14 / 75) (121 / 1600) hq2_1 hp2_1 (by norm_num) (by norm_num)
  have h25 : (121 / 1600 : ℝ) < distSq q2 q5 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q5 q2 (-2553 / 100) (-39 / 50) (31 / 100) (1 / 20) (121 / 1600) hq5_1 hq2_1 (by norm_num) (by norm_num)
  have h26 : (121 / 1600 : ℝ) < distSq q2 q6 :=
    k3c_gap0 q2 q6 (-27 / 20) 30 (1 / 20) (1 / 2) (121 / 1600) hq2_0 hq6_0 (by norm_num) (by norm_num)
  have h34 : (121 / 1600 : ℝ) < distSq q3 p2 :=
    k3c_gap1 q3 p2 (-39 / 50) (2643 / 100) (1 / 10) (14 / 75) (121 / 1600) hq3_1 hp2_1 (by norm_num) (by norm_num)
  have h35 : (121 / 1600 : ℝ) < distSq q3 q5 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q5 q3 (-2553 / 100) (-39 / 50) (31 / 100) (1 / 10) (121 / 1600) hq5_1 hq3_1 (by norm_num) (by norm_num)
  have h36 : (121 / 1600 : ℝ) < distSq q3 q6 :=
    k3c_gap0 q3 q6 (27 / 20) 30 (1 / 10) (1 / 2) (121 / 1600) hq3_0 hq6_0 (by norm_num) (by norm_num)
  have h45 : (1 / 4 : ℝ) < distSq p2 q5 := by
    rw [k3c_distSq_comm]
    exact k3c_gap1 q5 p2 (-2553 / 100) (2643 / 100) (31 / 100) (14 / 75) (1 / 4) hq5_1 hp2_1 (by norm_num) (by norm_num)
  have h46 : (1 / 4 : ℝ) < distSq p2 q6 :=
    k3c_gap0 p2 q6 (-711 / 50) 30 (253 / 1500) (1 / 2) (1 / 4) hp2_0 hq6_0 (by norm_num) (by norm_num)
  have h56 : (1 / 4 : ℝ) < distSq q5 q6 :=
    k3c_gap0 q5 q6 (-789 / 50) 30 (31 / 100) (1 / 2) (1 / 4) hq5_0 hq6_0 (by norm_num) (by norm_num)
  have h10 : (81 / 40000 : ℝ) < distSq p1 p0 := by rw [k3c_distSq_comm]; exact h01
  have h20 : (81 / 40000 : ℝ) < distSq q2 p0 := by rw [k3c_distSq_comm]; exact h02
  have h30 : (81 / 40000 : ℝ) < distSq q3 p0 := by rw [k3c_distSq_comm]; exact h03
  have h40 : (729 / 10000 : ℝ) < distSq p2 p0 := by rw [k3c_distSq_comm]; exact h04
  have h50 : (729 / 10000 : ℝ) < distSq q5 p0 := by rw [k3c_distSq_comm]; exact h05
  have h60 : (729 / 10000 : ℝ) < distSq q6 p0 := by rw [k3c_distSq_comm]; exact h06
  have h21 : (1 / 400 : ℝ) < distSq q2 p1 := by rw [k3c_distSq_comm]; exact h12
  have h31 : (1 / 400 : ℝ) < distSq q3 p1 := by rw [k3c_distSq_comm]; exact h13
  have h41 : (121 / 1600 : ℝ) < distSq p2 p1 := by rw [k3c_distSq_comm]; exact h14
  have h51 : (121 / 1600 : ℝ) < distSq q5 p1 := by rw [k3c_distSq_comm]; exact h15
  have h61 : (121 / 1600 : ℝ) < distSq q6 p1 := by rw [k3c_distSq_comm]; exact h16
  have h32 : (1 / 400 : ℝ) < distSq q3 q2 := by rw [k3c_distSq_comm]; exact h23
  have h42 : (121 / 1600 : ℝ) < distSq p2 q2 := by rw [k3c_distSq_comm]; exact h24
  have h52 : (121 / 1600 : ℝ) < distSq q5 q2 := by rw [k3c_distSq_comm]; exact h25
  have h62 : (121 / 1600 : ℝ) < distSq q6 q2 := by rw [k3c_distSq_comm]; exact h26
  have h43 : (121 / 1600 : ℝ) < distSq p2 q3 := by rw [k3c_distSq_comm]; exact h34
  have h53 : (121 / 1600 : ℝ) < distSq q5 q3 := by rw [k3c_distSq_comm]; exact h35
  have h63 : (121 / 1600 : ℝ) < distSq q6 q3 := by rw [k3c_distSq_comm]; exact h36
  have h54 : (1 / 4 : ℝ) < distSq q5 p2 := by rw [k3c_distSq_comm]; exact h45
  have h64 : (1 / 4 : ℝ) < distSq q6 p2 := by rw [k3c_distSq_comm]; exact h46
  have h65 : (1 / 4 : ℝ) < distSq q6 q5 := by rw [k3c_distSq_comm]; exact h56
  have hs0 : IsStronglyConcaveOnBall (gmmDensity k3GMM) p0 ((1 / 25 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (9 / 100)) := by
    rw [hgd]
    exact k3c_scale k3F p0 ((1 / 25 : ℝ) / 2) (9 / 100) (1 / (60000 * Real.pi)) hCpos hp0_sc
  have hs1 : IsStronglyConcaveOnBall (gmmDensity k3GMM) p1 ((1 / 20 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 8)) := by
    rw [hgd]
    exact k3c_scale k3F p1 ((1 / 20 : ℝ) / 2) (1 / 8) (1 / (60000 * Real.pi)) hCpos hp1_sc
  have hs2 : IsStronglyConcaveOnBall (gmmDensity k3GMM) q2 ((1 / 20 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 8)) := by
    rw [hgd]
    exact k3c_scale k3F q2 ((1 / 20 : ℝ) / 2) (1 / 8) (1 / (60000 * Real.pi)) hCpos
      (k3c_sc_rot p1 ((1 / 20 : ℝ) / 2) (1 / 8) hp1_sc)
  have hs3 : IsStronglyConcaveOnBall (gmmDensity k3GMM) q3 ((1 / 20 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 8)) := by
    rw [hgd]
    exact k3c_scale k3F q3 ((1 / 20 : ℝ) / 2) (1 / 8) (1 / (60000 * Real.pi)) hCpos
      (k3c_sc_rot q2 ((1 / 20 : ℝ) / 2) (1 / 8) (k3c_sc_rot p1 ((1 / 20 : ℝ) / 2) (1 / 8) hp1_sc))
  have hs4 : IsStronglyConcaveOnBall (gmmDensity k3GMM) p2 ((1 / 2 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 400000000)) := by
    rw [hgd]
    exact k3c_scale k3F p2 ((1 / 2 : ℝ) / 2) (1 / 400000000) (1 / (60000 * Real.pi)) hCpos hp2_sc
  have hs5 : IsStronglyConcaveOnBall (gmmDensity k3GMM) q5 ((1 / 2 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 400000000)) := by
    rw [hgd]
    exact k3c_scale k3F q5 ((1 / 2 : ℝ) / 2) (1 / 400000000) (1 / (60000 * Real.pi)) hCpos
      (k3c_sc_rot p2 ((1 / 2 : ℝ) / 2) (1 / 400000000) hp2_sc)
  have hs6 : IsStronglyConcaveOnBall (gmmDensity k3GMM) q6 ((1 / 2 : ℝ) / 2)
      ((1 / (60000 * Real.pi)) * (1 / 400000000)) := by
    rw [hgd]
    exact k3c_scale k3F q6 ((1 / 2 : ℝ) / 2) (1 / 400000000) (1 / (60000 * Real.pi)) hCpos
      (k3c_sc_rot q5 ((1 / 2 : ℝ) / 2) (1 / 400000000) (k3c_sc_rot p2 ((1 / 2 : ℝ) / 2) (1 / 400000000) hp2_sc))
  have hm0 : ∀ y : Vec 2, y ≠ p0 → distSq y p0 ≤ ((1 / 25 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM p0 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left (hp0_strict y hy hd) hCpos
  have hm1 : ∀ y : Vec 2, y ≠ p1 → distSq y p1 ≤ ((1 / 20 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM p1 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left (hp1_strict y hy hd) hCpos
  have hm2 : ∀ y : Vec 2, y ≠ q2 → distSq y q2 ≤ ((1 / 20 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM q2 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left (k3c_max_rot p1 ((1 / 20 : ℝ) / 2) hp1_strict y hy hd) hCpos
  have hm3 : ∀ y : Vec 2, y ≠ q3 → distSq y q3 ≤ ((1 / 20 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM q3 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left
      (k3c_max_rot q2 ((1 / 20 : ℝ) / 2) (k3c_max_rot p1 ((1 / 20 : ℝ) / 2) hp1_strict) y hy hd) hCpos
  have hm4 : ∀ y : Vec 2, y ≠ p2 → distSq y p2 ≤ ((1 / 2 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM p2 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left (hp2_strict y hy hd) hCpos
  have hm5 : ∀ y : Vec 2, y ≠ q5 → distSq y q5 ≤ ((1 / 2 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM q5 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left (k3c_max_rot p2 ((1 / 2 : ℝ) / 2) hp2_strict y hy hd) hCpos
  have hm6 : ∀ y : Vec 2, y ≠ q6 → distSq y q6 ≤ ((1 / 2 : ℝ) / 2) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM q6 := by
    rw [hgd]
    intro y hy hd
    exact mul_lt_mul_of_pos_left
      (k3c_max_rot q5 ((1 / 2 : ℝ) / 2) (k3c_max_rot p2 ((1 / 2 : ℝ) / 2) hp2_strict) y hy hd) hCpos
  let P : Fin 7 → Vec 2 := fun j =>
    if j = 0 then p0
    else if j = 1 then p1
    else if j = 2 then q2
    else if j = 3 then q3
    else if j = 4 then p2
    else if j = 5 then q5
    else q6
  let R : Fin 7 → ℝ := fun j =>
    if j = 0 then (1 / 25 : ℝ) / 2
    else if j = 1 then (1 / 20 : ℝ) / 2
    else if j = 2 then (1 / 20 : ℝ) / 2
    else if j = 3 then (1 / 20 : ℝ) / 2
    else if j = 4 then (1 / 2 : ℝ) / 2
    else if j = 5 then (1 / 2 : ℝ) / 2
    else (1 / 2 : ℝ) / 2
  let Cf : Fin 7 → ℝ := fun j =>
    if j = 0 then (1 / (60000 * Real.pi)) * (9 / 100)
    else if j = 1 then (1 / (60000 * Real.pi)) * (1 / 8)
    else if j = 2 then (1 / (60000 * Real.pi)) * (1 / 8)
    else if j = 3 then (1 / (60000 * Real.pi)) * (1 / 8)
    else if j = 4 then (1 / (60000 * Real.pi)) * (1 / 400000000)
    else if j = 5 then (1 / (60000 * Real.pi)) * (1 / 400000000)
    else (1 / (60000 * Real.pi)) * (1 / 400000000)
  have hrpos : ∀ j : Fin 7, 0 < R j := by
    intro j
    fin_cases j <;> simp [R]
  have hdisj : ∀ j1 j2 : Fin 7, j1 ≠ j2 → (R j1 + R j2) ^ 2 < distSq (P j1) (P j2) := by
    intro j1 j2 hne
    fin_cases j1 <;> fin_cases j2 <;> simp [P, R] at hne ⊢ <;> norm_num
    all_goals first
      | exact h01 | exact h10 | exact h02 | exact h20 | exact h03 | exact h30
      | exact h04 | exact h40 | exact h05 | exact h50 | exact h06 | exact h60
      | exact h12 | exact h21 | exact h13 | exact h31 | exact h14 | exact h41
      | exact h15 | exact h51 | exact h16 | exact h61 | exact h23 | exact h32
      | exact h24 | exact h42 | exact h25 | exact h52 | exact h26 | exact h62
      | exact h34 | exact h43 | exact h35 | exact h53 | exact h36 | exact h63
      | exact h45 | exact h54 | exact h46 | exact h64 | exact h56 | exact h65
  have hscAll : ∀ j : Fin 7, IsStronglyConcaveOnBall (gmmDensity k3GMM) (P j) (R j) (Cf j) := by
    intro j
    fin_cases j
    · dsimp only [P, R, Cf]; exact hs0
    · dsimp only [P, R, Cf]; exact hs1
    · dsimp only [P, R, Cf]; exact hs2
    · dsimp only [P, R, Cf]; exact hs3
    · dsimp only [P, R, Cf]; exact hs4
    · dsimp only [P, R, Cf]; exact hs5
    · dsimp only [P, R, Cf]; exact hs6
  have hmaxAll : ∀ j : Fin 7, ∀ y : Vec 2, y ≠ P j → distSq y (P j) ≤ (R j) ^ 2 →
      gmmDensity k3GMM y < gmmDensity k3GMM (P j) := by
    intro j
    fin_cases j
    · dsimp only [P, R]; exact hm0
    · dsimp only [P, R]; exact hm1
    · dsimp only [P, R]; exact hm2
    · dsimp only [P, R]; exact hm3
    · dsimp only [P, R]; exact hm4
    · dsimp only [P, R]; exact hm5
    · dsimp only [P, R]; exact hm6
  exact ⟨k3GMM, P, R, Cf, hrpos, hdisj, hscAll, hmaxAll⟩

theorem seed_2d_k3_core : HasCertifiedModes 2 3 7 :=
  k3c_core_of k3_F_conc0 k3c_grad0_lt k3_F_conc1 k3_grad1_lt k3_far_conc k3_far_grad

end GmmDirectSum
