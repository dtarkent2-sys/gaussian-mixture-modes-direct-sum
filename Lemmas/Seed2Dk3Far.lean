module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Seed2Dk3

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

namespace GmmDirectSum

lemma k3h_le_one_sub (z : ℝ) :
    k3h z ≤ 1 ∧ 1 - k3h z ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 := by
  constructor
  · exact k3_h_le_one z
  · have h := k3_h_ge_sub z; linarith

lemma k3h_abs_sub_one (z : ℝ) :
    |k3h z - 1| ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 := by
  have h := k3h_le_one_sub z
  have hnn : 0 ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

lemma k3_grad_term_err (u z a b U Z : ℝ) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hu : |u| ≤ U) (hz : |z| ≤ Z) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |k3g u * k3h z * (-(u * a + (1 / 100000000 : ℝ) * z * b)) - k3g u * (-(u * a))| ≤
      U * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2) + (1 / 100000000 : ℝ) * Z := by
  have he0 : (0 : ℝ) ≤ 1 / 100000000 := by norm_num
  have hg0 : 0 ≤ k3g u := (k3_g_pos u).le
  have hg1 : k3g u ≤ 1 := k3_g_le_one u
  have hh1 : k3h z ≤ 1 := k3_h_le_one z
  have hsplit : k3g u * k3h z * (-(u * a + (1 / 100000000 : ℝ) * z * b)) -
      k3g u * (-(u * a)) =
      k3g u * (-(u * a)) * (k3h z - 1) +
        k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z := by ring
  rw [hsplit]
  have htri : |k3g u * (-(u * a)) * (k3h z - 1) +
      k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z| ≤
      |k3g u * (-(u * a)) * (k3h z - 1)| +
        |k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (k3g u * (-(u * a)) * (k3h z - 1)),
      neg_abs_le (k3g u * (-(u * a)) * (k3h z - 1)),
      le_abs_self (k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z),
      neg_abs_le (k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z)]
  have hA : |k3g u * (-(u * a)) * (k3h z - 1)| ≤
      U * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2) := by
    have habs : |k3g u * (-(u * a)) * (k3h z - 1)| =
        |k3g u| * |u * a| * |k3h z - 1| := by
      rw [abs_mul, abs_mul, abs_neg]
    rw [habs]
    have h1 : |k3g u| ≤ 1 := by rw [abs_of_nonneg hg0]; exact hg1
    have h2 : |u * a| ≤ U := by
      rw [abs_mul]
      calc |u| * |a| ≤ U * 1 := mul_le_mul hu ha (abs_nonneg _) hU
        _ = U := by ring
    have h3 : |k3h z - 1| ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2 := by
      have h := k3h_abs_sub_one z
      have hz2 : z ^ 2 ≤ Z ^ 2 := k3_sq_le_abs z Z hz
      have hc : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) := by positivity
      calc |k3h z - 1| ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * z ^ 2 := h
        _ ≤ (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2 :=
            mul_le_mul_of_nonneg_left hz2 hc
    calc |k3g u| * |u * a| * |k3h z - 1| ≤ 1 * U * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2) :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _)
            (by positivity)
      _ = U * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * Z ^ 2) := by ring
  have hB : |k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z| ≤
      (1 / 100000000 : ℝ) * Z := by
    have h1 : |k3g u| ≤ 1 := by rw [abs_of_nonneg hg0]; exact hg1
    have hzb : |z| * |b| ≤ Z := by
      have hzz := mul_le_mul hz hb (abs_nonneg _) hZ
      simpa using hzz
    have h2 : |(1 / 100000000 : ℝ) * z * b| ≤ (1 / 100000000 : ℝ) * Z := by
      rw [abs_mul, abs_mul, abs_of_nonneg he0]
      nlinarith [hzb, abs_nonneg z, abs_nonneg b, hZ]
    have h3 : |k3h z| ≤ 1 := by rw [abs_of_pos (k3_h_pos z)]; exact hh1
    have habs : |k3g u * (-((1 / 100000000 : ℝ) * z * b)) * k3h z| =
        |k3g u| * |(1 / 100000000 : ℝ) * z * b| * |k3h z| := by
      rw [abs_mul, abs_mul, abs_neg]
    rw [habs]
    calc |k3g u| * |(1 / 100000000 : ℝ) * z * b| * |k3h z| ≤
        1 * ((1 / 100000000 : ℝ) * Z) * 1 := by
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _)
            (by positivity)
      _ = (1 / 100000000 : ℝ) * Z := by ring
  linarith [htri, hA, hB]

lemma k3_grad_term_err_32 (u z a b : ℝ) (hu : |u| ≤ 3) (hz : |z| ≤ 32)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |k3g u * k3h z * (-(u * a + (1 / 100000000 : ℝ) * z * b)) - k3g u * (-(u * a))| ≤
      (1 / 50000 : ℝ) := by
  have h := k3_grad_term_err u z a b 3 32 (by norm_num) (by norm_num) hu hz ha hb
  have hnum : (3 : ℝ) * ((1 / 2 : ℝ) * (1 / 100000000 : ℝ) * 32 ^ 2) +
      (1 / 100000000 : ℝ) * 32 ≤ (1 / 50000 : ℝ) := by norm_num
  linarith

lemma k3_abs3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 : |a + b| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]
  have h2 : |a + b + c| ≤ |a + b| + |c| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a + b), neg_abs_le (a + b),
      le_abs_self c, neg_abs_le c]
  linarith

lemma k3_abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b + c| ≤ |a| + |b| + |c| := k3_abs3 a b c
  have h2 : |a + b + c + d| ≤ |a + b + c| + |d| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a + b + c), neg_abs_le (a + b + c),
      le_abs_self d, neg_abs_le d]
  linarith

lemma k3_av_deriv0_eq :
    deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 =
      k3g (-(3 / 25)) * k3h (39 * k3s3 / 50 - 30) *
        (-((-(3 / 25)) * (k3s3 / 2) + (1 / 100000000 : ℝ) * (39 * k3s3 / 50 - 30) * (-(1 / 2))))
      + k3g (-(3 / 25)) * k3h (-(39 * k3s3 / 50) - 30) *
        (-((-(3 / 25)) * (-(k3s3 / 2)) + (1 / 100000000 : ℝ) * (-(39 * k3s3 / 50) - 30) * (-(1 / 2))))
      + k3g (-(123 / 50)) * k3h (-(30)) *
        (-((-(123 / 50)) * 0 + (1 / 100000000 : ℝ) * (-(30)) * 1)) := by
  rw [k3_F_line_deriv1,
    k3_T_line_deriv1 k3n0 k3t0 k3Av (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2),
    k3_T_line_deriv1 k3n1 k3t1 k3Av (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2),
    k3_T_line_deriv1 k3n2 k3t2 k3Av (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2)]
  simp [k3dot, k3n0, k3n1, k3n2, k3t0, k3t1, k3t2, k3Av]
  ring_nf

lemma k3_av_deriv1_eq :
    deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0 =
      k3g (-(3 / 25)) * k3h (39 * k3s3 / 50 - 30) *
        (-((-(3 / 25)) * (1 / 2) + (1 / 100000000 : ℝ) * (39 * k3s3 / 50 - 30) * (k3s3 / 2)))
      + k3g (-(3 / 25)) * k3h (-(39 * k3s3 / 50) - 30) *
        (-((-(3 / 25)) * (1 / 2) + (1 / 100000000 : ℝ) * (-(39 * k3s3 / 50) - 30) * (-(k3s3 / 2))))
      + k3g (-(123 / 50)) * k3h (-(30)) *
        (-((-(123 / 50)) * (-1) + (1 / 100000000 : ℝ) * (-(30)) * 0)) := by
  rw [k3_F_line_deriv1,
    k3_T_line_deriv1 k3n0 k3t0 k3Av (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2),
    k3_T_line_deriv1 k3n1 k3t1 k3Av (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2),
    k3_T_line_deriv1 k3n2 k3t2 k3Av (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2)]
  simp [k3dot, k3n0, k3n1, k3n2, k3t0, k3t1, k3t2, k3Av]
  ring_nf

lemma k3_av_deriv0_bound :
    |deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0| ≤ (1 / 10000 : ℝ) := by
  rw [k3_av_deriv0_eq]
  have hz0 : |39 * k3s3 / 50 - 30| ≤ 32 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hz1 : |-(39 * k3s3 / 50) - 30| ≤ 32 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hs : |k3s3 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hs' : |-(k3s3 / 2)| ≤ 1 := by rw [abs_neg]; exact hs
  have h0 := k3_grad_term_err_32 (-(3 / 25)) (39 * k3s3 / 50 - 30) (k3s3 / 2) (-(1 / 2))
    (by norm_num) hz0 hs (by norm_num)
  have h1 := k3_grad_term_err_32 (-(3 / 25)) (-(39 * k3s3 / 50) - 30) (-(k3s3 / 2)) (-(1 / 2))
    (by norm_num) hz1 hs' (by norm_num)
  have h2 := k3_grad_term_err_32 (-(123 / 50)) (-(30)) 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set A : ℝ := k3g (-(3 / 25)) * k3h (39 * k3s3 / 50 - 30) *
    (-((-(3 / 25)) * (k3s3 / 2) + (1 / 100000000 : ℝ) * (39 * k3s3 / 50 - 30) * (-(1 / 2)))) with hA
  set B : ℝ := k3g (-(3 / 25)) * k3h (-(39 * k3s3 / 50) - 30) *
    (-((-(3 / 25)) * (-(k3s3 / 2)) + (1 / 100000000 : ℝ) * (-(39 * k3s3 / 50) - 30) * (-(1 / 2)))) with hB
  set C : ℝ := k3g (-(123 / 50)) * k3h (-(30)) *
    (-((-(123 / 50)) * 0 + (1 / 100000000 : ℝ) * (-(30)) * 1)) with hC
  set p0 : ℝ := k3g (-(3 / 25)) * (-((-(3 / 25)) * (k3s3 / 2))) with hp0
  set p1 : ℝ := k3g (-(3 / 25)) * (-((-(3 / 25)) * (-(k3s3 / 2)))) with hp1
  set p2 : ℝ := k3g (-(123 / 50)) * (-((-(123 / 50)) * 0)) with hp2
  have h0' : |A - p0| ≤ (1 / 50000 : ℝ) := by rw [hA, hp0]; exact h0
  have h1' : |B - p1| ≤ (1 / 50000 : ℝ) := by rw [hB, hp1]; exact h1
  have h2' : |C - p2| ≤ (1 / 50000 : ℝ) := by rw [hC, hp2]; exact h2
  have hp_sum : p0 + p1 + p2 = 0 := by rw [hp0, hp1, hp2]; ring
  have heq : A + B + C = (A - p0) + (B - p1) + (C - p2) := by linarith [hp_sum]
  rw [heq]
  have htri := k3_abs3 (A - p0) (B - p1) (C - p2)
  linarith [htri, h0', h1', h2']

lemma k3_av_deriv1_bound :
    |deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0| ≤ (1 / 3000 : ℝ) := by
  rw [k3_av_deriv1_eq]
  have hz0 : |39 * k3s3 / 50 - 30| ≤ 32 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hz1 : |-(39 * k3s3 / 50) - 30| ≤ 32 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hs : |k3s3 / 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [k3s3_pos, k3s3_ub]
  have hs' : |-(k3s3 / 2)| ≤ 1 := by rw [abs_neg]; exact hs
  have h0 := k3_grad_term_err_32 (-(3 / 25)) (39 * k3s3 / 50 - 30) (1 / 2) (k3s3 / 2)
    (by norm_num) hz0 (by norm_num) hs
  have h1 := k3_grad_term_err_32 (-(3 / 25)) (-(39 * k3s3 / 50) - 30) (1 / 2) (-(k3s3 / 2))
    (by norm_num) hz1 (by norm_num) hs'
  have h2 := k3_grad_term_err_32 (-(123 / 50)) (-(30)) (-1) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set A : ℝ := k3g (-(3 / 25)) * k3h (39 * k3s3 / 50 - 30) *
    (-((-(3 / 25)) * (1 / 2) + (1 / 100000000 : ℝ) * (39 * k3s3 / 50 - 30) * (k3s3 / 2))) with hA
  set B : ℝ := k3g (-(3 / 25)) * k3h (-(39 * k3s3 / 50) - 30) *
    (-((-(3 / 25)) * (1 / 2) + (1 / 100000000 : ℝ) * (-(39 * k3s3 / 50) - 30) * (-(k3s3 / 2)))) with hB
  set C : ℝ := k3g (-(123 / 50)) * k3h (-(30)) *
    (-((-(123 / 50)) * (-1) + (1 / 100000000 : ℝ) * (-(30)) * 0)) with hC
  set p0 : ℝ := k3g (-(3 / 25)) * (-((-(3 / 25)) * (1 / 2))) with hp0
  set p1 : ℝ := k3g (-(3 / 25)) * (-((-(3 / 25)) * (1 / 2))) with hp1
  set p2 : ℝ := k3g (-(123 / 50)) * (-((-(123 / 50)) * (-1))) with hp2
  have h0' : |A - p0| ≤ (1 / 50000 : ℝ) := by rw [hA, hp0]; exact h0
  have h1' : |B - p1| ≤ (1 / 50000 : ℝ) := by rw [hB, hp1]; exact h1
  have h2' : |C - p2| ≤ (1 / 50000 : ℝ) := by rw [hC, hp2]; exact h2
  have hP : |p0 + p1 + p2| ≤ (1 / 4000 : ℝ) := by
    have hG1 : k3g (-(3 / 25)) = Real.exp (-(9 / 1250)) := by unfold k3g; congr 1; norm_num
    have hG2 : k3g (-(123 / 50)) = Real.exp (-(15129 / 5000)) := by unfold k3g; congr 1; norm_num
    have hp0' : p0 = Real.exp (-(9 / 1250)) * (3 / 50) := by
      rw [hp0]; rw [hp1]; rw [hG1]; ring
    have hp1' : p1 = Real.exp (-(9 / 1250)) * (3 / 50) := by
      rw [hp1]; rw [hG1]; ring
    have hp2' : p2 = Real.exp (-(15129 / 5000)) * (-(123 / 50)) := by
      rw [hp2]; rw [hG2]; ring
    rw [hp0', hp1', hp2']
    have h1 := k3_e1_lo; have h2 := k3_e1_hi; have h3 := k3_e3_lo; have h4 := k3_e3_hi
    rw [abs_le]; constructor <;> linarith
  have heq : A + B + C = (A - p0) + (B - p1) + (C - p2) + (p0 + p1 + p2) := by ring
  rw [heq]
  have htri := k3_abs4 (A - p0) (B - p1) (C - p2) (p0 + p1 + p2)
  linarith [htri, h0', h1', h2', hP]

theorem k3_grad1_lt :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 8 : ℝ) * (1 / 20) / 6 := by
  rw [Fin.sum_univ_two]
  have hxsq : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 ≤
      (1 / 10000 : ℝ) ^ 2 := k3_sq_le_abs _ _ k3_av_deriv0_bound
  have hysq : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 ≤
      (1 / 3000 : ℝ) ^ 2 := k3_sq_le_abs _ _ k3_av_deriv1_bound
  have hnum : (1 / 10000 : ℝ) ^ 2 + (1 / 3000 : ℝ) ^ 2 <
      ((1 / 8 : ℝ) * (1 / 20) / 6) ^ 2 := by norm_num
  have hlt : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 +
      (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 <
      ((1 / 8 : ℝ) * (1 / 20) / 6) ^ 2 := by linarith
  have hnn : 0 ≤ (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 +
      (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3Av j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 := by positivity
  have hs := Real.sqrt_lt_sqrt hnn hlt
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 20) / 6)] at hs
  exact hs

lemma k3_exp_neg_one_le : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
  have h := Real.add_one_le_exp (1 : ℝ)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  rw [Real.exp_neg]
  have hp : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, div_le_iff₀ hp]
  nlinarith

lemma k3g_le_half_pow (u : ℝ) (hu : 23 ≤ |u|) : k3g u ≤ (1 / 2 : ℝ) ^ 264 := by
  have hu2 : (23 : ℝ) ^ 2 ≤ u ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 23) hu 2
    simpa [sq_abs] using h
  have harg : -(1 / 2 : ℝ) * u ^ 2 ≤ -(264 : ℝ) := by nlinarith
  have h1 : k3g u ≤ Real.exp (-(264 : ℝ)) := by
    unfold k3g
    exact Real.exp_le_exp.mpr harg
  have h2 : Real.exp (-(264 : ℝ)) ≤ (1 / 2 : ℝ) ^ 264 := by
    have hbase := k3_exp_neg_one_le
    have hbase_nn : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
    have heq : Real.exp (-(264 : ℝ)) = (Real.exp (-1 : ℝ)) ^ 264 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [heq]
    exact pow_le_pow_left₀ hbase_nn hbase 264
  exact le_trans h1 h2

lemma k3_far_term0 (u z a b : ℝ) (hu : |u| ≤ 1 / 2) (hz : |z| ≤ 1 / 2) :
    k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
        ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) ≤
      -(3 / 8 : ℝ) * a ^ 2 - (3 / 8 : ℝ) * (1 / 100000000 : ℝ) * b ^ 2 := by
  have hu2 : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := k3_sq_le_abs u (1 / 2) hu
  have hz2 : z ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := k3_sq_le_abs z (1 / 2) hz
  have hu24 : u ^ 2 ≤ 1 / 4 := by norm_num at hu2 ⊢; exact hu2
  have hz24 : z ^ 2 ≤ 1 / 4 := by norm_num at hz2 ⊢; exact hz2
  have hphi : u ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by linarith
  have hGge : (7 / 8 : ℝ) ≤ k3g u := by
    have harg : -(1 / 8 : ℝ) ≤ -(1 / 2 : ℝ) * u ^ 2 := by nlinarith
    have hE := Real.exp_le_exp.mpr harg
    have hlin : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
      have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
      linarith
    unfold k3g
    exact le_trans hlin hE
  have hHge : 1 - (1 / 8 : ℝ) * (1 / 100000000 : ℝ) ≤ k3h z := by
    have h := k3_h_ge_sub z
    nlinarith [h, hz24]
  have hGH : (3 / 4 : ℝ) ≤ k3g u * k3h z := by
    have hGnn : 0 ≤ k3g u := (k3_g_pos u).le
    nlinarith [hGge, hHge, hGnn]
  have hcross : 2 * u * (1 / 100000000 : ℝ) * z * a * b ≤
      (1 / 400000000 : ℝ) * (a ^ 2 + b ^ 2) := by
    have hle : 2 * u * (1 / 100000000 : ℝ) * z * a * b ≤
        |2 * u * (1 / 100000000 : ℝ) * z * a * b| := le_abs_self _
    have habs : |2 * u * (1 / 100000000 : ℝ) * z * a * b| =
        2 * |u| * (1 / 100000000 : ℝ) * |z| * |a| * |b| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100000000)]
    rw [habs] at hle
    have huz : |u| * |z| ≤ (1 / 2 : ℝ) * (1 / 2) :=
      mul_le_mul hu hz (abs_nonneg _) (by norm_num)
    have hcoef : 2 * |u| * (1 / 100000000 : ℝ) * |z| ≤
        (1 / 2 : ℝ) * (1 / 100000000 : ℝ) := by
      nlinarith [huz, abs_nonneg u, abs_nonneg z]
    have hnn : 0 ≤ |a| * |b| := by positivity
    have hstep1 : 2 * |u| * (1 / 100000000 : ℝ) * |z| * |a| * |b| ≤
        ((1 / 2 : ℝ) * (1 / 100000000 : ℝ)) * (|a| * |b|) := by
      have h := mul_le_mul_of_nonneg_right hcoef hnn
      simpa [mul_assoc] using h
    have hab : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      have h := sq_nonneg (|a| - |b|)
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith [h, ha2, hb2, abs_nonneg a, abs_nonneg b]
    have hstep2 : ((1 / 2 : ℝ) * (1 / 100000000 : ℝ)) * (|a| * |b|) ≤
        ((1 / 2 : ℝ) * (1 / 100000000 : ℝ)) * ((a ^ 2 + b ^ 2) / 2) := by
      nlinarith [hab]
    have hfinal : ((1 / 2 : ℝ) * (1 / 100000000 : ℝ)) * ((a ^ 2 + b ^ 2) / 2) =
        (1 / 400000000 : ℝ) * (a ^ 2 + b ^ 2) := by ring
    linarith [hle, hstep1, hstep2, hfinal]
  have ht1 : (u ^ 2 - 1) * a ^ 2 ≤ -(3 / 4 : ℝ) * a ^ 2 :=
    mul_le_mul_of_nonneg_right hphi (sq_nonneg a)
  have ht2 : ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2 ≤
      ((1 / 100000000 : ℝ) ^ 2 * (1 / 4) - (1 / 100000000 : ℝ)) * b ^ 2 := by
    have hcoef : (1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ) ≤
        (1 / 100000000 : ℝ) ^ 2 * (1 / 4) - (1 / 100000000 : ℝ) := by
      nlinarith [hz24]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg b)
  have hB : (u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
      ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2 ≤
      -(1 / 2 : ℝ) * a ^ 2 - (1 / 2 : ℝ) * (1 / 100000000 : ℝ) * b ^ 2 := by
    nlinarith [ht1, ht2, hcross]
  have hBle : (u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
      ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2 ≤ 0 := by
    nlinarith [hB, sq_nonneg a, sq_nonneg b]
  have hstep : k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
        ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) ≤
      (3 / 4 : ℝ) * (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
        ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) :=
    mul_le_mul_of_nonpos_right hGH hBle
  have hfin : (3 / 4 : ℝ) * (((u ^ 2 - 1) * a ^ 2 +
      2 * u * (1 / 100000000 : ℝ) * z * a * b +
      ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) ≤
      -(3 / 8 : ℝ) * a ^ 2 - (3 / 8 : ℝ) * (1 / 100000000 : ℝ) * b ^ 2 := by
    nlinarith [hB, sq_nonneg a, sq_nonneg b]
  linarith [hstep, hfin]

lemma k3_far_term_small (u z a b : ℝ) (hu : 23 ≤ |u|) (hu2 : |u| ≤ 29) (hz : |z| ≤ 50) :
    k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
        ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) ≤
      (1 / 2 : ℝ) ^ 250 * (a ^ 2 + b ^ 2) := by
  have hG : k3g u ≤ (1 / 2 : ℝ) ^ 264 := k3g_le_half_pow u hu
  have hGnn : 0 ≤ k3g u := (k3_g_pos u).le
  have hHle : k3h z ≤ 1 := k3_h_le_one z
  have hHznn : 0 ≤ k3h z := (k3_h_pos z).le
  have hu28 : u ^ 2 ≤ 29 ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg u) hu2 2
    simpa [sq_abs] using h
  have hz50 : z ^ 2 ≤ 50 ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    simpa [sq_abs] using h
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hterm1 : (u ^ 2 - 1) * a ^ 2 ≤ 841 * a ^ 2 := by nlinarith [hu28, ha2]
  have hcross_abs : |2 * u * (1 / 100000000 : ℝ) * z * a * b| ≤
      2900 * (1 / 100000000 : ℝ) * |a| * |b| := by
    have habs : |2 * u * (1 / 100000000 : ℝ) * z * a * b| =
        2 * |u| * (1 / 100000000 : ℝ) * |z| * |a| * |b| := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100000000)]
    rw [habs]
    have huz : |u| * |z| ≤ 29 * 50 := mul_le_mul hu2 hz (abs_nonneg _) (by norm_num)
    have hnn : 0 ≤ |a| * |b| := by positivity
    have h1 : 2 * |u| * (1 / 100000000 : ℝ) * |z| ≤
        2900 * (1 / 100000000 : ℝ) := by nlinarith [huz, abs_nonneg u, abs_nonneg z]
    have h := mul_le_mul_of_nonneg_right h1 hnn
    simpa [mul_assoc] using h
  have hab : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    have h := sq_nonneg (|a| - |b|)
    have ha2' : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2' : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith [h, ha2', hb2', abs_nonneg a, abs_nonneg b]
  have hcross : 2 * u * (1 / 100000000 : ℝ) * z * a * b ≤ (a ^ 2 + b ^ 2) := by
    have hle : 2 * u * (1 / 100000000 : ℝ) * z * a * b ≤
        |2 * u * (1 / 100000000 : ℝ) * z * a * b| := le_abs_self _
    have h1 : 2900 * (1 / 100000000 : ℝ) * |a| * |b| ≤
        2900 * (1 / 100000000 : ℝ) * ((a ^ 2 + b ^ 2) / 2) := by
      nlinarith [hab]
    nlinarith [hle, hcross_abs, h1]
  have hterm3 : ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2 ≤
      b ^ 2 := by
    have hcoef : (1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ) ≤ 1 := by
      nlinarith [hz50]
    simpa using mul_le_mul_of_nonneg_right hcoef hb2
  have hB : ((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
      ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2) ≤
      1000 * (a ^ 2 + b ^ 2) := by
    nlinarith [hterm1, hcross, hterm3, ha2, hb2]
  have hGHnn : 0 ≤ k3g u * k3h z := mul_nonneg hGnn hHznn
  have h1 : k3g u * k3h z *
      (((u ^ 2 - 1) * a ^ 2 + 2 * u * (1 / 100000000 : ℝ) * z * a * b +
        ((1 / 100000000 : ℝ) ^ 2 * z ^ 2 - (1 / 100000000 : ℝ)) * b ^ 2)) ≤
      k3g u * k3h z * (1000 * (a ^ 2 + b ^ 2)) :=
    mul_le_mul_of_nonneg_left hB hGHnn
  have h2 : k3g u * k3h z ≤ k3g u := by
    have h := mul_le_mul_of_nonneg_left hHle hGnn
    simpa using h
  have h3 : k3g u * k3h z * (1000 * (a ^ 2 + b ^ 2)) ≤
      k3g u * (1000 * (a ^ 2 + b ^ 2)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : k3g u * (1000 * (a ^ 2 + b ^ 2)) ≤
      (1 / 2 : ℝ) ^ 264 * (1000 * (a ^ 2 + b ^ 2)) :=
    mul_le_mul_of_nonneg_right hG (by positivity)
  have h5 : (1 / 2 : ℝ) ^ 264 * (1000 * (a ^ 2 + b ^ 2)) ≤
      (1 / 2 : ℝ) ^ 250 * (a ^ 2 + b ^ 2) := by
    have hpow : (1 / 2 : ℝ) ^ 264 * 1000 ≤ (1 / 2 : ℝ) ^ 250 := by norm_num
    have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_right hpow hnn
    simpa [mul_assoc] using h
  linarith [h1, h3, h4, h5]

lemma k3_mu0_n1 : k3dot k3n1 k3mu0 = 15 * k3s3 - 9 / 20 := by
  unfold k3dot k3n1 k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]

lemma k3_mu0_t1 : k3dot k3t1 k3mu0 = -15 - 9 * k3s3 / 20 := by
  unfold k3dot k3t1 k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]

lemma k3_mu0_n2 : k3dot k3n2 k3mu0 = -(9 / 20) - 15 * k3s3 := by
  unfold k3dot k3n2 k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]

lemma k3_mu0_t2 : k3dot k3t2 k3mu0 = 9 * k3s3 / 20 - 15 := by
  unfold k3dot k3t2 k3mu0 k3n0 k3t0; simp; have h3 := k3s3_sq; nlinarith [h3]

lemma k3_ortho0 (w : Vec 2) :
    (k3dot k3n0 w) ^ 2 + (k3dot k3t0 w) ^ 2 = distSq w (0 : Vec 2) := by
  rw [k3_distSq_zero]
  unfold k3dot k3n0 k3t0; simp; nlinarith [k3s3_sq]

lemma k3_ortho1 (w : Vec 2) :
    (k3dot k3n1 w) ^ 2 + (k3dot k3t1 w) ^ 2 = distSq w (0 : Vec 2) := by
  rw [k3_distSq_zero]
  unfold k3dot k3n1 k3t1; simp; nlinarith [k3s3_sq]

lemma k3_ortho2 (w : Vec 2) :
    (k3dot k3n2 w) ^ 2 + (k3dot k3t2 w) ^ 2 = distSq w (0 : Vec 2) := by
  rw [k3_distSq_zero]
  unfold k3dot k3n2 k3t2; simp; ring

lemma k3_ball_dot (n : Vec 2) (c : ℝ) (x : Vec 2) (hn : (n 0) ^ 2 + (n 1) ^ 2 = 1)
    (hmu : k3dot n k3mu0 = c) (hx : distSq x k3mu0 ≤ (1 / 2 : ℝ) ^ 2) :
    |k3dot n x - c| ≤ 1 / 2 := by
  have hsub : k3dot n x - c = k3dot n (fun i => x i - k3mu0 i) := by
    rw [k3dot_sub, hmu]
  rw [hsub]
  have h1 : (k3dot n (fun i => x i - k3mu0 i)) ^ 2 ≤
      (x 0 - k3mu0 0) ^ 2 + (x 1 - k3mu0 1) ^ 2 := by
    have := k3_cauchy2 (n 0) (n 1) (x 0 - k3mu0 0) (x 1 - k3mu0 1) hn
    simpa [k3dot] using this
  have h2 : (x 0 - k3mu0 0) ^ 2 + (x 1 - k3mu0 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h := hx; unfold distSq at h; rw [Fin.sum_univ_two] at h; norm_num at h ⊢; exact h
  exact k3_abs_le_sq _ _ (by norm_num) (le_trans h1 h2)

theorem k3_far_conc (x w : Vec 2) (hx : distSq x k3mu0 ≤ (1 / 2 : ℝ) ^ 2) :
    deriv (deriv (fun s : ℝ => k3F (fun i => x i + s * w i))) 0 ≤
      -(1 / 400000000 : ℝ) * distSq w (0 : Vec 2) := by
  have hu0 : |k3dot k3n0 x - 9 / 10| ≤ 1 / 2 :=
    k3_ball_dot k3n0 (9 / 10) x k3_unit_n0 k3dot_n0_mu0 hx
  have hz0 : |k3dot k3t0 x - 30| ≤ 1 / 2 :=
    k3_ball_dot k3t0 30 x k3_unit_t0 k3dot_t0_mu0 hx
  have h1d : |k3dot k3n1 x - (15 * k3s3 - 9 / 20)| ≤ 1 / 2 :=
    k3_ball_dot k3n1 (15 * k3s3 - 9 / 20) x k3_unit_n1 k3_mu0_n1 hx
  have h1d' := abs_le.mp h1d
  have hu1_ge : 23 ≤ k3dot k3n1 x - 9 / 10 := by
    linarith [k3s3_lb, h1d'.1]
  have hu1_abs : 23 ≤ |k3dot k3n1 x - 9 / 10| := by
    rw [abs_of_nonneg (by linarith)]
    exact hu1_ge
  have hu1_le : k3dot k3n1 x - 9 / 10 ≤ 29 := by
    linarith [k3s3_ub, h1d'.2]
  have hu1_up : |k3dot k3n1 x - 9 / 10| ≤ 29 := by
    rw [abs_le]
    constructor <;> linarith
  have h1z : |k3dot k3t1 x - (-15 - 9 * k3s3 / 20)| ≤ 1 / 2 :=
    k3_ball_dot k3t1 (-15 - 9 * k3s3 / 20) x k3_unit_t1 k3_mu0_t1 hx
  have h1z' := abs_le.mp h1z
  have hz1_abs : |k3dot k3t1 x - 30| ≤ 50 := by
    rw [abs_le]
    constructor <;> linarith [k3s3_lb, k3s3_ub, h1z'.1, h1z'.2]
  have h2d : |k3dot k3n2 x - (-(9 / 20) - 15 * k3s3)| ≤ 1 / 2 :=
    k3_ball_dot k3n2 (-(9 / 20) - 15 * k3s3) x k3_unit_n2 k3_mu0_n2 hx
  have h2d' := abs_le.mp h2d
  have hu2_le : k3dot k3n2 x - 9 / 10 ≤ -23 := by
    linarith [k3s3_lb, h2d'.2]
  have hu2_abs : 23 ≤ |k3dot k3n2 x - 9 / 10| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hu2_up : |k3dot k3n2 x - 9 / 10| ≤ 29 := by
    rw [abs_le]
    constructor <;> linarith [k3s3_ub, h2d'.1, h2d'.2]
  have h2z : |k3dot k3t2 x - (9 * k3s3 / 20 - 15)| ≤ 1 / 2 :=
    k3_ball_dot k3t2 (9 * k3s3 / 20 - 15) x k3_unit_t2 k3_mu0_t2 hx
  have h2z' := abs_le.mp h2z
  have hz2_abs : |k3dot k3t2 x - 30| ≤ 50 := by
    rw [abs_le]
    constructor <;> linarith [k3s3_lb, k3s3_ub, h2z'.1, h2z'.2]
  rw [k3_F_line_deriv2, k3_T_line_deriv2 k3n0 k3t0 x w,
    k3_T_line_deriv2 k3n1 k3t1 x w, k3_T_line_deriv2 k3n2 k3t2 x w]
  have ht0 := k3_far_term0 (k3dot k3n0 x - 9 / 10) (k3dot k3t0 x - 30)
    (k3dot k3n0 w) (k3dot k3t0 w) hu0 hz0
  have ht1 := k3_far_term_small (k3dot k3n1 x - 9 / 10) (k3dot k3t1 x - 30)
    (k3dot k3n1 w) (k3dot k3t1 w) hu1_abs hu1_up hz1_abs
  have ht2 := k3_far_term_small (k3dot k3n2 x - 9 / 10) (k3dot k3t2 x - 30)
    (k3dot k3n2 w) (k3dot k3t2 w) hu2_abs hu2_up hz2_abs
  have ho0 := k3_ortho0 w
  have ho1 := k3_ortho1 w
  have ho2 := k3_ortho2 w
  rw [ho1] at ht1
  rw [ho2] at ht2
  have ht0D : -(3 / 8 : ℝ) * (k3dot k3n0 w) ^ 2 -
      (3 / 8 : ℝ) * (1 / 100000000 : ℝ) * (k3dot k3t0 w) ^ 2 ≤
      -(3 / 8 : ℝ) * (1 / 100000000 : ℝ) * ((k3dot k3n0 w) ^ 2 + (k3dot k3t0 w) ^ 2) := by
    nlinarith [sq_nonneg (k3dot k3n0 w), sq_nonneg (k3dot k3t0 w)]
  rw [ho0] at ht0D
  have hDnn : 0 ≤ distSq w (0 : Vec 2) := distSq_nonneg w 0
  have hnum : 2 * (1 / 2 : ℝ) ^ 250 ≤
      (3 / 8 : ℝ) * (1 / 100000000 : ℝ) - 1 / 400000000 := by norm_num
  have hm := mul_le_mul_of_nonneg_right hnum hDnn
  have hfin : -(3 / 8 : ℝ) * (1 / 100000000 : ℝ) * distSq w (0 : Vec 2) +
      (1 / 2 : ℝ) ^ 250 * distSq w (0 : Vec 2) +
      (1 / 2 : ℝ) ^ 250 * distSq w (0 : Vec 2) ≤
      -(1 / 400000000 : ℝ) * distSq w (0 : Vec 2) := by
    nlinarith [hm]
  linarith [ht0, ht0D, ht1, ht2, hfin]

lemma k3_far_grad_term_bound (u z a b : ℝ) (hu : 23 ≤ |u|) (hu2 : |u| ≤ 29)
    (hz : |z| ≤ 50) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    |k3g u * k3h z * (-(u * a + (1 / 100000000 : ℝ) * z * b))| ≤
      60 * (1 / 2 : ℝ) ^ 264 := by
  have hG : k3g u ≤ (1 / 2 : ℝ) ^ 264 := k3g_le_half_pow u hu
  have hGnn : 0 ≤ k3g u := (k3_g_pos u).le
  have hHle : k3h z ≤ 1 := k3_h_le_one z
  have hHnn : 0 ≤ k3h z := (k3_h_pos z).le
  have htri : |u * a + (1 / 100000000 : ℝ) * z * b| ≤
      |u * a| + |(1 / 100000000 : ℝ) * z * b| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (u * a), neg_abs_le (u * a),
      le_abs_self ((1 / 100000000 : ℝ) * z * b), neg_abs_le ((1 / 100000000 : ℝ) * z * b)]
  have h1 : |u * a| ≤ 58 := by
    rw [abs_mul]
    calc |u| * |a| ≤ 29 * 2 := mul_le_mul hu2 ha (abs_nonneg _) (by norm_num)
      _ = 58 := by ring
  have h2 : |(1 / 100000000 : ℝ) * z * b| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100000000)]
    have hzb : |z| * |b| ≤ 50 * 2 := mul_le_mul hz hb (abs_nonneg _) (by norm_num)
    nlinarith [hzb, abs_nonneg z, abs_nonneg b]
  have h3 : |u * a + (1 / 100000000 : ℝ) * z * b| ≤ 60 := by linarith
  have habs : |k3g u * k3h z * (-(u * a + (1 / 100000000 : ℝ) * z * b))| =
      k3g u * k3h z * |u * a + (1 / 100000000 : ℝ) * z * b| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hGnn, abs_of_nonneg hHnn]
  rw [habs]
  have hGHnn : 0 ≤ k3g u * k3h z := mul_nonneg hGnn hHnn
  have hstep1 : k3g u * k3h z * |u * a + (1 / 100000000 : ℝ) * z * b| ≤
      k3g u * k3h z * 60 := mul_le_mul_of_nonneg_left h3 hGHnn
  have hstep2 : k3g u * k3h z ≤ k3g u := by
    have h := mul_le_mul_of_nonneg_left hHle hGnn
    simpa using h
  have hstep3 : k3g u * k3h z * 60 ≤ k3g u * 60 := by
    nlinarith [hstep2, hGHnn, hGnn]
  have hstep4 : k3g u * 60 ≤ (1 / 2 : ℝ) ^ 264 * 60 :=
    mul_le_mul_of_nonneg_right hG (by norm_num)
  have hstep5 : (1 / 2 : ℝ) ^ 264 * 60 = 60 * (1 / 2 : ℝ) ^ 264 := by ring
  linarith [hstep1, hstep3, hstep4, hstep5]

lemma k3_dot_le2 (n : Vec 2) (w : Vec 2) (hn0 : |n 0| ≤ 1) (hn1 : |n 1| ≤ 1)
    (hw0 : |w 0| ≤ 1) (hw1 : |w 1| ≤ 1) : |k3dot n w| ≤ 2 := by
  unfold k3dot
  have htri : |n 0 * w 0 + n 1 * w 1| ≤ |n 0 * w 0| + |n 1 * w 1| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (n 0 * w 0), neg_abs_le (n 0 * w 0),
      le_abs_self (n 1 * w 1), neg_abs_le (n 1 * w 1)]
  have h1 : |n 0 * w 0| ≤ 1 := by
    rw [abs_mul]
    calc |n 0| * |w 0| ≤ 1 * 1 := mul_le_mul hn0 hw0 (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have h2 : |n 1 * w 1| ≤ 1 := by
    rw [abs_mul]
    calc |n 1| * |w 1| ≤ 1 * 1 := mul_le_mul hn1 hw1 (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  linarith

lemma k3_n1_comp0 : |k3n1 0| ≤ 1 := by
  unfold k3n1; simp; rw [abs_of_nonneg (by linarith [k3s3_pos])]; linarith [k3s3_ub]

lemma k3_n1_comp1 : |k3n1 1| ≤ 1 := by unfold k3n1; simp; norm_num

lemma k3_t1_comp0 : |k3t1 0| ≤ 1 := by unfold k3t1; simp; norm_num

lemma k3_t1_comp1 : |k3t1 1| ≤ 1 := by
  unfold k3t1; simp
  rw [abs_of_nonneg (by linarith [k3s3_pos])]; linarith [k3s3_ub]

lemma k3_n2_comp0 : |k3n2 0| ≤ 1 := by unfold k3n2; simp

lemma k3_n2_comp1 : |k3n2 1| ≤ 1 := by unfold k3n2; simp

lemma k3_t2_comp0 : |k3t2 0| ≤ 1 := by unfold k3t2; simp

lemma k3_t2_comp1 : |k3t2 1| ≤ 1 := by unfold k3t2; simp

lemma k3_mu0_deriv_bound (w : Vec 2) (hw0 : |w 0| ≤ 1) (hw1 : |w 1| ≤ 1) :
    |deriv (fun s : ℝ => k3F (fun i => k3mu0 i + s * w i)) 0| ≤
      120 * (1 / 2 : ℝ) ^ 264 := by
  rw [k3_F_line_deriv1,
    k3_T_line_deriv1 k3n0 k3t0 k3mu0 w,
    k3_T_line_deriv1 k3n1 k3t1 k3mu0 w,
    k3_T_line_deriv1 k3n2 k3t2 k3mu0 w]
  have hu0 : k3dot k3n0 k3mu0 - 9 / 10 = 0 := by rw [k3dot_n0_mu0]; norm_num
  have hz0 : k3dot k3t0 k3mu0 - 30 = 0 := by rw [k3dot_t0_mu0]; norm_num
  have hterm0 : k3g (k3dot k3n0 k3mu0 - 9 / 10) * k3h (k3dot k3t0 k3mu0 - 30) *
      (-((k3dot k3n0 k3mu0 - 9 / 10) * k3dot k3n0 w +
        (1 / 100000000 : ℝ) * (k3dot k3t0 k3mu0 - 30) * k3dot k3t0 w)) = 0 := by
    rw [hu0, hz0]; ring
  have hu1 : k3dot k3n1 k3mu0 - 9 / 10 = 15 * k3s3 - 27 / 20 := by
    rw [k3_mu0_n1]; ring
  have hz1 : k3dot k3t1 k3mu0 - 30 = -45 - 9 * k3s3 / 20 := by
    rw [k3_mu0_t1]; ring
  have hu2 : k3dot k3n2 k3mu0 - 9 / 10 = -15 * k3s3 - 27 / 20 := by
    rw [k3_mu0_n2]; ring
  have hz2 : k3dot k3t2 k3mu0 - 30 = 9 * k3s3 / 20 - 45 := by
    rw [k3_mu0_t2]; ring
  have hb1u : 23 ≤ |k3dot k3n1 k3mu0 - 9 / 10| := by
    rw [hu1, abs_of_nonneg (by linarith [k3s3_pos, k3s3_lb])]
    linarith [k3s3_lb]
  have hb1u2 : |k3dot k3n1 k3mu0 - 9 / 10| ≤ 29 := by
    rw [hu1, abs_of_nonneg (by linarith [k3s3_pos, k3s3_lb])]
    linarith [k3s3_ub]
  have hb1z : |k3dot k3t1 k3mu0 - 30| ≤ 50 := by
    rw [hz1, abs_le]; constructor <;> linarith [k3s3_lb, k3s3_ub]
  have hb2u : 23 ≤ |k3dot k3n2 k3mu0 - 9 / 10| := by
    rw [hu2, abs_of_nonpos (by linarith [k3s3_pos, k3s3_lb])]
    linarith [k3s3_lb]
  have hb2u2 : |k3dot k3n2 k3mu0 - 9 / 10| ≤ 29 := by
    rw [hu2, abs_of_nonpos (by linarith [k3s3_pos, k3s3_lb])]
    linarith [k3s3_ub]
  have hb2z : |k3dot k3t2 k3mu0 - 30| ≤ 50 := by
    rw [hz2, abs_le]; constructor <;> linarith [k3s3_lb, k3s3_ub]
  have hb1a : |k3dot k3n1 w| ≤ 2 := k3_dot_le2 k3n1 w k3_n1_comp0 k3_n1_comp1 hw0 hw1
  have hb1b : |k3dot k3t1 w| ≤ 2 := k3_dot_le2 k3t1 w k3_t1_comp0 k3_t1_comp1 hw0 hw1
  have hb2a : |k3dot k3n2 w| ≤ 2 := k3_dot_le2 k3n2 w k3_n2_comp0 k3_n2_comp1 hw0 hw1
  have hb2b : |k3dot k3t2 w| ≤ 2 := k3_dot_le2 k3t2 w k3_t2_comp0 k3_t2_comp1 hw0 hw1
  have hb1 := k3_far_grad_term_bound (k3dot k3n1 k3mu0 - 9 / 10) (k3dot k3t1 k3mu0 - 30)
    (k3dot k3n1 w) (k3dot k3t1 w) hb1u hb1u2 hb1z hb1a hb1b
  have hb2 := k3_far_grad_term_bound (k3dot k3n2 k3mu0 - 9 / 10) (k3dot k3t2 k3mu0 - 30)
    (k3dot k3n2 w) (k3dot k3t2 w) hb2u hb2u2 hb2z hb2a hb2b
  rw [hterm0, zero_add]
  have htri : |k3g (k3dot k3n1 k3mu0 - 9 / 10) * k3h (k3dot k3t1 k3mu0 - 30) *
      (-((k3dot k3n1 k3mu0 - 9 / 10) * k3dot k3n1 w +
        (1 / 100000000 : ℝ) * (k3dot k3t1 k3mu0 - 30) * k3dot k3t1 w)) +
      k3g (k3dot k3n2 k3mu0 - 9 / 10) * k3h (k3dot k3t2 k3mu0 - 30) *
      (-((k3dot k3n2 k3mu0 - 9 / 10) * k3dot k3n2 w +
        (1 / 100000000 : ℝ) * (k3dot k3t2 k3mu0 - 30) * k3dot k3t2 w))| ≤
      |k3g (k3dot k3n1 k3mu0 - 9 / 10) * k3h (k3dot k3t1 k3mu0 - 30) *
      (-((k3dot k3n1 k3mu0 - 9 / 10) * k3dot k3n1 w +
        (1 / 100000000 : ℝ) * (k3dot k3t1 k3mu0 - 30) * k3dot k3t1 w))| +
      |k3g (k3dot k3n2 k3mu0 - 9 / 10) * k3h (k3dot k3t2 k3mu0 - 30) *
      (-((k3dot k3n2 k3mu0 - 9 / 10) * k3dot k3n2 w +
        (1 / 100000000 : ℝ) * (k3dot k3t2 k3mu0 - 30) * k3dot k3t2 w))| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (k3g (k3dot k3n1 k3mu0 - 9 / 10) * k3h (k3dot k3t1 k3mu0 - 30) *
      (-((k3dot k3n1 k3mu0 - 9 / 10) * k3dot k3n1 w +
        (1 / 100000000 : ℝ) * (k3dot k3t1 k3mu0 - 30) * k3dot k3t1 w))),
      neg_abs_le (k3g (k3dot k3n1 k3mu0 - 9 / 10) * k3h (k3dot k3t1 k3mu0 - 30) *
      (-((k3dot k3n1 k3mu0 - 9 / 10) * k3dot k3n1 w +
        (1 / 100000000 : ℝ) * (k3dot k3t1 k3mu0 - 30) * k3dot k3t1 w))),
      le_abs_self (k3g (k3dot k3n2 k3mu0 - 9 / 10) * k3h (k3dot k3t2 k3mu0 - 30) *
      (-((k3dot k3n2 k3mu0 - 9 / 10) * k3dot k3n2 w +
        (1 / 100000000 : ℝ) * (k3dot k3t2 k3mu0 - 30) * k3dot k3t2 w))),
      neg_abs_le (k3g (k3dot k3n2 k3mu0 - 9 / 10) * k3h (k3dot k3t2 k3mu0 - 30) *
      (-((k3dot k3n2 k3mu0 - 9 / 10) * k3dot k3n2 w +
        (1 / 100000000 : ℝ) * (k3dot k3t2 k3mu0 - 30) * k3dot k3t2 w)))]
  linarith [htri, hb1, hb2]

theorem k3_far_grad :
    Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
      (1 / 400000000 : ℝ) * (1 / 2) / 6 := by
  rw [Fin.sum_univ_two]
  have hw0 : |((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) 0)| ≤ 1 := by simp
  have hw1 : |((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) 1)| ≤ 1 := by simp
  have hw2 : |((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) 0)| ≤ 1 := by simp
  have hw3 : |((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) 1)| ≤ 1 := by simp
  have h0 := k3_mu0_deriv_bound (Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) hw0 hw1
  have h1 := k3_mu0_deriv_bound (Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) hw2 hw3
  have hC : 120 * (1 / 2 : ℝ) ^ 264 ≤ 1 / 100000000000 := by norm_num
  have hsq0 : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 ≤
      (1 / 100000000000 : ℝ) ^ 2 := by
    have h := k3_sq_le_abs _ (120 * (1 / 2 : ℝ) ^ 264) h0
    have h2 : (120 * (1 / 2 : ℝ) ^ 264) ^ 2 ≤ (1 / 100000000000 : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ 120 * (1 / 2 : ℝ) ^ 264 := by positivity
      exact k3_sq_le_abs (120 * (1 / 2 : ℝ) ^ 264) (1 / 100000000000)
        (by rwa [abs_of_nonneg hnn])
    exact le_trans h h2
  have hsq1 : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 ≤
      (1 / 100000000000 : ℝ) ^ 2 := by
    have h := k3_sq_le_abs _ (120 * (1 / 2 : ℝ) ^ 264) h1
    have h2 : (120 * (1 / 2 : ℝ) ^ 264) ^ 2 ≤ (1 / 100000000000 : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ 120 * (1 / 2 : ℝ) ^ 264 := by positivity
      exact k3_sq_le_abs (120 * (1 / 2 : ℝ) ^ 264) (1 / 100000000000)
        (by rwa [abs_of_nonneg hnn])
    exact le_trans h h2
  have hlt : (1 / 100000000000 : ℝ) ^ 2 + (1 / 100000000000 : ℝ) ^ 2 <
      ((1 / 400000000 : ℝ) * (1 / 2) / 6) ^ 2 := by norm_num
  have hsum : (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 +
      (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 <
      ((1 / 400000000 : ℝ) * (1 / 2) / 6) ^ 2 := by linarith
  have hnn : 0 ≤ (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (0 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 +
      (deriv (fun t : ℝ => k3F (fun j : Fin 2 =>
      k3mu0 j + t * ((Pi.single (1 : Fin 2) (1 : ℝ) : Vec 2) j))) 0) ^ 2 := by positivity
  have hs := Real.sqrt_lt_sqrt hnn hsum
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 / 400000000 : ℝ) * (1 / 2) / 6)] at hs
  exact hs

end GmmDirectSum
