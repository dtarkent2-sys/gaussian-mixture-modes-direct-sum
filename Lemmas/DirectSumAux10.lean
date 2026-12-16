module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux7
public import Lemmas.DirectSumAux8
public import Lemmas.DirectSumAux9

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsDistSq_split {d₁ d₂ : ℕ} (x y : Vec (d₁ + d₂)) :
    distSq x y =
      distSq (fun i : Fin d₁ => x (Fin.castAdd d₂ i)) (fun i : Fin d₁ => y (Fin.castAdd d₂ i)) +
      distSq (fun j : Fin d₂ => x (Fin.natAdd d₁ j)) (fun j : Fin d₂ => y (Fin.natAdd d₁ j)) := by
  unfold distSq
  simpa using (Fin.sum_univ_add (a := d₁) (b := d₂)
    (f := fun k : Fin (d₁ + d₂) => (x k - y k) ^ 2))

lemma dsDistSq_affine {d : ℕ} (x₀ a b : Vec d) (t : ℝ) :
    distSq (fun i : Fin d => a i + t * (b i - a i)) x₀ =
      (1 - t) * distSq a x₀ + t * distSq b x₀ - t * (1 - t) * distSq a b := by
  unfold distSq
  have hterm : ∀ i : Fin d,
      (a i + t * (b i - a i) - x₀ i) ^ 2 =
        (1 - t) * (a i - x₀ i) ^ 2 + t * (b i - x₀ i) ^ 2
          - t * (1 - t) * (a i - b i) ^ 2 := by
    intro i
    ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

lemma dsDistSq_seg_le {d : ℕ} (x₀ a b : Vec d) {R t : ℝ}
    (ha : distSq a x₀ ≤ R ^ 2) (hb : distSq b x₀ ≤ R ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distSq (fun i : Fin d => a i + t * (b i - a i)) x₀ ≤ R ^ 2 := by
  rw [dsDistSq_affine]
  have h1 : (1 - t) * distSq a x₀ ≤ (1 - t) * R ^ 2 :=
    mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 : t * distSq b x₀ ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left hb ht0
  have hsum : (1 - t) * R ^ 2 + t * R ^ 2 = R ^ 2 := by ring
  have hnonneg : 0 ≤ t * (1 - t) * distSq a b :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (distSq_nonneg a b)
  linarith

noncomputable def dsBallR {d : ℕ} (p : Vec d) (r : ℝ) : ℝ :=
  Real.sqrt (2 * distSq p 0 + 2 * r ^ 2)

lemma dsBallR_nonneg {d : ℕ} (p : Vec d) (r : ℝ) : 0 ≤ dsBallR p r :=
  Real.sqrt_nonneg _

lemma dsDistSq_zero_le_ballR_sq {d : ℕ} (p : Vec d) (r : ℝ) (x : Vec d)
    (hx : distSq x p ≤ r ^ 2) : distSq x 0 ≤ (dsBallR p r) ^ 2 := by
  have hS : 0 ≤ 2 * distSq p 0 + 2 * r ^ 2 := by
    have := distSq_nonneg p (0 : Vec d); positivity
  rw [dsBallR, Real.sq_sqrt hS]
  have hpt : ∀ i : Fin d, (x i - 0) ^ 2 ≤ 2 * (x i - p i) ^ 2 + 2 * (p i - 0) ^ 2 := by
    intro i
    nlinarith [sq_nonneg ((x i - p i) - (p i - 0))]
  have hsum : distSq x 0 ≤ ∑ i : Fin d, (2 * (x i - p i) ^ 2 + 2 * (p i - 0) ^ 2) :=
    Finset.sum_le_sum (fun i _ => hpt i)
  have hsplit : (∑ i : Fin d, (2 * (x i - p i) ^ 2 + 2 * (p i - 0) ^ 2)) =
      2 * distSq x p + 2 * distSq p 0 := by
    unfold distSq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have hx2 : 2 * distSq x p ≤ 2 * r ^ 2 := by nlinarith [hx]
  have hpnonneg : 0 ≤ 2 * distSq p 0 := by have := distSq_nonneg p (0 : Vec d); linarith
  linarith [hsum, hsplit, hx2]

lemma dsSegDerivBound_mono {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k) {R R' : ℝ}
    (hR : R ≤ R') : dsSegDerivBound M R ≤ dsSegDerivBound M R' := by
  unfold dsSegDerivBound
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ?_)
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by
      exact mul_nonneg (Real.sqrt_pos.mpr (M.prec i).det_pos).le (dsMatAbsSum_nonneg _))
    have h1 : R + dsVecNorm (M.mean i) ≤ R' + dsVecNorm (M.mean i) := by linarith
    exact h1
  · have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
    have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
    have hsqrt : (0:ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr (pow_pos h2pi d)
    exact inv_pos.mpr (mul_pos hkR hsqrt)

lemma dsDeriv2_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (deriv (fun s : ℝ => f s + g s)) t = deriv (deriv f) t + deriv (deriv g) t := by
  have hd1 : ContDiff ℝ 1 (deriv f) := dsContDiff1_deriv_of_contDiff2 hf
  have hd2 : ContDiff ℝ 1 (deriv g) := dsContDiff1_deriv_of_contDiff2 hg
  have hdd1 : DifferentiableAt ℝ (deriv f) t := (hd1.differentiable (by norm_num)) t
  have hdd2 : DifferentiableAt ℝ (deriv g) t := (hd2.differentiable (by norm_num)) t
  have hf' : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg' : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfun : deriv (fun s : ℝ => f s + g s) = fun s : ℝ => deriv f s + deriv g s := by
    funext s
    exact deriv_add (hf' s) (hg' s)
  rw [hfun]
  exact deriv_add hdd1 hdd2

lemma dsGaussVec_seg_contDiff {d : ℕ} (ε : ℝ) (y v : Vec d) :
    ContDiff ℝ 2 (fun s : ℝ =>
      Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0)) := by
  have hfun : (fun s : ℝ =>
      Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0)) =
      fun s : ℝ => Real.exp (-(ε / 2) *
        (distSq y 0 + 2 * s * dsDot y v + s ^ 2 * distSq v 0)) := by
    funext s
    rw [dsDistSq_add_smul y v s]
  rw [hfun]
  fun_prop

end GmmDirectSum
