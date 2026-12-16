module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux7

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

noncomputable def dsDot {d : ℕ} (u v : Vec d) : ℝ := ∑ i : Fin d, u i * v i

lemma dsDistSq_add_smul {d : ℕ} (y v : Vec d) (t : ℝ) :
    distSq (fun i : Fin d => y i + t * v i) 0 =
      distSq y 0 + 2 * t * dsDot y v + t ^ 2 * distSq v 0 := by
  unfold distSq dsDot
  simp only [Pi.zero_apply, sub_zero]
  have hterm : ∀ i : Fin d,
      (y i + t * v i) ^ 2 = y i ^ 2 + 2 * t * (y i * v i) + t ^ 2 * v i ^ 2 := by
    intro i
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]

lemma dsDot_add_smul {d : ℕ} (y v : Vec d) (t : ℝ) :
    dsDot (fun i : Fin d => y i + t * v i) v = dsDot y v + t * distSq v 0 := by
  unfold dsDot distSq
  simp only [Pi.zero_apply, sub_zero]
  have hterm : ∀ i : Fin d,
      (y i + t * v i) * v i = y i * v i + t * (v i * v i) := by
    intro i
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring_nf

lemma dsDot_sq_le {d : ℕ} (u v : Vec d) :
    (dsDot u v) ^ 2 ≤ distSq u 0 * distSq v 0 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun i => u i) (fun i => v i)
  simpa [dsDot, distSq] using h

lemma dsAbs_dot_le_vecNorm {d : ℕ} (u v : Vec d) :
    |dsDot u v| ≤ dsVecNorm u * dsVecNorm v := by
  have hsq := dsDot_sq_le u v
  have h1 : |dsDot u v| = Real.sqrt ((dsDot u v) ^ 2) := (Real.sqrt_sq_eq_abs (dsDot u v)).symm
  rw [h1, dsVecNorm, dsVecNorm, ← Real.sqrt_mul (distSq_nonneg u 0)]
  exact Real.sqrt_le_sqrt hsq

lemma dsHasDerivAt_gaussVec {d : ℕ} (ε : ℝ) (y v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0))
      (-(ε * dsDot (fun i : Fin d => y i + t * v i) v) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0)) t := by
  let A : ℝ := distSq y 0
  let B : ℝ := dsDot y v
  let C : ℝ := distSq v 0
  have hq : ∀ s : ℝ, distSq (fun i : Fin d => y i + s * v i) 0 = A + 2 * s * B + s ^ 2 * C := by
    intro s
    dsimp only [A, B, C]
    exact dsDistSq_add_smul y v s
  have hinner : HasDerivAt
      (fun s : ℝ => -(ε / 2) * (A + 2 * s * B + s ^ 2 * C))
      (-(ε * (B + t * C))) t := by
    have h0 := dsHasDerivAt_quad_poly A B C t
    have h1 := h0.const_mul (-(ε / 2))
    convert h1 using 1
    ring
  have hexp := hinner.exp
  have heq : (fun s : ℝ => Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0))
      = fun s : ℝ => Real.exp (-(ε / 2) * (A + 2 * s * B + s ^ 2 * C)) := by
    funext s
    rw [hq s]
  have hdot : dsDot (fun i : Fin d => y i + t * v i) v = B + t * C := by
    dsimp only [B, C]
    exact dsDot_add_smul y v t
  have hderiv_eq : Real.exp (-(ε / 2) * (A + 2 * t * B + t ^ 2 * C)) * (-(ε * (B + t * C))) =
      -(ε * dsDot (fun i : Fin d => y i + t * v i) v) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0) := by
    rw [← hq t, hdot]
    ring
  rw [heq, ← hderiv_eq]
  exact hexp

lemma dsHasDerivAt_gaussVec' {d : ℕ} (ε : ℝ) (y v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(ε * dsDot (fun i : Fin d => y i + s * v i) v) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0))
      (ε * (ε * (dsDot (fun i : Fin d => y i + t * v i) v) ^ 2 - distSq v 0) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0)) t := by
  let D : ℝ → ℝ := fun s => ε * dsDot (fun i : Fin d => y i + s * v i) v
  let E : ℝ → ℝ := fun s => Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0)
  have hD : HasDerivAt D (ε * distSq v 0) t := by
    have hfun : D = fun s : ℝ => ε * (dsDot y v + s * distSq v 0) := by
      funext s
      dsimp only [D]
      rw [dsDot_add_smul y v s]
    rw [hfun]
    have h0 : HasDerivAt (fun s : ℝ => s * distSq v 0) (distSq v 0) t := by
      simpa using (hasDerivAt_id t).mul_const (distSq v 0)
    have hlin : HasDerivAt (fun s : ℝ => dsDot y v + s * distSq v 0) (distSq v 0) t :=
      h0.const_add (dsDot y v)
    exact hlin.const_mul ε
  have hE : HasDerivAt E (-(ε * dsDot (fun i : Fin d => y i + t * v i) v) * E t) t := by
    dsimp only [E]
    exact dsHasDerivAt_gaussVec ε y v t
  have hDE : HasDerivAt (fun s : ℝ => D s * E s)
      ((ε * distSq v 0) * E t + D t * (-(ε * dsDot (fun i : Fin d => y i + t * v i) v) * E t)) t :=
    hD.mul hE
  have hneg : HasDerivAt (fun s : ℝ => -(D s * E s))
      (-((ε * distSq v 0) * E t + D t * (-(ε * dsDot (fun i : Fin d => y i + t * v i) v) * E t))) t :=
    hDE.neg
  have hfun : (fun s : ℝ => -(ε * dsDot (fun i : Fin d => y i + s * v i) v) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0))
      = fun s : ℝ => -(D s * E s) := by
    funext s
    dsimp only [D, E]
    ring
  rw [hfun]
  convert hneg using 1
  dsimp only [D]
  ring

lemma dsDeriv2_prod_general (E u E' E'' u' u'' : ℝ → ℝ) (t : ℝ)
    (hE : ∀ s, HasDerivAt E (E' s) s)
    (hE' : HasDerivAt E' (E'' t) t)
    (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (u'' t) t) :
    deriv (deriv (fun s : ℝ => E s * u s)) t =
      E'' t * u t + 2 * E' t * u' t + E t * u'' t := by
  have hderiv_fun : deriv (fun s : ℝ => E s * u s) =
      fun s : ℝ => E' s * u s + E s * u' s := by
    funext s
    exact ((hE s).mul (hu s)).deriv
  rw [hderiv_fun]
  have h1 : HasDerivAt (fun s : ℝ => E' s * u s) (E'' t * u t + E' t * u' t) t :=
    hE'.mul (hu t)
  have h2 : HasDerivAt (fun s : ℝ => E s * u' s) (E' t * u' t + E t * u'' t) t :=
    (hE t).mul hu'
  have hsum := h1.add h2
  have hval : deriv (fun s : ℝ => E' s * u s + E s * u' s) t =
      (E'' t * u t + E' t * u' t) + (E' t * u' t + E t * u'' t) := hsum.deriv
  rw [hval]
  ring

lemma dsContDiff1_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hcast : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    have hnum : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    rw [hnum]
    exact hf
  have h := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞)) (f := f)).mp hcast
  exact h.2.2

lemma dsDeriv2_gaussVec_mul {d : ℕ} (ε : ℝ) (y v : Vec d) (u : ℝ → ℝ) (t : ℝ)
    (hC2u : ContDiff ℝ 2 u) :
    deriv (deriv (fun s : ℝ =>
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0) * u s)) t =
      (ε * (ε * (dsDot (fun i : Fin d => y i + t * v i) v) ^ 2 - distSq v 0) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0)) * u t +
      2 * (-(ε * dsDot (fun i : Fin d => y i + t * v i) v) *
        Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0)) * deriv u t +
      Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + t * v i) 0) * deriv (deriv u) t := by
  let E : ℝ → ℝ := fun s => Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0)
  let E' : ℝ → ℝ := fun s => -(ε * dsDot (fun i : Fin d => y i + s * v i) v) * E s
  let E'' : ℝ → ℝ := fun s => ε * (ε * (dsDot (fun i : Fin d => y i + s * v i) v) ^ 2 - distSq v 0) * E s
  have hE : ∀ s, HasDerivAt E (E' s) s := fun s => dsHasDerivAt_gaussVec ε y v s
  have hE' : HasDerivAt E' (E'' t) t := dsHasDerivAt_gaussVec' ε y v t
  have hu : ∀ s, HasDerivAt u (deriv u s) s :=
    fun s => (hC2u.differentiable (by norm_num) s).hasDerivAt
  have hu' : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    ((dsContDiff1_deriv_of_contDiff2 hC2u).differentiable (by norm_num) t).hasDerivAt
  have h := dsDeriv2_prod_general E u E' E'' (deriv u) (deriv (deriv u)) t hE hE' hu hu'
  have hfun : (fun s : ℝ =>
      Real.exp (-(ε / 2) * distSq (fun i : Fin d => y i + s * v i) 0) * u s)
      = fun s : ℝ => E s * u s := rfl
  rw [hfun, h]

end GmmDirectSum
