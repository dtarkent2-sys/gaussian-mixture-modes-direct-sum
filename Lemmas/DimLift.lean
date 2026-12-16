module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.StrongConcavity
public import Lemmas.StrongConcavityConverse
public import Lemmas.StrongMax
public import Lemmas.GmmRegularity

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

private def liftMat (d : ℕ) (P : Mat d) : Mat (d+1) :=
  Matrix.of fun i j =>
    if hi : i.val < d then
      if hj : j.val < d then P ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if _hj : j.val < d then 0 else 1

private lemma liftMat_symm {d : ℕ} {P : Mat d} (hs : ∀ i j, P i j = P j i) :
    ∀ i j, liftMat d P i j = liftMat d P j i := by
  intro i j
  unfold liftMat
  simp only [Matrix.of_apply]
  by_cases hi : i.val < d <;> by_cases hj : j.val < d <;> simp [hi, hj, hs]

private lemma quadForm_liftMat (d : ℕ) (P : Mat d) (v : Vec d) (w : ℝ) :
    quadForm (liftMat d P) (Fin.snoc v w) = quadForm P v + w ^ 2 := by
  unfold quadForm
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, liftMat, Matrix.of_apply,
    Fin.val_castSucc, Fin.val_last]
  have h1 : ∀ x : Fin d, x.val < d := fun x => x.isLt
  simp [h1]
  ring

private lemma finSumFinEquiv_symm_last (d : ℕ) :
    (finSumFinEquiv (m := d) (n := 1)).symm (Fin.last d) = Sum.inr 0 := by
  have h : (finSumFinEquiv (m := d) (n := 1)) (Sum.inr (0 : Fin 1)) = Fin.last d := by
    apply Fin.ext
    simp [finSumFinEquiv, Fin.last]
  rw [← h, Equiv.symm_apply_apply]

private lemma liftMat_eq_reindex (d : ℕ) (P : Mat d) :
    liftMat d P = Matrix.reindex (finSumFinEquiv (m := d) (n := 1))
      (finSumFinEquiv (m := d) (n := 1))
      (Matrix.fromBlocks P 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : ∀ x : Fin d, x.val < d := fun x => x.isLt
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_apply_castSucc]
      simp [liftMat, Matrix.fromBlocks_apply₁₁, Fin.val_castSucc, h1]
    · rw [finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]
      simp [liftMat, Matrix.fromBlocks_apply₁₂, Fin.val_castSucc, Fin.val_last, h1]
  · rw [finSumFinEquiv_symm_last]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rw [finSumFinEquiv_symm_apply_castSucc]
      simp [liftMat, Matrix.fromBlocks_apply₂₁, Fin.val_castSucc, Fin.val_last, h1]
    · rw [finSumFinEquiv_symm_last]
      simp [liftMat, Matrix.fromBlocks_apply₂₂, Fin.val_last]

private lemma liftMat_det (d : ℕ) (P : Mat d) : (liftMat d P).det = P.det := by
  rw [liftMat_eq_reindex]
  rw [Matrix.det_reindex_self]
  rw [Matrix.det_fromBlocks_zero₂₁]
  simp

private lemma quadForm_nonneg {d : ℕ} (P : PosDefMat d) (v : Vec d) :
    0 ≤ quadForm P.mat v := by
  by_cases h : ∃ i, v i ≠ 0
  · exact (P.pos v h).le
  · have hzero : ∀ i, v i = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    have h0 : quadForm P.mat v = 0 := by
      unfold quadForm
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      simp [hzero i]
    rw [h0]

private lemma snoc_eta {d : ℕ} (v : Vec (d+1)) :
    v = Fin.snoc (fun i : Fin d => v i.castSucc) (v (Fin.last d)) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

private def liftPosDef (d : ℕ) (P : PosDefMat d) : PosDefMat (d+1) where
  mat := liftMat d P.mat
  symm := liftMat_symm P.symm
  pos := by
    intro v hv
    have hsplit : quadForm (liftMat d P.mat) v =
        quadForm P.mat (fun i : Fin d => v i.castSucc) + (v (Fin.last d)) ^ 2 := by
      conv_lhs => rw [snoc_eta v]
      exact quadForm_liftMat d P.mat (fun i : Fin d => v i.castSucc) (v (Fin.last d))
    rw [hsplit]
    by_cases hl : v (Fin.last d) = 0
    · have hne : ∃ i : Fin d, v i.castSucc ≠ 0 := by
        rcases hv with ⟨i, hi⟩
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact ⟨j, hi⟩
        · exact absurd hl hi
      have hpos := P.pos (fun i : Fin d => v i.castSucc) hne
      have hzero : (v (Fin.last d)) ^ 2 = 0 := by simp [hl]
      linarith
    · have hsq : 0 < (v (Fin.last d)) ^ 2 := by
        have h' : v (Fin.last d) * v (Fin.last d) > 0 := mul_self_pos.mpr hl
        simpa [sq] using h'
      have hnonneg := quadForm_nonneg P (fun i : Fin d => v i.castSucc)
      linarith
  det_pos := by
    rw [liftMat_det]
    exact P.det_pos

private noncomputable def liftGMM {d k : ℕ} (M : EqualWeightGMM d k) :
    EqualWeightGMM (d+1) k where
  mean := fun i => Fin.snoc (M.mean i) 0
  prec := fun i => liftPosDef d (M.prec i)

private lemma snoc_sub {d : ℕ} (x y : Vec d) (z w : ℝ) :
    (fun i : Fin (d+1) => (Fin.snoc x z : Vec (d+1)) i - (Fin.snoc y w : Vec (d+1)) i) =
      (Fin.snoc (fun i : Fin d => x i - y i) (z - w) : Vec (d+1)) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

private lemma density_coeff_lift (d k : ℕ) (hk : 0 < k) :
    ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ (d+1)))⁻¹ =
      (1 / Real.sqrt (2 * Real.pi)) * ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hkB : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpow : (2 * Real.pi) ^ (d+1) = (2 * Real.pi) ^ d * (2 * Real.pi) := by rw [pow_succ]
  rw [hpow, Real.sqrt_mul (pow_nonneg h2pi.le d) (2 * Real.pi)]
  have hApos : (0 : ℝ) < (k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d) :=
    mul_pos hkB (Real.sqrt_pos.mpr (pow_pos h2pi d))
  have hBpos : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
  have hden : ((k : ℝ) * (Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt (2 * Real.pi))) ≠ 0 := by positivity
  field_simp [hden, hBpos.ne', hApos.ne']

private lemma gmmDensity_liftGMM {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (x : Vec d) (z : ℝ) :
    gmmDensity (liftGMM M) (Fin.snoc x z) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) * gmmDensity M x := by
  have hq : ∀ i : Fin k,
      quadForm (((liftGMM M).prec i).mat)
        (fun j : Fin (d+1) => ((Fin.snoc x z : Vec (d+1)) j) - (liftGMM M).mean i j)
      = quadForm (M.prec i).mat (fun j : Fin d => x j - M.mean i j) + z ^ 2 := by
    intro i
    have hmat : (((liftGMM M).prec i).mat) = liftMat d (M.prec i).mat := rfl
    have hmean : (liftGMM M).mean i = (Fin.snoc (M.mean i) (0 : ℝ) : Vec (d+1)) := rfl
    rw [hmat, hmean, snoc_sub, quadForm_liftMat]
    ring
  have hdet : ∀ i : Fin k,
      (((liftGMM M).prec i).mat).det = (M.prec i).mat.det := by
    intro i
    exact liftMat_det d (M.prec i).mat
  unfold gmmDensity
  rw [density_coeff_lift d k hk]
  have hterm : ∀ i : Fin k,
      Real.sqrt ((((liftGMM M).prec i).mat).det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (((liftGMM M).prec i).mat)
          (fun j : Fin (d+1) => ((Fin.snoc x z : Vec (d+1)) j) - (liftGMM M).mean i j))
      = Real.exp (-(z ^ 2) / 2) *
        (Real.sqrt ((M.prec i).mat.det) *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => x j - M.mean i j))) := by
    intro i
    rw [hdet i, hq i]
    rw [show -(1 / 2 : ℝ) * (quadForm (M.prec i).mat (fun j : Fin d => x j - M.mean i j) + z ^ 2)
        = (-(z ^ 2) / 2) + -(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => x j - M.mean i j) by ring]
    rw [Real.exp_add]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  ring

private noncomputable def bilin {d : ℕ} (P : Mat d) (u v : Vec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * P i j * v j

private lemma bilin_comm {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i) (u v : Vec d) :
    bilin P u v = bilin P v u := by
  unfold bilin
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs i j]
  ring

private lemma quadForm_add_smul {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i)
    (y v : Vec d) (t : ℝ) :
    quadForm P (fun i => y i + t * v i) =
      quadForm P y + 2 * t * bilin P y v + t ^ 2 * quadForm P v := by
  unfold quadForm bilin
  have hterm : ∀ i j : Fin d,
      (y i + t * v i) * P i j * (y j + t * v j) =
        y i * P i j * y j + t * (v i * P i j * y j) + t * (y i * P i j * v j)
          + t ^ 2 * (v i * P i j * v j) := by
    intro i j
    ring
  have hL : (∑ i : Fin d, ∑ j : Fin d,
        (y i + t * v i) * P i j * (y j + t * v j)) =
      (∑ i : Fin d, ∑ j : Fin d, y i * P i j * y j)
        + t * (∑ i : Fin d, ∑ j : Fin d, v i * P i j * y j)
        + t * (∑ i : Fin d, ∑ j : Fin d, y i * P i j * v j)
        + t ^ 2 * (∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j) := by
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hS : (∑ i : Fin d, ∑ j : Fin d, v i * P i j * y j) =
      (∑ i : Fin d, ∑ j : Fin d, y i * P i j * v j) := bilin_comm P hs v y
  rw [hL, hS]
  ring

private lemma hasDerivAt_quad_poly (A B C t : ℝ) :
    HasDerivAt (fun s : ℝ => A + 2 * s * B + s ^ 2 * C) (2 * B + 2 * t * C) t := by
  have h1 : HasDerivAt (fun s : ℝ => s * B) B t := by
    simpa using (hasDerivAt_id t).mul_const B
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * C) (2 * t * C) t := by
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    simpa using hsq.mul_const C
  have hsum : HasDerivAt (fun s : ℝ => (A + 2 * (s * B)) + s ^ 2 * C) (2 * B + 2 * t * C) t :=
    ((h1.const_mul 2).const_add A).add h2
  have hfun : (fun s : ℝ => A + 2 * s * B + s ^ 2 * C)
      = fun s : ℝ => (A + 2 * (s * B)) + s ^ 2 * C := by
    funext s
    ring
  rw [hfun]
  exact hsum

private lemma hasDerivAt_exp_quadForm_seg {d : ℕ} (P : Mat d) (hs : ∀ i j, P i j = P j i)
    (y v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + s * v i)))
      (Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + t * v i)) *
        (-(bilin P (fun i => y i + t * v i) v))) t := by
  have hqfun : (fun s : ℝ => quadForm P (fun i => y i + s * v i)) =
      fun s : ℝ => quadForm P y + 2 * s * bilin P y v + s ^ 2 * quadForm P v := by
    funext s
    exact quadForm_add_smul P hs y v s
  have hinner : HasDerivAt
      (fun s : ℝ => -(1 / 2 : ℝ) * (quadForm P y + 2 * s * bilin P y v + s ^ 2 * quadForm P v))
      (-(bilin P y v + t * quadForm P v)) t := by
    have h0 := hasDerivAt_quad_poly (quadForm P y) (bilin P y v) (quadForm P v) t
    have h1 := h0.const_mul (-(1 / 2 : ℝ))
    convert h1 using 1
    ring
  have hexp := hinner.exp
  have heq : (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + s * v i)))
      = fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (quadForm P y + 2 * s * bilin P y v + s ^ 2 * quadForm P v)) := by
    funext s
    rw [congrFun hqfun s]
  have hbil : bilin P (fun i => y i + t * v i) v = bilin P y v + t * quadForm P v := by
    unfold bilin quadForm
    have hterm : ∀ i j : Fin d,
        (y i + t * v i) * P i j * v j =
          y i * P i j * v j + t * (v i * P i j * v j) := by
      intro i j
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hderiv_eq : Real.exp (-(1 / 2 : ℝ) * (quadForm P y + 2 * t * bilin P y v + t ^ 2 * quadForm P v)) *
      (-(bilin P y v + t * quadForm P v)) =
      Real.exp (-(1 / 2 : ℝ) * quadForm P (fun i => y i + t * v i)) *
        (-(bilin P (fun i => y i + t * v i) v)) := by
    rw [congrFun hqfun t, hbil]
  rw [heq, ← hderiv_eq]
  exact hexp

private lemma gmmDensity_seg_hasDerivAt {d k : ℕ} (M : EqualWeightGMM d k)
    (a v : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gmmDensity M (fun j => a j + s * v j))
      (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
        ∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))) t := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin k,
      Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j)))
      (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hy : (fun s : ℝ => quadForm (M.prec i).mat (fun j => a j + s * v j - M.mean i j))
        = fun s : ℝ => quadForm (M.prec i).mat (fun j => (a j - M.mean i j) + s * v j) := by
      funext s
      congr 1
      funext j
      ring
    have hbase := hasDerivAt_exp_quadForm_seg (M.prec i).mat (M.prec i).symm
      (fun j : Fin d => a j - M.mean i j) v t
    have hfun : (fun s : ℝ => Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j)))
        = fun s : ℝ => Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => (a j - M.mean i j) + s * v j)) := by
      funext s
      rw [congrFun hy s]
    rw [hfun]
    exact hbase.const_mul (Real.sqrt ((M.prec i).mat.det))
  have hfun2 : (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) =
      fun s : ℝ => (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
        ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j => a j + s * v j - M.mean i j)) := by
    funext s
    rfl
  rw [hfun2]
  exact hsum.const_mul (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹)

private noncomputable def vecNorm {d : ℕ} (v : Vec d) : ℝ := Real.sqrt (distSq v 0)

private noncomputable def matAbsSum {d : ℕ} (P : Mat d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |P i j|

private lemma matAbsSum_nonneg {d : ℕ} (P : Mat d) : 0 ≤ matAbsSum P := by
  unfold matAbsSum
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact abs_nonneg _

private lemma vecNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

private lemma abs_coord_le_vecNorm {d : ℕ} (v : Vec d) (i : Fin d) :
    |v i| ≤ vecNorm v := by
  unfold vecNorm
  have hsq : (|v i|) ^ 2 ≤ distSq v 0 := by
    have hterm : (|v i|) ^ 2 = (v i - 0) ^ 2 := by rw [sq_abs]; simp
    rw [hterm]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j - 0)) (Finset.mem_univ i)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg (v i))] at h

private lemma vecNorm_le_of_distSq_le_sq {d : ℕ} (v : Vec d) {R : ℝ}
    (hv : distSq v 0 ≤ R ^ 2) (hR : 0 ≤ R) : vecNorm v ≤ R := by
  unfold vecNorm
  calc Real.sqrt (distSq v 0) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hv
    _ = R := Real.sqrt_sq hR

private noncomputable def ballR {d : ℕ} (p : Vec d) (r : ℝ) : ℝ :=
  Real.sqrt (2 * distSq p 0 + 2 * r ^ 2)

private lemma ballR_nonneg {d : ℕ} (p : Vec d) (r : ℝ) : 0 ≤ ballR p r :=
  Real.sqrt_nonneg _

private lemma distSq_zero_le_ballR_sq {d : ℕ} (p : Vec d) (r : ℝ) (x : Vec d)
    (hx : distSq x p ≤ r ^ 2) : distSq x 0 ≤ (ballR p r) ^ 2 := by
  have hS : 0 ≤ 2 * distSq p 0 + 2 * r ^ 2 := by
    have := distSq_nonneg p (0 : Vec d); positivity
  rw [ballR, Real.sq_sqrt hS]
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
  have hx2 : 2 * distSq x p ≤ 2 * r ^ 2 := by
    nlinarith [hx]
  have hpnonneg : 0 ≤ 2 * distSq p 0 := by
    have := distSq_nonneg p (0 : Vec d); linarith
  linarith [hsum, hsplit, hx2]

private lemma abs_coord_sub_le {d : ℕ} (x μ : Vec d) (R : ℝ) (i : Fin d)
    (hx : distSq x 0 ≤ R ^ 2) (hR : 0 ≤ R) :
    |x i - μ i| ≤ R + vecNorm μ := by
  have hxi : |x i| ≤ R := (abs_coord_le_vecNorm x i).trans (vecNorm_le_of_distSq_le_sq x hx hR)
  have hμi : |μ i| ≤ vecNorm μ := abs_coord_le_vecNorm μ i
  calc |x i - μ i| = |x i + (-μ i)| := by ring_nf
    _ ≤ |x i| + |-μ i| := abs_add_le _ _
    _ = |x i| + |μ i| := by rw [abs_neg]
    _ ≤ R + vecNorm μ := add_le_add hxi hμi

private lemma abs_bilin_le {d : ℕ} (P : Mat d) (x μ v : Vec d) (R : ℝ)
    (hx : distSq x 0 ≤ R ^ 2) (hR : 0 ≤ R) :
    |bilin P (fun i => x i - μ i) v| ≤ matAbsSum P * (R + vecNorm μ) * vecNorm v := by
  unfold bilin matAbsSum
  have hw : ∀ i : Fin d, |x i - μ i| ≤ R + vecNorm μ :=
    fun i => abs_coord_sub_le x μ R i hx hR
  have hv : ∀ j : Fin d, |v j| ≤ vecNorm v := fun j => abs_coord_le_vecNorm v j
  have hstep1 : |∑ i : Fin d, ∑ j : Fin d, (x i - μ i) * P i j * v j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, |(x i - μ i) * P i j * v j| :=
    (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin d))).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have hstep2 : ∑ i : Fin d, ∑ j : Fin d, |(x i - μ i) * P i j * v j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, (R + vecNorm μ) * |P i j| * vecNorm v := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul]
    have hP : 0 ≤ |P i j| := abs_nonneg _
    have hwpos : 0 ≤ R + vecNorm μ := add_nonneg hR (vecNorm_nonneg μ)
    have hprod1 : |x i - μ i| * (|P i j| * |v j|) ≤ (R + vecNorm μ) * (|P i j| * |v j|) :=
      mul_le_mul_of_nonneg_right (hw i) (mul_nonneg hP (abs_nonneg _))
    have hprod2 : (R + vecNorm μ) * (|P i j| * |v j|) ≤ (R + vecNorm μ) * (|P i j| * vecNorm v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv j) hP) hwpos
    calc |x i - μ i| * |P i j| * |v j|
        = |x i - μ i| * (|P i j| * |v j|) := by ring
      _ ≤ (R + vecNorm μ) * (|P i j| * vecNorm v) := hprod1.trans hprod2
      _ = (R + vecNorm μ) * |P i j| * vecNorm v := by ring
  have hsumfactor : (∑ i : Fin d, ∑ j : Fin d, (R + vecNorm μ) * |P i j| * vecNorm v)
      = (∑ i : Fin d, ∑ j : Fin d, |P i j|) * (R + vecNorm μ) * vecNorm v := by
    rw [show (∑ i : Fin d, ∑ j : Fin d, |P i j|) * (R + vecNorm μ) * vecNorm v
        = (∑ i : Fin d, ∑ j : Fin d, |P i j|) * ((R + vecNorm μ) * vecNorm v) by ring]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [← hsumfactor]
  exact hstep1.trans hstep2

private noncomputable def segDerivBound {d k : ℕ} (M : EqualWeightGMM d k) (R : ℝ) : ℝ :=
  (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
    ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
      (R + vecNorm (M.mean i))

private lemma segDerivBound_nonneg {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ segDerivBound M R := by
  unfold segDerivBound
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hCpos : (0 : ℝ) < ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := by
    have hsqrt : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) :=
      Real.sqrt_pos.mpr (pow_pos h2pi d)
    exact inv_pos.mpr (mul_pos hkR hsqrt)
  apply mul_nonneg hCpos.le
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg
  · apply mul_nonneg (Real.sqrt_pos.mpr (M.prec i).det_pos).le (matAbsSum_nonneg _)
  · exact add_nonneg hR (vecNorm_nonneg _)

private lemma gmmDensity_seg_deriv_bound {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (a v : Vec d) (R : ℝ) (hR : 0 ≤ R) (t : ℝ)
    (hx : distSq (fun j => a j + t * v j) 0 ≤ R ^ 2) :
    |deriv (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) t| ≤
      segDerivBound M R * vecNorm v := by
  have hder := gmmDensity_seg_hasDerivAt M a v t
  rw [hder.deriv]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hCpos : (0 : ℝ) < ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ := by
    have hsqrt : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) :=
      Real.sqrt_pos.mpr (pow_pos h2pi d)
    exact inv_pos.mpr (mul_pos hkR hsqrt)
  rw [abs_mul, abs_of_nonneg hCpos.le]
  have hterm : ∀ i : Fin k,
      |Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))| ≤
      Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
        (R + vecNorm (M.mean i)) * vecNorm v := by
    intro i
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((M.prec i).mat.det) :=
      (Real.sqrt_pos.mpr (M.prec i).det_pos).le
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
        (fun j : Fin d => (a j - M.mean i j) + t * v j)) := Real.exp_pos _
    have hQ : 0 ≤ quadForm (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) :=
      quadForm_nonneg (M.prec i) _
    have hExpLe : Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
        (fun j : Fin d => (a j - M.mean i j) + t * v j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hbil_i : |bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v| ≤
        matAbsSum (M.prec i).mat * (R + vecNorm (M.mean i)) * vecNorm v := by
      have hfun : (fun j : Fin d => (a j - M.mean i j) + t * v j)
          = (fun j : Fin d => (a j + t * v j) - M.mean i j) := by
        funext j
        ring
      rw [hfun]
      exact abs_bilin_le (M.prec i).mat (fun j => a j + t * v j) (M.mean i) v R hx hR
    calc |Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))|
        = Real.sqrt ((M.prec i).mat.det) *
            (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
              |bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v|) := by
          rw [abs_mul, abs_of_nonneg hsqrt_nonneg, abs_mul, abs_of_pos hexp_pos, abs_neg]
      _ ≤ Real.sqrt ((M.prec i).mat.det) *
            (1 * (matAbsSum (M.prec i).mat * (R + vecNorm (M.mean i)) * vecNorm v)) := by
          apply mul_le_mul_of_nonneg_left _ hsqrt_nonneg
          apply mul_le_mul hExpLe hbil_i (abs_nonneg _) (by linarith)
      _ = Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
            (R + vecNorm (M.mean i)) * vecNorm v := by ring
  have hsum_bound : |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
        (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
          (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
      ≤ ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
        (R + vecNorm (M.mean i)) * vecNorm v := by
    calc |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
        ≤ ∑ i : Fin k, |Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hfactor : (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
        (R + vecNorm (M.mean i)) * vecNorm v)
      = (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
          (R + vecNorm (M.mean i))) * vecNorm v := by
    rw [Finset.sum_mul]
  calc (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
        |∑ i : Fin k, (Real.sqrt ((M.prec i).mat.det) *
          (Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
              (fun j : Fin d => (a j - M.mean i j) + t * v j)) *
            (-(bilin (M.prec i).mat (fun j : Fin d => (a j - M.mean i j) + t * v j) v))))|
      ≤ (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
          (∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) * matAbsSum (M.prec i).mat *
            (R + vecNorm (M.mean i)) * vecNorm v) :=
        mul_le_mul_of_nonneg_left hsum_bound hCpos.le
    _ = segDerivBound M R * vecNorm v := by
        unfold segDerivBound
        rw [hfactor]
        ring

private lemma gmmDensity_seg_contDiff2 {d k : ℕ} (M : EqualWeightGMM d k) (a v : Vec d) :
    ContDiff ℝ 2 (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) := by
  have hterm : ∀ i : Fin k, ContDiff ℝ 2 (fun s : ℝ =>
      Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j))) := by
    intro i
    let y : Vec d := fun j => a j - M.mean i j
    have hpoly : ContDiff ℝ 2 (fun s : ℝ => quadForm (M.prec i).mat
        (fun j => y j + s * v j)) := by
      have heq : (fun s : ℝ => quadForm (M.prec i).mat (fun j => y j + s * v j)) =
          fun s : ℝ => quadForm (M.prec i).mat y + 2 * s * bilin (M.prec i).mat y v
            + s ^ 2 * quadForm (M.prec i).mat v := by
        funext s
        exact quadForm_add_smul (M.prec i).mat (M.prec i).symm y v s
      rw [heq]
      fun_prop
    have hquadfun : (fun s : ℝ => quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j))
        = fun s : ℝ => quadForm (M.prec i).mat (fun j => y j + s * v j) := by
      funext s
      congr 1
      funext j
      ring
    have hinner : ContDiff ℝ 2 (fun s : ℝ => -(1 / 2 : ℝ) *
        quadForm (M.prec i).mat (fun j => a j + s * v j - M.mean i j)) := by
      have hinnerfun : (fun s : ℝ => -(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j => a j + s * v j - M.mean i j))
          = fun s : ℝ => -(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => y j + s * v j) := by
        funext s
        rw [congrFun hquadfun s]
      rw [hinnerfun]
      exact contDiff_const.mul hpoly
    have hexp := ContDiff.exp hinner
    exact contDiff_const.mul hexp
  have hsum : ContDiff ℝ 2 (fun s : ℝ => ∑ i : Fin k,
      Real.sqrt ((M.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
          (fun j => a j + s * v j - M.mean i j))) :=
    ContDiff.sum (fun i _ => hterm i)
  have hfin : (fun s : ℝ => gmmDensity M (fun j => a j + s * v j)) =
      fun s : ℝ => (((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹) *
        ∑ i : Fin k, Real.sqrt ((M.prec i).mat.det) *
          Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat
            (fun j => a j + s * v j - M.mean i j)) := by
    funext s
    rfl
  rw [hfin]
  exact contDiff_const.mul hsum

private noncomputable def gaussE (z0 w : ℝ) (s : ℝ) : ℝ :=
  Real.exp (-((z0 + s * w) ^ 2) / 2)

private lemma hasDerivAt_gauss_point (y : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2))
      (-y * Real.exp (-(y ^ 2) / 2)) y := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y)
  have harg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-y) y := by
    have h : HasDerivAt (fun y : ℝ => -(1 / 2 : ℝ) * y ^ 2) (-(1 / 2 : ℝ) * (2 * y)) y :=
      hsq.const_mul (-(1 / 2 : ℝ))
    convert h using 1
    · ext z
      ring
    · ring
  have he := harg.exp
  convert he using 1
  ring

private lemma hasDerivAt_gaussE (z0 w s : ℝ) :
    HasDerivAt (gaussE z0 w) (-((z0 + s * w) * w) * gaussE z0 w s) s := by
  have hz : HasDerivAt (fun x : ℝ => z0 + x * w) w s := by
    have h0 : HasDerivAt (fun x : ℝ => x * w) w s := by
      simpa using (hasDerivAt_id s).mul_const w
    simpa using h0.const_add z0
  have hcomp := (hasDerivAt_gauss_point (z0 + s * w)).comp s hz
  have hfun : gaussE z0 w = (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) ∘ (fun x : ℝ => z0 + x * w) := by
    funext x
    simp [gaussE]
  rw [hfun]
  convert hcomp using 1
  simp
  ring

private lemma hasDerivAt_gaussE' (z0 w s : ℝ) :
    HasDerivAt (fun x : ℝ => -((z0 + x * w) * w) * gaussE z0 w x)
      (((z0 + s * w) ^ 2 - 1) * w ^ 2 * gaussE z0 w s) s := by
  have hz : HasDerivAt (fun x : ℝ => z0 + x * w) w s := by
    have h0 : HasDerivAt (fun x : ℝ => x * w) w s := by
      simpa using (hasDerivAt_id s).mul_const w
    simpa using h0.const_add z0
  have hZE : HasDerivAt (fun x : ℝ => (z0 + x * w) * gaussE z0 w x)
      (w * gaussE z0 w s + (z0 + s * w) * (-((z0 + s * w) * w) * gaussE z0 w s)) s :=
    hz.mul (hasDerivAt_gaussE z0 w s)
  have hprod := hZE.const_mul (-(w))
  convert hprod using 1
  · funext x
    ring
  · ring

private lemma deriv2_prod_general (E u E' E'' u' u'' : ℝ → ℝ) (t : ℝ)
    (hE : ∀ s, HasDerivAt E (E' s) s)
    (hE' : HasDerivAt E' (E'' t) t)
    (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (u'' t) t) :
    deriv (deriv (fun s : ℝ => E s * u s)) t =
      E'' t * u t + 2 * E' t * u' t + E t * u'' t := by
  have hderiv_fun : deriv (fun s : ℝ => E s * u s) =
      fun s : ℝ => E' s * u s + E s * u' s := by
    funext s
    exact (hE s).mul (hu s) |>.deriv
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

private lemma contDiff1_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have hcast : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    have hnum : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
    rw [hnum]
    exact hf
  have h := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞)) (f := f)).mp hcast
  exact h.2.2

private lemma deriv2_const_gauss_prod (c z0 w : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hC2u : ContDiff ℝ 2 u) :
    deriv (deriv (fun s : ℝ => c * gaussE z0 w s * u s)) t =
      c * (((z0 + t * w) ^ 2 - 1) * w ^ 2 * gaussE z0 w t * u t
        + 2 * (-((z0 + t * w) * w) * gaussE z0 w t) * deriv u t
        + gaussE z0 w t * deriv (deriv u) t) := by
  let E : ℝ → ℝ := gaussE z0 w
  let E' : ℝ → ℝ := fun s => -((z0 + s * w) * w) * gaussE z0 w s
  let E'' : ℝ → ℝ := fun s => ((z0 + s * w) ^ 2 - 1) * w ^ 2 * gaussE z0 w s
  let Etilde : ℝ → ℝ := fun s => c * E s
  let Etilde' : ℝ → ℝ := fun s => c * E' s
  let Etilde'' : ℝ → ℝ := fun s => c * E'' s
  have hE : ∀ s, HasDerivAt Etilde (Etilde' s) s := fun s =>
    (hasDerivAt_gaussE z0 w s).const_mul c
  have hE' : HasDerivAt Etilde' (Etilde'' t) t :=
    (hasDerivAt_gaussE' z0 w t).const_mul c
  have hu : ∀ s, HasDerivAt u (deriv u s) s :=
    fun s => (hC2u.differentiable (by norm_num) s).hasDerivAt
  have hu' : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    ((contDiff1_deriv_of_contDiff2 hC2u).differentiable (by norm_num) t).hasDerivAt
  have h := deriv2_prod_general Etilde u Etilde' Etilde'' (deriv u) (deriv (deriv u)) t hE hE' hu hu'
  have hfun : (fun s : ℝ => c * gaussE z0 w s * u s) = fun s => Etilde s * u s := rfl
  rw [hfun, h]
  simp only [Etilde'', Etilde', Etilde, E'', E', E]
  ring

private lemma distSq_snoc {d : ℕ} (x p : Vec d) (z w : ℝ) :
    distSq (Fin.snoc x z : Vec (d+1)) (Fin.snoc p w : Vec (d+1)) =
      distSq x p + (z - w) ^ 2 := by
  unfold distSq
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma distSq_affine {d : ℕ} (x₀ a b : Vec d) (t : ℝ) :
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

private lemma distSq_seg_le {d : ℕ} (x₀ a b : Vec d) {R t : ℝ}
    (ha : distSq a x₀ ≤ R ^ 2) (hb : distSq b x₀ ≤ R ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    distSq (fun i : Fin d => a i + t * (b i - a i)) x₀ ≤ R ^ 2 := by
  rw [distSq_affine]
  have h1 : (1 - t) * distSq a x₀ ≤ (1 - t) * R ^ 2 :=
    mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 : t * distSq b x₀ ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left hb ht0
  have hsum : (1 - t) * R ^ 2 + t * R ^ 2 = R ^ 2 := by ring
  have hnonneg : 0 ≤ t * (1 - t) * distSq a b :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (distSq_nonneg a b)
  linarith

private lemma distSq_sub_self {d : ℕ} (x p : Vec d) :
    distSq (fun i => x i - p i) (0 : Vec d) = distSq x p := by
  unfold distSq
  simp

private lemma distSq_comm {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma snoc_seg {d : ℕ} (ax bx : Vec d) (za zb t : ℝ) :
    (fun i : Fin (d+1) => (Fin.snoc ax za : Vec (d+1)) i +
        t * ((Fin.snoc bx zb : Vec (d+1)) i - (Fin.snoc ax za : Vec (d+1)) i))
      = (Fin.snoc (fun j : Fin d => ax j + t * (bx j - ax j)) (za + t * (zb - za)) : Vec (d+1)) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

private lemma young_bound {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    2 * a * b ≤ (c / 2) * a ^ 2 + (2 / c) * b ^ 2 := by
  have hcne : c ≠ 0 := hc.ne'
  field_simp [hcne]
  nlinarith [sq_nonneg (c * a - 2 * b)]

private lemma young_scale_bound {c m0 L rt w : ℝ} (hc : 0 < c) (hm0 : 0 < m0)
    (hL : 0 ≤ L)
    (hrt_sq : rt ^ 2 ≤ c * m0 / (8 * (L + 1) ^ 2)) :
    (2 / c) * (rt * L * w) ^ 2 ≤ (m0 / 4) * w ^ 2 := by
  have hL1 : 0 < L + 1 := by linarith
  have hLsq : L ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have hdenpos : 0 < 8 * (L + 1) ^ 2 := by positivity
  have hrtL : rt ^ 2 * L ^ 2 ≤ c * m0 / 8 := by
    have h1 : rt ^ 2 * L ^ 2 ≤ (c * m0 / (8 * (L + 1) ^ 2)) * (L + 1) ^ 2 :=
      mul_le_mul hrt_sq hLsq (sq_nonneg L) (by positivity)
    have h2 : (c * m0 / (8 * (L + 1) ^ 2)) * (L + 1) ^ 2 = c * m0 / 8 := by
      field_simp [hdenpos.ne']
    rwa [h2] at h1
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hcne : c ≠ 0 := hc.ne'
  have hmul : (2 / c) * (rt ^ 2 * L ^ 2) * w ^ 2 ≤ (2 / c) * (c * m0 / 8) * w ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hw2
    apply mul_le_mul_of_nonneg_left hrtL
    positivity
  have hleft : (2 / c) * (rt * L * w) ^ 2 = (2 / c) * (rt ^ 2 * L ^ 2) * w ^ 2 := by ring
  have hright : (2 / c) * (c * m0 / 8) * w ^ 2 = (m0 / 4) * w ^ 2 := by
    field_simp [hcne]
    ring
  rw [hleft, ← hright]
  exact hmul

private lemma cross_term_bound {c m0 L rt w D zt u' : ℝ}
    (hc : 0 < c) (hm0 : 0 < m0) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hrt_sq : rt ^ 2 ≤ c * m0 / (8 * (L + 1) ^ 2))
    (hzt : |zt| ≤ rt) (hu' : |u'| ≤ L * Real.sqrt D) :
    2 * |zt| * |w| * |u'| ≤ (c / 2) * D + (m0 / 4) * w ^ 2 := by
  have hw_nonneg : 0 ≤ |w| := abs_nonneg w
  have hsqrt_nonneg : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hrt_nonneg : 0 ≤ rt := (abs_nonneg zt).trans hzt
  have hstep1 : |zt| * |w| ≤ rt * |w| :=
    mul_le_mul hzt (le_refl |w|) hw_nonneg hrt_nonneg
  have hstep2 : |zt| * |w| * |u'| ≤ rt * |w| * (L * Real.sqrt D) :=
    mul_le_mul hstep1 hu' (abs_nonneg u') (mul_nonneg hrt_nonneg hw_nonneg)
  have hstep3 : 2 * |zt| * |w| * |u'| ≤ 2 * (rt * |w| * (L * Real.sqrt D)) := by
    nlinarith [hstep2]
  have hstep4 : 2 * (rt * |w| * (L * Real.sqrt D)) =
      2 * Real.sqrt D * (rt * L * |w|) := by ring
  have hyoung := young_bound hc (Real.sqrt D) (rt * L * |w|)
  have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  have hscale := young_scale_bound hc hm0 hL (w := w) hrt_sq
  have hscale' : (2 / c) * (rt * L * |w|) ^ 2 ≤ (m0 / 4) * w ^ 2 := by
    have hsqabs : |w| ^ 2 = w ^ 2 := by rw [sq_abs]
    have habs : (rt * L * |w|) ^ 2 = (rt * L * w) ^ 2 := by
      calc (rt * L * |w|) ^ 2 = (rt * L) ^ 2 * |w| ^ 2 := by ring
        _ = (rt * L) ^ 2 * w ^ 2 := by rw [hsqabs]
        _ = (rt * L * w) ^ 2 := by ring
    rwa [habs]
  calc 2 * |zt| * |w| * |u'| ≤ 2 * Real.sqrt D * (rt * L * |w|) :=
        le_trans hstep3 (le_of_eq hstep4)
    _ ≤ (c / 2) * (Real.sqrt D) ^ 2 + (2 / c) * (rt * L * |w|) ^ 2 := hyoung
    _ ≤ (c / 2) * D + (m0 / 4) * w ^ 2 := by
        rw [hsq]
        exact add_le_add (le_refl _) hscale'

private lemma bracket_bound {E u u' u'' zt w c m0 D : ℝ}
    (hEpos : 0 < E) (hEge : 7 / 8 ≤ E)
    (hzt2 : zt ^ 2 ≤ 1 / 4) (hD : 0 ≤ D)
    (hu : m0 ≤ u) (hm0 : 0 < m0) (hc : 0 < c)
    (hu'' : u'' ≤ -c * D)
    (hcross : 2 * |zt| * |w| * |u'| ≤ (c / 2) * D + (m0 / 4) * w ^ 2) :
    ((zt ^ 2 - 1) * w ^ 2 * E * u + 2 * (-((zt * w) * E)) * u' + E * u'')
      ≤ -(7 / 16) * min c m0 * (D + w ^ 2) := by
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hu_nonneg : 0 ≤ u := le_trans hm0.le hu
  have hwE_u_nonneg : 0 ≤ w ^ 2 * E * u :=
    mul_nonneg (mul_nonneg hw2 hEpos.le) hu_nonneg
  have hzt_le : zt ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by linarith
  have h1 : (zt ^ 2 - 1) * (w ^ 2 * E * u) ≤ (-(3 / 4 : ℝ)) * (w ^ 2 * E * u) :=
    mul_le_mul_of_nonneg_right hzt_le hwE_u_nonneg
  have hstep1 : (zt ^ 2 - 1) * w ^ 2 * E * u ≤ (-(3 / 4 : ℝ)) * w ^ 2 * E * u := by
    calc (zt ^ 2 - 1) * w ^ 2 * E * u = (zt ^ 2 - 1) * (w ^ 2 * E * u) := by ring
      _ ≤ (-(3 / 4 : ℝ)) * (w ^ 2 * E * u) := h1
      _ = (-(3 / 4 : ℝ)) * w ^ 2 * E * u := by ring
  have hcneg : (-(3 / 4 : ℝ)) * w ^ 2 * E ≤ 0 := by nlinarith [hw2, hEpos]
  have h2 : (-(3 / 4 : ℝ)) * w ^ 2 * E * u ≤ (-(3 / 4 : ℝ)) * w ^ 2 * E * m0 :=
    mul_le_mul_of_nonpos_left hu hcneg
  have hterm1 : (zt ^ 2 - 1) * w ^ 2 * E * u ≤ E * (-(3 / 4) * m0 * w ^ 2) := by
    have h := hstep1.trans h2
    nlinarith [h]
  have htri : -(zt * w * u') ≤ |zt| * |w| * |u'| := by
    have h := neg_le_abs (zt * w * u')
    rwa [abs_mul, abs_mul] at h
  have hcross_abs : 2 * (-((zt * w) * E)) * u' ≤ E * (2 * |zt| * |w| * |u'|) := by
    have h2E : 0 < 2 * E := by positivity
    have hmul := mul_le_mul_of_nonneg_left htri h2E.le
    nlinarith [hmul]
  have hcross_le : E * (2 * |zt| * |w| * |u'|) ≤
      E * ((c / 2) * D + (m0 / 4) * w ^ 2) :=
    mul_le_mul_of_nonneg_left hcross hEpos.le
  have hterm2 : 2 * (-((zt * w) * E)) * u' ≤ E * ((c / 2) * D + (m0 / 4) * w ^ 2) :=
    hcross_abs.trans hcross_le
  have hterm3 : E * u'' ≤ E * (-c * D) := mul_le_mul_of_nonneg_left hu'' hEpos.le
  have hsum : ((zt ^ 2 - 1) * w ^ 2 * E * u + 2 * (-((zt * w) * E)) * u' + E * u'')
      ≤ E * (-(3 / 4) * m0 * w ^ 2) + E * ((c / 2) * D + (m0 / 4) * w ^ 2) + E * (-c * D) :=
    by linarith [hterm1, hterm2, hterm3]
  have hX_nonneg : 0 ≤ (c / 2) * D + (m0 / 2) * w ^ 2 := by positivity
  have hrewrite : E * (-(3 / 4) * m0 * w ^ 2) + E * ((c / 2) * D + (m0 / 4) * w ^ 2) + E * (-c * D)
      = -(E * ((c / 2) * D + (m0 / 2) * w ^ 2)) := by ring
  have hEbound : E * ((c / 2) * D + (m0 / 2) * w ^ 2) ≥
      (7 / 8) * ((c / 2) * D + (m0 / 2) * w ^ 2) :=
    mul_le_mul_of_nonneg_right hEge hX_nonneg
  have hmiddle : E * (-(3 / 4) * m0 * w ^ 2) + E * ((c / 2) * D + (m0 / 4) * w ^ 2) + E * (-c * D)
      ≤ -(7 / 16) * (c * D + m0 * w ^ 2) := by
    rw [hrewrite]
    nlinarith [hEbound]
  have hcmin : min c m0 ≤ c := min_le_left c m0
  have hmmin : min c m0 ≤ m0 := min_le_right c m0
  have hcd : min c m0 * D ≤ c * D := mul_le_mul_of_nonneg_right hcmin hD
  have hmw : min c m0 * w ^ 2 ≤ m0 * w ^ 2 :=
    mul_le_mul_of_nonneg_right hmmin hw2
  have hminle : min c m0 * (D + w ^ 2) ≤ c * D + m0 * w ^ 2 := by
    rw [mul_add]
    linarith
  have hlast : -(7 / 16) * (c * D + m0 * w ^ 2) ≤ -(7 / 16) * (min c m0 * (D + w ^ 2)) :=
    by nlinarith [hminle]
  have hfinal : -(7 / 16) * (min c m0 * (D + w ^ 2)) =
      -(7 / 16) * min c m0 * (D + w ^ 2) := by ring
  linarith [hsum, hmiddle, hlast, hfinal]

private noncomputable def liftM0 {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) : ℝ :=
  gmmDensity M p / 2

private noncomputable def liftR {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ) : ℝ :=
  min (min r (1 / 2))
    (min (liftM0 M p / (segDerivBound M (ballR p r) + 1))
      (c * liftM0 M p / (8 * (segDerivBound M (ballR p r) + 1) ^ 2)))

private noncomputable def liftC {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (c : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (7 / 16) * min c (liftM0 M p)

private lemma liftM0_pos {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k) (p : Vec d) :
    0 < liftM0 M p := by
  unfold liftM0
  have h := (gmmDensity_pos_le hk M p).1
  linarith

private lemma liftR_pos {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ)
    (hr : 0 < r) (hc : 0 < c) : 0 < liftR M p r c := by
  set L := segDerivBound M (ballR p r) with hLdef
  have hL : 0 ≤ L := segDerivBound_nonneg hk M (ballR_nonneg p r)
  have hL1 : 0 < L + 1 := by linarith
  have hm0 := liftM0_pos hk M p
  unfold liftR
  rw [← hLdef]
  apply lt_min
  · exact lt_min hr (by norm_num)
  · apply lt_min
    · exact div_pos hm0 hL1
    · have hden : 0 < 8 * (L + 1) ^ 2 := by positivity
      exact div_pos (mul_pos hc hm0) hden

private lemma liftR_le_r {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ) :
    liftR M p r c ≤ r := by
  unfold liftR
  exact le_trans (min_le_left _ _) (min_le_left _ _)

private lemma liftR_le_half {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ) :
    liftR M p r c ≤ 1 / 2 := by
  unfold liftR
  exact le_trans (min_le_left _ _) (min_le_right _ _)

private lemma liftR_le_m0 {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ) :
    liftR M p r c ≤ liftM0 M p / (segDerivBound M (ballR p r) + 1) := by
  unfold liftR
  exact le_trans (min_le_right _ _) (min_le_left _ _)

private lemma liftR_le_young {d k : ℕ} (M : EqualWeightGMM d k) (p : Vec d) (r c : ℝ) :
    liftR M p r c ≤ c * liftM0 M p / (8 * (segDerivBound M (ballR p r) + 1) ^ 2) := by
  unfold liftR
  exact le_trans (min_le_right _ _) (min_le_right _ _)

private lemma liftC_pos {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k) (p : Vec d)
    {c : ℝ} (hc : 0 < c) : 0 < liftC M p c := by
  unfold liftC
  have hm0 := liftM0_pos hk M p
  have hmin : 0 < min c (liftM0 M p) := lt_min hc hm0
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
  have hfac : 0 < (1 / Real.sqrt (2 * Real.pi)) * (7 / 16) := by positivity
  exact mul_pos hfac hmin

private lemma value_bound_of_deriv_bound (f : ℝ → ℝ) (C : ℝ)
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f s)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv f s| ≤ C) :
    |f 1 - f 0| ≤ C := by
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv f s‖ ≤ C := by
    intro s hs
    simpa [Real.norm_eq_abs] using hbound s hs
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    (x := (0:ℝ)) (y := (1:ℝ))
  simpa [Real.norm_eq_abs] using h

private lemma lift_value_lower {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (p : Vec d) (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (x : Vec d) (hx : distSq x p ≤ (liftR M p r c) ^ 2) :
    liftM0 M p ≤ gmmDensity M x := by
  let rt : ℝ := liftR M p r c
  let L : ℝ := segDerivBound M (ballR p r)
  let m0 : ℝ := liftM0 M p
  have hrtpos : 0 < rt := liftR_pos hk M p r c hr hc
  have hrt_r : rt ≤ r := liftR_le_r M p r c
  have hL : 0 ≤ L := segDerivBound_nonneg hk M (ballR_nonneg p r)
  have hm0pos : 0 < m0 := liftM0_pos hk M p
  have hrt_m0 : rt ≤ m0 / (L + 1) := liftR_le_m0 M p r c
  have hrt_sq_r : rt ^ 2 ≤ r ^ 2 := by nlinarith [hrtpos, hrt_r]
  have hx_r : distSq x p ≤ r ^ 2 := le_trans hx hrt_sq_r
  let v : Vec d := fun i => x i - p i
  let g : ℝ → ℝ := fun s => gmmDensity M (fun i => p i + s * v i)
  have hpp : distSq p p ≤ r ^ 2 := by
    have hzero : distSq p p = 0 := by unfold distSq; simp
    rw [hzero]
    exact sq_nonneg r
  have hC2g : ContDiff ℝ 2 g := gmmDensity_seg_contDiff2 M p v
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g s :=
    fun s _ => hC2g.differentiable (by norm_num) s
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv g s| ≤ L * vecNorm v := by
    intro s hs
    have hseg : distSq (fun i => p i + s * v i) p ≤ r ^ 2 :=
      distSq_seg_le p p x (R := r) (t := s) hpp hx_r hs.1 hs.2
    have hn0 : distSq (fun i => p i + s * v i) (0 : Vec d) ≤ (ballR p r) ^ 2 :=
      distSq_zero_le_ballR_sq p r _ hseg
    exact gmmDensity_seg_deriv_bound hk M p v (ballR p r) (ballR_nonneg p r) s hn0
  have hmvt := value_bound_of_deriv_bound g (L * vecNorm v) hdiff hbound
  have hg1 : g 1 = gmmDensity M x := by
    unfold g
    congr 1
    funext i
    simp [v]
  have hg0 : g 0 = gmmDensity M p := by
    unfold g
    congr 1
    funext i
    simp [v]
  rw [hg1, hg0] at hmvt
  have hvnorm : vecNorm v ≤ rt := by
    have hv_eq : distSq v 0 = distSq x p := distSq_sub_self x p
    exact vecNorm_le_of_distSq_le_sq v (R := rt) (by rwa [hv_eq]) hrtpos.le
  have hbound2 : L * vecNorm v ≤ L * rt := mul_le_mul_of_nonneg_left hvnorm hL
  have hrt_m0' : L * rt ≤ m0 := by
    have h1 : L * rt ≤ L * (m0 / (L + 1)) := mul_le_mul_of_nonneg_left hrt_m0 hL
    have hL1 : 0 < L + 1 := by linarith
    have h2 : L * (m0 / (L + 1)) ≤ m0 := by
      have hEq : L * (m0 / (L + 1)) = (L * m0) / (L + 1) := by
        field_simp [hL1.ne']
      rw [hEq, div_le_iff₀ hL1]
      nlinarith [hm0pos]
    linarith
  have habs : |gmmDensity M x - gmmDensity M p| ≤ m0 := by
    calc |gmmDensity M x - gmmDensity M p| ≤ L * vecNorm v := hmvt
      _ ≤ L * rt := hbound2
      _ ≤ m0 := hrt_m0'
  have hfp : gmmDensity M p = 2 * m0 := by
    dsimp [m0, liftM0]
    ring
  have hle : gmmDensity M p - gmmDensity M x ≤ m0 := by
    have h1 : -(gmmDensity M x - gmmDensity M p) ≤ |gmmDensity M x - gmmDensity M p| := neg_le_abs _
    linarith
  linarith [hle, hfp]

private lemma lift_gmmDensity_seg_contDiff2 {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (a b : Vec (d+1)) :
    ContDiff ℝ 2 (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i))) := by
  let ax : Vec d := fun j => a j.castSucc
  let az : ℝ := a (Fin.last d)
  let bx : Vec d := fun j => b j.castSucc
  let bz : ℝ := b (Fin.last d)
  have ha : a = (Fin.snoc ax az : Vec (d+1)) := snoc_eta a
  have hb : b = (Fin.snoc bx bz : Vec (d+1)) := snoc_eta b
  have hseg : (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i)))
      = fun s : ℝ => gmmDensity (liftGMM M) (Fin.snoc (fun j : Fin d => ax j + s * (bx j - ax j))
          (az + s * (bz - az))) := by
    funext s
    rw [ha, hb]
    congr 1
    exact snoc_seg ax bx az bz s
  rw [hseg]
  have hden : (fun s : ℝ => gmmDensity (liftGMM M) (Fin.snoc (fun j : Fin d => ax j + s * (bx j - ax j))
        (az + s * (bz - az))))
      = fun s : ℝ => (1 / Real.sqrt (2 * Real.pi)) *
          gaussE az (bz - az) s *
          gmmDensity M (fun j : Fin d => ax j + s * (bx j - ax j)) := by
    funext s
    rw [gmmDensity_liftGMM hk M (fun j : Fin d => ax j + s * (bx j - ax j)) (az + s * (bz - az))]
    simp [gaussE]
  rw [hden]
  have hE : ContDiff ℝ 2 (gaussE az (bz - az)) := by
    unfold gaussE
    fun_prop
  have hu : ContDiff ℝ 2 (fun s : ℝ => gmmDensity M (fun j : Fin d => ax j + s * (bx j - ax j))) :=
    gmmDensity_seg_contDiff2 M ax (fun j : Fin d => bx j - ax j)
  exact (contDiff_const.mul hE).mul hu

private lemma lift_stronglyConcave {d k : ℕ} (hk : 0 < k) (M : EqualWeightGMM d k)
    (p : Vec d) (r c : ℝ) (hr : 0 < r)
    (hsc : IsStronglyConcaveOnBall (gmmDensity M) p r c) :
    IsStronglyConcaveOnBall (gmmDensity (liftGMM M)) (Fin.snoc p 0)
      (liftR M p r c) (liftC M p c) := by
  have hc : 0 < c := hsc.1
  have hRnonneg : 0 ≤ ballR p r := ballR_nonneg p r
  have hLnonneg : 0 ≤ segDerivBound M (ballR p r) := segDerivBound_nonneg hk M hRnonneg
  have hm0pos : 0 < liftM0 M p := liftM0_pos hk M p
  have hrtpos : 0 < liftR M p r c := liftR_pos hk M p r c hr hc
  have hctpos : 0 < liftC M p c := liftC_pos hk M p hc
  have hrt_r : liftR M p r c ≤ r := liftR_le_r M p r c
  have hrt_half : liftR M p r c ≤ 1 / 2 := liftR_le_half M p r c
  have hrt_m0 : liftR M p r c ≤ liftM0 M p / (segDerivBound M (ballR p r) + 1) := liftR_le_m0 M p r c
  have hrt_young : liftR M p r c ≤ c * liftM0 M p / (8 * (segDerivBound M (ballR p r) + 1) ^ 2) := liftR_le_young M p r c
  have hrt_one : liftR M p r c ≤ 1 := by linarith
  have hrt_sq_le_self : (liftR M p r c) ^ 2 ≤ liftR M p r c := by
    have h := mul_le_mul_of_nonneg_left hrt_one hrtpos.le
    simpa [sq] using h
  have hrt_sq_young : (liftR M p r c) ^ 2 ≤ c * liftM0 M p / (8 * (segDerivBound M (ballR p r) + 1) ^ 2) :=
    le_trans hrt_sq_le_self hrt_young
  have hrt_sq_r : (liftR M p r c) ^ 2 ≤ r ^ 2 := by nlinarith [hrtpos, hrt_r]
  have hrt_sq_half : (liftR M p r c) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hrtpos, hrt_half]
  apply stronglyConcave_of_seg_deriv2 (gmmDensity (liftGMM M)) (Fin.snoc p (0:ℝ))
    (liftR M p r c) (liftC M p c) hctpos
  intro a b ha hb
  let ax : Vec d := fun j => a j.castSucc
  let az : ℝ := a (Fin.last d)
  let bx : Vec d := fun j => b j.castSucc
  let bz : ℝ := b (Fin.last d)
  let vx : Vec d := fun j => bx j - ax j
  let w : ℝ := bz - az
  have ha_eq : a = (Fin.snoc ax az : Vec (d+1)) := snoc_eta a
  have hb_eq : b = (Fin.snoc bx bz : Vec (d+1)) := snoc_eta b
  have hdist_a : distSq a (Fin.snoc p (0:ℝ)) = distSq ax p + az ^ 2 := by
    rw [ha_eq, distSq_snoc]
    ring
  have hdist_b : distSq b (Fin.snoc p (0:ℝ)) = distSq bx p + bz ^ 2 := by
    rw [hb_eq, distSq_snoc]
    ring
  have ha' : distSq ax p + az ^ 2 ≤ (liftR M p r c) ^ 2 := by
    rw [hdist_a] at ha
    exact ha
  have hb' : distSq bx p + bz ^ 2 ≤ (liftR M p r c) ^ 2 := by
    rw [hdist_b] at hb
    exact hb
  have h_ax_rt : distSq ax p ≤ (liftR M p r c) ^ 2 := by
    have := distSq_nonneg ax p; have := sq_nonneg az; linarith
  have h_bx_rt : distSq bx p ≤ (liftR M p r c) ^ 2 := by
    have := distSq_nonneg bx p; have := sq_nonneg bz; linarith
  have h_ax_r : distSq ax p ≤ r ^ 2 := le_trans h_ax_rt hrt_sq_r
  have h_bx_r : distSq bx p ≤ r ^ 2 := le_trans h_bx_rt hrt_sq_r
  have hdist_ab : distSq a b = distSq ax bx + w ^ 2 := by
    rw [ha_eq, hb_eq, distSq_snoc]
    unfold w
    ring
  have hC2seg : ContDiff ℝ 2 (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i))) :=
    lift_gmmDensity_seg_contDiff2 hk M a b
  refine ⟨hC2seg.continuous.continuousOn, ?_, ?_, ?_⟩
  · exact (hC2seg.differentiable (by norm_num)).differentiableOn
  · exact (contDiff1_deriv_of_contDiff2 hC2seg).differentiable (by norm_num) |>.differentiableOn
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    let xt : Vec d := fun j => ax j + t * vx j
    let zt : ℝ := az + t * w
    let u : ℝ → ℝ := fun s => gmmDensity M (fun j => ax j + s * vx j)
    have hX_eq : (fun i : Fin (d+1) => a i + t * (b i - a i)) = (Fin.snoc xt zt : Vec (d+1)) := by
      rw [ha_eq, hb_eq]
      have h := snoc_seg ax bx az bz t
      simpa [xt, zt, vx, w] using h
    have hX_ball : distSq (fun i : Fin (d+1) => a i + t * (b i - a i)) (Fin.snoc p (0:ℝ)) ≤
        (liftR M p r c) ^ 2 :=
      distSq_seg_le (Fin.snoc p (0:ℝ)) a b (R := liftR M p r c) ha hb ht0 ht1
    have hfull : distSq xt p + zt ^ 2 ≤ (liftR M p r c) ^ 2 := by
      rw [hX_eq, distSq_snoc] at hX_ball
      simpa [zt] using hX_ball
    have hxt_rt : distSq xt p ≤ (liftR M p r c) ^ 2 := by
      have := sq_nonneg zt; linarith
    have hzt_sq : zt ^ 2 ≤ (liftR M p r c) ^ 2 := by
      have := distSq_nonneg xt p; linarith
    have hxt_r : distSq xt p ≤ r ^ 2 := le_trans hxt_rt hrt_sq_r
    have hzt_sq_half : zt ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [hzt_sq, hrt_sq_half]
    have hzt_abs : |zt| ≤ liftR M p r c := by
      have hsqabs : |zt| ^ 2 = zt ^ 2 := sq_abs zt
      have hzabs_nonneg : 0 ≤ |zt| := abs_nonneg zt
      have hsq' : |zt| ^ 2 ≤ (liftR M p r c) ^ 2 := by rwa [hsqabs]
      nlinarith [hrtpos, hzabs_nonneg, hsq']
    have hC2u : ContDiff ℝ 2 u := gmmDensity_seg_contDiff2 M ax vx
    have hu_bound : |deriv u t| ≤ segDerivBound M (ballR p r) * vecNorm vx := by
      have hxnorm : distSq (fun j : Fin d => ax j + t * vx j) (0 : Vec d) ≤ (ballR p r) ^ 2 :=
        distSq_zero_le_ballR_sq p r xt hxt_r
      have h := gmmDensity_seg_deriv_bound hk M ax vx (ballR p r) hRnonneg t hxnorm
      simpa [u] using h
    have hvx_norm : vecNorm vx = Real.sqrt (distSq ax bx) := by
      unfold vecNorm
      have h1 : distSq vx (0 : Vec d) = distSq bx ax := by
        unfold vx
        exact distSq_sub_self bx ax
      have h2 : distSq bx ax = distSq ax bx := distSq_comm bx ax
      rw [h1, h2]
    have hu_bound' : |deriv u t| ≤ segDerivBound M (ballR p r) * Real.sqrt (distSq ax bx) := by
      rw [← hvx_norm]
      exact hu_bound
    have hu_lower : liftM0 M p ≤ gmmDensity M xt :=
      lift_value_lower hk M p r c hr hc xt hxt_rt
    have hu_t_ge : liftM0 M p ≤ u t := by
      simpa [u, xt, vx] using hu_lower
    have hu'' : deriv (deriv u) t ≤ -c * distSq ax bx := by
      have hC2u' : ContDiff ℝ 2 (fun s : ℝ => gmmDensity M (fun j : Fin d => ax j + s * (bx j - ax j))) := by
        simpa [u, vx] using hC2u
      have hconv := seg_deriv2_le_of_stronglyConcave (gmmDensity M) p r c hsc ax bx
        h_ax_r h_bx_r hC2u' t ht
      simpa [u, vx] using hconv
    have hdensfun : (fun s : ℝ => gmmDensity (liftGMM M)
          (Fin.snoc (fun j : Fin d => ax j + s * vx j) (az + s * w)))
        = fun s : ℝ => (1 / Real.sqrt (2 * Real.pi)) * gaussE az w s * u s := by
      funext s
      rw [gmmDensity_liftGMM hk M (fun j : Fin d => ax j + s * vx j) (az + s * w)]
      simp [gaussE, u]
    have hVeq : (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i)))
        = fun s : ℝ => gmmDensity (liftGMM M)
          (Fin.snoc (fun j : Fin d => ax j + s * vx j) (az + s * w)) := by
      funext s
      rw [ha_eq, hb_eq]
      congr 1
      have h := snoc_seg ax bx az bz s
      simpa [vx, w] using h
    have hderiv2_eq : deriv (deriv (fun s : ℝ => gmmDensity (liftGMM M)
          (fun i => a i + s * (b i - a i)))) t =
        deriv (deriv (fun s : ℝ => (1 / Real.sqrt (2 * Real.pi)) * gaussE az w s * u s)) t := by
      rw [hVeq, hdensfun]
    have hformula := deriv2_const_gauss_prod (1 / Real.sqrt (2 * Real.pi)) az w u t hC2u
    let E : ℝ := gaussE az w t
    have hEpos : 0 < E := by
      unfold E gaussE
      exact Real.exp_pos _
    have hEeq : E = Real.exp (-(zt ^ 2) / 2) := by
      unfold E gaussE
      have hzt : zt = az + t * w := rfl
      rw [hzt]
    have hEge : 7 / 8 ≤ E := by
      rw [hEeq]
      have h := Real.add_one_le_exp (-(zt ^ 2) / 2)
      have h2 : (7 / 8 : ℝ) ≤ -(zt ^ 2) / 2 + 1 := by linarith
      linarith
    have hD_nonneg : 0 ≤ distSq ax bx := distSq_nonneg ax bx
    have hcross := cross_term_bound (c := c) (m0 := liftM0 M p) (L := segDerivBound M (ballR p r))
      (rt := liftR M p r c) (w := w) (D := distSq ax bx) (zt := zt) (u' := deriv u t)
      hc hm0pos hLnonneg hD_nonneg hrt_sq_young hzt_abs hu_bound'
    have hbracket := bracket_bound (E := E) (u := u t) (u' := deriv u t) (u'' := deriv (deriv u) t)
      (zt := zt) (w := w) (c := c) (m0 := liftM0 M p) (D := distSq ax bx)
      hEpos hEge hzt_sq_half hD_nonneg hu_t_ge hm0pos hc hu'' hcross
    have hc0pos : 0 < (1 / Real.sqrt (2 * Real.pi)) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
      positivity
    have hmul := mul_le_mul_of_nonneg_left hbracket hc0pos.le
    have hstep : deriv (deriv (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i)))) t
        = (1 / Real.sqrt (2 * Real.pi)) *
          (((zt ^ 2 - 1) * w ^ 2 * E * (u t) + 2 * (-((zt * w) * E)) * (deriv u t)
            + E * (deriv (deriv u) t))) := by
      rw [hderiv2_eq, hformula]
      simp [E, zt]
    have hstep_le : (1 / Real.sqrt (2 * Real.pi)) *
          (((zt ^ 2 - 1) * w ^ 2 * E * (u t) + 2 * (-((zt * w) * E)) * (deriv u t)
            + E * (deriv (deriv u) t)))
        ≤ (1 / Real.sqrt (2 * Real.pi)) *
          (-(7 / 16) * min c (liftM0 M p) * (distSq ax bx + w ^ 2)) := hmul
    have hct_eq : (1 / Real.sqrt (2 * Real.pi)) *
          (-(7 / 16) * min c (liftM0 M p) * (distSq ax bx + w ^ 2))
        = -liftC M p c * (distSq ax bx + w ^ 2) := by
      unfold liftC
      ring
    have hgoal : deriv (deriv (fun s : ℝ => gmmDensity (liftGMM M) (fun i => a i + s * (b i - a i)))) t
        ≤ -liftC M p c * (distSq ax bx + w ^ 2) := by
      rw [hstep]
      linarith [hstep_le, hct_eq]
    rw [hdist_ab]
    exact hgoal

theorem dim_lift_modes_core
    (d k m : ℕ) (hd : 0 < d) (hk : 0 < k)
    (h : HasCertifiedModes d k m) :
    HasCertifiedModes (d + 1) k m := by
  obtain ⟨M, p, r, c, hrpos, hsep, hsc, hstrict⟩ := h
  refine ⟨liftGMM M, fun j => Fin.snoc (p j) (0:ℝ),
    fun j => liftR M (p j) (r j) (c j), fun j => liftC M (p j) (c j), ?_, ?_, ?_, ?_⟩
  · intro j
    exact liftR_pos hk M (p j) (r j) (c j) (hrpos j) (hsc j).1
  · intro j1 j2 hne
    have h1 : liftR M (p j1) (r j1) (c j1) ≤ r j1 := liftR_le_r M (p j1) (r j1) (c j1)
    have h2 : liftR M (p j2) (r j2) (c j2) ≤ r j2 := liftR_le_r M (p j2) (r j2) (c j2)
    have hp1 : 0 ≤ liftR M (p j1) (r j1) (c j1) :=
      (liftR_pos hk M (p j1) (r j1) (c j1) (hrpos j1) (hsc j1).1).le
    have hp2 : 0 ≤ liftR M (p j2) (r j2) (c j2) :=
      (liftR_pos hk M (p j2) (r j2) (c j2) (hrpos j2) (hsc j2).1).le
    have hsum_le : liftR M (p j1) (r j1) (c j1) + liftR M (p j2) (r j2) (c j2) ≤ r j1 + r j2 :=
      add_le_add h1 h2
    have hsep' := hsep j1 j2 hne
    have hsq_le : (liftR M (p j1) (r j1) (c j1) + liftR M (p j2) (r j2) (c j2)) ^ 2 ≤ (r j1 + r j2) ^ 2 := by
      have hnonneg_target : 0 ≤ r j1 + r j2 := add_nonneg (hrpos j1).le (hrpos j2).le
      nlinarith [hsum_le, hp1, hp2, hnonneg_target]
    have hdist : distSq (Fin.snoc (p j1) (0:ℝ) : Vec (d+1)) (Fin.snoc (p j2) (0:ℝ) : Vec (d+1))
        = distSq (p j1) (p j2) := by
      rw [distSq_snoc]
      ring
    rw [hdist]
    exact lt_of_le_of_lt hsq_le hsep'
  · intro j
    exact lift_stronglyConcave hk M (p j) (r j) (c j) (hrpos j) (hsc j)
  · intro j y hyne hyball
    let x : Vec d := fun i => y i.castSucc
    let z : ℝ := y (Fin.last d)
    have hy_eq : y = (Fin.snoc x z : Vec (d+1)) := snoc_eta y
    have hdist_y : distSq y (Fin.snoc (p j) (0:ℝ)) = distSq x (p j) + z ^ 2 := by
      rw [hy_eq, distSq_snoc]
      ring
    have hball' : distSq x (p j) + z ^ 2 ≤ (liftR M (p j) (r j) (c j)) ^ 2 := by
      rw [hdist_y] at hyball
      exact hyball
    have hx_rt : distSq x (p j) ≤ (liftR M (p j) (r j) (c j)) ^ 2 := by
      have := sq_nonneg z; linarith
    have hrt_r : liftR M (p j) (r j) (c j) ≤ r j := liftR_le_r M (p j) (r j) (c j)
    have hrt_pos : 0 < liftR M (p j) (r j) (c j) :=
      liftR_pos hk M (p j) (r j) (c j) (hrpos j) (hsc j).1
    have hrt_sq_r : (liftR M (p j) (r j) (c j)) ^ 2 ≤ (r j) ^ 2 := by
      nlinarith [hrt_pos, hrt_r]
    have hx_r : distSq x (p j) ≤ (r j) ^ 2 := le_trans hx_rt hrt_sq_r
    have hdens_y : gmmDensity (liftGMM M) y =
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) * gmmDensity M x := by
      rw [hy_eq]
      exact gmmDensity_liftGMM hk M x z
    have hdens_p : gmmDensity (liftGMM M) (Fin.snoc (p j) (0:ℝ)) =
        (1 / Real.sqrt (2 * Real.pi)) * gmmDensity M (p j) := by
      have h := gmmDensity_liftGMM hk M (p j) (0:ℝ)
      simpa using h
    have hc0pos : 0 < (1 / Real.sqrt (2 * Real.pi)) := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi
      positivity
    have hfpos : 0 < gmmDensity M x := (gmmDensity_pos_le hk M x).1
    have hfx_le : gmmDensity M x ≤ gmmDensity M (p j) := by
      by_cases hxp : x = p j
      · rw [hxp]
      · exact le_of_lt (hstrict j x hxp hx_r)
    by_cases hz : z = 0
    · have hxne : x ≠ p j := by
        intro hxp
        apply hyne
        rw [hy_eq, hxp, hz]
      have hstrictx : gmmDensity M x < gmmDensity M (p j) := hstrict j x hxne hx_r
      have hE : Real.exp (-(z ^ 2) / 2) = 1 := by simp [hz]
      rw [hdens_y, hdens_p, hE]
      have h := mul_lt_mul_of_pos_left hstrictx hc0pos
      simpa using h
    · have hz2pos : 0 < z ^ 2 := sq_pos_of_ne_zero hz
      have hexplt : Real.exp (-(z ^ 2) / 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have hprod_lt : Real.exp (-(z ^ 2) / 2) * gmmDensity M x < 1 * gmmDensity M x :=
        mul_lt_mul_of_pos_right hexplt hfpos
      have hstep : Real.exp (-(z ^ 2) / 2) * gmmDensity M x < gmmDensity M (p j) := by
        have h1 : (1 : ℝ) * gmmDensity M x = gmmDensity M x := by ring
        rw [h1] at hprod_lt
        exact lt_of_lt_of_le hprod_lt hfx_le
      rw [hdens_y, hdens_p]
      have hmul := mul_lt_mul_of_pos_left hstep hc0pos
      simpa [mul_assoc] using hmul

end GmmDirectSum
