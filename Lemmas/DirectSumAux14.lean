module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux4
public import Lemmas.StrongConcavity
public import Lemmas.StrongConcavityConverse
public import Lemmas.GmmRegularity
public import Lemmas.DirectSumAux7
public import Lemmas.DirectSumAux8
public import Lemmas.DirectSumAux9
public import Lemmas.DirectSumAux10

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

noncomputable def dsProdVec {d₁ d₂ : ℕ} (p₁ : Vec d₁) (p₂ : Vec d₂) : Vec (d₁ + d₂) :=
  fun k => Fin.addCases (motive := fun _ => ℝ) (fun a => p₁ a) (fun b => p₂ b) k

lemma dsProdVec_left {d₁ d₂ : ℕ} (p₁ : Vec d₁) (p₂ : Vec d₂) (a : Fin d₁) :
    dsProdVec p₁ p₂ (Fin.castAdd d₂ a) = p₁ a := by
  simp [dsProdVec, Fin.addCases_left]

lemma dsProdVec_right {d₁ d₂ : ℕ} (p₁ : Vec d₁) (p₂ : Vec d₂) (b : Fin d₂) :
    dsProdVec p₁ p₂ (Fin.natAdd d₁ b) = p₂ b := by
  simp [dsProdVec, Fin.addCases_right]

lemma dsProdStronglyConcave {d₁ d₂ k₁ k₂ m₁ m₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (M₁ : EqualWeightGMM d₁ k₁) (M₂ : EqualWeightGMM d₂ k₂)
    (p₁ : Fin m₁ → Vec d₁) (r₁ : Fin m₁ → ℝ) (c₁ : Fin m₁ → ℝ)
    (p₂ : Fin m₂ → Vec d₂) (r₂ : Fin m₂ → ℝ) (c₂ : Fin m₂ → ℝ)
    (hr₁ : ∀ j, 0 < r₁ j) (hr₂ : ∀ j, 0 < r₂ j)
    (hsc₁ : ∀ j, IsStronglyConcaveOnBall (gmmDensity M₁) (p₁ j) (r₁ j) (c₁ j))
    (hsc₂ : ∀ j, IsStronglyConcaveOnBall (gmmDensity M₂) (p₂ j) (r₂ j) (c₂ j))
    (ε₁ ε₂ cmin R1max R2max L1max L2max M01 M02 : ℝ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hcmin : 0 < cmin)
    (hR1 : 0 ≤ R1max) (hR2 : 0 ≤ R2max) (hL1 : 0 ≤ L1max) (hL2 : 0 ≤ L2max)
    (hM01 : 0 ≤ M01) (hM02 : 0 ≤ M02)
    (hc1 : ∀ j, cmin ≤ c₁ j) (hc2 : ∀ j, cmin ≤ c₂ j)
    (hR1bound : ∀ j : Fin m₁, dsBallR (p₁ j) (r₁ j) ≤ R1max)
    (hR2bound : ∀ j : Fin m₂, dsBallR (p₂ j) (r₂ j) ≤ R2max)
    (hL1bound : ∀ j : Fin m₁, dsSegDerivBound M₁ (dsBallR (p₁ j) (r₁ j)) ≤ L1max)
    (hL2bound : ∀ j : Fin m₂, dsSegDerivBound M₂ (dsBallR (p₂ j) (r₂ j)) ≤ L2max)
    (hM01bound : ∀ x : Vec d₁, gmmDensity M₁ x ≤ M01)
    (hM02bound : ∀ x : Vec d₂, gmmDensity M₂ x ≤ M02)
    (heps1 : ε₁ * R2max * L1max ≤ cmin / 16)
    (heps2 : ε₂ * R1max * L2max ≤ cmin / 16)
    (heps3 : ε₁ ^ 2 * R2max ^ 2 * M01 ≤ cmin / 16)
    (heps4 : ε₂ ^ 2 * R1max ^ 2 * M02 ≤ cmin / 16)
    (heps5 : ε₁ * R2max ^ 2 ≤ 1 / 2)
    (heps6 : ε₂ * R1max ^ 2 ≤ 1 / 2) :
    ∀ (j₁ : Fin m₁) (j₂ : Fin m₂),
      IsStronglyConcaveOnBall
        (fun x : Vec (d₁ + d₂) =>
          Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => x (Fin.natAdd d₁ b)) 0) *
              gmmDensity M₁ (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) +
            Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) 0) *
              gmmDensity M₂ (fun b : Fin d₂ => x (Fin.natAdd d₁ b)))
        (dsProdVec (p₁ j₁) (p₂ j₂))
        (min (r₁ j₁) (r₂ j₂)) (cmin / 2) := by
  intro j₁ j₂
  let φ : Vec (d₁ + d₂) → ℝ := fun x =>
    Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => x (Fin.natAdd d₁ b)) 0) *
        gmmDensity M₁ (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) +
      Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) 0) *
        gmmDensity M₂ (fun b : Fin d₂ => x (Fin.natAdd d₁ b))
  let pprod : Vec (d₁ + d₂) := dsProdVec (p₁ j₁) (p₂ j₂)
  let Rpair : ℝ := min (r₁ j₁) (r₂ j₂)
  have hRpairpos : 0 < Rpair := lt_min (hr₁ j₁) (hr₂ j₂)
  have hRpair_r1 : Rpair ≤ r₁ j₁ := min_le_left _ _
  have hRpair_r2 : Rpair ≤ r₂ j₂ := min_le_right _ _
  have hRpair_sq_r1 : Rpair ^ 2 ≤ (r₁ j₁) ^ 2 := by nlinarith [hRpairpos, hRpair_r1]
  have hRpair_sq_r2 : Rpair ^ 2 ≤ (r₂ j₂) ^ 2 := by nlinarith [hRpairpos, hRpair_r2]
  have hpp1 : (fun a : Fin d₁ => pprod (Fin.castAdd d₂ a)) = p₁ j₁ := by
    funext a; exact dsProdVec_left (p₁ j₁) (p₂ j₂) a
  have hpp2 : (fun b : Fin d₂ => pprod (Fin.natAdd d₁ b)) = p₂ j₂ := by
    funext b; exact dsProdVec_right (p₁ j₁) (p₂ j₂) b
  change IsStronglyConcaveOnBall φ pprod Rpair (cmin / 2)
  apply stronglyConcave_of_seg_deriv2 φ pprod Rpair (cmin / 2) (by positivity)
  intro a b ha hb
  let a₁ : Vec d₁ := fun i => a (Fin.castAdd d₂ i)
  let a₂ : Vec d₂ := fun j => a (Fin.natAdd d₁ j)
  let b₁ : Vec d₁ := fun i => b (Fin.castAdd d₂ i)
  let b₂ : Vec d₂ := fun j => b (Fin.natAdd d₁ j)
  let v₁ : Vec d₁ := fun i => b₁ i - a₁ i
  let v₂ : Vec d₂ := fun j => b₂ j - a₂ j
  let D₁ : ℝ := distSq v₁ 0
  let D₂ : ℝ := distSq v₂ 0
  have hD₁ : 0 ≤ D₁ := distSq_nonneg v₁ 0
  have hD₂ : 0 ≤ D₂ := distSq_nonneg v₂ 0
  have hcomp_a : distSq a pprod = distSq a₁ (p₁ j₁) + distSq a₂ (p₂ j₂) := by
    have h := dsDistSq_split a pprod
    rw [hpp1, hpp2] at h
    exact h
  have hcomp_b : distSq b pprod = distSq b₁ (p₁ j₁) + distSq b₂ (p₂ j₂) := by
    have h := dsDistSq_split b pprod
    rw [hpp1, hpp2] at h
    exact h
  have ha1 : distSq a₁ (p₁ j₁) ≤ Rpair ^ 2 := by
    have h := ha; rw [hcomp_a] at h
    have := distSq_nonneg a₂ (p₂ j₂); linarith
  have ha2 : distSq a₂ (p₂ j₂) ≤ Rpair ^ 2 := by
    have h := ha; rw [hcomp_a] at h
    have := distSq_nonneg a₁ (p₁ j₁); linarith
  have hb1 : distSq b₁ (p₁ j₁) ≤ Rpair ^ 2 := by
    have h := hb; rw [hcomp_b] at h
    have := distSq_nonneg b₂ (p₂ j₂); linarith
  have hb2 : distSq b₂ (p₂ j₂) ≤ Rpair ^ 2 := by
    have h := hb; rw [hcomp_b] at h
    have := distSq_nonneg b₁ (p₁ j₁); linarith
  have ha1r : distSq a₁ (p₁ j₁) ≤ (r₁ j₁) ^ 2 := le_trans ha1 hRpair_sq_r1
  have hb1r : distSq b₁ (p₁ j₁) ≤ (r₁ j₁) ^ 2 := le_trans hb1 hRpair_sq_r1
  have ha2r : distSq a₂ (p₂ j₂) ≤ (r₂ j₂) ^ 2 := le_trans ha2 hRpair_sq_r2
  have hb2r : distSq b₂ (p₂ j₂) ≤ (r₂ j₂) ^ 2 := le_trans hb2 hRpair_sq_r2
  have hD1_eq : distSq a₁ b₁ = D₁ := by
    unfold distSq
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [v₁]
    simp only [Pi.zero_apply, sub_zero]
    ring
  have hD2_eq : distSq a₂ b₂ = D₂ := by
    unfold distSq
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only [v₂]
    simp only [Pi.zero_apply, sub_zero]
    ring
  let u₁ : ℝ → ℝ := fun s => gmmDensity M₁ (fun i => a₁ i + s * v₁ i)
  let u₂ : ℝ → ℝ := fun s => gmmDensity M₂ (fun j => a₂ j + s * v₂ j)
  let g₁ : ℝ → ℝ := fun s => Real.exp (-(ε₁ / 2) * distSq (fun j : Fin d₂ => a₂ j + s * v₂ j) 0)
  let g₂ : ℝ → ℝ := fun s => Real.exp (-(ε₂ / 2) * distSq (fun i : Fin d₁ => a₁ i + s * v₁ i) 0)
  have hC2u1 : ContDiff ℝ 2 u₁ := by
    simpa only [u₁, v₁] using gmmDensity_seg_contDiff M₁ a₁ b₁
  have hC2u2 : ContDiff ℝ 2 u₂ := by
    simpa only [u₂, v₂] using gmmDensity_seg_contDiff M₂ a₂ b₂
  have hC2g1 : ContDiff ℝ 2 g₁ := dsGaussVec_seg_contDiff ε₁ a₂ v₂
  have hC2g2 : ContDiff ℝ 2 g₂ := dsGaussVec_seg_contDiff ε₂ a₁ v₁
  have hC2eq : (fun s : ℝ => φ (fun i => a i + s * (b i - a i))) =
      fun s : ℝ => g₁ s * u₁ s + g₂ s * u₂ s := by
    funext s
    dsimp only [φ, g₁, g₂, u₁, u₂, a₁, a₂, b₁, b₂, v₁, v₂]
  have hC2seg : ContDiff ℝ 2 (fun s : ℝ => φ (fun i => a i + s * (b i - a i))) := by
    rw [hC2eq]
    exact (hC2g1.mul hC2u1).add (hC2g2.mul hC2u2)
  have hC2f1 : ContDiff ℝ 2 (fun s : ℝ => g₁ s * u₁ s) := hC2g1.mul hC2u1
  have hC2f2 : ContDiff ℝ 2 (fun s : ℝ => g₂ s * u₂ s) := hC2g2.mul hC2u2
  refine ⟨hC2seg.continuous.continuousOn, ?_, ?_, ?_⟩
  · exact (hC2seg.differentiable (by norm_num)).differentiableOn
  · exact (dsContDiff1_deriv_of_contDiff2 hC2seg).differentiable (by norm_num) |>.differentiableOn
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    have ht1 : t ≤ 1 := le_of_lt ht.2
    let xt : Vec (d₁ + d₂) := fun i => a i + t * (b i - a i)
    have hxtball : distSq xt pprod ≤ Rpair ^ 2 :=
      dsDistSq_seg_le pprod a b ha hb ht0 ht1
    have hxt1 : distSq (fun i : Fin d₁ => xt (Fin.castAdd d₂ i)) (p₁ j₁) ≤ (r₁ j₁) ^ 2 := by
      have hsplit := dsDistSq_split xt pprod
      rw [hpp1, hpp2] at hsplit
      have h1 : distSq (fun i : Fin d₁ => xt (Fin.castAdd d₂ i)) (p₁ j₁) ≤ Rpair ^ 2 := by
        have h := hxtball; rw [hsplit] at h
        have := distSq_nonneg (fun j : Fin d₂ => xt (Fin.natAdd d₁ j)) (p₂ j₂); linarith
      exact le_trans h1 hRpair_sq_r1
    have hxt2 : distSq (fun j : Fin d₂ => xt (Fin.natAdd d₁ j)) (p₂ j₂) ≤ (r₂ j₂) ^ 2 := by
      have hsplit := dsDistSq_split xt pprod
      rw [hpp1, hpp2] at hsplit
      have h1 : distSq (fun j : Fin d₂ => xt (Fin.natAdd d₁ j)) (p₂ j₂) ≤ Rpair ^ 2 := by
        have h := hxtball; rw [hsplit] at h
        have := distSq_nonneg (fun i : Fin d₁ => xt (Fin.castAdd d₂ i)) (p₁ j₁); linarith
      exact le_trans h1 hRpair_sq_r2
    have hxt1_eq : (fun i : Fin d₁ => xt (Fin.castAdd d₂ i)) = fun i => a₁ i + t * v₁ i := by
      funext i; rfl
    have hxt2_eq : (fun j : Fin d₂ => xt (Fin.natAdd d₁ j)) = fun j => a₂ j + t * v₂ j := by
      funext j; rfl
    have hball1 : distSq (fun i : Fin d₁ => a₁ i + t * v₁ i) 0 ≤ (dsBallR (p₁ j₁) (r₁ j₁)) ^ 2 :=
      dsDistSq_zero_le_ballR_sq (p₁ j₁) (r₁ j₁) _ (by rwa [← hxt1_eq])
    have hball2 : distSq (fun j : Fin d₂ => a₂ j + t * v₂ j) 0 ≤ (dsBallR (p₂ j₂) (r₂ j₂)) ^ 2 :=
      dsDistSq_zero_le_ballR_sq (p₂ j₂) (r₂ j₂) _ (by rwa [← hxt2_eq])
    have hball1max : distSq (fun i : Fin d₁ => a₁ i + t * v₁ i) 0 ≤ R1max ^ 2 := by
      have h1 := hball1
      have h2 : (dsBallR (p₁ j₁) (r₁ j₁)) ^ 2 ≤ R1max ^ 2 :=
        pow_le_pow_left₀ (dsBallR_nonneg _ _) (hR1bound j₁) 2
      exact le_trans h1 h2
    have hball2max : distSq (fun j : Fin d₂ => a₂ j + t * v₂ j) 0 ≤ R2max ^ 2 := by
      have h1 := hball2
      have h2 : (dsBallR (p₂ j₂) (r₂ j₂)) ^ 2 ≤ R2max ^ 2 :=
        pow_le_pow_left₀ (dsBallR_nonneg _ _) (hR2bound j₂) 2
      exact le_trans h1 h2
    have hu1_pos : 0 < u₁ t := by
      dsimp only [u₁]
      exact (gmmDensity_pos_le hk₁ M₁ _).1
    have hu1_le : u₁ t ≤ M01 := by
      dsimp only [u₁]
      exact hM01bound _
    have hu2_pos : 0 < u₂ t := by
      dsimp only [u₂]
      exact (gmmDensity_pos_le hk₂ M₂ _).1
    have hu2_le : u₂ t ≤ M02 := by
      dsimp only [u₂]
      exact hM02bound _
    have hu1'' : deriv (deriv u₁) t ≤ -cmin * D₁ := by
      have hC2diff : ContDiff ℝ 2 (fun s : ℝ => gmmDensity M₁ (fun i => a₁ i + s * (b₁ i - a₁ i))) :=
        gmmDensity_seg_contDiff M₁ a₁ b₁
      have hconv := seg_deriv2_le_of_stronglyConcave (gmmDensity M₁) (p₁ j₁) (r₁ j₁) (c₁ j₁)
        (hsc₁ j₁) a₁ b₁ ha1r hb1r hC2diff t ht
      rw [hD1_eq] at hconv
      have h1 : deriv (deriv u₁) t ≤ -(c₁ j₁) * D₁ := by
        simpa only [u₁, v₁] using hconv
      have h2 : -(c₁ j₁) * D₁ ≤ -cmin * D₁ := by
        have hle : cmin * D₁ ≤ c₁ j₁ * D₁ := mul_le_mul_of_nonneg_right (hc1 j₁) hD₁
        have hle2 : -(c₁ j₁) * D₁ = -(c₁ j₁ * D₁) := by ring
        have hle3 : -cmin * D₁ = -(cmin * D₁) := by ring
        rw [hle2, hle3]
        exact neg_le_neg hle
      exact le_trans h1 h2
    have hu2'' : deriv (deriv u₂) t ≤ -cmin * D₂ := by
      have hC2diff : ContDiff ℝ 2 (fun s : ℝ => gmmDensity M₂ (fun j => a₂ j + s * (b₂ j - a₂ j))) :=
        gmmDensity_seg_contDiff M₂ a₂ b₂
      have hconv := seg_deriv2_le_of_stronglyConcave (gmmDensity M₂) (p₂ j₂) (r₂ j₂) (c₂ j₂)
        (hsc₂ j₂) a₂ b₂ ha2r hb2r hC2diff t ht
      rw [hD2_eq] at hconv
      have h1 : deriv (deriv u₂) t ≤ -(c₂ j₂) * D₂ := by
        simpa only [u₂, v₂] using hconv
      have h2 : -(c₂ j₂) * D₂ ≤ -cmin * D₂ := by
        have hle : cmin * D₂ ≤ c₂ j₂ * D₂ := mul_le_mul_of_nonneg_right (hc2 j₂) hD₂
        have hle2 : -(c₂ j₂) * D₂ = -(c₂ j₂ * D₂) := by ring
        have hle3 : -cmin * D₂ = -(cmin * D₂) := by ring
        rw [hle2, hle3]
        exact neg_le_neg hle
      exact le_trans h1 h2
    have hu1' : |deriv u₁ t| ≤ L1max * Real.sqrt D₁ := by
      have hder := gmmDensity_seg_deriv_bound2 hk₁ M₁ a₁ v₁ (dsBallR (p₁ j₁) (r₁ j₁))
        (dsBallR_nonneg _ _) t hball1
      have h1 : |deriv u₁ t| ≤ dsSegDerivBound M₁ (dsBallR (p₁ j₁) (r₁ j₁)) * dsVecNorm v₁ := by
        simpa only [u₁] using hder
      have h2 : dsVecNorm v₁ = Real.sqrt D₁ := rfl
      have h3 : dsSegDerivBound M₁ (dsBallR (p₁ j₁) (r₁ j₁)) * dsVecNorm v₁ ≤
          L1max * Real.sqrt D₁ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right (hL1bound j₁) (Real.sqrt_nonneg D₁)
      exact le_trans h1 h3
    have hu2' : |deriv u₂ t| ≤ L2max * Real.sqrt D₂ := by
      have hder := gmmDensity_seg_deriv_bound2 hk₂ M₂ a₂ v₂ (dsBallR (p₂ j₂) (r₂ j₂))
        (dsBallR_nonneg _ _) t hball2
      have h1 : |deriv u₂ t| ≤ dsSegDerivBound M₂ (dsBallR (p₂ j₂) (r₂ j₂)) * dsVecNorm v₂ := by
        simpa only [u₂] using hder
      have h2 : dsVecNorm v₂ = Real.sqrt D₂ := rfl
      have h3 : dsSegDerivBound M₂ (dsBallR (p₂ j₂) (r₂ j₂)) * dsVecNorm v₂ ≤
          L2max * Real.sqrt D₂ := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right (hL2bound j₂) (Real.sqrt_nonneg D₂)
      exact le_trans h1 h3
    have hterm1 := dsGaussVec_mul_deriv2_le (d := d₂) (ε := ε₁) hε₁ (y := a₂) (v := v₂) (t := t)
      (u := u₁) hC2u1 (R := R2max) (M0 := M01) (c := cmin) (L := L1max) (Du := D₁)
      hR2 hM01 hcmin hL1 hD₁ hball2max heps5 (le_of_lt hu1_pos) hu1_le hu1'' hu1'
    have hterm2 := dsGaussVec_mul_deriv2_le (d := d₁) (ε := ε₂) hε₂ (y := a₁) (v := v₁) (t := t)
      (u := u₂) hC2u2 (R := R1max) (M0 := M02) (c := cmin) (L := L2max) (Du := D₂)
      hR1 hM02 hcmin hL2 hD₂ hball1max heps6 (le_of_lt hu2_pos) hu2_le hu2'' hu2'
    have hderivsplit : deriv (deriv (fun s : ℝ => φ (fun i => a i + s * (b i - a i)))) t =
        deriv (deriv (fun s : ℝ => g₁ s * u₁ s)) t + deriv (deriv (fun s : ℝ => g₂ s * u₂ s)) t := by
      rw [hC2eq]
      exact dsDeriv2_add hC2f1 hC2f2 t
    have hgoal : deriv (deriv (fun s : ℝ => φ (fun i => a i + s * (b i - a i)))) t ≤
        -(cmin / 2) * distSq a b := by
      have hdist : distSq a b = D₁ + D₂ := by
        have h := dsDistSq_split a b
        rw [hD1_eq, hD2_eq] at h
        exact h
      rw [hdist, hderivsplit]
      have hcross1 : ε₁ * R2max * L1max * (D₁ + D₂) ≤ (cmin / 16) * (D₁ + D₂) :=
        mul_le_mul_of_nonneg_right heps1 (by linarith)
      have hcross2 : ε₂ * R1max * L2max * (D₂ + D₁) ≤ (cmin / 16) * (D₂ + D₁) :=
        mul_le_mul_of_nonneg_right heps2 (by linarith)
      have hsq1 : ε₁ ^ 2 * R2max ^ 2 * M01 * D₂ ≤ (cmin / 16) * D₂ :=
        mul_le_mul_of_nonneg_right heps3 hD₂
      have hsq2 : ε₂ ^ 2 * R1max ^ 2 * M02 * D₁ ≤ (cmin / 16) * D₁ :=
        mul_le_mul_of_nonneg_right heps4 hD₁
      have hb1 : deriv (deriv (fun s : ℝ => g₁ s * u₁ s)) t ≤
          -(3 / 4) * cmin * D₁ + (cmin / 16) * (D₁ + D₂) + (cmin / 16) * D₂ :=
        by linarith [hterm1, hcross1, hsq1]
      have hb2 : deriv (deriv (fun s : ℝ => g₂ s * u₂ s)) t ≤
          -(3 / 4) * cmin * D₂ + (cmin / 16) * (D₂ + D₁) + (cmin / 16) * D₁ :=
        by linarith [hterm2, hcross2, hsq2]
      have hadd : deriv (deriv (fun s : ℝ => g₁ s * u₁ s)) t +
            deriv (deriv (fun s : ℝ => g₂ s * u₂ s)) t ≤
          (-(9 / 16) * cmin) * (D₁ + D₂) := by
        have hsum := add_le_add hb1 hb2
        have heq : (-(3 / 4) * cmin * D₁ + (cmin / 16) * (D₁ + D₂) + (cmin / 16) * D₂) +
              (-(3 / 4) * cmin * D₂ + (cmin / 16) * (D₂ + D₁) + (cmin / 16) * D₁)
            = (-(9 / 16) * cmin) * (D₁ + D₂) := by ring
        rwa [heq] at hsum
      have hcoef : (-(9 / 16) * cmin) ≤ -(cmin / 2) := by linarith
      have hdistnonneg : 0 ≤ D₁ + D₂ := by linarith
      have hlast : (-(9 / 16) * cmin) * (D₁ + D₂) ≤ -(cmin / 2) * (D₁ + D₂) :=
        mul_le_mul_of_nonneg_right hcoef hdistnonneg
      exact le_trans hadd hlast
    exact hgoal

end GmmDirectSum
