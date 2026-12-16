module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.StrongMax
public import Lemmas.GmmRegularity
public import Lemmas.BasicGeometry
public import Lemmas.DirectSumAux10
public import Lemmas.DirectSumAux14
public import Lemmas.DirectSumAux15
public import Lemmas.DirectSumAux16
public import Lemmas.DirectSumAux17

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace GmmDirectSum

noncomputable def dsPhi {d₁ d₂ k₁ k₂ : ℕ} (M₁ : EqualWeightGMM d₁ k₁)
    (M₂ : EqualWeightGMM d₂ k₂) (ε₁ ε₂ : ℝ) : Vec (d₁ + d₂) → ℝ :=
  fun x =>
    Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => x (Fin.natAdd d₁ b)) 0) *
        gmmDensity M₁ (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) +
      Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) 0) *
        gmmDensity M₂ (fun b : Fin d₂ => x (Fin.natAdd d₁ b))

lemma dsAssembleModes {d₁ d₂ k₁ k₂ m₁ m₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (M₁ : EqualWeightGMM d₁ k₁) (M₂ : EqualWeightGMM d₂ k₂)
    (M : EqualWeightGMM (d₁ + d₂) (k₁ + k₂))
    (p₁ : Fin m₁ → Vec d₁) (r₁ : Fin m₁ → ℝ) (c₁ : Fin m₁ → ℝ)
    (p₂ : Fin m₂ → Vec d₂) (r₂ : Fin m₂ → ℝ) (c₂ : Fin m₂ → ℝ)
    (hr₁ : ∀ j, 0 < r₁ j) (hr₂ : ∀ j, 0 < r₂ j)
    (hsc₁ : ∀ j, IsStronglyConcaveOnBall (gmmDensity M₁) (p₁ j) (r₁ j) (c₁ j))
    (hsc₂ : ∀ j, IsStronglyConcaveOnBall (gmmDensity M₂) (p₂ j) (r₂ j) (c₂ j))
    (hstrict₁ : ∀ j, ∀ y : Vec d₁, y ≠ p₁ j → distSq y (p₁ j) ≤ (r₁ j) ^ 2 →
      gmmDensity M₁ y < gmmDensity M₁ (p₁ j))
    (hstrict₂ : ∀ j, ∀ y : Vec d₂, y ≠ p₂ j → distSq y (p₂ j) ≤ (r₂ j) ^ 2 →
      gmmDensity M₂ y < gmmDensity M₂ (p₂ j))
    (hsep₁ : ∀ j₁ j₁', j₁ ≠ j₁' → (r₁ j₁ + r₁ j₁') ^ 2 < distSq (p₁ j₁) (p₁ j₁'))
    (hsep₂ : ∀ j₂ j₂', j₂ ≠ j₂' → (r₂ j₂ + r₂ j₂') ^ 2 < distSq (p₂ j₂) (p₂ j₂'))
    {ε₁ ε₂ α cmin rmin R1max R2max M01 M02 : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα : 0 < α) (hcmin : 0 < cmin) (hrmin : 0 < rmin)
    (hM01 : 0 ≤ M01) (hM02 : 0 ≤ M02)
    (hc1 : ∀ j : Fin m₁, cmin ≤ c₁ j) (hc2 : ∀ j : Fin m₂, cmin ≤ c₂ j)
    (hrmin1 : ∀ j : Fin m₁, rmin ≤ r₁ j) (hrmin2 : ∀ j : Fin m₂, rmin ≤ r₂ j)
    (hR1bound : ∀ j : Fin m₁, dsBallR (p₁ j) (r₁ j) ≤ R1max)
    (hR2bound : ∀ j : Fin m₂, dsBallR (p₂ j) (r₂ j) ≤ R2max)
    (hM01bound : ∀ x : Vec d₁, gmmDensity M₁ x ≤ M01)
    (hM02bound : ∀ x : Vec d₂, gmmDensity M₂ x ≤ M02)
    (hdens : ∀ x : Vec (d₁ + d₂), gmmDensity M x = α * dsPhi M₁ M₂ ε₁ ε₂ x)
    (hscφ : ∀ (j₁ : Fin m₁) (j₂ : Fin m₂),
      IsStronglyConcaveOnBall (dsPhi M₁ M₂ ε₁ ε₂)
        (dsProdVec (p₁ j₁) (p₂ j₂)) (min (r₁ j₁) (r₂ j₂)) (cmin / 2))
    (hshift1 : ε₁ * R2max ^ 2 * M01 ≤ cmin * rmin ^ 2 / 40)
    (hshift2 : ε₂ * R1max ^ 2 * M02 ≤ cmin * rmin ^ 2 / 40) :
    HasCertifiedModes (d₁ + d₂) (k₁ + k₂) (m₁ * m₂) := by
  let idx : Fin (m₁ * m₂) → Fin m₁ × Fin m₂ :=
    fun k => (finProdFinEquiv (m := m₁) (n := m₂)).symm k
  let pMode : Fin (m₁ * m₂) → Vec (d₁ + d₂) :=
    fun k => dsProdVec (p₁ (idx k).1) (p₂ (idx k).2)
  let Rpair : Fin (m₁ * m₂) → ℝ :=
    fun k => min (r₁ (idx k).1) (r₂ (idx k).2)
  have hRpair_pos : ∀ k, 0 < Rpair k := fun k => lt_min (hr₁ _) (hr₂ _)
  have hRpair_min1 : ∀ k, Rpair k ≤ r₁ (idx k).1 := fun k => min_le_left _ _
  have hRpair_min2 : ∀ k, Rpair k ≤ r₂ (idx k).2 := fun k => min_le_right _ _
  let rMode : Fin (m₁ * m₂) → ℝ := fun k => Rpair k / 3
  let cMode : Fin (m₁ * m₂) → ℝ := fun k => α * (cmin / 2)
  have hexists : ∀ k : Fin (m₁ * m₂), ∃ q : Vec (d₁ + d₂),
      distSq q (pMode k) ≤ (Rpair k) ^ 2 ∧
      ∀ y : Vec (d₁ + d₂), distSq y (pMode k) ≤ (Rpair k) ^ 2 →
        gmmDensity M y ≤ gmmDensity M q := by
    intro k
    have hcomp := closedBall_distSq_isCompact (pMode k) (Rpair k)
    have hne : Set.Nonempty {x : Vec (d₁ + d₂) | distSq x (pMode k) ≤ (Rpair k) ^ 2} := by
      refine ⟨pMode k, ?_⟩
      show distSq (pMode k) (pMode k) ≤ (Rpair k) ^ 2
      rw [dsDistSq_self]
      exact sq_nonneg _
    have hcont : ContinuousOn (fun x : Vec (d₁ + d₂) => gmmDensity M x)
        {x : Vec (d₁ + d₂) | distSq x (pMode k) ≤ (Rpair k) ^ 2} :=
      (dsGmmDensity_continuous M).continuousOn
    obtain ⟨q, hqmem, hqmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨q, hqmem, fun y hy => hqmax hy⟩
  let qMode : Fin (m₁ * m₂) → Vec (d₁ + d₂) := fun k => Classical.choose (hexists k)
  have hq_ball : ∀ k, distSq (qMode k) (pMode k) ≤ (Rpair k) ^ 2 :=
    fun k => (Classical.choose_spec (hexists k)).1
  have hq_max : ∀ k (y : Vec (d₁ + d₂)),
      distSq y (pMode k) ≤ (Rpair k) ^ 2 →
      gmmDensity M y ≤ gmmDensity M (qMode k) :=
    fun k => (Classical.choose_spec (hexists k)).2
  have hscDens : ∀ k, IsStronglyConcaveOnBall (gmmDensity M) (pMode k) (Rpair k)
      (α * (cmin / 2)) := by
    intro k
    have hφ := hscφ (idx k).1 (idx k).2
    have hsm := dsStronglyConcave_smul hα hφ
    have hfun : (fun x : Vec (d₁ + d₂) => α * dsPhi M₁ M₂ ε₁ ε₂ x) = gmmDensity M :=
      (funext hdens).symm
    rwa [hfun] at hsm
  have hshift_bound : ∀ k, distSq (qMode k) (pMode k) ≤ rmin ^ 2 / 10 := by
    intro k
    let j₁ : Fin m₁ := (idx k).1
    let j₂ : Fin m₂ := (idx k).2
    let q : Vec (d₁ + d₂) := qMode k
    let q₁ : Vec d₁ := fun i => q (Fin.castAdd d₂ i)
    let q₂ : Vec d₂ := fun j => q (Fin.natAdd d₁ j)
    have hpm1 : (fun i : Fin d₁ => pMode k (Fin.castAdd d₂ i)) = p₁ j₁ := by
      funext i
      exact dsProdVec_left (p₁ j₁) (p₂ j₂) i
    have hpm2 : (fun j : Fin d₂ => pMode k (Fin.natAdd d₁ j)) = p₂ j₂ := by
      funext j
      exact dsProdVec_right (p₁ j₁) (p₂ j₂) j
    have hqsplit : distSq q (pMode k) = distSq q₁ (p₁ j₁) + distSq q₂ (p₂ j₂) := by
      have h := dsDistSq_split q (pMode k)
      rw [hpm1, hpm2] at h
      exact h
    have hq1_le : distSq q₁ (p₁ j₁) ≤ (Rpair k) ^ 2 := by
      have h := hq_ball k
      rw [hqsplit] at h
      have := distSq_nonneg q₂ (p₂ j₂)
      linarith
    have hq2_le : distSq q₂ (p₂ j₂) ≤ (Rpair k) ^ 2 := by
      have h := hq_ball k
      rw [hqsplit] at h
      have := distSq_nonneg q₁ (p₁ j₁)
      linarith
    have hq1_r : distSq q₁ (p₁ j₁) ≤ (r₁ j₁) ^ 2 :=
      le_trans hq1_le (by nlinarith [hRpair_pos k, hRpair_min1 k])
    have hq2_r : distSq q₂ (p₂ j₂) ≤ (r₂ j₂) ^ 2 :=
      le_trans hq2_le (by nlinarith [hRpair_pos k, hRpair_min2 k])
    have hmax1 : ∀ y : Vec d₁, distSq y (p₁ j₁) ≤ (r₁ j₁) ^ 2 →
        gmmDensity M₁ y ≤ gmmDensity M₁ (p₁ j₁) := by
      intro y hy
      by_cases h : y = p₁ j₁
      · rw [h]
      · exact le_of_lt (hstrict₁ j₁ y h hy)
    have hmax2 : ∀ y : Vec d₂, distSq y (p₂ j₂) ≤ (r₂ j₂) ^ 2 →
        gmmDensity M₂ y ≤ gmmDensity M₂ (p₂ j₂) := by
      intro y hy
      by_cases h : y = p₂ j₂
      · rw [h]
      · exact le_of_lt (hstrict₂ j₂ y h hy)
    have hdrop1 := strictMax_and_quadDrop_of_stronglyConcave (gmmDensity M₁) (p₁ j₁)
      (r₁ j₁) (c₁ j₁) (hsc₁ j₁) (p₁ j₁) (by rw [dsDistSq_self]; exact sq_nonneg _) hmax1
    have hdrop2 := strictMax_and_quadDrop_of_stronglyConcave (gmmDensity M₂) (p₂ j₂)
      (r₂ j₂) (c₂ j₂) (hsc₂ j₂) (p₂ j₂) (by rw [dsDistSq_self]; exact sq_nonneg _) hmax2
    have hdrop1q := hdrop1 q₁ hq1_r
    have hdrop2q := hdrop2 q₂ hq2_r
    have hcomm1 : distSq (p₁ j₁) q₁ = distSq q₁ (p₁ j₁) := dsDistSq_comm _ _
    have hcomm2 : distSq (p₂ j₂) q₂ = distSq q₂ (p₂ j₂) := dsDistSq_comm _ _
    rw [hcomm1] at hdrop1q
    rw [hcomm2] at hdrop2q
    have hpmem : distSq (pMode k) (pMode k) ≤ (Rpair k) ^ 2 := by
      rw [dsDistSq_self]; exact sq_nonneg _
    have hMp_le : gmmDensity M (pMode k) ≤ gmmDensity M q := hq_max k (pMode k) hpmem
    have hφp_le_φq : dsPhi M₁ M₂ ε₁ ε₂ (pMode k) ≤ dsPhi M₁ M₂ ε₁ ε₂ q := by
      have h' : α * dsPhi M₁ M₂ ε₁ ε₂ (pMode k) ≤ α * dsPhi M₁ M₂ ε₁ ε₂ q := by
        rwa [← hdens (pMode k), ← hdens q]
      exact le_of_mul_le_mul_left h' hα
    let f1p : ℝ := gmmDensity M₁ (p₁ j₁)
    let f1q : ℝ := gmmDensity M₁ q₁
    let f2p : ℝ := gmmDensity M₂ (p₂ j₂)
    let f2q : ℝ := gmmDensity M₂ q₂
    have hf1p_pos : 0 < f1p := (gmmDensity_pos_le hk₁ M₁ _).1
    have hf2p_pos : 0 < f2p := (gmmDensity_pos_le hk₂ M₂ _).1
    have hf1q_pos : 0 < f1q := (gmmDensity_pos_le hk₁ M₁ _).1
    have hf2q_pos : 0 < f2q := (gmmDensity_pos_le hk₂ M₂ _).1
    have hf1pM : f1p ≤ M01 := hM01bound _
    have hf2pM : f2p ≤ M02 := hM02bound _
    let δ1 : ℝ := (ε₁ / 2) * distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0
    let δ2 : ℝ := (ε₂ / 2) * distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0
    have hE1p_ge : 1 - δ1 ≤ Real.exp (-(ε₁ / 2) *
        distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0) := by
      have h := Real.add_one_le_exp (-δ1)
      have heq : -(ε₁ / 2) * distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0 = -δ1 := by
        dsimp only [δ1]; ring
      rw [heq]
      linarith
    have hE2p_ge : 1 - δ2 ≤ Real.exp (-(ε₂ / 2) *
        distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0) := by
      have h := Real.add_one_le_exp (-δ2)
      have heq : -(ε₂ / 2) * distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0 = -δ2 := by
        dsimp only [δ2]; ring
      rw [heq]
      linarith
    have hE1q_le : Real.exp (-(ε₁ / 2) *
        distSq (fun b : Fin d₂ => q (Fin.natAdd d₁ b)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := distSq_nonneg (fun b : Fin d₂ => q (Fin.natAdd d₁ b)) 0
      nlinarith [hε₁]
    have hE2q_le : Real.exp (-(ε₂ / 2) *
        distSq (fun a : Fin d₁ => q (Fin.castAdd d₂ a)) 0) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have := distSq_nonneg (fun a : Fin d₁ => q (Fin.castAdd d₂ a)) 0
      nlinarith [hε₂]
    have hφp_eq : dsPhi M₁ M₂ ε₁ ε₂ (pMode k) =
        Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0) * f1p +
        Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0) * f2p := by
      dsimp only [dsPhi, f1p, f2p, j₁, j₂]
      rw [hpm1, hpm2]
    have hφp_lower : (1 - δ1) * f1p + (1 - δ2) * f2p ≤ dsPhi M₁ M₂ ε₁ ε₂ (pMode k) := by
      have h1 : (1 - δ1) * f1p ≤ Real.exp (-(ε₁ / 2) *
          distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0) * f1p :=
        mul_le_mul_of_nonneg_right hE1p_ge hf1p_pos.le
      have h2 : (1 - δ2) * f2p ≤ Real.exp (-(ε₂ / 2) *
          distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0) * f2p :=
        mul_le_mul_of_nonneg_right hE2p_ge hf2p_pos.le
      rw [hφp_eq]
      linarith
    have hφq_eq : dsPhi M₁ M₂ ε₁ ε₂ q =
        Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => q (Fin.natAdd d₁ b)) 0) * f1q +
        Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => q (Fin.castAdd d₂ a)) 0) * f2q := by
      dsimp only [dsPhi, f1q, f2q, q₁, q₂]
    have hφq_upper : dsPhi M₁ M₂ ε₁ ε₂ q ≤ f1q + f2q := by
      have h1 : Real.exp (-(ε₁ / 2) *
          distSq (fun b : Fin d₂ => q (Fin.natAdd d₁ b)) 0) * f1q ≤ 1 * f1q :=
        mul_le_mul_of_nonneg_right hE1q_le hf1q_pos.le
      have h2 : Real.exp (-(ε₂ / 2) *
          distSq (fun a : Fin d₁ => q (Fin.castAdd d₂ a)) 0) * f2q ≤ 1 * f2q :=
        mul_le_mul_of_nonneg_right hE2q_le hf2q_pos.le
      rw [hφq_eq]
      linarith
    have hshift_ineq : (1 - δ1) * f1p + (1 - δ2) * f2p ≤ f1q + f2q :=
      le_trans hφp_lower (le_trans hφp_le_φq hφq_upper)
    have hp2bound : distSq (fun b : Fin d₂ => pMode k (Fin.natAdd d₁ b)) 0 ≤ R2max ^ 2 := by
      rw [hpm2]
      have h1 := dsDistSq_zero_le_ballR_sq (p₂ j₂) (r₂ j₂) (p₂ j₂)
        (by rw [dsDistSq_self]; exact sq_nonneg _)
      have h2 : (dsBallR (p₂ j₂) (r₂ j₂)) ^ 2 ≤ R2max ^ 2 :=
        pow_le_pow_left₀ (dsBallR_nonneg _ _) (hR2bound j₂) 2
      exact le_trans h1 h2
    have hp1bound : distSq (fun a : Fin d₁ => pMode k (Fin.castAdd d₂ a)) 0 ≤ R1max ^ 2 := by
      rw [hpm1]
      have h1 := dsDistSq_zero_le_ballR_sq (p₁ j₁) (r₁ j₁) (p₁ j₁)
        (by rw [dsDistSq_self]; exact sq_nonneg _)
      have h2 : (dsBallR (p₁ j₁) (r₁ j₁)) ^ 2 ≤ R1max ^ 2 :=
        pow_le_pow_left₀ (dsBallR_nonneg _ _) (hR1bound j₁) 2
      exact le_trans h1 h2
    have hδ1M : δ1 * f1p ≤ cmin * rmin ^ 2 / 80 := by
      have h1 : δ1 ≤ (ε₁ / 2) * R2max ^ 2 :=
        mul_le_mul_of_nonneg_left hp2bound (by positivity)
      have h2 : δ1 * f1p ≤ ((ε₁ / 2) * R2max ^ 2) * M01 :=
        mul_le_mul h1 hf1pM hf1p_pos.le (by positivity)
      have heq : ((ε₁ / 2) * R2max ^ 2) * M01 = (ε₁ * R2max ^ 2 * M01) / 2 := by ring
      rw [heq] at h2
      have h3 : (ε₁ * R2max ^ 2 * M01) / 2 ≤ (cmin * rmin ^ 2 / 40) / 2 :=
        div_le_div_of_nonneg_right hshift1 (by norm_num)
      have h4 : (cmin * rmin ^ 2 / 40) / 2 = cmin * rmin ^ 2 / 80 := by ring
      linarith
    have hδ2M : δ2 * f2p ≤ cmin * rmin ^ 2 / 80 := by
      have h1 : δ2 ≤ (ε₂ / 2) * R1max ^ 2 :=
        mul_le_mul_of_nonneg_left hp1bound (by positivity)
      have h2 : δ2 * f2p ≤ ((ε₂ / 2) * R1max ^ 2) * M02 :=
        mul_le_mul h1 hf2pM hf2p_pos.le (by positivity)
      have heq : ((ε₂ / 2) * R1max ^ 2) * M02 = (ε₂ * R1max ^ 2 * M02) / 2 := by ring
      rw [heq] at h2
      have h3 : (ε₂ * R1max ^ 2 * M02) / 2 ≤ (cmin * rmin ^ 2 / 40) / 2 :=
        div_le_div_of_nonneg_right hshift2 (by norm_num)
      have h4 : (cmin * rmin ^ 2 / 40) / 2 = cmin * rmin ^ 2 / 80 := by ring
      linarith
    have hsum_f : f1p - f1q + (f2p - f2q) ≤ δ1 * f1p + δ2 * f2p := by linarith [hshift_ineq]
    have hsum_f2 : δ1 * f1p + δ2 * f2p ≤ cmin * rmin ^ 2 / 40 := by linarith [hδ1M, hδ2M]
    have hlow1 : (cmin / 4) * distSq q₁ (p₁ j₁) ≤ f1p - f1q := by
      have h1 : (cmin / 4) * distSq q₁ (p₁ j₁) ≤ (c₁ j₁ / 4) * distSq q₁ (p₁ j₁) :=
        mul_le_mul_of_nonneg_right (by have := hc1 j₁; linarith) (distSq_nonneg _ _)
      linarith [hdrop1q]
    have hlow2 : (cmin / 4) * distSq q₂ (p₂ j₂) ≤ f2p - f2q := by
      have h1 : (cmin / 4) * distSq q₂ (p₂ j₂) ≤ (c₂ j₂ / 4) * distSq q₂ (p₂ j₂) :=
        mul_le_mul_of_nonneg_right (by have := hc2 j₂; linarith) (distSq_nonneg _ _)
      linarith [hdrop2q]
    have hle_total : (cmin / 4) * (distSq q₁ (p₁ j₁) + distSq q₂ (p₂ j₂)) ≤
        cmin * rmin ^ 2 / 40 := by linarith [hlow1, hlow2, hsum_f, hsum_f2]
    have hle_q : (cmin / 4) * distSq q (pMode k) ≤ cmin * rmin ^ 2 / 40 := by
      rw [hqsplit]
      linarith [hle_total]
    have hfinal_le : distSq q (pMode k) ≤ rmin ^ 2 / 10 := by
      have h1 : cmin * distSq q (pMode k) ≤ cmin * (rmin ^ 2 / 10) := by
        have hmul := mul_le_mul_of_nonneg_left hle_q (by norm_num : (0 : ℝ) ≤ 4)
        have hl : 4 * ((cmin / 4) * distSq q (pMode k)) = cmin * distSq q (pMode k) := by ring
        have hr : 4 * (cmin * rmin ^ 2 / 40) = cmin * (rmin ^ 2 / 10) := by ring
        linarith [hmul, hl, hr]
      exact le_of_mul_le_mul_left h1 hcmin
    exact hfinal_le
  have hshift_lt : ∀ k, distSq (qMode k) (pMode k) < (rMode k) ^ 2 := by
    intro k
    have hrle : rmin ≤ Rpair k := le_min (hrmin1 (idx k).1) (hrmin2 (idx k).2)
    have hRpos := hRpair_pos k
    have hsq : rmin ^ 2 ≤ (Rpair k) ^ 2 := by nlinarith [hrmin, hrle]
    have h1 := hshift_bound k
    have h2 : rmin ^ 2 / 10 < (Rpair k / 3) ^ 2 := by
      have ha : rmin ^ 2 / 10 ≤ (Rpair k) ^ 2 / 10 := by nlinarith
      have hb : (Rpair k) ^ 2 / 10 < (Rpair k) ^ 2 / 9 := by nlinarith [sq_pos_of_pos hRpos]
      have hc : (Rpair k) ^ 2 / 9 = (Rpair k / 3) ^ 2 := by ring
      linarith
    exact lt_of_le_of_lt h1 h2
  have hball_sub : ∀ k (y : Vec (d₁ + d₂)),
      distSq y (qMode k) ≤ (rMode k) ^ 2 → distSq y (pMode k) ≤ (Rpair k) ^ 2 := by
    intro k y hy
    have hRpos := hRpair_pos k
    have hrmode_nonneg : 0 ≤ rMode k := by
      dsimp only [rMode]
      exact div_nonneg (hRpair_pos k).le (by norm_num)
    have hsqrt_yq : Real.sqrt (distSq y (qMode k)) ≤ rMode k := by
      have h := Real.sqrt_le_sqrt hy
      rwa [Real.sqrt_sq hrmode_nonneg] at h
    have hsqrt_qp : Real.sqrt (distSq (qMode k) (pMode k)) ≤ rMode k := by
      have h := Real.sqrt_le_sqrt (le_of_lt (hshift_lt k))
      rwa [Real.sqrt_sq hrmode_nonneg] at h
    have htri := dsSqrtDistSq_add_le y (qMode k) (pMode k)
    have hsqrt_le : Real.sqrt (distSq y (pMode k)) ≤ 2 * Rpair k / 3 := by
      have hr : 2 * rMode k = 2 * Rpair k / 3 := by dsimp only [rMode]; ring
      linarith
    have hsq_le : distSq y (pMode k) ≤ (2 * Rpair k / 3) ^ 2 := by
      rw [← Real.sq_sqrt (distSq_nonneg y (pMode k))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hc2 : (2 * Rpair k / 3) ^ 2 ≤ (Rpair k) ^ 2 := by nlinarith [hRpos]
    linarith
  have hsc_sub : ∀ k, IsStronglyConcaveOnBall (gmmDensity M) (qMode k) (rMode k) (cMode k) := by
    intro k
    have hmono := dsStronglyConcaveOnBall_mono (hscDens k) (fun y hy => hball_sub k y hy)
    simpa only [cMode] using hmono
  have hstrict_q : ∀ k, ∀ y : Vec (d₁ + d₂), y ≠ qMode k →
      distSq y (qMode k) ≤ (rMode k) ^ 2 →
      gmmDensity M y < gmmDensity M (qMode k) := by
    intro k y hyne hy
    have hmaxq : ∀ z : Vec (d₁ + d₂), distSq z (qMode k) ≤ (rMode k) ^ 2 →
        gmmDensity M z ≤ gmmDensity M (qMode k) :=
      fun z hz => hq_max k z (hball_sub k z hz)
    have hqball : distSq (qMode k) (qMode k) ≤ (rMode k) ^ 2 := by
      rw [dsDistSq_self]; exact sq_nonneg _
    have hdrop := strictMax_and_quadDrop_of_stronglyConcave (gmmDensity M) (qMode k) (rMode k)
      (cMode k) (hsc_sub k) (qMode k) hqball hmaxq y hy
    have hpos : 0 < distSq (qMode k) y := dsDistSq_pos_of_ne (Ne.symm hyne)
    have hcpos : 0 < cMode k := by dsimp only [cMode]; positivity
    have hprod : 0 < (cMode k / 4) * distSq (qMode k) y := mul_pos (by positivity) hpos
    linarith
  have hsplit_pMode : ∀ k k' : Fin (m₁ * m₂),
      distSq (pMode k) (pMode k') =
        distSq (p₁ (idx k).1) (p₁ (idx k').1) +
          distSq (p₂ (idx k).2) (p₂ (idx k').2) := by
    intro k k'
    have h := dsDistSq_split (pMode k) (pMode k')
    have h1 : (fun i : Fin d₁ => pMode k (Fin.castAdd d₂ i)) = p₁ (idx k).1 := by
      funext i; exact dsProdVec_left (p₁ (idx k).1) (p₂ (idx k).2) i
    have h2 : (fun j : Fin d₂ => pMode k (Fin.natAdd d₁ j)) = p₂ (idx k).2 := by
      funext j; exact dsProdVec_right (p₁ (idx k).1) (p₂ (idx k).2) j
    have h1' : (fun i : Fin d₁ => pMode k' (Fin.castAdd d₂ i)) = p₁ (idx k').1 := by
      funext i; exact dsProdVec_left (p₁ (idx k').1) (p₂ (idx k').2) i
    have h2' : (fun j : Fin d₂ => pMode k' (Fin.natAdd d₁ j)) = p₂ (idx k').2 := by
      funext j; exact dsProdVec_right (p₁ (idx k').1) (p₂ (idx k').2) j
    rw [h1, h2, h1', h2'] at h
    exact h
  have hsep_q : ∀ k k' : Fin (m₁ * m₂), k ≠ k' →
      (rMode k + rMode k') ^ 2 < distSq (qMode k) (qMode k') := by
    intro k k' hne
    have hidx : idx k ≠ idx k' := by
      intro h
      exact hne ((finProdFinEquiv (m := m₁) (n := m₂)).symm.injective h)
    have hcase : (idx k).1 ≠ (idx k').1 ∨ (idx k).2 ≠ (idx k').2 := by
      by_contra h
      push Not at h
      exact hidx (Prod.ext h.1 h.2)
    have hDpk : (Rpair k + Rpair k') ^ 2 < distSq (pMode k) (pMode k') := by
      rcases hcase with h1 | h2
      · have hs := hsep₁ (idx k).1 (idx k').1 h1
        have hle : Rpair k + Rpair k' ≤ r₁ (idx k).1 + r₁ (idx k').1 :=
          add_le_add (hRpair_min1 k) (hRpair_min1 k')
        have hle2 : (Rpair k + Rpair k') ^ 2 ≤ (r₁ (idx k).1 + r₁ (idx k').1) ^ 2 := by
          exact pow_le_pow_left₀ (by linarith [hRpair_pos k, hRpair_pos k']) hle 2
        have hsplit := hsplit_pMode k k'
        have hpart : distSq (p₁ (idx k).1) (p₁ (idx k').1) ≤
            distSq (p₁ (idx k).1) (p₁ (idx k').1) + distSq (p₂ (idx k).2) (p₂ (idx k').2) :=
          by have := distSq_nonneg (p₂ (idx k).2) (p₂ (idx k').2); linarith
        linarith
      · have hs := hsep₂ (idx k).2 (idx k').2 h2
        have hle : Rpair k + Rpair k' ≤ r₂ (idx k).2 + r₂ (idx k').2 :=
          add_le_add (hRpair_min2 k) (hRpair_min2 k')
        have hle2 : (Rpair k + Rpair k') ^ 2 ≤ (r₂ (idx k).2 + r₂ (idx k').2) ^ 2 := by
          exact pow_le_pow_left₀ (by linarith [hRpair_pos k, hRpair_pos k']) hle 2
        have hsplit := hsplit_pMode k k'
        have hpart : distSq (p₂ (idx k).2) (p₂ (idx k').2) ≤
            distSq (p₁ (idx k).1) (p₁ (idx k').1) + distSq (p₂ (idx k).2) (p₂ (idx k').2) :=
          by have := distSq_nonneg (p₁ (idx k).1) (p₁ (idx k').1); linarith
        linarith
    have hRsum_nonneg : 0 ≤ Rpair k + Rpair k' := by linarith [hRpair_pos k, hRpair_pos k']
    have hsqrt_pp : Rpair k + Rpair k' < Real.sqrt (distSq (pMode k) (pMode k')) :=
      (Real.lt_sqrt hRsum_nonneg).mpr hDpk
    have htri1 := dsSqrtDistSq_add_le (pMode k) (qMode k) (pMode k')
    have htri2 := dsSqrtDistSq_add_le (qMode k) (qMode k') (pMode k')
    have hsp1 : Real.sqrt (distSq (pMode k) (qMode k)) ≤ rMode k := by
      have hsq : distSq (pMode k) (qMode k) < (rMode k) ^ 2 :=
        (dsDistSq_comm _ _).trans_lt (hshift_lt k)
      have h := Real.sqrt_le_sqrt (le_of_lt hsq)
      have hrm : 0 ≤ rMode k := by
        dsimp only [rMode]
        exact div_nonneg (hRpair_pos k).le (by norm_num)
      rwa [Real.sqrt_sq hrm] at h
    have hsp2 : Real.sqrt (distSq (qMode k') (pMode k')) ≤ rMode k' := by
      have h := Real.sqrt_le_sqrt (le_of_lt (hshift_lt k'))
      have hrm : 0 ≤ rMode k' := by
        dsimp only [rMode]
        exact div_nonneg (hRpair_pos k').le (by norm_num)
      rwa [Real.sqrt_sq hrm] at h
    have hlow : Real.sqrt (distSq (pMode k) (pMode k')) -
        Real.sqrt (distSq (pMode k) (qMode k)) -
        Real.sqrt (distSq (qMode k') (pMode k')) ≤
        Real.sqrt (distSq (qMode k) (qMode k')) := by linarith [htri1, htri2]
    have hsqrt_q : rMode k + rMode k' < Real.sqrt (distSq (qMode k) (qMode k')) := by
      have hrm_eq : rMode k + rMode k' = (Rpair k + Rpair k') / 3 := by dsimp only [rMode]; ring
      have htmp : (Rpair k + Rpair k') / 3 < Real.sqrt (distSq (qMode k) (qMode k')) := by
        linarith [hlow, hsqrt_pp, hsp1, hsp2, hrm_eq]
      linarith [hrm_eq, htmp]
    have hrm_nonneg : 0 ≤ rMode k + rMode k' := by
      have h1 : 0 ≤ rMode k := by
        dsimp only [rMode]
        exact div_nonneg (hRpair_pos k).le (by norm_num)
      have h2 : 0 ≤ rMode k' := by
        dsimp only [rMode]
        exact div_nonneg (hRpair_pos k').le (by norm_num)
      exact add_nonneg h1 h2
    exact (Real.lt_sqrt hrm_nonneg).mp hsqrt_q
  have hrMode_pos : ∀ k, 0 < rMode k := by
    intro k
    have h1 : 0 < Rpair k * (1 / 3 : ℝ) := mul_pos (hRpair_pos k) (by norm_num)
    have heq : Rpair k / 3 = Rpair k * (1 / 3 : ℝ) := by ring
    dsimp only [rMode]
    rwa [heq]
  exact ⟨M, qMode, rMode, cMode, hrMode_pos, hsep_q, hsc_sub, hstrict_q⟩

end GmmDirectSum
