module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux1
public import Lemmas.DirectSumAux2
public import Lemmas.DirectSumAux3
public import Lemmas.DirectSumAux4
public import Lemmas.DirectSumAux5
public import Lemmas.DirectSumAux11
public import Lemmas.DirectSumAux13
public import Lemmas.DirectSumAux14
public import Lemmas.DirectSumAux18
public import Lemmas.DirectSumAux19

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace GmmDirectSum

theorem direct_sum_modes_core
    (d₁ d₂ k₁ k₂ m₁ m₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : HasCertifiedModes d₁ k₁ m₁) (h₂ : HasCertifiedModes d₂ k₂ m₂) :
    HasCertifiedModes (d₁ + d₂) (k₁ + k₂) (m₁ * m₂) := by
  by_cases hzero : m₁ = 0 ∨ m₂ = 0
  · have hmul : m₁ * m₂ = 0 := by
      rcases hzero with h | h <;> simp [h]
    rw [hmul]
    exact hasCertifiedModes_zero (d₁ + d₂) (k₁ + k₂)
  · push Not at hzero
    obtain ⟨hm₁, hm₂⟩ := hzero
    obtain ⟨M₁, p₁, r₁, c₁, hr₁, hsep₁, hsc₁, hstrict₁⟩ := h₁
    obtain ⟨M₂, p₂, r₂, c₂, hr₂, hsep₂, hsc₂, hstrict₂⟩ := h₂
    let M01 : ℝ := ((k₁ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₁))⁻¹ *
      ∑ i : Fin k₁, Real.sqrt (M₁.prec i).mat.det
    let M02 : ℝ := ((k₂ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₂))⁻¹ *
      ∑ i : Fin k₂, Real.sqrt (M₂.prec i).mat.det
    have hM01bound : ∀ x : Vec d₁, gmmDensity M₁ x ≤ M01 := fun x =>
      (gmmDensity_pos_le hk₁ M₁ x).2
    have hM02bound : ∀ x : Vec d₂, gmmDensity M₂ x ≤ M02 := fun x =>
      (gmmDensity_pos_le hk₂ M₂ x).2
    have hM01pos : 0 < M01 := by
      have h := gmmDensity_pos_le hk₁ M₁ 0
      linarith [h.1, h.2]
    have hM02pos : 0 < M02 := by
      have h := gmmDensity_pos_le hk₂ M₂ 0
      linarith [h.1, h.2]
    haveI : Nonempty (Fin m₁) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm₁)
    haveI : Nonempty (Fin m₂) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm₂)
    have hne1 : (Finset.univ : Finset (Fin m₁)).Nonempty := Finset.univ_nonempty
    have hne2 : (Finset.univ : Finset (Fin m₂)).Nonempty := Finset.univ_nonempty
    obtain ⟨j1c, -, hj1c⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m₁)) c₁ hne1
    obtain ⟨j2c, -, hj2c⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m₂)) c₂ hne2
    let cmin : ℝ := min (c₁ j1c) (c₂ j2c)
    have hcmin_pos : 0 < cmin := lt_min (hsc₁ j1c).1 (hsc₂ j2c).1
    have hc1 : ∀ j : Fin m₁, cmin ≤ c₁ j :=
      fun j => le_trans (min_le_left _ _) (hj1c j (Finset.mem_univ j))
    have hc2 : ∀ j : Fin m₂, cmin ≤ c₂ j :=
      fun j => le_trans (min_le_right _ _) (hj2c j (Finset.mem_univ j))
    obtain ⟨j1r, -, hj1r⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m₁)) r₁ hne1
    obtain ⟨j2r, -, hj2r⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m₂)) r₂ hne2
    let rmin : ℝ := min (r₁ j1r) (r₂ j2r)
    have hrmin_pos : 0 < rmin := lt_min (hr₁ j1r) (hr₂ j2r)
    have hrmin1 : ∀ j : Fin m₁, rmin ≤ r₁ j :=
      fun j => le_trans (min_le_left _ _) (hj1r j (Finset.mem_univ j))
    have hrmin2 : ∀ j : Fin m₂, rmin ≤ r₂ j :=
      fun j => le_trans (min_le_right _ _) (hj2r j (Finset.mem_univ j))
    obtain ⟨j1R, -, hj1R⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m₁))
      (fun j : Fin m₁ => dsBallR (p₁ j) (r₁ j)) hne1
    obtain ⟨j2R, -, hj2R⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m₂))
      (fun j : Fin m₂ => dsBallR (p₂ j) (r₂ j)) hne2
    let R1max : ℝ := dsBallR (p₁ j1R) (r₁ j1R)
    let R2max : ℝ := dsBallR (p₂ j2R) (r₂ j2R)
    have hR1nonneg : 0 ≤ R1max := dsBallR_nonneg _ _
    have hR2nonneg : 0 ≤ R2max := dsBallR_nonneg _ _
    have hR1bound : ∀ j : Fin m₁, dsBallR (p₁ j) (r₁ j) ≤ R1max :=
      fun j => hj1R j (Finset.mem_univ j)
    have hR2bound : ∀ j : Fin m₂, dsBallR (p₂ j) (r₂ j) ≤ R2max :=
      fun j => hj2R j (Finset.mem_univ j)
    obtain ⟨j1L, -, hj1L⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m₁))
      (fun j : Fin m₁ => dsSegDerivBound M₁ (dsBallR (p₁ j) (r₁ j))) hne1
    obtain ⟨j2L, -, hj2L⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m₂))
      (fun j : Fin m₂ => dsSegDerivBound M₂ (dsBallR (p₂ j) (r₂ j))) hne2
    let L1max : ℝ := dsSegDerivBound M₁ (dsBallR (p₁ j1L) (r₁ j1L))
    let L2max : ℝ := dsSegDerivBound M₂ (dsBallR (p₂ j2L) (r₂ j2L))
    have hL1nonneg : 0 ≤ L1max := dsSegDerivBound_nonneg hk₁ M₁ (dsBallR_nonneg _ _)
    have hL2nonneg : 0 ≤ L2max := dsSegDerivBound_nonneg hk₂ M₂ (dsBallR_nonneg _ _)
    have hL1bound : ∀ j : Fin m₁,
        dsSegDerivBound M₁ (dsBallR (p₁ j) (r₁ j)) ≤ L1max :=
      fun j => hj1L j (Finset.mem_univ j)
    have hL2bound : ∀ j : Fin m₂,
        dsSegDerivBound M₂ (dsBallR (p₂ j) (r₂ j)) ≤ L2max :=
      fun j => hj2L j (Finset.mem_univ j)
    obtain ⟨ε0, hε0pos, hε0spec⟩ := dsExistsEps0'
      (c := cmin) (rmin := rmin) (R1 := R1max) (R2 := R2max)
      (L1 := L1max) (L2 := L2max) (M01 := M01) (M02 := M02)
      hcmin_pos hrmin_pos hR1nonneg hR2nonneg hL1nonneg hL2nonneg hM01pos.le hM02pos.le
    obtain ⟨ε₁, ε₂, α, hε1pos, hε2pos, hαpos, hε1le, hε2le, hrel1, hrel2⟩ :=
      dsExistsBlockParams hd₁ hd₂ hk₁ hk₂ hε0pos
    obtain ⟨heps1, heps2, heps3, heps4, heps5, heps6, heps7, heps8⟩ :=
      hε0spec ε₁ ε₂ hε1pos hε1le hε2pos hε2le
    obtain ⟨M, hM⟩ := blockGMM_density hk₁ hk₂ M₁ M₂ hε1pos hε2pos hrel1 hrel2
    have hdens : ∀ x : Vec (d₁ + d₂), gmmDensity M x = α * dsPhi M₁ M₂ ε₁ ε₂ x := by
      intro x
      rw [hM x]
      rfl
    have hscφ_raw := dsProdStronglyConcave (hk₁ := hk₁) (hk₂ := hk₂)
      (M₁ := M₁) (M₂ := M₂) (p₁ := p₁) (r₁ := r₁) (c₁ := c₁)
      (p₂ := p₂) (r₂ := r₂) (c₂ := c₂)
      hr₁ hr₂ hsc₁ hsc₂
      (ε₁ := ε₁) (ε₂ := ε₂) (cmin := cmin) (R1max := R1max) (R2max := R2max)
      (L1max := L1max) (L2max := L2max) (M01 := M01) (M02 := M02)
      hε1pos hε2pos hcmin_pos hR1nonneg hR2nonneg hL1nonneg hL2nonneg
      hM01pos.le hM02pos.le hc1 hc2 hR1bound hR2bound hL1bound hL2bound
      hM01bound hM02bound heps1 heps2 heps3 heps4 heps5 heps6
    have hscφ : ∀ (j₁ : Fin m₁) (j₂ : Fin m₂),
        IsStronglyConcaveOnBall (dsPhi M₁ M₂ ε₁ ε₂)
          (dsProdVec (p₁ j₁) (p₂ j₂)) (min (r₁ j₁) (r₂ j₂)) (cmin / 2) :=
      hscφ_raw
    exact dsAssembleModes hk₁ hk₂ M₁ M₂ M p₁ r₁ c₁ p₂ r₂ c₂ hr₁ hr₂ hsc₁ hsc₂
      hstrict₁ hstrict₂ hsep₁ hsep₂ hε1pos hε2pos hαpos hcmin_pos hrmin_pos
      hM01pos.le hM02pos.le hc1 hc2 hrmin1 hrmin2 hR1bound hR2bound hM01bound hM02bound
      hdens hscφ heps7 heps8

end GmmDirectSum
