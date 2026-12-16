module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux12

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsExistsEps0' {c rmin R1 R2 L1 L2 M01 M02 : ℝ} (hc : 0 < c) (hr : 0 < rmin)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hM01 : 0 ≤ M01) (hM02 : 0 ≤ M02) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε1 ε2 : ℝ, 0 < ε1 → ε1 ≤ ε0 → 0 < ε2 → ε2 ≤ ε0 →
      ε1 * R2 * L1 ≤ c / 16 ∧ ε2 * R1 * L2 ≤ c / 16 ∧
      ε1 ^ 2 * R2 ^ 2 * M01 ≤ c / 16 ∧ ε2 ^ 2 * R1 ^ 2 * M02 ≤ c / 16 ∧
      ε1 * R2 ^ 2 ≤ 1 / 2 ∧ ε2 * R1 ^ 2 ≤ 1 / 2 ∧
      ε1 * R2 ^ 2 * M01 ≤ c * rmin ^ 2 / 40 ∧ ε2 * R1 ^ 2 * M02 ≤ c * rmin ^ 2 / 40 := by
  obtain ⟨εbase, hεbasepos, hbase⟩ := dsExistsEps0 hc hR1 hR2 hL1 hL2 hM01 hM02
  let A : ℝ := R2 ^ 2 * M01
  let B : ℝ := R1 ^ 2 * M02
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg R2) hM01
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg R1) hM02
  have hδ : 0 < c * rmin ^ 2 / 40 := by positivity
  let tA : ℝ := (c * rmin ^ 2 / 40) / (A + 1)
  let tB : ℝ := (c * rmin ^ 2 / 40) / (B + 1)
  have htApos : 0 < tA := by dsimp only [tA]; positivity
  have htBpos : 0 < tB := by dsimp only [tB]; positivity
  let ε0 : ℝ := min εbase (min tA tB)
  have hε0pos : 0 < ε0 := by
    dsimp only [ε0]
    exact lt_min hεbasepos (lt_min htApos htBpos)
  refine ⟨ε0, hε0pos, ?_⟩
  intro ε1 ε2 hε1pos hε1le hε2pos hε2le
  have hε1base : ε1 ≤ εbase := le_trans hε1le (min_le_left _ _)
  have hε2base : ε2 ≤ εbase := le_trans hε2le (min_le_left _ _)
  have hε1tA : ε1 ≤ tA := le_trans hε1le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε1tB : ε1 ≤ tB := le_trans hε1le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε2tA : ε2 ≤ tA := le_trans hε2le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε2tB : ε2 ≤ tB := le_trans hε2le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hbase14 := hbase ε1 ε2 hε1pos hε1base hε2pos hε2base
  have h7 : ε1 * R2 ^ 2 * M01 ≤ c * rmin ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right hε1tA hA
    have h2 : tA * A ≤ c * rmin ^ 2 / 40 := by
      dsimp only [tA]
      exact dsDivSuccMulLe (c * rmin ^ 2 / 40) A (by positivity) hA
    have hgoal : ε1 * A ≤ c * rmin ^ 2 / 40 := le_trans h h2
    have hring : ε1 * R2 ^ 2 * M01 = ε1 * A := by dsimp only [A]; ring
    rwa [hring]
  have h8 : ε2 * R1 ^ 2 * M02 ≤ c * rmin ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right hε2tB hB
    have h2 : tB * B ≤ c * rmin ^ 2 / 40 := by
      dsimp only [tB]
      exact dsDivSuccMulLe (c * rmin ^ 2 / 40) B (by positivity) hB
    have hgoal : ε2 * B ≤ c * rmin ^ 2 / 40 := le_trans h h2
    have hring : ε2 * R1 ^ 2 * M02 = ε2 * B := by dsimp only [B]; ring
    rwa [hring]
  exact ⟨hbase14.1, hbase14.2.1, hbase14.2.2.1, hbase14.2.2.2.1, hbase14.2.2.2.2.1,
    hbase14.2.2.2.2.2, h7, h8⟩

end GmmDirectSum
