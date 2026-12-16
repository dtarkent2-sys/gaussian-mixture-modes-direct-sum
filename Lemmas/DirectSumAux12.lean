module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsDivSuccMulLe (δ A : ℝ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) :
    (δ / (A + 1)) * A ≤ δ := by
  have hpos : 0 < A + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

lemma dsExistsEps0 {c R1 R2 L1 L2 M01 M02 : ℝ} (hc : 0 < c)
    (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hM01 : 0 ≤ M01) (hM02 : 0 ≤ M02) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε1 ε2 : ℝ, 0 < ε1 → ε1 ≤ ε0 → 0 < ε2 → ε2 ≤ ε0 →
      ε1 * R2 * L1 ≤ c / 16 ∧ ε2 * R1 * L2 ≤ c / 16 ∧
      ε1 ^ 2 * R2 ^ 2 * M01 ≤ c / 16 ∧ ε2 ^ 2 * R1 ^ 2 * M02 ≤ c / 16 ∧
      ε1 * R2 ^ 2 ≤ 1 / 2 ∧ ε2 * R1 ^ 2 ≤ 1 / 2 := by
  let A : ℝ := R2 * L1
  let B : ℝ := R1 * L2
  let C : ℝ := R2 ^ 2 * M01
  let D : ℝ := R1 ^ 2 * M02
  let E : ℝ := R2 ^ 2
  let F : ℝ := R1 ^ 2
  have hA : 0 ≤ A := mul_nonneg hR2 hL1
  have hB : 0 ≤ B := mul_nonneg hR1 hL2
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg R2) hM01
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg R1) hM02
  have hE : 0 ≤ E := sq_nonneg R2
  have hF : 0 ≤ F := sq_nonneg R1
  let t1 : ℝ := c / (16 * (A + 1))
  let t2 : ℝ := c / (16 * (B + 1))
  let t3 : ℝ := min 1 (c / (16 * (C + 1)))
  let t4 : ℝ := min 1 (c / (16 * (D + 1)))
  let t5 : ℝ := (1 / 2) / (E + 1)
  let t6 : ℝ := (1 / 2) / (F + 1)
  have ht1pos : 0 < t1 := by dsimp only [t1]; positivity
  have ht2pos : 0 < t2 := by dsimp only [t2]; positivity
  have ht3pos : 0 < t3 := by
    dsimp only [t3]
    exact lt_min (by norm_num) (div_pos hc (by positivity))
  have ht4pos : 0 < t4 := by
    dsimp only [t4]
    exact lt_min (by norm_num) (div_pos hc (by positivity))
  have ht5pos : 0 < t5 := by dsimp only [t5]; positivity
  have ht6pos : 0 < t6 := by dsimp only [t6]; positivity
  let ε0 : ℝ := min (min (min t1 t2) (min t3 t4)) (min t5 t6)
  have hε0pos : 0 < ε0 := by
    dsimp only [ε0]
    apply lt_min
    · apply lt_min
      · exact lt_min ht1pos ht2pos
      · exact lt_min ht3pos ht4pos
    · exact lt_min ht5pos ht6pos
  have hε0_t1 : ε0 ≤ t1 := by
    dsimp only [ε0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε0_t2 : ε0 ≤ t2 := by
    dsimp only [ε0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε0_t3 : ε0 ≤ t3 := by
    dsimp only [ε0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε0_t4 : ε0 ≤ t4 := by
    dsimp only [ε0]
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε0_t5 : ε0 ≤ t5 := by
    dsimp only [ε0]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hε0_t6 : ε0 ≤ t6 := by
    dsimp only [ε0]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε0, hε0pos, ?_⟩
  intro ε1 ε2 hε1pos hε1le hε2pos hε2le
  have hε1t1 : ε1 ≤ t1 := le_trans hε1le hε0_t1
  have hε1t3 : ε1 ≤ t3 := le_trans hε1le hε0_t3
  have hε1t5 : ε1 ≤ t5 := le_trans hε1le hε0_t5
  have hε2t2 : ε2 ≤ t2 := le_trans hε2le hε0_t2
  have hε2t4 : ε2 ≤ t4 := le_trans hε2le hε0_t4
  have hε2t6 : ε2 ≤ t6 := le_trans hε2le hε0_t6
  have hε1le1 : ε1 ≤ 1 := le_trans hε1t3 (min_le_left _ _)
  have hε2le1 : ε2 ≤ 1 := le_trans hε2t4 (min_le_left _ _)
  have hε1square : ε1 ^ 2 ≤ ε1 := by nlinarith [hε1pos, hε1le1]
  have hε2square : ε2 ^ 2 ≤ ε2 := by nlinarith [hε2pos, hε2le1]
  have h1a : ε1 * R2 * L1 ≤ c / 16 := by
    have h := mul_le_mul_of_nonneg_right hε1t1 hA
    have heqA : t1 * A = (c / 16) / (A + 1) * A := by
      dsimp only [t1]
      field_simp
    have h2 : (c / 16) / (A + 1) * A ≤ c / 16 :=
      dsDivSuccMulLe (c / 16) A (by positivity) hA
    have hgoal : ε1 * A ≤ c / 16 := by nlinarith [h, heqA, h2]
    have hring : ε1 * R2 * L1 = ε1 * A := by dsimp only [A]; ring
    rwa [hring]
  have h2a : ε2 * R1 * L2 ≤ c / 16 := by
    have h := mul_le_mul_of_nonneg_right hε2t2 hB
    have heqB : t2 * B = (c / 16) / (B + 1) * B := by
      dsimp only [t2]
      field_simp
    have h2 : (c / 16) / (B + 1) * B ≤ c / 16 :=
      dsDivSuccMulLe (c / 16) B (by positivity) hB
    have hgoal : ε2 * B ≤ c / 16 := by nlinarith [h, heqB, h2]
    have hring : ε2 * R1 * L2 = ε2 * B := by dsimp only [B]; ring
    rwa [hring]
  have h3a : ε1 ^ 2 * R2 ^ 2 * M01 ≤ c / 16 := by
    have h1 : ε1 ^ 2 ≤ ε1 := hε1square
    have h2 : ε1 ^ 2 * C ≤ ε1 * C := mul_le_mul_of_nonneg_right h1 hC
    have h3 : ε1 * C ≤ t3 * C := mul_le_mul_of_nonneg_right hε1t3 hC
    have h3c : t3 * C ≤ (c / (16 * (C + 1))) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact min_le_right _ _
    have h4 : (c / (16 * (C + 1))) * C ≤ c / 16 := by
      have heq : c / (16 * (C + 1)) = (c / 16) / (C + 1) := by field_simp
      rw [heq]
      exact dsDivSuccMulLe (c / 16) C (by positivity) hC
    have hgoal : ε1 ^ 2 * C ≤ c / 16 := le_trans h2 (le_trans h3 (le_trans h3c h4))
    have hring : ε1 ^ 2 * R2 ^ 2 * M01 = ε1 ^ 2 * C := by dsimp only [C]; ring
    rwa [hring]
  have h4a : ε2 ^ 2 * R1 ^ 2 * M02 ≤ c / 16 := by
    have h1 : ε2 ^ 2 ≤ ε2 := hε2square
    have h2 : ε2 ^ 2 * D ≤ ε2 * D := mul_le_mul_of_nonneg_right h1 hD
    have h3 : ε2 * D ≤ t4 * D := mul_le_mul_of_nonneg_right hε2t4 hD
    have h3c : t4 * D ≤ (c / (16 * (D + 1))) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      exact min_le_right _ _
    have h4 : (c / (16 * (D + 1))) * D ≤ c / 16 := by
      have heq : c / (16 * (D + 1)) = (c / 16) / (D + 1) := by field_simp
      rw [heq]
      exact dsDivSuccMulLe (c / 16) D (by positivity) hD
    have hgoal : ε2 ^ 2 * D ≤ c / 16 := le_trans h2 (le_trans h3 (le_trans h3c h4))
    have hring : ε2 ^ 2 * R1 ^ 2 * M02 = ε2 ^ 2 * D := by dsimp only [D]; ring
    rwa [hring]
  have h5a : ε1 * R2 ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hε1t5 hE
    have h2 : t5 * E ≤ 1 / 2 := by
      dsimp only [t5]
      exact dsDivSuccMulLe (1 / 2) E (by norm_num) hE
    have hring : ε1 * R2 ^ 2 = ε1 * E := by dsimp only [E]
    rw [hring]
    exact le_trans h h2
  have h6a : ε2 * R1 ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hε2t6 hF
    have h2 : t6 * F ≤ 1 / 2 := by
      dsimp only [t6]
      exact dsDivSuccMulLe (1 / 2) F (by norm_num) hF
    have hring : ε2 * R1 ^ 2 = ε2 * F := by dsimp only [F]
    rw [hring]
    exact le_trans h h2
  exact ⟨h1a, h2a, h3a, h4a, h5a, h6a⟩

end GmmDirectSum
