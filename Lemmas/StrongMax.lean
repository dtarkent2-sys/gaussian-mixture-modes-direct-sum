module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private lemma distSq_affine {d : ℕ} (x₀ x y : Vec d) (t : ℝ) :
    distSq (fun i => (1 - t) * x i + t * y i) x₀ =
      (1 - t) * distSq x x₀ + t * distSq y x₀ - t * (1 - t) * distSq x y := by
  unfold distSq
  change (∑ i : Fin d, ((1 - t) * x i + t * y i - x₀ i) ^ 2) =
    (1 - t) * (∑ i : Fin d, (x i - x₀ i) ^ 2) + t * (∑ i : Fin d, (y i - x₀ i) ^ 2)
      - t * (1 - t) * (∑ i : Fin d, (x i - y i) ^ 2)
  have hsum :
      (1 - t) * (∑ i : Fin d, (x i - x₀ i) ^ 2) + t * (∑ i : Fin d, (y i - x₀ i) ^ 2)
        - t * (1 - t) * (∑ i : Fin d, (x i - y i) ^ 2) =
      ∑ i : Fin d, ((1 - t) * (x i - x₀ i) ^ 2 + t * (y i - x₀ i) ^ 2
        - t * (1 - t) * (x i - y i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem strictMax_and_quadDrop_of_stronglyConcave {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c : ℝ)
    (hsc : IsStronglyConcaveOnBall f x₀ r c) (q : Vec d) (hq : distSq q x₀ ≤ r ^ 2)
    (hmax : ∀ y : Vec d, distSq y x₀ ≤ r ^ 2 → f y ≤ f q) :
    ∀ y : Vec d, distSq y x₀ ≤ r ^ 2 → f q - f y ≥ (c / 4) * distSq q y := by
  intro y hy
  obtain ⟨hcpos, hconc⟩ := hsc
  have hmid := distSq_affine x₀ q y (1 / 2 : ℝ)
  have hbound :
      distSq (fun i => (1 - (1 / 2 : ℝ)) * q i + (1 / 2) * y i) x₀ ≤ r ^ 2 := by
    rw [hmid]
    nlinarith [hq, hy, distSq_nonneg q y]
  have hmaxm := hmax (fun i => (1 - (1 / 2 : ℝ)) * q i + (1 / 2) * y i) hbound
  have hconc' := hconc q y hq hy (1 / 2 : ℝ) (by norm_num) (by norm_num)
  linarith

end GmmDirectSum
