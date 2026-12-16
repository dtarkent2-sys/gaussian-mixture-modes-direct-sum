module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def distSq {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ i : Fin d, (x i - y i) ^ 2

def quadForm {d : ℕ} (P : Mat d) (v : Vec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, v i * P i j * v j

structure PosDefMat (d : ℕ) where
  mat : Mat d
  symm : ∀ i j, mat i j = mat j i
  pos : ∀ v : Vec d, (∃ i, v i ≠ 0) → 0 < quadForm mat v
  det_pos : 0 < mat.det

structure EqualWeightGMM (d k : ℕ) where
  mean : Fin k → Vec d
  prec : Fin k → PosDefMat d

noncomputable def gmmDensity {d k : ℕ} (M : EqualWeightGMM d k) (x : Vec d) : ℝ :=
  ((k : ℝ) * Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
    ∑ i : Fin k,
      Real.sqrt (M.prec i).mat.det *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M.prec i).mat (fun j => x j - M.mean i j))

def IsStrictLocalMax {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ y : Vec d, y ≠ x → distSq y x < r ^ 2 → f y < f x

def HasAtLeastModes {d : ℕ} (f : Vec d → ℝ) (m : ℕ) : Prop :=
  ∃ p : Fin m → Vec d, Function.Injective p ∧ ∀ j : Fin m, IsStrictLocalMax f (p j)

def IsStronglyConcaveOnBall {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c : ℝ) : Prop :=
  0 < c ∧
  ∀ x y : Vec d, distSq x x₀ ≤ r ^ 2 → distSq y x₀ ≤ r ^ 2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y ≤
        f (fun i => (1 - t) * x i + t * y i)

def HasCertifiedModes (d k m : ℕ) : Prop :=
  ∃ (M : EqualWeightGMM d k) (p : Fin m → Vec d) (r c : Fin m → ℝ),
    (∀ j, 0 < r j) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → (r j₁ + r j₂) ^ 2 < distSq (p j₁) (p j₂)) ∧
    (∀ j, IsStronglyConcaveOnBall (gmmDensity M) (p j) (r j) (c j)) ∧
    (∀ j, ∀ y : Vec d, y ≠ p j → distSq y (p j) ≤ (r j) ^ 2 →
      gmmDensity M y < gmmDensity M (p j))

/-- Main Theorem 1: Direct-Sum Closure (additive components, multiplicative modes). -/
theorem direct_sum_modes
    (d₁ d₂ k₁ k₂ m₁ m₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : HasCertifiedModes d₁ k₁ m₁) (h₂ : HasCertifiedModes d₂ k₂ m₂) :
    HasCertifiedModes (d₁ + d₂) (k₁ + k₂) (m₁ * m₂) := by
  sorry

/-- Main Theorem 2: Dimension-Lift Closure. -/
theorem dim_lift_modes
    (d k m : ℕ) (hd : 0 < d) (hk : 0 < k)
    (h : HasCertifiedModes d k m) :
    HasCertifiedModes (d + 1) k m := by
  sorry

/-- Certified Equal-Weight Planar Seeds (2D). -/
theorem seed_2d_k2 : HasCertifiedModes 2 2 3 := by
  sorry

theorem seed_2d_k3 : HasCertifiedModes 2 3 7 := by
  sorry

theorem seed_2d_k5 : HasCertifiedModes 2 5 20 := by
  sorry

/-- For every r ≥ 1, there is an equal-weight Gaussian mixture in dimension 2r
with 3r components and at least 7^r distinct strict local maxima. -/
theorem gmm_modes_even_dim_7_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r) (3 * r), HasAtLeastModes (gmmDensity M) (7 ^ r) := by
  sorry

theorem gmm_modes_odd_dim_7_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r + 1) (3 * r), HasAtLeastModes (gmmDensity M) (7 ^ r) := by
  sorry

theorem gmm_modes_even_dim_20_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r) (5 * r), HasAtLeastModes (gmmDensity M) (20 ^ r) := by
  sorry

theorem gmm_modes_3d_k5_20 :
    ∃ M : EqualWeightGMM 3 5, HasAtLeastModes (gmmDensity M) 20 := by
  sorry

theorem gmm_modes_4d_k5_21 :
    ∃ M : EqualWeightGMM 4 5, HasAtLeastModes (gmmDensity M) 21 := by
  sorry

theorem gmm_modes_4d_k6_49 :
    ∃ M : EqualWeightGMM 4 6, HasAtLeastModes (gmmDensity M) 49 := by
  sorry

theorem gmm_modes_4d_k10_400 :
    ∃ M : EqualWeightGMM 4 10, HasAtLeastModes (gmmDensity M) 400 := by
  sorry

end GmmDirectSum
