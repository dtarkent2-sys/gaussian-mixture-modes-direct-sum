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

lemma distSq_nonneg {d : ℕ} (x y : Vec d) : 0 ≤ distSq x y := by
  unfold distSq
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end GmmDirectSum
