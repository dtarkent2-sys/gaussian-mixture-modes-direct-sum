module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsGmmDensity_continuous {d k : ℕ} (M : EqualWeightGMM d k) :
    Continuous (fun x : Vec d => gmmDensity M x) := by
  unfold gmmDensity quadForm
  fun_prop

lemma dsPhiContinuous {d₁ d₂ k₁ k₂ : ℕ} (M₁ : EqualWeightGMM d₁ k₁)
    (M₂ : EqualWeightGMM d₂ k₂) (ε₁ ε₂ : ℝ) :
    Continuous (fun x : Vec (d₁ + d₂) =>
      Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => x (Fin.natAdd d₁ b)) 0) *
          gmmDensity M₁ (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) +
        Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) 0) *
          gmmDensity M₂ (fun b : Fin d₂ => x (Fin.natAdd d₁ b))) := by
  have hx1 : Continuous (fun x : Vec (d₁ + d₂) => (fun a : Fin d₁ => x (Fin.castAdd d₂ a))) :=
    continuous_pi (fun a => continuous_apply (Fin.castAdd d₂ a))
  have hx2 : Continuous (fun x : Vec (d₁ + d₂) => (fun b : Fin d₂ => x (Fin.natAdd d₁ b))) :=
    continuous_pi (fun b => continuous_apply (Fin.natAdd d₁ b))
  have hd1 : Continuous (fun y : Vec d₁ => distSq y 0) := by
    unfold distSq
    fun_prop
  have hd2 : Continuous (fun y : Vec d₂ => distSq y 0) := by
    unfold distSq
    fun_prop
  have hE1 : Continuous (fun x : Vec (d₁ + d₂) =>
      Real.exp (-(ε₁ / 2) * distSq (fun b : Fin d₂ => x (Fin.natAdd d₁ b)) 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (hd2.comp hx2))
  have hE2 : Continuous (fun x : Vec (d₁ + d₂) =>
      Real.exp (-(ε₂ / 2) * distSq (fun a : Fin d₁ => x (Fin.castAdd d₂ a)) 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (hd1.comp hx1))
  have hf1 : Continuous (fun x : Vec (d₁ + d₂) =>
      gmmDensity M₁ (fun a : Fin d₁ => x (Fin.castAdd d₂ a))) :=
    (dsGmmDensity_continuous M₁).comp hx1
  have hf2 : Continuous (fun x : Vec (d₁ + d₂) =>
      gmmDensity M₂ (fun b : Fin d₂ => x (Fin.natAdd d₁ b))) :=
    (dsGmmDensity_continuous M₂).comp hx2
  exact (hE1.mul hf1).add (hE2.mul hf2)

lemma dsStronglyConcave_smul {d : ℕ} {f : Vec d → ℝ} {x₀ : Vec d} {r c α : ℝ}
    (hα : 0 < α) (hsc : IsStronglyConcaveOnBall f x₀ r c) :
    IsStronglyConcaveOnBall (fun x : Vec d => α * f x) x₀ r (α * c) := by
  obtain ⟨hc, hconc⟩ := hsc
  refine ⟨mul_pos hα hc, ?_⟩
  intro x y hx hy t ht0 ht1
  have h := hconc x y hx hy t ht0 ht1
  have hmul := mul_le_mul_of_nonneg_left h hα.le
  have hleft : α * ((1 - t) * f x + t * f y + (c / 2) * t * (1 - t) * distSq x y) =
      (1 - t) * (α * f x) + t * (α * f y) + (α * c / 2) * t * (1 - t) * distSq x y := by ring
  rw [hleft] at hmul
  exact hmul

end GmmDirectSum
