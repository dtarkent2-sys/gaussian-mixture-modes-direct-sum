module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

theorem stronglyConcave_of_seg_deriv2 {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c : ℝ)
    (hc : 0 < c)
    (h : ∀ a b : Vec d, distSq a x₀ ≤ r ^ 2 → distSq b x₀ ≤ r ^ 2 →
      ContinuousOn (fun t : ℝ => f (fun i => a i + t * (b i - a i))) (Set.Icc 0 1) ∧
      DifferentiableOn ℝ (fun t : ℝ => f (fun i => a i + t * (b i - a i))) (Set.Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv (fun t : ℝ => f (fun i => a i + t * (b i - a i)))) (Set.Ioo 0 1) ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1,
        deriv (deriv (fun s : ℝ => f (fun i => a i + s * (b i - a i)))) t ≤ -c * distSq a b) :
    IsStronglyConcaveOnBall f x₀ r c := by
  refine ⟨hc, ?_⟩
  intro x y hx hy t ht0 ht1
  let u : ℝ → ℝ := fun s => f (fun i => x i + s * (y i - x i))
  let K : ℝ := (c / 2) * distSq x y
  let psi : ℝ → ℝ := fun s => u s + K * s ^ 2
  obtain ⟨hcont, hdiff, hdiff2, hle⟩ := h x y hx hy
  have hqdiff : Differentiable ℝ (fun s : ℝ => K * s ^ 2) := by
    have h1 : Differentiable ℝ (fun s : ℝ => s ^ 2) := by
      simp
    simp
  have hqcont : Continuous (fun s : ℝ => K * s ^ 2) := hqdiff.continuous
  have hpsi_eq : psi = u + (fun s : ℝ => K * s ^ 2) := rfl
  have hpsicont : ContinuousOn psi (Set.Icc 0 1) := by
    rw [hpsi_eq]
    exact hcont.add hqcont.continuousOn
  have hpsidiff : DifferentiableOn ℝ psi (Set.Ioo 0 1) := by
    rw [hpsi_eq]
    exact hdiff.add hqdiff.differentiableOn
  have hderivpsi : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      deriv psi s = deriv u s + K * (2 * s) := by
    intro s hs
    have hu : DifferentiableAt ℝ u s := hdiff.differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hq : DifferentiableAt ℝ (fun s : ℝ => K * s ^ 2) s := hqdiff s
    have hqderiv : HasDerivAt (fun s : ℝ => K * s ^ 2) (K * (2 * s)) s := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s : HasDerivAt (fun s : ℝ => s ^ 2) ((2:ℕ) * s ^ (2 - 1)) s)
      exact hp.const_mul K
    rw [hpsi_eq]
    rw [deriv_add hu hq]
    rw [hqderiv.deriv]
  have hdiff_deriv_psi : DifferentiableOn ℝ (deriv psi) (Set.Ioo 0 1) := by
    have hlin : DifferentiableOn ℝ (fun s : ℝ => K * (2 * s)) (Set.Ioo 0 1) := by
      have h1 : Differentiable ℝ (fun s : ℝ => 2 * s) := by
        simpa using (differentiable_id.const_mul (2:ℝ))
      exact (h1.const_mul K).differentiableOn
    have hg : DifferentiableOn ℝ (fun s : ℝ => deriv u s + K * (2 * s)) (Set.Ioo 0 1) :=
      hdiff2.add hlin
    exact hg.congr (fun s hs => hderivpsi s hs)
  have hderiv2psi : ∀ s ∈ Set.Ioo (0:ℝ) 1,
      deriv (deriv psi) s = deriv (deriv u) s + K * 2 := by
    intro s hs
    have hmem : Set.Ioo (0:ℝ) 1 ∈ nhds s := isOpen_Ioo.mem_nhds hs
    have heq : deriv psi =ᶠ[nhds s] (fun z : ℝ => deriv u z + K * (2 * z)) := by
      filter_upwards [hmem] with z hz
      exact hderivpsi z hz
    rw [heq.deriv_eq]
    have hu2 : DifferentiableAt ℝ (deriv u) s := hdiff2.differentiableAt hmem
    have hlin : DifferentiableAt ℝ (fun z : ℝ => K * (2 * z)) s := by
      have h1 : Differentiable ℝ (fun z : ℝ => 2 * z) := by
        simpa using (differentiable_id.const_mul (2:ℝ))
      exact (h1.const_mul K) s
    have hadd : deriv (fun z : ℝ => deriv u z + K * (2 * z)) s =
        deriv (deriv u) s + deriv (fun z : ℝ => K * (2 * z)) s := by
      rw [show (fun z : ℝ => deriv u z + K * (2 * z))
          = (deriv u) + (fun z : ℝ => K * (2 * z)) from rfl]
      exact deriv_add hu2 hlin
    rw [hadd]
    have hlin_deriv : deriv (fun z : ℝ => K * (2 * z)) s = K * 2 := by
      have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2:ℝ)
      exact (h1.const_mul K).deriv
    rw [hlin_deriv]
  have hconc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) psi := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hpsicont
    · rw [interior_Icc]
      exact hpsidiff
    · rw [interior_Icc]
      exact hdiff_deriv_psi
    · intro s hs
      rw [interior_Icc] at hs
      have h2 : deriv^[2] psi s = deriv (deriv psi) s := by
        simp [Function.iterate_succ]
      rw [h2, hderiv2psi s hs]
      have hle_s : deriv (deriv u) s ≤ -c * distSq x y := by
        simpa [u] using hle s hs
      have hK : K * 2 = c * distSq x y := by
        dsimp [K]
        ring
      rw [hK]
      linarith
  obtain ⟨_, hconcineq⟩ := hconc
  have hineq : (1 - t) * psi 0 + t * psi 1 ≤ psi t := by
    have h0 := hconcineq (x := (0:ℝ)) (by simp) (y := (1:ℝ)) (by simp)
      (a := 1 - t) (b := t) (by linarith) (by linarith) (by ring)
    simpa using h0
  have hpsi0 : psi 0 = f x := by
    dsimp only [psi, u]
    have hfun : (fun i : Fin d => x i + (0:ℝ) * (y i - x i)) = x := by
      funext i
      simp
    rw [hfun]
    simp
  have hpsi1 : psi 1 = f y + K := by
    dsimp only [psi, u]
    have hfun : (fun i : Fin d => x i + (1:ℝ) * (y i - x i)) = y := by
      funext i
      ring
    rw [hfun]
    ring
  have hrewrite : (1 - t) * f x + t * f y + K * t * (1 - t) ≤ u t := by
    rw [hpsi0, hpsi1] at hineq
    dsimp only [psi] at hineq
    have h' : (1 - t) * f x + t * (f y + K) ≤ u t + K * t ^ 2 := by simpa using hineq
    have heq : (1 - t) * f x + t * f y + K * t * (1 - t)
        = (1 - t) * f x + t * (f y + K) - K * t ^ 2 := by ring
    rw [heq]
    linarith
  have hu_t : u t = f (fun i : Fin d => (1 - t) * x i + t * y i) := by
    dsimp only [u]
    congr 1
    funext i
    ring
  have hK_eq : K * t * (1 - t) = (c / 2) * t * (1 - t) * distSq x y := by
    dsimp only [K]
    ring
  rw [hK_eq] at hrewrite
  rw [hu_t] at hrewrite
  exact hrewrite

end GmmDirectSum
