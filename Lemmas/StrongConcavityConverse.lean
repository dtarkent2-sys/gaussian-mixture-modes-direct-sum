module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

theorem seg_deriv2_le_of_stronglyConcave {d : ℕ} (f : Vec d → ℝ) (x₀ : Vec d) (r c : ℝ)
    (h : IsStronglyConcaveOnBall f x₀ r c)
    (a b : Vec d) (ha : distSq a x₀ ≤ r ^ 2) (hb : distSq b x₀ ≤ r ^ 2)
    (hC2 : ContDiff ℝ 2 (fun t : ℝ => f (fun i => a i + t * (b i - a i))))
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    deriv (deriv (fun s : ℝ => f (fun i => a i + s * (b i - a i)))) t ≤ -c * distSq a b := by
  obtain ⟨hc, hconc⟩ := h
  let X : ℝ → Vec d := fun s i => a i + s * (b i - a i)
  let u : ℝ → ℝ := fun s => f (X s)
  let ψ : ℝ → ℝ := fun s => u s + (c / 2) * distSq a b * s ^ 2
  have hconv : ∀ s : ℝ, distSq (X s) x₀ =
      (1 - s) * distSq a x₀ + s * distSq b x₀ - s * (1 - s) * distSq a b := by
    intro s
    unfold distSq
    have hpt : ∀ i : Fin d,
        (X s i - x₀ i) ^ 2 =
        (1 - s) * (a i - x₀ i) ^ 2 + s * (b i - x₀ i) ^ 2
          - s * (1 - s) * (a i - b i) ^ 2 := by
      intro i
      simp only [X]
      ring
    calc
      ∑ i : Fin d, (X s i - x₀ i) ^ 2
          = ∑ i : Fin d, ((1 - s) * (a i - x₀ i) ^ 2 + s * (b i - x₀ i) ^ 2
              - s * (1 - s) * (a i - b i) ^ 2) := by
            refine Finset.sum_congr rfl ?_; intro i _; exact hpt i
      _ = ∑ i : Fin d, ((1 - s) * (a i - x₀ i) ^ 2)
            + ∑ i : Fin d, (s * (b i - x₀ i) ^ 2)
            - ∑ i : Fin d, (s * (1 - s) * (a i - b i) ^ 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (1 - s) * (∑ i : Fin d, (a i - x₀ i) ^ 2)
            + s * (∑ i : Fin d, (b i - x₀ i) ^ 2)
            - s * (1 - s) * (∑ i : Fin d, (a i - b i) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hseg : ∀ s₁ s₂ : ℝ, distSq (X s₁) (X s₂) = (s₂ - s₁) ^ 2 * distSq a b := by
    intro s₁ s₂
    unfold distSq
    have hpt : ∀ i : Fin d,
        (X s₁ i - X s₂ i) ^ 2 = (s₂ - s₁) ^ 2 * (a i - b i) ^ 2 := by
      intro i
      simp only [X]
      ring
    calc
      ∑ i : Fin d, (X s₁ i - X s₂ i) ^ 2
          = ∑ i : Fin d, (s₂ - s₁) ^ 2 * (a i - b i) ^ 2 := by
            refine Finset.sum_congr rfl ?_; intro i _; exact hpt i
      _ = (s₂ - s₁) ^ 2 * (∑ i : Fin d, (a i - b i) ^ 2) := by
            rw [Finset.mul_sum]
  have hball : ∀ s ∈ Set.Icc (0:ℝ) 1, distSq (X s) x₀ ≤ r ^ 2 := by
    intro s hs
    rw [hconv s]
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hDnonneg : 0 ≤ distSq a b := distSq_nonneg a b
    have h1 : (1 - s) * distSq a x₀ ≤ (1 - s) * r ^ 2 :=
      mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : s * distSq b x₀ ≤ s * r ^ 2 :=
      mul_le_mul_of_nonneg_left hb hs0
    have h3 : (1 - s) * r ^ 2 + s * r ^ 2 = r ^ 2 := by ring
    nlinarith [h1, h2, h3, mul_nonneg (mul_nonneg hs0 (by linarith : 0 ≤ 1 - s)) hDnonneg]
  have hconcψ : ConcaveOn ℝ (Set.Ioo (0:ℝ) 1) ψ := by
    refine ⟨convex_Ioo 0 1, ?_⟩
    intro x hx y hy α β hα hβ hαβ
    simp only [smul_eq_mul]
    have hxIcc : x ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hyIcc : y ∈ Set.Icc (0:ℝ) 1 := ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hβ1 : β ≤ 1 := by linarith [hα, hαβ]
    have h1β : (1:ℝ) - β = α := by linarith
    have hthis := hconc (X x) (X y) (hball x hxIcc) (hball y hyIcc) β hβ hβ1
    rw [h1β] at hthis
    have hXcomb : (fun i => α * X x i + β * X y i) = X (α * x + β * y) := by
      funext i
      simp only [X]
      have hs : α + β = 1 := hαβ
      calc
        α * (a i + x * (b i - a i)) + β * (a i + y * (b i - a i))
            = (α + β) * a i + (α * x + β * y) * (b i - a i) := by ring
        _ = a i + (α * x + β * y) * (b i - a i) := by rw [hs]; ring
    rw [hXcomb, hseg x y] at hthis
    have hthis' : α * u x + β * u y + (c / 2) * β * α * ((y - x) ^ 2 * distSq a b)
        ≤ u (α * x + β * y) := by
      simpa [u] using hthis
    have hquad : α * x ^ 2 + β * y ^ 2 = α * β * (y - x) ^ 2 + (α * x + β * y) ^ 2 := by
      have hs : α + β = 1 := hαβ
      linear_combination -(α * x ^ 2 + β * y ^ 2) * hs
    have hquadD : (c / 2) * distSq a b * (α * x ^ 2 + β * y ^ 2)
        = (c / 2) * distSq a b * (α * β * (y - x) ^ 2)
          + (c / 2) * distSq a b * (α * x + β * y) ^ 2 := by
      rw [hquad]; ring
    have hterm : (c / 2) * β * α * ((y - x) ^ 2 * distSq a b)
        = (c / 2) * distSq a b * (α * β * (y - x) ^ 2) := by ring
    rw [hterm] at hthis'
    have hL : α * ψ x + β * ψ y
        = α * u x + β * u y + (c / 2) * distSq a b * (α * x ^ 2 + β * y ^ 2) := by
      simp only [ψ]; ring
    have hR : ψ (α * x + β * y)
        = u (α * x + β * y) + (c / 2) * distSq a b * (α * x + β * y) ^ 2 := by
      simp only [ψ]
    rw [hL, hR, hquadD]
    linarith [hthis']
  have hC2u : ContDiff ℝ 2 u := by simpa [u, X] using hC2
  have hdiffu : Differentiable ℝ u := hC2u.differentiable (by norm_num)
  have hderivC1 : ContDiff ℝ 1 (deriv u) := by
    have hcast : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) u := by
      have hnum : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
      rw [hnum]; exact hC2u
    have h := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞)) (f := u)).mp hcast
    exact h.2.2
  have hddiffu : Differentiable ℝ (deriv u) := hderivC1.differentiable (by norm_num)
  have hdiffψ : ∀ x ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ ψ x := by
    intro x hx
    have hpoly : DifferentiableAt ℝ (fun s : ℝ => (c / 2) * distSq a b * s ^ 2) x := by
      fun_prop
    have h := (hdiffu x).add hpoly
    change DifferentiableAt ℝ (fun s : ℝ => u s + (c / 2) * distSq a b * s ^ 2) x at h
    simpa [ψ] using h
  have hantitone : AntitoneOn (deriv ψ) (Set.Ioo (0:ℝ) 1) :=
    hconcψ.antitoneOn_deriv hdiffψ
  have hderivψ_nonpos : deriv (deriv ψ) t ≤ 0 := by
    have h1 := hantitone.derivWithin_nonpos (x := t)
    have hopen : IsOpen (Set.Ioo (0:ℝ) 1) := isOpen_Ioo
    rwa [derivWithin_of_isOpen hopen ht] at h1
  have hderivψ_eq : deriv ψ = fun s : ℝ => deriv u s + c * distSq a b * s := by
    funext s
    have hg : HasDerivAt (fun x : ℝ => (c / 2) * distSq a b * x ^ 2)
        ((c / 2) * distSq a b * (2 * s)) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_mul ((c / 2) * distSq a b)
    have hsum : HasDerivAt (fun x : ℝ => u x + (c / 2) * distSq a b * x ^ 2)
        (deriv u s + (c / 2) * distSq a b * (2 * s)) s :=
      (hdiffu s).hasDerivAt.add hg
    have hψderiv : deriv ψ s = deriv u s + (c / 2) * distSq a b * (2 * s) := by
      simpa [ψ] using hsum.deriv
    rw [hψderiv]; ring
  have hsum2 : HasDerivAt (fun s : ℝ => deriv u s + c * distSq a b * s)
      (deriv (deriv u) t + c * distSq a b) t := by
    have h1 : HasDerivAt (deriv u) (deriv (deriv u) t) t := (hddiffu t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => c * distSq a b * s) (c * distSq a b) t := by
      simpa using ((hasDerivAt_id t).const_mul (c * distSq a b))
    have h := h1.add h2
    change HasDerivAt (fun s : ℝ => deriv u s + c * distSq a b * s)
      (deriv (deriv u) t + c * distSq a b) t at h
    exact h
  have hsecondψ : deriv (deriv ψ) t = deriv (deriv u) t + c * distSq a b := by
    rw [hderivψ_eq]
    exact hsum2.deriv
  have hgoal : deriv (deriv u) t ≤ -c * distSq a b := by
    linarith [hderivψ_nonpos, hsecondψ]
  simpa [u, X] using hgoal

end GmmDirectSum
