module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.BasicGeometry
public import Lemmas.StrongConcavity
public import Lemmas.StrongMax

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

open Filter

private lemma distSq_comm {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

private lemma distSq_self {d : ℕ} (x : Vec d) : distSq x x = 0 := by
  unfold distSq
  simp

private lemma distSq_eq_zero_iff {d : ℕ} (x y : Vec d) : distSq x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold distSq at h
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), (x i - y i) ^ 2 = 0 := by
      have h' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => (x i - y i) ^ 2) ?_).mp h
      · exact h'
      · intro i _
        exact sq_nonneg _
    funext i
    have hi := hterm i (Finset.mem_univ i)
    have hsub : x i - y i = 0 := by
      exact sq_eq_zero_iff.mp hi
    linarith
  · intro h
    subst h
    exact distSq_self x

private lemma distSq_pos_of_ne {d : ℕ} (x y : Vec d) (hne : x ≠ y) : 0 < distSq x y := by
  have h0 := distSq_nonneg x y
  have hne0 : distSq x y ≠ 0 := by
    intro h
    exact hne ((distSq_eq_zero_iff x y).mp h)
  exact lt_of_le_of_ne h0 (Ne.symm hne0)

private lemma distSq_affine {d : ℕ} (x₀ x y : Vec d) (t : ℝ) :
    distSq (fun i => x i + t * (y i - x i)) x₀ =
      (1 - t) * distSq x x₀ + t * distSq y x₀ - t * (1 - t) * distSq x y := by
  unfold distSq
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

private lemma distSq_le_two_mul_add {d : ℕ} (y p a : Vec d) :
    distSq y a ≤ 2 * distSq y p + 2 * distSq p a := by
  unfold distSq
  calc
    (∑ i : Fin d, (y i - a i) ^ 2)
        = ∑ i : Fin d, ((y i - p i) + (p i - a i)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ ≤ ∑ i : Fin d, (2 * (y i - p i) ^ 2 + 2 * (p i - a i) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro i _
            nlinarith [sq_nonneg ((y i - p i) - (p i - a i))]
    _ = 2 * (∑ i : Fin d, (y i - p i) ^ 2) + 2 * (∑ i : Fin d, (p i - a i) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma hasDerivAt_affine {d : ℕ} (x v : Vec d) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  have h := (hasDerivAt_id (0:ℝ)).smul_const v
  have h' : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using h
  have h2 := h'.const_add x
  simpa using h2

private lemma fderiv_apply_eq_sum {d : ℕ} (f : Vec d → ℝ) (a : Vec d) (v : Vec d) :
    fderiv ℝ f a v = ∑ i : Fin d, v i * fderiv ℝ f a (Pi.single i (1:ℝ)) := by
  have hlin := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ f a).toLinearMap v
  have hlin' : fderiv ℝ f a v =
      ∑ i : Fin d, v i • fderiv ℝ f a (fun j => if i = j then (1:ℝ) else 0) := by
    simpa using hlin
  rw [hlin']
  refine Finset.sum_congr rfl ?_
  intro i _
  have hfun : (fun j : Fin d => if i = j then (1:ℝ) else 0) = Pi.single i (1:ℝ) := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hfun, smul_eq_mul]

private lemma hasDerivAt_line_eq_sum {d : ℕ} (f : Vec d → ℝ) (a : Vec d)
    (hf : DifferentiableAt ℝ f a) (v : Vec d) :
    HasDerivAt (fun t : ℝ => f (fun i : Fin d => a i + t * v i))
      (∑ i : Fin d, v i * deriv (fun t : ℝ => f (fun j : Fin d => a j + t * ((Pi.single i (1:ℝ) : Vec d) j))) 0) 0 := by
  have hfF : HasFDerivAt f (fderiv ℝ f a) a := hf.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => a + t • v) v 0 := hasDerivAt_affine a v
  have hfF' : HasFDerivAt f (fderiv ℝ f a) (a + (0:ℝ) • v) := by simpa using hfF
  have hcomp := hfF'.comp_hasDerivAt (0:ℝ) hLine
  have hcomp' : HasDerivAt (fun t : ℝ => f (fun i : Fin d => a i + t * v i)) (fderiv ℝ f a v) 0 :=
    hcomp
  have hcoord : ∀ i : Fin d,
      fderiv ℝ f a (Pi.single i (1:ℝ)) =
        deriv (fun t : ℝ => f (fun j : Fin d => a j + t * ((Pi.single i (1:ℝ) : Vec d) j))) 0 := by
    intro i
    have hLine_i : HasDerivAt (fun t : ℝ => a + t • (Pi.single i (1:ℝ) : Vec d)) (Pi.single i (1:ℝ) : Vec d) 0 :=
      hasDerivAt_affine a (Pi.single i (1:ℝ) : Vec d)
    have hfFi : HasFDerivAt f (fderiv ℝ f a) (a + (0:ℝ) • (Pi.single i (1:ℝ) : Vec d)) := by simpa using hfF
    have hcomp_i := hfFi.comp_hasDerivAt (0:ℝ) hLine_i
    have hcomp_i' : HasDerivAt
        (fun t : ℝ => f (fun j : Fin d => a j + t * ((Pi.single i (1:ℝ) : Vec d) j)))
        (fderiv ℝ f a (Pi.single i (1:ℝ) : Vec d)) 0 :=
      hcomp_i
    exact hcomp_i'.deriv.symm
  have hsum_eq : fderiv ℝ f a v =
      ∑ i : Fin d, v i * deriv (fun t : ℝ => f (fun j : Fin d => a j + t * ((Pi.single i (1:ℝ) : Vec d) j))) 0 := by
    rw [fderiv_apply_eq_sum f a v]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hcoord i]
  rw [← hsum_eq]
  exact hcomp'

private lemma sum_mul_le_sqrt {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i, a i * b i ≤ Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2) := by
  classical
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha : 0 ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb : 0 ≤ ∑ i, (b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hprod : (Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2)) ^ 2 =
      (∑ i, (a i) ^ 2) * (∑ i, (b i) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hle_sq : (∑ i, a i * b i) ^ 2 ≤
      (Real.sqrt (∑ i, (a i) ^ 2) * Real.sqrt (∑ i, (b i) ^ 2)) ^ 2 := by
    rw [hprod]
    exact hsq
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rw [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsqrt
  exact le_trans (le_abs_self _) hsqrt

theorem certify_mode_ball_2d (f : Vec 2 → ℝ) (hf : ContDiff ℝ 2 f) (a : Vec 2) (R c : ℝ)
    (hR : 0 < R) (hc : 0 < c)
    (hconc : ∀ x w : Vec 2, distSq x a ≤ R ^ 2 →
      deriv (deriv (fun t : ℝ => f (fun i => x i + t * w i))) 0 ≤ -c * distSq w (0 : Vec 2))
    (hgrad : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => f (fun j => a j + t * ((Pi.single i (1:ℝ) : Vec 2) j))) 0) ^ 2) < c * R / 6) :
    ∃ p : Vec 2, distSq p a < (R / 3) ^ 2 ∧
      ∀ y : Vec 2, distSq y p < (R / 2) ^ 2 → y ≠ p → f y < f p := by
  have hsc : IsStronglyConcaveOnBall f a R c := by
    refine stronglyConcave_of_seg_deriv2 f a R c hc ?_
    intro x y hx hy
    set w : Vec 2 := fun i => y i - x i
    set u : ℝ → ℝ := fun t => f (fun i : Fin 2 => x i + t * w i)
    have hLineCont : ContDiff ℝ 2 (fun t : ℝ => (fun i : Fin 2 => x i + t * w i)) := by
      have heq : (fun t : ℝ => (fun i : Fin 2 => x i + t * w i)) = fun t : ℝ => x + t • w := by
        funext t i
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have huc : ContDiff ℝ 2 u := by
      have hcomp := hf.comp hLineCont
      simpa [u, Function.comp_def] using hcomp
    have hcont : Continuous u := huc.continuous
    have hdiff : Differentiable ℝ u := huc.differentiable (by norm_num)
    have hderivdiff : Differentiable ℝ (deriv u) := ContDiff.differentiable_deriv_two huc
    refine ⟨hcont.continuousOn, hdiff.differentiableOn, hderivdiff.differentiableOn, ?_⟩
    intro t ht
    set xt : Vec 2 := fun i => x i + t * w i
    have hxt_ball : distSq xt a ≤ R ^ 2 := by
      have hxt_eq : distSq xt a = (1 - t) * distSq x a + t * distSq y a - t * (1 - t) * distSq x y := by
        simpa [xt, w] using distSq_affine a x y t
      rw [hxt_eq]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht1 : t ≤ 1 := le_of_lt ht.2
      have h1 : (1 - t) * distSq x a ≤ (1 - t) * R ^ 2 :=
        mul_le_mul_of_nonneg_left hx (by linarith)
      have h2 : t * distSq y a ≤ t * R ^ 2 :=
        mul_le_mul_of_nonneg_left hy ht0
      have hnonneg : 0 ≤ t * (1 - t) * distSq x y :=
        mul_nonneg (mul_nonneg ht0 (by linarith)) (distSq_nonneg x y)
      nlinarith
    have hb := hconc xt w hxt_ball
    have hfun_eq : (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i)) = fun s : ℝ => u (s + t) := by
      funext s
      dsimp [u]
      congr 1
      funext i
      dsimp [xt, w]
      ring
    have hderiv1 : deriv (fun s : ℝ => u (s + t)) = fun s : ℝ => deriv u (s + t) := by
      funext s
      exact deriv_comp_add_const u t s
    have h2shift : deriv (deriv u) t =
        deriv (deriv (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i))) 0 := by
      rw [hfun_eq, hderiv1]
      have h := deriv_comp_add_const (deriv u) t 0
      simpa using h.symm
    rw [h2shift]
    calc
      deriv (deriv (fun s : ℝ => f (fun i : Fin 2 => xt i + s * w i))) 0
          ≤ -c * distSq w 0 := hb
      _ = -c * distSq x y := by
          congr 1
          unfold distSq
          refine Finset.sum_congr rfl ?_
          intro i _
          dsimp [w]
          ring
  have hcompact : IsCompact {x : Vec 2 | distSq x a ≤ R ^ 2} :=
    closedBall_distSq_isCompact a R
  have hne : Set.Nonempty {x : Vec 2 | distSq x a ≤ R ^ 2} :=
    ⟨a, by change distSq a a ≤ R ^ 2; rw [distSq_self]; exact sq_nonneg R⟩
  obtain ⟨p, hp_mem, hp_max⟩ := hcompact.exists_isMaxOn hne (hf.continuous.continuousOn)
  have hmax : ∀ y : Vec 2, distSq y a ≤ R ^ 2 → f y ≤ f p := by
    intro y hy
    exact hp_max hy
  let d : Vec 2 := fun i => p i - a i
  let g : Fin 2 → ℝ := fun i =>
    deriv (fun t : ℝ => f (fun j : Fin 2 => a j + t * ((Pi.single i (1:ℝ) : Vec 2) j))) 0
  let P : ℝ := ∑ i : Fin 2, (g i) ^ 2
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hgrad' : Real.sqrt P < c * R / 6 := by
    simpa [P, g] using hgrad
  have hfa_diff : DifferentiableAt ℝ f a := (hf.differentiable (by norm_num)) a
  let u : ℝ → ℝ := fun t => f (fun i : Fin 2 => a i + t * d i)
  have hline := hasDerivAt_line_eq_sum f a hfa_diff d
  have hline' : HasDerivAt u (∑ i : Fin 2, d i * g i) 0 := by
    simpa [u, g] using hline
  have hderiv_u : deriv u 0 = ∑ i : Fin 2, d i * g i := hline'.deriv
  have hderiv_u0 : HasDerivAt u (deriv u 0) 0 := by
    rw [hderiv_u]
    exact hline'
  have hineq_div : ∀ t : ℝ, 0 < t → t < 1 →
      (f p - f a) + (c / 2) * distSq a p ≤
        t⁻¹ * (u t - u 0) + (c / 2) * t * distSq a p := by
    intro t ht0 ht1
    have ha_mem : distSq a a ≤ R ^ 2 := by
      rw [distSq_self]
      exact sq_nonneg R
    have hineq := hsc.2 a p ha_mem hp_mem t ht0.le ht1.le
    have hRHS : f (fun i : Fin 2 => (1 - t) * a i + t * p i) = u t := by
      dsimp [u, d]
      congr 1
      funext i
      ring
    rw [hRHS] at hineq
    have hu0 : u 0 = f a := by
      dsimp [u, d]
      congr 1
      funext i
      ring
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hmul := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr ht0.le)
    have hcalcL : t⁻¹ * ((1 - t) * f a + t * f p + (c / 2) * t * (1 - t) * distSq a p)
        = t⁻¹ * f a + (f p - f a) + (c / 2) * (1 - t) * distSq a p := by
      field_simp [ht_ne]; ring
    rw [hcalcL] at hmul
    have htarget : (f p - f a) + (c / 2) * (1 - t) * distSq a p ≤
        t⁻¹ * (u t - f a) := by
      rw [mul_sub]
      linarith [hmul]
    have hsplit : (c / 2) * distSq a p =
        (c / 2) * (1 - t) * distSq a p + (c / 2) * t * distSq a p := by ring
    rw [hsplit, hu0]
    linarith [htarget]
  let G : ℝ → ℝ := fun t => t⁻¹ * (u t - u 0) + (c / 2) * t * distSq a p
  have hG : Filter.Tendsto G (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (deriv u 0)) := by
    have h1 := hderiv_u0.tendsto_slope_zero_right
    have h1' : Filter.Tendsto (fun t : ℝ => t⁻¹ * (u t - u 0)) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (deriv u 0)) := by
      simpa using h1
    have h2 : Filter.Tendsto (fun t : ℝ => (c / 2) * t * distSq a p) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun t : ℝ => (c / 2) * t * distSq a p) := by continuity
      have ht := hcont.tendsto 0
      have h0 : (c / 2) * 0 * distSq a p = 0 := by ring
      simpa [h0] using ht.mono_left nhdsWithin_le_nhds
    have hsum := h1'.add h2
    simpa [G] using hsum
  let L : ℝ := (f p - f a) + (c / 2) * distSq a p
  have hconst_t : Filter.Tendsto (fun _ : ℝ => L) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds L) :=
    tendsto_const_nhds
  have hev : (fun _ : ℝ => L) ≤ᶠ[nhdsWithin (0:ℝ) (Set.Ioi 0)] G := by
    have hev_lt : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t < 1 := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [hev_lt, self_mem_nhdsWithin] with t ht1 htI
    have ht0 : 0 < t := htI
    exact hineq_div t ht0 ht1
  have hle : L ≤ deriv u 0 := le_of_tendsto_of_tendsto hconst_t hG hev
  have hmaxa : f a ≤ f p := hmax a (by rw [distSq_self]; exact sq_nonneg R)
  have hle' : (f p - f a) + (c / 2) * distSq a p ≤ deriv u 0 := by
    simpa [L] using hle
  have hKD : (c / 2) * distSq a p ≤ deriv u 0 := by
    linarith [hle', hmaxa]
  have hD_nonneg : 0 ≤ distSq a p := distSq_nonneg a p
  have hderiv_le : deriv u 0 ≤ Real.sqrt (distSq a p) * Real.sqrt P := by
    rw [hderiv_u]
    have hcs := sum_mul_le_sqrt d g
    have hd2 : (∑ i : Fin 2, (d i) ^ 2) = distSq a p := by
      rw [distSq_comm a p]
      unfold distSq
      simp [d]
    rw [hd2] at hcs
    exact hcs
  have hKD_le : (c / 2) * distSq a p ≤ Real.sqrt (distSq a p) * Real.sqrt P :=
    le_trans hKD hderiv_le
  have hD_lt : distSq a p < (R / 3) ^ 2 := by
    rcases lt_or_eq_of_le hD_nonneg with hDpos | hDzero
    · set s := Real.sqrt (distSq a p)
      have hs_sq : s ^ 2 = distSq a p := Real.sq_sqrt hD_nonneg
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hDpos
      have hstep1 : (c / 2) * s ^ 2 ≤ s * Real.sqrt P := by
        rw [hs_sq]
        exact hKD_le
      have hdiv : (c / 2) * s ≤ Real.sqrt P := by
        have hmul : ((c / 2) * s) * s ≤ Real.sqrt P * s := by
          have h1 : ((c / 2) * s) * s = (c / 2) * s ^ 2 := by ring
          have h2 : Real.sqrt P * s = s * Real.sqrt P := by ring
          rw [h1, h2]
          exact hstep1
        exact le_of_mul_le_mul_right hmul hs_pos
      have h2pos : 0 < 2 / c := by positivity
      have h_s_le : s ≤ (2 / c) * Real.sqrt P := by
        have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt h2pos)
        have hleft : (2 / c) * ((c / 2) * s) = s := by
          field_simp [ne_of_gt hc]
        rwa [hleft] at hmul
      have h_s_lt : s < R / 3 := by
        have htmp : (2 / c) * Real.sqrt P < R / 3 := by
          have h := mul_lt_mul_of_pos_left hgrad' h2pos
          have heq : (2 / c) * (c * R / 6) = R / 3 := by
            field_simp [ne_of_gt hc]; ring
          rwa [heq] at h
        exact lt_of_le_of_lt h_s_le htmp
      have hR3pos : 0 < R / 3 := div_pos hR (by norm_num)
      have hfac : 0 < (R / 3 - s) * (R / 3 + s) := by
        apply mul_pos
        · linarith
        · have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
          linarith
      have hfac_eq : (R / 3 - s) * (R / 3 + s) = (R / 3) ^ 2 - s ^ 2 := by ring
      rw [hfac_eq] at hfac
      nlinarith [hfac, hs_sq]
    · rw [← hDzero]
      exact sq_pos_of_pos (div_pos hR (by norm_num : (0:ℝ) < 3))
  have hD_lt' : distSq p a < (R / 3) ^ 2 := by
    rwa [distSq_comm p a]
  refine ⟨p, hD_lt', ?_⟩
  intro y hy hyne
  have hdrop := strictMax_and_quadDrop_of_stronglyConcave f a R c hsc p hp_mem hmax y ?_
  · have hpos : 0 < distSq p y := distSq_pos_of_ne p y (Ne.symm hyne)
    have hc4 : 0 < c / 4 := by linarith
    have hmul : 0 < (c / 4) * distSq p y := mul_pos hc4 hpos
    linarith [hdrop]
  · have hle2 := distSq_le_two_mul_add y p a
    have hp_lt : distSq p a < (R / 3) ^ 2 := hD_lt'
    have hy_lt : distSq y p < (R / 2) ^ 2 := hy
    have h1 := mul_lt_mul_of_pos_left hy_lt (by norm_num : (0:ℝ) < 2)
    have h2 := mul_lt_mul_of_pos_left hp_lt (by norm_num : (0:ℝ) < 2)
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    have hsum_lt : 2 * distSq y p + 2 * distSq p a < R ^ 2 := by
      nlinarith [h1, h2, hR2]
    exact le_of_lt (lt_of_le_of_lt hle2 hsum_lt)

end GmmDirectSum
