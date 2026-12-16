module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsRpowInvPow {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 0 < d) :
    (Real.rpow x (1 / (d : ℝ))) ^ d = x := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := Real.rpow_mul hx.le (1 / (d : ℝ)) (d : ℝ)
  have hexp : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
  rw [hexp, Real.rpow_one] at h
  rw [Real.rpow_natCast] at h
  exact h.symm

lemma dsRpowInvPow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d)
    (h : x ≤ y ^ d) : Real.rpow x (1 / (d : ℝ)) ≤ y := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : Real.rpow x (1 / (d : ℝ)) ≤ (y ^ d : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow hx h (by positivity)
  have hyid : (y ^ d : ℝ) ^ (1 / (d : ℝ)) = y := by
    rw [← Real.rpow_natCast y d, ← Real.rpow_mul hy]
    have hexp : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
    rw [hexp, Real.rpow_one]
  rwa [hyid] at h1

lemma dsExistsBlockParams {d₁ d₂ k₁ k₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε₁ ε₂ α : ℝ, 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < α ∧ ε₁ ≤ ε₀ ∧ ε₂ ≤ ε₀ ∧
      Real.sqrt (ε₁ ^ d₂) = ((k₁ + k₂ : ℝ) * α / k₁) * Real.sqrt ((2 * Real.pi) ^ d₂) ∧
      Real.sqrt (ε₂ ^ d₁) = ((k₁ + k₂ : ℝ) * α / k₂) * Real.sqrt ((2 * Real.pi) ^ d₁) := by
  let T : ℝ := 2 * Real.pi
  let scap : ℝ := Real.sqrt (ε₀ / T)
  let K : ℝ := ((k₁ + k₂ : ℕ) : ℝ)
  have hTpos : 0 < T := by dsimp only [T]; positivity
  have hk1p : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk2p : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
  have hKpos : 0 < K := by
    dsimp only [K]
    push_cast
    positivity
  have hscappos : 0 < scap := Real.sqrt_pos.mpr (by positivity)
  let α : ℝ := (1 / 2) * min (((k₁ : ℝ) / K) * scap ^ d₂) (((k₂ : ℝ) / K) * scap ^ d₁)
  have hαpos : 0 < α := by
    apply mul_pos (by norm_num)
    apply lt_min
    · exact mul_pos (div_pos hk1p hKpos) (pow_pos hscappos d₂)
    · exact mul_pos (div_pos hk2p hKpos) (pow_pos hscappos d₁)
  let q₁ : ℝ := K * α / (k₁ : ℝ)
  let q₂ : ℝ := K * α / (k₂ : ℝ)
  have hKcast : K = (k₁ : ℝ) + (k₂ : ℝ) := by dsimp only [K]; push_cast; ring
  have hq1pos : 0 < q₁ := div_pos (mul_pos hKpos hαpos) hk1p
  have hq2pos : 0 < q₂ := div_pos (mul_pos hKpos hαpos) hk2p
  have hq1_le : q₁ ≤ scap ^ d₂ := by
    have hα_le : α ≤ (1 / 2) * (((k₁ : ℝ) / K) * scap ^ d₂) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hcalc : K * α / (k₁ : ℝ) ≤ K * ((1 / 2) * (((k₁ : ℝ) / K) * scap ^ d₂)) / (k₁ : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le hKpos.le) hk1p.le
    have heq : K * ((1 / 2) * (((k₁ : ℝ) / K) * scap ^ d₂)) / (k₁ : ℝ) =
        (1 / 2) * scap ^ d₂ := by
      field_simp [hKpos.ne', hk1p.ne']
    rw [heq] at hcalc
    have hpow_nonneg : 0 ≤ scap ^ d₂ := pow_nonneg hscappos.le d₂
    nlinarith [hcalc, hpow_nonneg]
  have hq2_le : q₂ ≤ scap ^ d₁ := by
    have hα_le : α ≤ (1 / 2) * (((k₂ : ℝ) / K) * scap ^ d₁) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hcalc : K * α / (k₂ : ℝ) ≤ K * ((1 / 2) * (((k₂ : ℝ) / K) * scap ^ d₁)) / (k₂ : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le hKpos.le) hk2p.le
    have heq : K * ((1 / 2) * (((k₂ : ℝ) / K) * scap ^ d₁)) / (k₂ : ℝ) =
        (1 / 2) * scap ^ d₁ := by
      field_simp [hKpos.ne', hk2p.ne']
    rw [heq] at hcalc
    have hpow_nonneg : 0 ≤ scap ^ d₁ := pow_nonneg hscappos.le d₁
    nlinarith [hcalc, hpow_nonneg]
  let s₁ : ℝ := Real.rpow q₁ (1 / (d₂ : ℝ))
  let s₂ : ℝ := Real.rpow q₂ (1 / (d₁ : ℝ))
  have hs1pos : 0 < s₁ := Real.rpow_pos_of_pos hq1pos _
  have hs2pos : 0 < s₂ := Real.rpow_pos_of_pos hq2pos _
  have hpow1 : s₁ ^ d₂ = q₁ := dsRpowInvPow hq1pos hd₂
  have hpow2 : s₂ ^ d₁ = q₂ := dsRpowInvPow hq2pos hd₁
  have hs1_le : s₁ ≤ scap := by
    have h := dsRpowInvPow_le (le_of_lt hq1pos) (le_of_lt hscappos) hd₂ hq1_le
    simpa only [s₁] using h
  have hs2_le : s₂ ≤ scap := by
    have h := dsRpowInvPow_le (le_of_lt hq2pos) (le_of_lt hscappos) hd₁ hq2_le
    simpa only [s₂] using h
  let ε₁ : ℝ := T * s₁ ^ 2
  let ε₂ : ℝ := T * s₂ ^ 2
  have hε1pos : 0 < ε₁ := mul_pos hTpos (pow_pos hs1pos 2)
  have hε2pos : 0 < ε₂ := mul_pos hTpos (pow_pos hs2pos 2)
  have hscap_sq : scap ^ 2 = ε₀ / T := by
    dsimp only [scap]
    rw [Real.sq_sqrt (by positivity)]
  have hε1_le : ε₁ ≤ ε₀ := by
    have h1 : s₁ ^ 2 ≤ scap ^ 2 := by nlinarith [hs1pos, hscappos, hs1_le]
    have h2 : T * s₁ ^ 2 ≤ T * scap ^ 2 := mul_le_mul_of_nonneg_left h1 hTpos.le
    have h3 : T * scap ^ 2 = ε₀ := by rw [hscap_sq]; field_simp [hTpos.ne']
    linarith
  have hε2_le : ε₂ ≤ ε₀ := by
    have h1 : s₂ ^ 2 ≤ scap ^ 2 := by nlinarith [hs2pos, hscappos, hs2_le]
    have h2 : T * s₂ ^ 2 ≤ T * scap ^ 2 := mul_le_mul_of_nonneg_left h1 hTpos.le
    have h3 : T * scap ^ 2 = ε₀ := by rw [hscap_sq]; field_simp [hTpos.ne']
    linarith
  have hsqrt1 : Real.sqrt (ε₁ ^ d₂) = q₁ * Real.sqrt (T ^ d₂) := by
    have hpowexp : ε₁ ^ d₂ = T ^ d₂ * q₁ ^ 2 := by
      dsimp only [ε₁]
      rw [mul_pow]
      congr 1
      rw [← hpow1]
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hpowexp, Real.sqrt_mul (pow_nonneg hTpos.le d₂)]
    have hq1sq : Real.sqrt (q₁ ^ 2) = q₁ := Real.sqrt_sq hq1pos.le
    rw [hq1sq]
    ring
  have hsqrt2 : Real.sqrt (ε₂ ^ d₁) = q₂ * Real.sqrt (T ^ d₁) := by
    have hpowexp : ε₂ ^ d₁ = T ^ d₁ * q₂ ^ 2 := by
      dsimp only [ε₂]
      rw [mul_pow]
      congr 1
      rw [← hpow2]
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hpowexp, Real.sqrt_mul (pow_nonneg hTpos.le d₁)]
    have hq2sq : Real.sqrt (q₂ ^ 2) = q₂ := Real.sqrt_sq hq2pos.le
    rw [hq2sq]
    ring
  have hrel1 : Real.sqrt (ε₁ ^ d₂) = ((k₁ + k₂ : ℝ) * α / k₁) * Real.sqrt ((2 * Real.pi) ^ d₂) := by
    rw [hsqrt1]
    dsimp only [q₁, K, T]
    push_cast
    ring
  have hrel2 : Real.sqrt (ε₂ ^ d₁) = ((k₁ + k₂ : ℝ) * α / k₂) * Real.sqrt ((2 * Real.pi) ^ d₁) := by
    rw [hsqrt2]
    dsimp only [q₂, K, T]
    push_cast
    ring
  exact ⟨ε₁, ε₂, α, hε1pos, hε2pos, hαpos, hε1_le, hε2_le, hrel1, hrel2⟩

end GmmDirectSum
