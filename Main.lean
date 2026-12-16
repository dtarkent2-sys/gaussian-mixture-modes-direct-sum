module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.BasicGeometry
public import Lemmas.ToAtLeastModes
public import Lemmas.StrongConcavity
public import Lemmas.StrongConcavityConverse
public import Lemmas.StrongMax
public import Lemmas.GmmRegularity
public import Lemmas.ExpTaylor
public import Lemmas.Certify2D
public import Lemmas.DirectSum
public import Lemmas.DimLift
public import Lemmas.Seed2Dk2
public import Lemmas.Seed2Dk3
public import Lemmas.Seed2Dk3Core
public import Lemmas.Seed2Dk5
public import Lemmas.Seed2Dk5Done

@[expose] public section
set_option autoImplicit false
namespace GmmDirectSum
theorem direct_sum_modes
    (d₁ d₂ k₁ k₂ m₁ m₂ : ℕ)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h₁ : HasCertifiedModes d₁ k₁ m₁) (h₂ : HasCertifiedModes d₂ k₂ m₂) :
    HasCertifiedModes (d₁ + d₂) (k₁ + k₂) (m₁ * m₂) :=
  direct_sum_modes_core d₁ d₂ k₁ k₂ m₁ m₂ hd₁ hd₂ hk₁ hk₂ h₁ h₂
theorem dim_lift_modes
    (d k m : ℕ) (hd : 0 < d) (hk : 0 < k)
    (h : HasCertifiedModes d k m) :
    HasCertifiedModes (d + 1) k m :=
  dim_lift_modes_core d k m hd hk h
theorem seed_2d_k2 : HasCertifiedModes 2 2 3 := seed_2d_k2_core
theorem seed_2d_k3 : HasCertifiedModes 2 3 7 := seed_2d_k3_core
theorem seed_2d_k5 : HasCertifiedModes 2 5 20 := seed_2d_k5_core
private theorem certified_even_dim_7_pow (r : ℕ) (hr : 1 ≤ r) :
    HasCertifiedModes (2 * r) (3 * r) (7 ^ r) := by
  induction r, hr using Nat.le_induction with
  | base => simpa using seed_2d_k3_core
  | succ n hn ih =>
    have h := direct_sum_modes_core (2 * n) 2 (3 * n) 3 (7 ^ n) 7
      (by omega) (by norm_num) (by omega) (by norm_num) ih seed_2d_k3_core
    have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
    have h3 : 3 * n + 3 = 3 * (n + 1) := by ring
    have h4 : 7 ^ n * 7 = 7 ^ (n + 1) := (pow_succ 7 n).symm
    simpa [h2, h3, h4] using h
theorem gmm_modes_even_dim_7_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r) (3 * r), HasAtLeastModes (gmmDensity M) (7 ^ r) :=
  hasCertifiedModes_to_hasAtLeastModes (certified_even_dim_7_pow r hr)
theorem gmm_modes_odd_dim_7_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r + 1) (3 * r), HasAtLeastModes (gmmDensity M) (7 ^ r) :=
  hasCertifiedModes_to_hasAtLeastModes
    (dim_lift_modes_core (2 * r) (3 * r) (7 ^ r) (by omega) (by omega) (certified_even_dim_7_pow r hr))
private theorem certified_even_dim_20_pow (r : ℕ) (hr : 1 ≤ r) :
    HasCertifiedModes (2 * r) (5 * r) (20 ^ r) := by
  induction r, hr using Nat.le_induction with
  | base => simpa using seed_2d_k5_core
  | succ n hn ih =>
    have h := direct_sum_modes_core (2 * n) 2 (5 * n) 5 (20 ^ n) 20
      (by omega) (by norm_num) (by omega) (by norm_num) ih seed_2d_k5_core
    have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
    have h3 : 5 * n + 5 = 5 * (n + 1) := by ring
    have h4 : 20 ^ n * 20 = 20 ^ (n + 1) := (pow_succ 20 n).symm
    simpa [h2, h3, h4] using h
theorem gmm_modes_even_dim_20_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : EqualWeightGMM (2 * r) (5 * r), HasAtLeastModes (gmmDensity M) (20 ^ r) :=
  hasCertifiedModes_to_hasAtLeastModes (certified_even_dim_20_pow r hr)
theorem gmm_modes_3d_k5_20 :
    ∃ M : EqualWeightGMM 3 5, HasAtLeastModes (gmmDensity M) 20 :=
  hasCertifiedModes_to_hasAtLeastModes
    (dim_lift_modes_core 2 5 20 (by norm_num) (by norm_num) seed_2d_k5_core)
theorem gmm_modes_4d_k5_21 :
    ∃ M : EqualWeightGMM 4 5, HasAtLeastModes (gmmDensity M) 21 := by
  have h := direct_sum_modes_core 2 2 2 3 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_2d_k2_core seed_2d_k3_core
  simpa using hasCertifiedModes_to_hasAtLeastModes h
theorem gmm_modes_4d_k6_49 :
    ∃ M : EqualWeightGMM 4 6, HasAtLeastModes (gmmDensity M) 49 := by
  have h := direct_sum_modes_core 2 2 3 3 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_2d_k3_core seed_2d_k3_core
  simpa using hasCertifiedModes_to_hasAtLeastModes h
theorem gmm_modes_4d_k10_400 :
    ∃ M : EqualWeightGMM 4 10, HasAtLeastModes (gmmDensity M) 400 := by
  have h := direct_sum_modes_core 2 2 5 5 20 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    seed_2d_k5_core seed_2d_k5_core
  simpa using hasCertifiedModes_to_hasAtLeastModes h
end GmmDirectSum
