module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux2
public import Lemmas.DirectSumAux3

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

theorem blockGMM_density_gen {d₁ d₂ k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (M₁ : EqualWeightGMM d₁ k₁) (M₂ : EqualWeightGMM d₂ k₂)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ M : EqualWeightGMM (d₁ + d₂) (k₁ + k₂),
      ∀ x : Vec (d₁ + d₂),
        gmmDensity M x =
          ((k₁ : ℝ) * Real.sqrt (ε₁ ^ d₂) /
              (((k₁ : ℝ) + (k₂ : ℝ)) * Real.sqrt ((2 * Real.pi) ^ d₂))) *
              (Real.exp (-(ε₁ / 2) * distSq (fun j => x (Fin.natAdd d₁ j)) 0) *
                gmmDensity M₁ (fun i => x (Fin.castAdd d₂ i))) +
          ((k₂ : ℝ) * Real.sqrt (ε₂ ^ d₁) /
              (((k₁ : ℝ) + (k₂ : ℝ)) * Real.sqrt ((2 * Real.pi) ^ d₁))) *
              (Real.exp (-(ε₂ / 2) * distSq (fun i => x (Fin.castAdd d₂ i)) 0) *
                gmmDensity M₂ (fun j => x (Fin.natAdd d₁ j))) := by
  let p₁ : Fin k₁ → PosDefMat (d₁ + d₂) :=
    fun i => Classical.choose (blockDiagScalar_posDef (d₁ := d₁) (d₂ := d₂) (M₁.prec i) hε₁)
  have hp₁_det : ∀ i : Fin k₁, (p₁ i).mat.det = (M₁.prec i).mat.det * ε₁ ^ d₂ := fun i =>
    (Classical.choose_spec (blockDiagScalar_posDef (d₁ := d₁) (d₂ := d₂) (M₁.prec i) hε₁)).1
  have hp₁_quad : ∀ (i : Fin k₁) (v : Vec (d₁ + d₂)),
      quadForm (p₁ i).mat v =
        quadForm (M₁.prec i).mat (fun a => v (Fin.castAdd d₂ a)) +
          ε₁ * ∑ b : Fin d₂, (v (Fin.natAdd d₁ b)) ^ 2 := fun i =>
    (Classical.choose_spec (blockDiagScalar_posDef (d₁ := d₁) (d₂ := d₂) (M₁.prec i) hε₁)).2
  let p₂ : Fin k₂ → PosDefMat (d₁ + d₂) :=
    fun j => Classical.choose (blockScalarRight_posDef (d₁ := d₁) (d₂ := d₂) (M₂.prec j) hε₂)
  have hp₂_det : ∀ j : Fin k₂, (p₂ j).mat.det = ε₂ ^ d₁ * (M₂.prec j).mat.det := fun j =>
    (Classical.choose_spec (blockScalarRight_posDef (d₁ := d₁) (d₂ := d₂) (M₂.prec j) hε₂)).1
  have hp₂_quad : ∀ (j : Fin k₂) (v : Vec (d₁ + d₂)),
      quadForm (p₂ j).mat v =
        ε₂ * ∑ a : Fin d₁, (v (Fin.castAdd d₂ a)) ^ 2 +
          quadForm (M₂.prec j).mat (fun b => v (Fin.natAdd d₁ b)) := fun j =>
    (Classical.choose_spec (blockScalarRight_posDef (d₁ := d₁) (d₂ := d₂) (M₂.prec j) hε₂)).2
  let m₁ : Fin k₁ → Vec (d₁ + d₂) := fun i p =>
    Fin.addCases (motive := fun _ => ℝ) (fun a : Fin d₁ => M₁.mean i a) (fun _ : Fin d₂ => 0) p
  let m₂ : Fin k₂ → Vec (d₁ + d₂) := fun j p =>
    Fin.addCases (motive := fun _ => ℝ) (fun _ : Fin d₁ => 0) (fun b : Fin d₂ => M₂.mean j b) p
  let mean : Fin (k₁ + k₂) → Vec (d₁ + d₂) :=
    Fin.addCases (motive := fun _ => Vec (d₁ + d₂)) m₁ m₂
  let prec : Fin (k₁ + k₂) → PosDefMat (d₁ + d₂) :=
    Fin.addCases (motive := fun _ => PosDefMat (d₁ + d₂)) p₁ p₂
  refine ⟨⟨mean, prec⟩, ?_⟩
  intro x
  have hm₁_left : ∀ (i : Fin k₁), mean (Fin.castAdd k₂ i) = m₁ i := by
    intro i
    simp [mean, Fin.addCases_left]
  have hm₂_right : ∀ (j : Fin k₂), mean (Fin.natAdd k₁ j) = m₂ j := by
    intro j
    simp [mean, Fin.addCases_right]
  have hp₁_left : ∀ (i : Fin k₁), prec (Fin.castAdd k₂ i) = p₁ i := by
    intro i
    simp [prec, Fin.addCases_left]
  have hp₂_right : ∀ (j : Fin k₂), prec (Fin.natAdd k₁ j) = p₂ j := by
    intro j
    simp [prec, Fin.addCases_right]
  have hm₁_cast : ∀ (i : Fin k₁) (a : Fin d₁),
      mean (Fin.castAdd k₂ i) (Fin.castAdd d₂ a) = M₁.mean i a := by
    intro i a
    rw [hm₁_left i]
    simp only [m₁, Fin.addCases_left]
  have hm₁_nat : ∀ (i : Fin k₁) (b : Fin d₂),
      mean (Fin.castAdd k₂ i) (Fin.natAdd d₁ b) = 0 := by
    intro i b
    rw [hm₁_left i]
    simp only [m₁, Fin.addCases_right]
  have hm₂_nat : ∀ (j : Fin k₂) (b : Fin d₂),
      mean (Fin.natAdd k₁ j) (Fin.natAdd d₁ b) = M₂.mean j b := by
    intro j b
    rw [hm₂_right j]
    simp only [m₂, Fin.addCases_right]
  have hm₂_cast : ∀ (j : Fin k₂) (a : Fin d₁),
      mean (Fin.natAdd k₁ j) (Fin.castAdd d₂ a) = 0 := by
    intro j a
    rw [hm₂_right j]
    simp only [m₂, Fin.addCases_left]
  let x₁ : Vec d₁ := fun a => x (Fin.castAdd d₂ a)
  let x₂ : Vec d₂ := fun b => x (Fin.natAdd d₁ b)
  let S : Fin (k₁ + k₂) → ℝ := fun p =>
    Real.sqrt (prec p).mat.det *
      Real.exp (-(1 / 2 : ℝ) * quadForm (prec p).mat (fun q => x q - mean p q))
  have hsplit : (∑ p : Fin (k₁ + k₂), S p) =
      (∑ i : Fin k₁, S (Fin.castAdd k₂ i)) + (∑ j : Fin k₂, S (Fin.natAdd k₁ j)) :=
    Fin.sum_univ_add (f := S)
  have hleft : (∑ i : Fin k₁, S (Fin.castAdd k₂ i)) =
      Real.sqrt (ε₁ ^ d₂) * Real.exp (-(ε₁ / 2) * distSq x₂ 0) *
        ((k₁ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₁) * gmmDensity M₁ x₁) := by
    let T₁ : Fin k₁ → ℝ := fun i =>
      Real.sqrt ((M₁.prec i).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M₁.prec i).mat (fun a => x₁ a - M₁.mean i a))
    have hterm : ∀ i : Fin k₁, S (Fin.castAdd k₂ i) =
        Real.sqrt (ε₁ ^ d₂) * Real.exp (-(ε₁ / 2) * distSq x₂ 0) * T₁ i := by
      intro i
      have hq : quadForm (prec (Fin.castAdd k₂ i)).mat
            (fun q => x q - mean (Fin.castAdd k₂ i) q)
          = quadForm (M₁.prec i).mat (fun a => x₁ a - M₁.mean i a) + ε₁ * distSq x₂ 0 := by
        rw [hp₁_left i, hp₁_quad i]
        congr 1
        · congr 1
          funext a
          rw [hm₁_cast i a]
        · congr 1
          unfold distSq
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [hm₁_nat i b]
          simp [x₂]
      have hsqrt : Real.sqrt (prec (Fin.castAdd k₂ i)).mat.det =
          Real.sqrt (ε₁ ^ d₂) * Real.sqrt ((M₁.prec i).mat.det) := by
        rw [hp₁_left i, hp₁_det i, Real.sqrt_mul (le_of_lt (M₁.prec i).det_pos), mul_comm]
      have hexp : Real.exp (-(1 / 2 : ℝ) *
            quadForm (prec (Fin.castAdd k₂ i)).mat (fun q => x q - mean (Fin.castAdd k₂ i) q)) =
          Real.exp (-(ε₁ / 2) * distSq x₂ 0) *
            Real.exp (-(1 / 2 : ℝ) * quadForm (M₁.prec i).mat (fun a => x₁ a - M₁.mean i a)) := by
        rw [hq, show -(1 / 2 : ℝ) *
              (quadForm (M₁.prec i).mat (fun a => x₁ a - M₁.mean i a) + ε₁ * distSq x₂ 0)
            = (-(ε₁ / 2) * distSq x₂ 0) +
                (-(1 / 2 : ℝ) * quadForm (M₁.prec i).mat (fun a => x₁ a - M₁.mean i a)) by ring]
        rw [Real.exp_add]
      dsimp only [S, T₁]
      rw [hsqrt, hexp]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [← Finset.mul_sum]
    have hgm : (∑ i : Fin k₁, T₁ i) =
        (k₁ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₁) * gmmDensity M₁ x₁ := by
      dsimp only [T₁, x₁]
      unfold gmmDensity
      have hk1R : ((k₁ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₁)) ≠ 0 := by
        have hk1pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        positivity
      rw [← mul_assoc, mul_inv_cancel₀ hk1R, one_mul]
    rw [hgm]
  have hright : (∑ j : Fin k₂, S (Fin.natAdd k₁ j)) =
      Real.sqrt (ε₂ ^ d₁) * Real.exp (-(ε₂ / 2) * distSq x₁ 0) *
        ((k₂ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₂) * gmmDensity M₂ x₂) := by
    let T₂ : Fin k₂ → ℝ := fun j =>
      Real.sqrt ((M₂.prec j).mat.det) *
        Real.exp (-(1 / 2 : ℝ) * quadForm (M₂.prec j).mat (fun b => x₂ b - M₂.mean j b))
    have hterm : ∀ j : Fin k₂, S (Fin.natAdd k₁ j) =
        Real.sqrt (ε₂ ^ d₁) * Real.exp (-(ε₂ / 2) * distSq x₁ 0) * T₂ j := by
      intro j
      have hq : quadForm (prec (Fin.natAdd k₁ j)).mat
            (fun q => x q - mean (Fin.natAdd k₁ j) q)
          = ε₂ * distSq x₁ 0 + quadForm (M₂.prec j).mat (fun b => x₂ b - M₂.mean j b) := by
        rw [hp₂_right j, hp₂_quad j]
        congr 1
        · congr 1
          unfold distSq
          refine Finset.sum_congr rfl ?_
          intro a _
          rw [hm₂_cast j a]
          simp [x₁]
        · congr 1
          funext b
          rw [hm₂_nat j b]
      have hsqrt : Real.sqrt (prec (Fin.natAdd k₁ j)).mat.det =
          Real.sqrt (ε₂ ^ d₁) * Real.sqrt ((M₂.prec j).mat.det) := by
        rw [hp₂_right j, hp₂_det j, Real.sqrt_mul (pow_nonneg hε₂.le d₁), mul_comm]
      have hexp : Real.exp (-(1 / 2 : ℝ) *
            quadForm (prec (Fin.natAdd k₁ j)).mat (fun q => x q - mean (Fin.natAdd k₁ j) q)) =
          Real.exp (-(ε₂ / 2) * distSq x₁ 0) *
            Real.exp (-(1 / 2 : ℝ) * quadForm (M₂.prec j).mat (fun b => x₂ b - M₂.mean j b)) := by
        rw [hq, show -(1 / 2 : ℝ) *
              (ε₂ * distSq x₁ 0 + quadForm (M₂.prec j).mat (fun b => x₂ b - M₂.mean j b))
            = (-(ε₂ / 2) * distSq x₁ 0) +
                (-(1 / 2 : ℝ) * quadForm (M₂.prec j).mat (fun b => x₂ b - M₂.mean j b)) by ring]
        rw [Real.exp_add]
      dsimp only [S, T₂]
      rw [hsqrt, hexp]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    rw [← Finset.mul_sum]
    have hgm : (∑ j : Fin k₂, T₂ j) =
        (k₂ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₂) * gmmDensity M₂ x₂ := by
      dsimp only [T₂, x₂]
      unfold gmmDensity
      have hk2R : ((k₂ : ℝ) * Real.sqrt ((2 * Real.pi) ^ d₂)) ≠ 0 := by
        have hk2pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        positivity
      rw [← mul_assoc, mul_inv_cancel₀ hk2R, one_mul]
    rw [hgm]
  have hdensity : gmmDensity ⟨mean, prec⟩ x =
      ((((k₁ : ℝ) + (k₂ : ℝ)) * Real.sqrt ((2 * Real.pi) ^ (d₁ + d₂)))⁻¹) *
        ((∑ i : Fin k₁, S (Fin.castAdd k₂ i)) + (∑ j : Fin k₂, S (Fin.natAdd k₁ j))) := by
    unfold gmmDensity
    rw [hsplit]
    push_cast
    ring_nf
  rw [hdensity, hleft, hright]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsqrt_split : Real.sqrt ((2 * Real.pi) ^ (d₁ + d₂)) =
      Real.sqrt ((2 * Real.pi) ^ d₁) * Real.sqrt ((2 * Real.pi) ^ d₂) := by
    rw [pow_add, Real.sqrt_mul (pow_nonneg h2pi.le d₁)]
  rw [hsqrt_split]
  have hd1 : Real.sqrt ((2 * Real.pi) ^ d₁) ≠ 0 := by positivity
  have hd2 : Real.sqrt ((2 * Real.pi) ^ d₂) ≠ 0 := by positivity
  have hK : ((k₁ : ℝ) + (k₂ : ℝ)) ≠ 0 := by
    have hk1pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
    have hk2pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
    positivity
  field_simp [hK, hd1, hd2]
  ring

end GmmDirectSum
