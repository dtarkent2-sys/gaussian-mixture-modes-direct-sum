module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private noncomputable def scalarBlockMat {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) : Mat (d₁ + d₂) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks P 0 0 (Matrix.diagonal (fun _ : Fin d₂ => ε)))

private lemma scalarBlockMat_entry_LL {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) (a c : Fin d₁) :
    scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.castAdd d₂ a) (Fin.castAdd d₂ c) = P a c := by
  simp [scalarBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]

private lemma scalarBlockMat_entry_LR {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) (a : Fin d₁)
    (e : Fin d₂) :
    scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.castAdd d₂ a) (Fin.natAdd d₁ e) = 0 := by
  simp [scalarBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₂]

private lemma scalarBlockMat_entry_RL {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) (b : Fin d₂)
    (c : Fin d₁) :
    scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.castAdd d₂ c) = 0 := by
  simp [scalarBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₁]

private lemma scalarBlockMat_entry_RR {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) (b e : Fin d₂) :
    scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.natAdd d₁ e) =
      if b = e then ε else 0 := by
  simp [scalarBlockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]

private lemma scalarBlockMat_det {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ) :
    (scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε).det = P.det * ε ^ d₂ := by
  rw [scalarBlockMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_diagonal]
  simp [Finset.prod_const]

private lemma scalarBlockMat_quadForm {d₁ d₂ : ℕ} (P : Mat d₁) (ε : ℝ)
    (v : Vec (d₁ + d₂)) :
    quadForm (scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε) v =
      quadForm P (fun i => v (Fin.castAdd d₂ i)) +
        ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
  have hmain :
      (∑ i : Fin (d₁ + d₂), ∑ j : Fin (d₁ + d₂),
          v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i j * v j) =
        quadForm P (fun i => v (Fin.castAdd d₂ i)) +
          ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
    have hstep1 :
        (∑ i : Fin (d₁ + d₂), ∑ j : Fin (d₁ + d₂),
            v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i j * v j)
          = ∑ i : Fin (d₁ + d₂),
              ((∑ c : Fin d₁,
                  v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i (Fin.castAdd d₂ c)
                    * v (Fin.castAdd d₂ c))
                + ∑ e : Fin d₂,
                  v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i (Fin.natAdd d₁ e)
                    * v (Fin.natAdd d₁ e)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact Fin.sum_univ_add (a := d₁) (b := d₂)
        (f := fun j => v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i j * v j)
    rw [hstep1, Finset.sum_add_distrib]
    rw [Fin.sum_univ_add (a := d₁) (b := d₂)
        (f := fun i => ∑ c : Fin d₁,
          v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i (Fin.castAdd d₂ c)
            * v (Fin.castAdd d₂ c))]
    rw [Fin.sum_univ_add (a := d₁) (b := d₂)
        (f := fun i => ∑ e : Fin d₂,
          v i * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε i (Fin.natAdd d₁ e)
            * v (Fin.natAdd d₁ e))]
    have hA :
        (∑ a : Fin d₁, ∑ c : Fin d₁,
            v (Fin.castAdd d₂ a)
              * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.castAdd d₂ a) (Fin.castAdd d₂ c)
              * v (Fin.castAdd d₂ c))
          = quadForm P (fun i => v (Fin.castAdd d₂ i)) := by
      unfold quadForm
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro c _
      rw [scalarBlockMat_entry_LL]
    have hB :
        (∑ b : Fin d₂, ∑ c : Fin d₁,
            v (Fin.natAdd d₁ b)
              * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.castAdd d₂ c)
              * v (Fin.castAdd d₂ c)) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      apply Finset.sum_eq_zero
      intro c _
      rw [scalarBlockMat_entry_RL]
      ring
    have hC :
        (∑ a : Fin d₁, ∑ e : Fin d₂,
            v (Fin.castAdd d₂ a)
              * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.castAdd d₂ a) (Fin.natAdd d₁ e)
              * v (Fin.natAdd d₁ e)) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro e _
      rw [scalarBlockMat_entry_LR]
      ring
    have hD :
        (∑ b : Fin d₂, ∑ e : Fin d₂,
            v (Fin.natAdd d₁ b)
              * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.natAdd d₁ e)
              * v (Fin.natAdd d₁ e))
          = ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      calc
        (∑ e : Fin d₂, v (Fin.natAdd d₁ b)
            * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.natAdd d₁ e)
            * v (Fin.natAdd d₁ e))
            = v (Fin.natAdd d₁ b)
                * scalarBlockMat (d₁ := d₁) (d₂ := d₂) P ε (Fin.natAdd d₁ b) (Fin.natAdd d₁ b)
                * v (Fin.natAdd d₁ b) := by
              exact Finset.sum_eq_single b
                (fun e _ hne => by
                  rw [scalarBlockMat_entry_RR]
                  simp [Ne.symm hne])
                (fun hb => absurd (Finset.mem_univ b) hb)
        _ = ε * (v (Fin.natAdd d₁ b)) ^ 2 := by
              rw [scalarBlockMat_entry_RR]
              simp
              ring
    rw [hA, hB, hC, hD]
    ring
  simpa [quadForm] using hmain

private noncomputable def scalarBlockPosDef {d₁ d₂ : ℕ} (P : PosDefMat d₁) {ε : ℝ}
    (hε : 0 < ε) : PosDefMat (d₁ + d₂) where
  mat := scalarBlockMat (d₁ := d₁) (d₂ := d₂) P.mat ε
  symm := by
    intro i j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
    rcases s with a | b <;> rcases t with c | e
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
        scalarBlockMat_entry_LL, scalarBlockMat_entry_LL, P.symm]
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        scalarBlockMat_entry_LR, scalarBlockMat_entry_RL]
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        scalarBlockMat_entry_RL, scalarBlockMat_entry_LR]
    · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
        scalarBlockMat_entry_RR, scalarBlockMat_entry_RR]
      by_cases hbe : b = e
      · subst hbe; simp
      · have heh : e ≠ b := fun h => hbe h.symm
        simp [hbe, heh]
  pos := by
    intro v hv
    rw [scalarBlockMat_quadForm]
    obtain ⟨k, hk⟩ := hv
    have hsplit : (∃ a : Fin d₁, v (Fin.castAdd d₂ a) ≠ 0) ∨
        (∃ b : Fin d₂, v (Fin.natAdd d₁ b) ≠ 0) := by
      obtain ⟨s, hs⟩ := finSumFinEquiv.surjective k
      rw [← hs] at hk
      rcases s with a | b
      · left
        refine ⟨a, ?_⟩
        rwa [finSumFinEquiv_apply_left] at hk
      · right
        refine ⟨b, ?_⟩
        rwa [finSumFinEquiv_apply_right] at hk
    have hqnonneg : 0 ≤ quadForm P.mat (fun i => v (Fin.castAdd d₂ i)) := by
      by_cases h : ∃ i, v (Fin.castAdd d₂ i) ≠ 0
      · exact (P.pos _ h).le
      · push Not at h
        have h0 : quadForm P.mat (fun i => v (Fin.castAdd d₂ i)) = 0 := by
          unfold quadForm
          apply Finset.sum_eq_zero
          intro i _
          apply Finset.sum_eq_zero
          intro j _
          simp [h i]
        rw [h0]
    rcases hsplit with ⟨a, ha⟩ | ⟨b, hb⟩
    · have h1 : 0 < quadForm P.mat (fun i => v (Fin.castAdd d₂ i)) :=
        P.pos _ ⟨a, ha⟩
      have h2 : 0 ≤ ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
        apply mul_nonneg hε.le
        exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
      linarith
    · have hsumpos : 0 < ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
        have hle : (v (Fin.natAdd d₁ b)) ^ 2 ≤
            ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (v (Fin.natAdd d₁ j)))
            (Finset.mem_univ b)
        have hpos : 0 < (v (Fin.natAdd d₁ b)) ^ 2 := by
          have h := mul_self_pos.mpr hb
          nlinarith [h]
        linarith
      have hmulpos : 0 < ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 :=
        mul_pos hε hsumpos
      linarith
  det_pos := by
    rw [scalarBlockMat_det]
    exact mul_pos P.det_pos (pow_pos hε d₂)

theorem blockDiagScalar_posDef {d₁ d₂ : ℕ} (P : PosDefMat d₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : PosDefMat (d₁ + d₂),
      Q.mat.det = P.mat.det * ε ^ d₂ ∧
      ∀ v : Vec (d₁ + d₂), quadForm Q.mat v =
        quadForm P.mat (fun i => v (Fin.castAdd d₂ i)) +
          ε * ∑ j : Fin d₂, (v (Fin.natAdd d₁ j)) ^ 2 := by
  refine ⟨scalarBlockPosDef P hε, ?_, ?_⟩
  · exact scalarBlockMat_det P.mat ε
  · intro v
    exact scalarBlockMat_quadForm P.mat ε v

end GmmDirectSum
