module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux2

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

lemma blockQuadForm_reindex {m n : ℕ} (e : Fin m ≃ Fin n) (A : Mat m) (v : Vec n) :
    quadForm (Matrix.reindex e e A) v = quadForm A (fun k => v (e k)) := by
  unfold quadForm
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, v i * A (e.symm i) (e.symm j) * v j)
      = ∑ i : Fin m, ∑ j : Fin m, v (e i) * A i j * v (e j) := by
    rw [← Equiv.sum_comp e (fun i : Fin n => ∑ j : Fin n, v i * A (e.symm i) (e.symm j) * v j)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Equiv.sum_comp e (fun j : Fin n => v (e i) * A (e.symm (e i)) (e.symm j) * v j)]
    simp only [Equiv.symm_apply_apply]
  exact h1

noncomputable def reindexPosDef {m n : ℕ} (e : Fin m ≃ Fin n) (Q : PosDefMat m) :
    PosDefMat n where
  mat := Matrix.reindex e e Q.mat
  symm := by
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Q.symm (e.symm i) (e.symm j)
  pos := by
    intro v hv
    rw [blockQuadForm_reindex]
    apply Q.pos
    obtain ⟨i, hi⟩ := hv
    exact ⟨e.symm i, by simpa using hi⟩
  det_pos := by
    show (Matrix.reindex e e Q.mat).det > 0
    rw [Matrix.det_reindex_self]
    exact Q.det_pos

noncomputable def sumCommFinEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) :=
  (finSumFinEquiv (m := a) (n := b)).symm.trans
    ((Equiv.sumComm (Fin a) (Fin b)).trans (finSumFinEquiv (m := b) (n := a)))

lemma sumCommFinEquiv_cast {a b : ℕ} (j : Fin a) :
    sumCommFinEquiv a b (Fin.castAdd b j) = Fin.natAdd b j := by
  unfold sumCommFinEquiv
  simp [finSumFinEquiv_apply_right]

lemma sumCommFinEquiv_nat {a b : ℕ} (i : Fin b) :
    sumCommFinEquiv a b (Fin.natAdd a i) = Fin.castAdd a i := by
  unfold sumCommFinEquiv
  simp [finSumFinEquiv_apply_left]

theorem blockScalarRight_posDef {d₁ d₂ : ℕ} (P : PosDefMat d₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : PosDefMat (d₁ + d₂),
      Q.mat.det = ε ^ d₁ * P.mat.det ∧
      ∀ v : Vec (d₁ + d₂), quadForm Q.mat v =
        ε * ∑ i : Fin d₁, (v (Fin.castAdd d₂ i)) ^ 2 +
          quadForm P.mat (fun j => v (Fin.natAdd d₁ j)) := by
  obtain ⟨Q0, hdet, hquad⟩ := blockDiagScalar_posDef (d₁ := d₂) (d₂ := d₁) P hε
  let e : Fin (d₂ + d₁) ≃ Fin (d₁ + d₂) := sumCommFinEquiv d₂ d₁
  refine ⟨reindexPosDef e Q0, ?_, ?_⟩
  · show (Matrix.reindex e e Q0.mat).det = ε ^ d₁ * P.mat.det
    rw [Matrix.det_reindex_self, hdet]
    ring
  · intro v
    show quadForm (Matrix.reindex e e Q0.mat) v = _
    rw [blockQuadForm_reindex]
    rw [hquad]
    have hfirst : (fun i : Fin d₂ => v (e (Fin.castAdd d₁ i))) =
        fun j : Fin d₂ => v (Fin.natAdd d₁ j) := by
      funext j
      simp only [e, sumCommFinEquiv_cast]
    have hsum : (∑ j : Fin d₁, (v (e (Fin.natAdd d₂ j))) ^ 2)
        = ∑ i : Fin d₁, (v (Fin.castAdd d₂ i)) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [e, sumCommFinEquiv_nat]
    rw [hfirst, hsum]
    ring

end GmmDirectSum
