module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private def stdMat (d : ℕ) : Mat d := fun i j => if i = j then (1:ℝ) else 0

private lemma stdMat_symm (d : ℕ) (i j : Fin d) : stdMat d i j = stdMat d j i := by
  by_cases h : i = j
  · subst h; simp [stdMat]
  · have h' : j ≠ i := fun hh => h hh.symm
    simp [stdMat, h, h']

private lemma stdMat_quadForm (d : ℕ) (v : Vec d) :
    quadForm (stdMat d) v = ∑ i : Fin d, v i * v i := by
  unfold quadForm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [stdMat]
  · intro j _ hji
    have hij : i ≠ j := fun h => hji h.symm
    simp [stdMat, hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma stdMat_det (d : ℕ) : (stdMat d).det = 1 := by
  have h : stdMat d = Matrix.diagonal (fun _ : Fin d => (1:ℝ)) := by
    ext i j
    simp [stdMat, Matrix.diagonal_apply]
  rw [h, Matrix.det_diagonal]
  simp

private def idPosDefMat (d : ℕ) : PosDefMat d where
  mat := stdMat d
  symm := stdMat_symm d
  pos := by
    intro v hv
    rw [stdMat_quadForm]
    obtain ⟨i, hi⟩ := hv
    have hpos : 0 < v i * v i := mul_self_pos.mpr hi
    have hle : v i * v i ≤ ∑ j : Fin d, v j * v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    linarith
  det_pos := by
    rw [stdMat_det]
    norm_num

theorem hasCertifiedModes_zero (d k : ℕ) : HasCertifiedModes d k 0 := by
  refine ⟨⟨fun _ => (0 : Vec d), fun _ => idPosDefMat d⟩, fun j => Fin.elim0 j,
    fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_, ?_, ?_, ?_⟩
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j

end GmmDirectSum
