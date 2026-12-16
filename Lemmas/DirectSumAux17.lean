module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsDistSq_comm {d : ℕ} (x y : Vec d) : distSq x y = distSq y x := by
  unfold distSq
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dsDistSq_pos_of_ne {d : ℕ} {x y : Vec d} (hne : x ≠ y) : 0 < distSq x y := by
  have hex : ∃ i : Fin d, x i ≠ y i := by
    by_contra h
    push Not at h
    apply hne
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < (x i - y i) ^ 2 := by
    have hsub : x i - y i ≠ 0 := sub_ne_zero.mpr hi
    have := mul_self_pos.mpr hsub
    simpa [sq] using this
  unfold distSq
  have hle : (x i - y i) ^ 2 ≤ ∑ j : Fin d, (x j - y j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
  linarith

lemma dsDistSq_self {d : ℕ} (x : Vec d) : distSq x x = 0 := by
  unfold distSq
  simp

end GmmDirectSum
