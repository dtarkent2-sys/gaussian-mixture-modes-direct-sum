module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

private lemma continuous_distSq_right {d : ℕ} (x₀ : Vec d) :
    Continuous (fun x : Vec d => distSq x x₀) := by
  unfold distSq
  refine continuous_finsetSum _ ?_
  intro i _
  have h1 : Continuous (fun x : Vec d => x i - x₀ i) :=
    (continuous_apply i).sub continuous_const
  exact h1.pow 2

theorem closedBall_distSq_isCompact {d : ℕ} (x₀ : Vec d) (r : ℝ) :
    IsCompact {x : Vec d | distSq x x₀ ≤ r ^ 2} := by
  refine IsCompact.of_isClosed_subset (ProperSpace.isCompact_closedBall x₀ |r|) ?_ ?_
  · exact isClosed_le (continuous_distSq_right x₀) continuous_const
  · intro x hx
    rw [Metric.mem_closedBall]
    rw [dist_pi_le_iff (abs_nonneg r)]
    intro i
    have hterm : (x i - x₀ i) ^ 2 ≤ distSq x x₀ := by
      unfold distSq
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)
    have hsq : (x i - x₀ i) ^ 2 ≤ r ^ 2 := hterm.trans hx
    have habs : |x i - x₀ i| ≤ |r| := sq_le_sq.mp hsq
    simpa [Real.dist_eq] using habs

end GmmDirectSum
