module

public import Mathlib
public import Lemmas.Defs

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

theorem gmmDensity_seg_contDiff {d k : ℕ} (M : EqualWeightGMM d k) (a b : Vec d) :
    ContDiff ℝ 2 (fun t : ℝ => gmmDensity M (fun i => a i + t * (b i - a i))) := by
  unfold gmmDensity quadForm
  fun_prop

end GmmDirectSum
