module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux4

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

theorem gmmDensity_seg_deriv_differentiable {d k : ℕ} (M : EqualWeightGMM d k) (a b : Vec d)
    (t : ℝ) :
    DifferentiableAt ℝ (deriv (fun s : ℝ => gmmDensity M (fun i => a i + s * (b i - a i)))) t := by
  have h := gmmDensity_seg_contDiff M a b
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
      (fun s : ℝ => gmmDensity M (fun i => a i + s * (b i - a i))) := by
    convert h using 1
    norm_num
  have h1 := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))
    (f := fun s : ℝ => gmmDensity M (fun i => a i + s * (b i - a i)))).mp h2
  exact (h1.2.2.differentiable (by norm_num)) t

end GmmDirectSum
