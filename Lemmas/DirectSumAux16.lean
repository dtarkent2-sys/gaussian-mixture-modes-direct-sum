module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.DirectSumAux7
public import Lemmas.DirectSumAux8

@[expose] public section

set_option autoImplicit false
namespace GmmDirectSum

lemma dsVecNorm_add_le {d : ℕ} (u v : Vec d) :
    dsVecNorm (fun i => u i + v i) ≤ dsVecNorm u + dsVecNorm v := by
  let U : ℝ := dsVecNorm u
  let V : ℝ := dsVecNorm v
  have hU : 0 ≤ U := dsVecNorm_nonneg u
  have hV : 0 ≤ V := dsVecNorm_nonneg v
  have hU2 : U ^ 2 = distSq u 0 := by dsimp only [U, dsVecNorm]; exact Real.sq_sqrt (distSq_nonneg u 0)
  have hV2 : V ^ 2 = distSq v 0 := by dsimp only [V, dsVecNorm]; exact Real.sq_sqrt (distSq_nonneg v 0)
  have hdot : dsDot u v ≤ U * V :=
    le_trans (le_abs_self _) (dsAbs_dot_le_vecNorm u v)
  have hsq : distSq (fun i => u i + v i) 0 =
      distSq u 0 + 2 * dsDot u v + distSq v 0 := by
    have h := dsDistSq_add_smul u v 1
    simpa using h
  have hle : distSq (fun i => u i + v i) 0 ≤ (U + V) ^ 2 := by
    rw [hsq, ← hU2, ← hV2]
    have : 2 * dsDot u v ≤ 2 * (U * V) := by linarith
    nlinarith [hU, hV]
  have hsqrt : Real.sqrt (distSq (fun i => u i + v i) 0) ≤ Real.sqrt ((U + V) ^ 2) :=
    Real.sqrt_le_sqrt hle
  have hUV : 0 ≤ U + V := by linarith
  rw [Real.sqrt_sq hUV] at hsqrt
  exact hsqrt

lemma dsSqrtDistSq_add_le {d : ℕ} (x y z : Vec d) :
    Real.sqrt (distSq x z) ≤ Real.sqrt (distSq x y) + Real.sqrt (distSq y z) := by
  have hfun : distSq x z = distSq (fun i => (x i - y i) + (y i - z i)) 0 := by
    unfold distSq
    have hterm : ∀ i : Fin d, (x i - z i) ^ 2 = ((x i - y i) + (y i - z i) - 0) ^ 2 := by
      intro i
      ring
    simp_rw [hterm]
    simp
  rw [hfun]
  have h := dsVecNorm_add_le (fun i => x i - y i) (fun i => y i - z i)
  have hxy : dsVecNorm (fun i => x i - y i) = Real.sqrt (distSq x y) := by
    unfold dsVecNorm
    congr 1
    unfold distSq
    simp
  have hyz : dsVecNorm (fun i => y i - z i) = Real.sqrt (distSq y z) := by
    unfold dsVecNorm
    congr 1
    unfold distSq
    simp
  rw [hxy, hyz] at h
  exact h

lemma dsStronglyConcaveOnBall_mono {d : ℕ} {f : Vec d → ℝ} {x₀ q : Vec d} {r r' c : ℝ}
    (hsc : IsStronglyConcaveOnBall f x₀ r c)
    (hsub : ∀ y : Vec d, distSq y q ≤ r' ^ 2 → distSq y x₀ ≤ r ^ 2) :
    IsStronglyConcaveOnBall f q r' c := by
  obtain ⟨hc, hconc⟩ := hsc
  refine ⟨hc, ?_⟩
  intro x y hx hy t ht0 ht1
  exact hconc x y (hsub x hx) (hsub y hy) t ht0 ht1

end GmmDirectSum
