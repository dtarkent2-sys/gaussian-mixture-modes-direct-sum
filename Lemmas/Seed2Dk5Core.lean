module

public import Mathlib
public import Lemmas.Defs
public import Lemmas.ExpTaylor
public import Lemmas.Certify2D
public import Lemmas.RidgeEngine
public import Lemmas.Seed2Dk5
public import Lemmas.Seed2Dk5Far

@[expose] public section

set_option autoImplicit false

namespace GmmDirectSum

noncomputable def rot5 (x : Vec 2) : Vec 2 :=
  fun i => if i = (0:Fin 2) then x 0 * Real.cos (ang5 1) - x 1 * Real.sin (ang5 1)
           else x 0 * Real.sin (ang5 1) + x 1 * Real.cos (ang5 1)

lemma k5c_cs : Real.cos (ang5 1) ^ 2 + Real.sin (ang5 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ang5 1)

lemma k5c_distSq_rot (x y : Vec 2) : distSq (rot5 x) (rot5 y) = distSq x y := by
  unfold distSq rot5
  simp
  ring_nf
  rw [show Real.cos (ang5 1) ^ 2 = 1 - Real.sin (ang5 1) ^ 2 by linarith [k5c_cs]]
  ring

lemma k5c_cos_shift (j : Fin 5) : Real.cos (ang5 j - ang5 1) = Real.cos (ang5 (j - 1)) := by
  fin_cases j
  · simp [ang5]
    rw [show (2 * Real.pi * 4 / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub]
  · simp [ang5]
  · simp [ang5]; congr 1; ring
  · simp [ang5]; congr 1; ring
  · simp [ang5]; congr 1; ring

lemma k5c_sin_shift (j : Fin 5) : Real.sin (ang5 j - ang5 1) = Real.sin (ang5 (j - 1)) := by
  fin_cases j
  · simp [ang5]
    rw [show (2 * Real.pi * 4 / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub]
  · simp [ang5]
  · simp [ang5]; congr 1; ring
  · simp [ang5]; congr 1; ring
  · simp [ang5]; congr 1; ring

lemma k5c_dot_n_rot (j : Fin 5) (x : Vec 2) : dot2 (n5 j) (rot5 x) = dot2 (n5 (j - 1)) x := by
  rw [dot2, dot2, n5_0 j, n5_1 j, n5_0 (j - 1), n5_1 (j - 1)]
  simp only [rot5]
  simp
  rw [← k5c_cos_shift j, ← k5c_sin_shift j]
  rw [Real.cos_sub, Real.sin_sub]
  ring

lemma k5c_dot_t_rot (j : Fin 5) (x : Vec 2) : dot2 (t5 j) (rot5 x) = dot2 (t5 (j - 1)) x := by
  rw [dot2, dot2, t5_0 j, t5_1 j, t5_0 (j - 1), t5_1 (j - 1)]
  simp only [rot5]
  simp
  rw [← k5c_cos_shift j, ← k5c_sin_shift j]
  rw [Real.cos_sub, Real.sin_sub]
  ring

lemma k5c_sum_shift (g : Fin 5 → ℝ) : ∑ j : Fin 5, g (j - 1) = ∑ j : Fin 5, g j := by
  have h := Equiv.sum_comp (Equiv.addRight (-1 : Fin 5)) g
  simpa [sub_eq_add_neg] using h

lemma k5c_F_rot (e : ℝ) (x : Vec 2) : F5 e (rot5 x) = F5 e x := by
  unfold F5
  have hterm : ∀ j : Fin 5,
      Real.exp (-(1 / 2 : ℝ) * ((dot2 (n5 j) (rot5 x) - r5) ^ 2 + e * (dot2 (t5 j) (rot5 x) - s5) ^ 2))
      = Real.exp (-(1 / 2 : ℝ) * ((dot2 (n5 (j - 1)) x - r5) ^ 2 + e * (dot2 (t5 (j - 1)) x - s5) ^ 2)) := by
    intro j
    rw [k5c_dot_n_rot, k5c_dot_t_rot]
  refine (Finset.sum_congr rfl (fun j _ => hterm j)).trans ?_
  exact k5c_sum_shift (fun j : Fin 5 =>
    Real.exp (-(1 / 2 : ℝ) * ((dot2 (n5 j) x - r5) ^ 2 + e * (dot2 (t5 j) x - s5) ^ 2)))

noncomputable def rotG (a : ℝ) (x : Vec 2) : Vec 2 :=
  fun i => if i = (0 : Fin 2) then x 0 * Real.cos a - x 1 * Real.sin a
           else x 0 * Real.sin a + x 1 * Real.cos a

lemma k5c_rot5_is_rotG (x : Vec 2) : rot5 x = rotG (ang5 1) x := rfl

lemma k5c_rotG_add (a b : ℝ) (x : Vec 2) : rotG a (rotG b x) = rotG (a + b) x := by
  funext i
  fin_cases i <;> simp [rotG, Real.cos_add, Real.sin_add] <;> ring

lemma k5c_rotG_zero (x : Vec 2) : rotG 0 x = x := by
  funext i
  fin_cases i <;> simp [rotG]

lemma k5c_rotG_two_pi (x : Vec 2) : rotG (2 * Real.pi) x = x := by
  funext i
  fin_cases i <;> simp [rotG, Real.cos_two_pi, Real.sin_two_pi]

lemma k5c_rotG_lin (a b t : ℝ) (x y : Vec 2) :
    rotG a (fun i => b * x i + t * y i) = fun i => b * rotG a x i + t * rotG a y i := by
  funext i
  fin_cases i <;> simp [rotG] <;> ring

noncomputable def rot5k (n : ℕ) (x : Vec 2) : Vec 2 := (rot5^[n]) x

lemma k5c_rot5k_zero (x : Vec 2) : rot5k 0 x = x := rfl

lemma k5c_rot5k_succ (n : ℕ) (x : Vec 2) : rot5k (n+1) x = rot5 (rot5k n x) := by
  simp [rot5k, Function.iterate_succ_apply']

lemma k5c_rot5k_add (a b : ℕ) (x : Vec 2) : rot5k (a + b) x = rot5k a (rot5k b x) := by
  simp [rot5k, Function.iterate_add_apply]

lemma k5c_rot5k_eq_rotG (n : ℕ) (x : Vec 2) : rot5k n x = rotG (n * ang5 1) x := by
  induction n with
  | zero => simp [k5c_rot5k_zero, k5c_rotG_zero]
  | succ n ih =>
    rw [k5c_rot5k_succ, ih]
    rw [show rot5 = rotG (ang5 1) from rfl, k5c_rotG_add]
    congr 1
    push_cast
    ring

lemma k5c_rot5k_5 (x : Vec 2) : rot5k 5 x = x := by
  rw [k5c_rot5k_eq_rotG]
  have h : (5 : ℕ) * ang5 1 = 2 * Real.pi := by simp [ang5]; ring
  rw [h, k5c_rotG_two_pi]

lemma k5c_rot5k_mul5 (m : ℕ) (y : Vec 2) : rot5k (5 * m) y = y := by
  induction m with
  | zero => simpa using k5c_rot5k_zero y
  | succ m ih =>
    rw [show 5 * (m + 1) = 5 * m + 5 by ring, k5c_rot5k_add, k5c_rot5k_5, ih]

lemma k5c_rot5k_mod (n : ℕ) (x : Vec 2) : rot5k n x = rot5k (n % 5) x := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [k5c_rot5k_add, k5c_rot5k_mul5]

lemma k5c_distSq_rot5k (n : ℕ) (x y : Vec 2) : distSq (rot5k n x) (rot5k n y) = distSq x y := by
  induction n with
  | zero => simp [k5c_rot5k_zero]
  | succ n ih =>
    rw [k5c_rot5k_succ, k5c_rot5k_succ, k5c_distSq_rot, ih]

lemma k5c_rot5_rot5k4 (x : Vec 2) : rot5 (rot5k 4 x) = x := by
  have h := k5c_rot5k_succ 4 x
  rw [show (4 + 1 : ℕ) = 5 by norm_num] at h
  rw [← h, k5c_rot5k_5]

lemma k5c_rotG_rot5k4 (x : Vec 2) : rotG (ang5 1) (rot5k 4 x) = x := k5c_rot5_rot5k4 x

lemma k5c_gd_rot (z : Vec 2) : gmmDensity seedK5M (rot5 z) = gmmDensity seedK5M z := by
  rw [seedK5_density, seedK5_density, k5c_F_rot]

noncomputable def k5c_pt (X Y : ℝ) : Vec 2 := fun i => if i = (0 : Fin 2) then X else Y

lemma k5c_pt_0 (X Y : ℝ) : k5c_pt X Y 0 = X := by simp [k5c_pt]
lemma k5c_pt_1 (X Y : ℝ) : k5c_pt X Y 1 = Y := by simp [k5c_pt]

lemma k5c_rotG_pt (a X Y : ℝ) :
    rotG a (k5c_pt X Y) =
      k5c_pt (X * Real.cos a - Y * Real.sin a) (X * Real.sin a + Y * Real.cos a) := by
  funext i
  fin_cases i <;> simp [rotG, k5c_pt]

lemma k5c_rot5k_pt (m : Fin 5) (X Y : ℝ) :
    rot5k (m : ℕ) (k5c_pt X Y) =
      k5c_pt (X * Real.cos (ang5 m) - Y * Real.sin (ang5 m))
        (X * Real.sin (ang5 m) + Y * Real.cos (ang5 m)) := by
  rw [k5c_rot5k_eq_rotG, k5c_rotG_pt]
  have h : ((m : ℕ) : ℝ) * ang5 1 = ang5 m := by simp [ang5]; ring
  rw [h]

lemma k5c_rot5k_pt0 (X Y : ℝ) : rot5k 0 (k5c_pt X Y) = k5c_pt X Y := by
  simp [k5c_rot5k_zero]

lemma k5c_rot5k_pt1 (X Y : ℝ) :
    rot5k 1 (k5c_pt X Y) =
      k5c_pt (X * Real.cos (ang5 1) - Y * Real.sin (ang5 1))
        (X * Real.sin (ang5 1) + Y * Real.cos (ang5 1)) := k5c_rot5k_pt 1 X Y

lemma k5c_rot5k_pt2 (X Y : ℝ) :
    rot5k 2 (k5c_pt X Y) =
      k5c_pt (X * Real.cos (ang5 2) - Y * Real.sin (ang5 2))
        (X * Real.sin (ang5 2) + Y * Real.cos (ang5 2)) := k5c_rot5k_pt 2 X Y

lemma k5c_rot5k_pt3 (X Y : ℝ) :
    rot5k 3 (k5c_pt X Y) =
      k5c_pt (X * Real.cos (ang5 3) - Y * Real.sin (ang5 3))
        (X * Real.sin (ang5 3) + Y * Real.cos (ang5 3)) := k5c_rot5k_pt 3 X Y

lemma k5c_rot5k_pt4 (X Y : ℝ) :
    rot5k 4 (k5c_pt X Y) =
      k5c_pt (X * Real.cos (ang5 4) - Y * Real.sin (ang5 4))
        (X * Real.sin (ang5 4) + Y * Real.cos (ang5 4)) := k5c_rot5k_pt 4 X Y

noncomputable def k5c_anchor (o : Fin 4) : Vec 2 :=
  if o = 0 then k5c_pt (-10193 / 5597) 0
  else if o = 1 then k5c_pt (34031 / 6782) 0
  else if o = 2 then k5c_pt (25893 / 13465) 0
  else k5c_pt (313 / 200) 30

noncomputable def k5c_dev (o : Fin 4) : ℝ :=
  if o = 0 then 1 / 3000 else if o = 1 then 1 / 300 else if o = 2 then 1 / 3000 else 1 / 6

noncomputable def k5c_r (o : Fin 4) : ℝ :=
  if o = 0 then 1 / 2000 else if o = 1 then 1 / 200 else if o = 2 then 1 / 2000 else 1 / 4

noncomputable def k5c_c0 (o : Fin 4) : ℝ :=
  if o = 0 then 1 / 150 else if o = 1 then 1 / 25 else if o = 2 then 1 / 150 else 1 / 1000000000000

noncomputable def k5c_C : ℝ := 1 / (10 * Real.pi * 500000)

lemma k5c_c1v_bounds : (3 / 10 : ℝ) ≤ c1v ∧ c1v ≤ 31 / 100 := by
  constructor <;> simp only [c1v] <;> linarith [sqrt5_bounds.1, sqrt5_bounds.2]

lemma k5c_c2v_bounds : (-8091 / 10000 : ℝ) ≤ c2v ∧ c2v ≤ -4 / 5 := by
  constructor <;> simp only [c2v] <;> linarith [sqrt5_bounds.1, sqrt5_bounds.2]

lemma k5c_sin1_nonneg : 0 ≤ Real.sin (ang5 1) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · simp [ang5]; positivity
  · simp [ang5]; nlinarith [Real.pi_pos]

lemma k5c_sin2_nonneg : 0 ≤ Real.sin (ang5 2) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · simp [ang5]; positivity
  · simp [ang5]; nlinarith [Real.pi_pos]

lemma k5c_sin1_ge : (9 / 10 : ℝ) ≤ Real.sin (ang5 1) := by
  have hsq : (Real.sin (ang5 1)) ^ 2 = 1 - c1v ^ 2 := by rw [sin_ang5_sq, cos_ang5_1]
  have h0 := k5c_c1v_bounds
  have h1 : c1v ^ 2 ≤ (31 / 100 : ℝ) ^ 2 := by nlinarith [h0.1, h0.2]
  have h2 : ((9 / 10 : ℝ)) ^ 2 ≤ (Real.sin (ang5 1)) ^ 2 := by rw [hsq]; linarith
  have h3 := sq_le_sq.mp h2
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)] at h3
  rwa [abs_of_nonneg k5c_sin1_nonneg] at h3

lemma k5c_sin2_ge : (29 / 50 : ℝ) ≤ Real.sin (ang5 2) := by
  have hsq : (Real.sin (ang5 2)) ^ 2 = 1 - c2v ^ 2 := by rw [sin_ang5_sq, cos_ang5_2]
  have h0 := k5c_c2v_bounds
  have h1 : c2v ^ 2 ≤ (8091 / 10000 : ℝ) ^ 2 := by nlinarith [h0.1, h0.2]
  have h2 : ((29 / 50 : ℝ)) ^ 2 ≤ (Real.sin (ang5 2)) ^ 2 := by rw [hsq]; linarith
  have h3 := sq_le_sq.mp h2
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 29 / 50)] at h3
  rwa [abs_of_nonneg k5c_sin2_nonneg] at h3

lemma k5c_sin1_le : Real.sin (ang5 1) ≤ 1 := (abs_le.mp (Real.abs_sin_le_one (ang5 1))).2
lemma k5c_sin2_le : Real.sin (ang5 2) ≤ 1 := (abs_le.mp (Real.abs_sin_le_one (ang5 2))).2

lemma k5c_abs_sin0 : |Real.sin (ang5 0)| = 0 := by rw [sin_ang5_0]; simp
lemma k5c_abs_sin1 : |Real.sin (ang5 1)| = Real.sin (ang5 1) := abs_of_nonneg k5c_sin1_nonneg
lemma k5c_abs_sin2 : |Real.sin (ang5 2)| = Real.sin (ang5 2) := abs_of_nonneg k5c_sin2_nonneg
lemma k5c_abs_sin3 : |Real.sin (ang5 3)| = Real.sin (ang5 2) := by
  rw [sin_ang5_3, abs_of_nonpos (by linarith [k5c_sin2_nonneg])]
  ring
lemma k5c_abs_sin4 : |Real.sin (ang5 4)| = Real.sin (ang5 1) := by
  rw [sin_ang5_4, abs_of_nonpos (by linarith [k5c_sin1_nonneg])]
  ring

lemma k5c_sq_coord_le (u a : Vec 2) (i : Fin 2) : (u i - a i) ^ 2 ≤ distSq u a := by
  fin_cases i
  · unfold distSq
    rw [Fin.sum_univ_two]
    simp
    nlinarith [sq_nonneg (u 1 - a 1)]
  · unfold distSq
    rw [Fin.sum_univ_two]
    simp
    nlinarith [sq_nonneg (u 0 - a 0)]

lemma k5c_coord_dev (u a : Vec 2) (i : Fin 2) (d : ℝ) (hd : 0 ≤ d) (h : distSq u a < d ^ 2) :
    |u i - a i| ≤ d := by
  have h1 : (u i - a i) ^ 2 ≤ distSq u a := k5c_sq_coord_le u a i
  have h2 : (u i - a i) ^ 2 < d ^ 2 := lt_of_le_of_lt h1 h
  have h3 := sq_lt_sq.mp h2
  rw [abs_of_nonneg hd] at h3
  exact le_of_lt h3

lemma k5c_coord_lb (u v a b : Vec 2) (i : Fin 2) {du dv t : ℝ}
    (hu : |u i - a i| ≤ du) (hv : |v i - b i| ≤ dv)
    (hgap : t ≤ |a i - b i| - du - dv) (ht : 0 < t) :
    t ^ 2 ≤ distSq u v := by
  have hcoord : (u i - v i) ^ 2 ≤ distSq u v := k5c_sq_coord_le u v i
  have htri : |a i - b i| ≤ |u i - v i| + (du + dv) := by
    have heq : a i - b i = (u i - v i) - ((u i - a i) - (v i - b i)) := by ring
    rw [heq]
    have h1 : |(u i - v i) - ((u i - a i) - (v i - b i))|
        ≤ |u i - v i| + |(u i - a i) - (v i - b i)| := abs_sub _ _
    have h2 : |(u i - a i) - (v i - b i)| ≤ |u i - a i| + |v i - b i| := by
      have h := abs_add_le (u i - a i) (-(v i - b i))
      rw [abs_neg] at h
      have heq2 : (u i - a i) + -(v i - b i) = (u i - a i) - (v i - b i) := by ring
      rw [heq2] at h
      exact h
    linarith
  have h1 : t ≤ |u i - v i| := by linarith
  have h2 : t ^ 2 ≤ |u i - v i| ^ 2 := by nlinarith [ht, h1, abs_nonneg (u i - v i)]
  rw [sq_abs] at h2
  linarith

lemma k5c_dev_nonneg (o : Fin 4) : 0 ≤ k5c_dev o := by
  fin_cases o <;> simp [k5c_dev]

macro "k5c_num" h:ident : tactic =>
  `(tactic| first
    | (exfalso; exact $h ⟨rfl, rfl⟩)
    | (left
       simp [k5c_anchor, k5c_dev, k5c_pt_0, k5c_pt_1, k5c_rot5k_pt0, k5c_rot5k_pt1,
         k5c_rot5k_pt2, k5c_rot5k_pt3, k5c_rot5k_pt4, cos_ang5_1, cos_ang5_2, cos_ang5_3,
         cos_ang5_4, c1v, c2v, k5c_abs_sin0, k5c_abs_sin1, k5c_abs_sin2, k5c_abs_sin3,
         k5c_abs_sin4, sin_ang5_3, sin_ang5_4]
       first
       | (rw [abs_of_nonneg (by linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge,
             k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])];
           linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])
       | (rw [abs_of_nonpos (by linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge,
             k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])];
           linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])
       | linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])
    | (right
       simp [k5c_anchor, k5c_dev, k5c_pt_0, k5c_pt_1, k5c_rot5k_pt0, k5c_rot5k_pt1,
         k5c_rot5k_pt2, k5c_rot5k_pt3, k5c_rot5k_pt4, cos_ang5_1, cos_ang5_2, cos_ang5_3,
         cos_ang5_4, c1v, c2v, k5c_abs_sin0, k5c_abs_sin1, k5c_abs_sin2, k5c_abs_sin3,
         k5c_abs_sin4, sin_ang5_3, sin_ang5_4]
       first
       | (rw [abs_of_nonneg (by linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge,
             k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])];
           linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])
       | (rw [abs_of_nonpos (by linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge,
             k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])];
           linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le])
       | linarith [sqrt5_bounds.1, sqrt5_bounds.2, k5c_sin1_ge, k5c_sin1_le, k5c_sin2_ge, k5c_sin2_le]))

lemma k5c_sep_num_0 (o' : Fin 4) (m : Fin 5) (hne : ¬((0 : Fin 4) = o' ∧ m = 0)) :
    (1 : ℝ) ≤ |k5c_anchor 0 0 - rot5k (m : ℕ) (k5c_anchor o') 0| - k5c_dev 0 - k5c_dev o'
    ∨ (1 : ℝ) ≤ |k5c_anchor 0 1 - rot5k (m : ℕ) (k5c_anchor o') 1| - k5c_dev 0 - k5c_dev o' := by
  fin_cases o' <;> fin_cases m <;> k5c_num hne

lemma k5c_sep_num_1 (o' : Fin 4) (m : Fin 5) (hne : ¬((1 : Fin 4) = o' ∧ m = 0)) :
    (1 : ℝ) ≤ |k5c_anchor 1 0 - rot5k (m : ℕ) (k5c_anchor o') 0| - k5c_dev 1 - k5c_dev o'
    ∨ (1 : ℝ) ≤ |k5c_anchor 1 1 - rot5k (m : ℕ) (k5c_anchor o') 1| - k5c_dev 1 - k5c_dev o' := by
  fin_cases o' <;> fin_cases m <;> k5c_num hne

lemma k5c_sep_num_2 (o' : Fin 4) (m : Fin 5) (hne : ¬((2 : Fin 4) = o' ∧ m = 0)) :
    (1 : ℝ) ≤ |k5c_anchor 2 0 - rot5k (m : ℕ) (k5c_anchor o') 0| - k5c_dev 2 - k5c_dev o'
    ∨ (1 : ℝ) ≤ |k5c_anchor 2 1 - rot5k (m : ℕ) (k5c_anchor o') 1| - k5c_dev 2 - k5c_dev o' := by
  fin_cases o' <;> fin_cases m <;> k5c_num hne

lemma k5c_sep_num_3 (o' : Fin 4) (m : Fin 5) (hne : ¬((3 : Fin 4) = o' ∧ m = 0)) :
    (1 : ℝ) ≤ |k5c_anchor 3 0 - rot5k (m : ℕ) (k5c_anchor o') 0| - k5c_dev 3 - k5c_dev o'
    ∨ (1 : ℝ) ≤ |k5c_anchor 3 1 - rot5k (m : ℕ) (k5c_anchor o') 1| - k5c_dev 3 - k5c_dev o' := by
  fin_cases o' <;> fin_cases m <;> k5c_num hne

lemma k5c_sep_numeric (o o' : Fin 4) (m : Fin 5) (hne : ¬(o = o' ∧ m = 0)) :
    (1 : ℝ) ≤ |k5c_anchor o 0 - rot5k (m : ℕ) (k5c_anchor o') 0| - k5c_dev o - k5c_dev o'
    ∨ (1 : ℝ) ≤ |k5c_anchor o 1 - rot5k (m : ℕ) (k5c_anchor o') 1| - k5c_dev o - k5c_dev o' := by
  revert hne
  fin_cases o
  · intro hne; exact k5c_sep_num_0 o' m hne
  · intro hne; exact k5c_sep_num_1 o' m hne
  · intro hne; exact k5c_sep_num_2 o' m hne
  · intro hne; exact k5c_sep_num_3 o' m hne

lemma k5c_sep (pb : Fin 4 → Vec 2) (hdev : ∀ o, distSq (pb o) (k5c_anchor o) < (k5c_dev o) ^ 2)
    (o o' : Fin 4) (m : Fin 5) (hne : ¬(o = o' ∧ m = 0)) :
    (1 : ℝ) ≤ distSq (pb o) (rot5k (m : ℕ) (pb o')) := by
  have hnum := k5c_sep_numeric o o' m hne
  have hdu : ∀ i : Fin 2, |pb o i - k5c_anchor o i| ≤ k5c_dev o :=
    fun i => k5c_coord_dev (pb o) (k5c_anchor o) i (k5c_dev o) (k5c_dev_nonneg o) (hdev o)
  have hdv : ∀ i : Fin 2,
      |rot5k (m : ℕ) (pb o') i - rot5k (m : ℕ) (k5c_anchor o') i| ≤ k5c_dev o' := by
    intro i
    apply k5c_coord_dev _ _ i (k5c_dev o') (k5c_dev_nonneg o')
    rw [k5c_distSq_rot5k (m : ℕ) (pb o') (k5c_anchor o')]
    exact hdev o'
  rcases hnum with h | h
  · have hh := k5c_coord_lb (pb o) (rot5k (m : ℕ) (pb o')) (k5c_anchor o)
      (rot5k (m : ℕ) (k5c_anchor o')) 0 (hdu 0) (hdv 0) h (by norm_num)
    simpa using hh
  · have hh := k5c_coord_lb (pb o) (rot5k (m : ℕ) (pb o')) (k5c_anchor o)
      (rot5k (m : ℕ) (k5c_anchor o')) 1 (hdu 1) (hdv 1) h (by norm_num)
    simpa using hh

lemma k5c_sc_transport (f : Vec 2 → ℝ) (hf : ∀ x, f (rot5 x) = f x) (p : Vec 2) (r c : ℝ)
    (h : IsStronglyConcaveOnBall f p r c) : IsStronglyConcaveOnBall f (rot5 p) r c := by
  unfold IsStronglyConcaveOnBall at h ⊢
  obtain ⟨hc, hh⟩ := h
  refine ⟨hc, ?_⟩
  intro x y hx hy t ht0 ht1
  have hfx : f (rot5k 4 x) = f x := by
    have hf' := hf (rot5k 4 x)
    rw [k5c_rot5_rot5k4 x] at hf'
    exact hf'.symm
  have hfy : f (rot5k 4 y) = f y := by
    have hf' := hf (rot5k 4 y)
    rw [k5c_rot5_rot5k4 y] at hf'
    exact hf'.symm
  have hx' : distSq (rot5k 4 x) p ≤ r ^ 2 := by
    have hd := k5c_distSq_rot (rot5k 4 x) p
    rw [k5c_rot5_rot5k4 x] at hd
    rw [← hd]; exact hx
  have hy' : distSq (rot5k 4 y) p ≤ r ^ 2 := by
    have hd := k5c_distSq_rot (rot5k 4 y) p
    rw [k5c_rot5_rot5k4 y] at hd
    rw [← hd]; exact hy
  have hdist : distSq (rot5k 4 x) (rot5k 4 y) = distSq x y := by
    have hd := k5c_distSq_rot (rot5k 4 x) (rot5k 4 y)
    rw [k5c_rot5_rot5k4 x, k5c_rot5_rot5k4 y] at hd
    exact hd.symm
  have hseg : (fun i => (1 - t) * x i + t * y i)
      = rot5 (fun i => (1 - t) * rot5k 4 x i + t * rot5k 4 y i) := by
    rw [show rot5 = rotG (ang5 1) from rfl, k5c_rotG_lin]
    funext i
    rw [k5c_rotG_rot5k4 x, k5c_rotG_rot5k4 y]
  have h3 : f (fun i => (1 - t) * rot5k 4 x i + t * rot5k 4 y i)
      = f (fun i => (1 - t) * x i + t * y i) := by
    rw [hseg]; exact (hf _).symm
  have h := hh (rot5k 4 x) (rot5k 4 y) hx' hy' t ht0 ht1
  rw [h3, hdist] at h
  rw [hfx, hfy] at h
  exact h

lemma k5c_sc_rot5k (f : Vec 2 → ℝ) (hf : ∀ x, f (rot5 x) = f x) (q : Vec 2) (r c : ℝ)
    (h : IsStronglyConcaveOnBall f q r c) (n : ℕ) :
    IsStronglyConcaveOnBall f (rot5k n q) r c := by
  induction n with
  | zero => simpa [k5c_rot5k_zero] using h
  | succ n ih =>
    rw [k5c_rot5k_succ]
    exact k5c_sc_transport f hf _ r c ih

lemma k5c_max_transport (f : Vec 2 → ℝ) (hf : ∀ x, f (rot5 x) = f x) (p : Vec 2) (s : ℝ)
    (h : ∀ y, y ≠ p → distSq y p ≤ s ^ 2 → f y < f p) :
    ∀ y, y ≠ rot5 p → distSq y (rot5 p) ≤ s ^ 2 → f y < f (rot5 p) := by
  intro y hy hd
  have hy' : rot5k 4 y ≠ p := by
    intro hEq
    apply hy
    rw [← k5c_rot5_rot5k4 y, hEq]
  have hd' : distSq (rot5k 4 y) p ≤ s ^ 2 := by
    have hdist := k5c_distSq_rot (rot5k 4 y) p
    rw [k5c_rot5_rot5k4 y] at hdist
    rw [← hdist]; exact hd
  have hlt := h (rot5k 4 y) hy' hd'
  have h1 : f y = f (rot5k 4 y) := by
    have hf' := hf (rot5k 4 y)
    rw [k5c_rot5_rot5k4 y] at hf'
    exact hf'
  have h2 : f p = f (rot5 p) := (hf p).symm
  linarith

lemma k5c_max_rot5k (f : Vec 2 → ℝ) (hf : ∀ x, f (rot5 x) = f x) (q : Vec 2) (s : ℝ)
    (h : ∀ y, y ≠ q → distSq y q ≤ s ^ 2 → f y < f q) (n : ℕ) :
    ∀ y, y ≠ rot5k n q → distSq y (rot5k n q) ≤ s ^ 2 → f y < f (rot5k n q) := by
  induction n with
  | zero => simpa [k5c_rot5k_zero] using h
  | succ n ih =>
    rw [k5c_rot5k_succ]
    exact k5c_max_transport f hf _ s ih

lemma k5c_sc_scale (C : ℝ) (hC : 0 < C) (g : Vec 2 → ℝ) (p : Vec 2) (r c : ℝ)
    (h : IsStronglyConcaveOnBall g p r c) :
    IsStronglyConcaveOnBall (fun z => C * g z) p r (C * c) := by
  unfold IsStronglyConcaveOnBall at h ⊢
  obtain ⟨hc, hh⟩ := h
  refine ⟨mul_pos hC hc, ?_⟩
  intro x y hx hy t ht0 ht1
  have hh' := hh x y hx hy t ht0 ht1
  have heq : (1 - t) * (C * g x) + t * (C * g y) + (C * c / 2) * t * (1 - t) * distSq x y
      = C * ((1 - t) * g x + t * g y + (c / 2) * t * (1 - t) * distSq x y) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hh' hC.le

lemma k5c_max_scale (C : ℝ) (hC : 0 < C) (g : Vec 2 → ℝ) (p : Vec 2) (s : ℝ)
    (h : ∀ y, y ≠ p → distSq y p ≤ s ^ 2 → g y < g p) :
    ∀ y, y ≠ p → distSq y p ≤ s ^ 2 → C * g y < C * g p :=
  fun y hy hd => mul_lt_mul_of_pos_left (h y hy hd) hC

lemma k5c_r_pos (o : Fin 4) : 0 < k5c_r o := by
  fin_cases o <;> simp [k5c_r]

lemma k5c_r_le (o : Fin 4) : k5c_r o ≤ 1 / 4 := by
  fin_cases o <;> simp [k5c_r] <;> norm_num

noncomputable def k5c_o (j : Fin 20) : Fin 4 := ⟨j.val / 5, by have := j.isLt; omega⟩
noncomputable def k5c_k (j : Fin 20) : Fin 5 := ⟨j.val % 5, by have := j.isLt; omega⟩

lemma k5c_o_val (j : Fin 20) : (k5c_o j).val = j.val / 5 := rfl
lemma k5c_k_val (j : Fin 20) : (k5c_k j).val = j.val % 5 := rfl

lemma k5c_index_eq (j1 j2 : Fin 20) (ho : k5c_o j1 = k5c_o j2) (hk : k5c_k j1 = k5c_k j2) :
    j1 = j2 := by
  have h1 : j1.val / 5 = j2.val / 5 := by rw [← k5c_o_val, ← k5c_o_val, ho]
  have h2 : j1.val % 5 = j2.val % 5 := by rw [← k5c_k_val, ← k5c_k_val, hk]
  apply Fin.ext
  have e1 := Nat.div_add_mod j1.val 5
  have e2 := Nat.div_add_mod j2.val 5
  omega

lemma k5c_mod_arith (k1 k2 : ℕ) (h1 : k1 < 5) (h2 : k2 < 5) :
    (k1 + (k2 + 5 - k1) % 5) % 5 = k2 := by
  interval_cases k1 <;> interval_cases k2 <;> decide

lemma k5c_mod_arith_zero (k1 k2 : ℕ) (h1 : k1 < 5) (h2 : k2 < 5)
    (h : (k2 + 5 - k1) % 5 = 0) : k1 = k2 := by
  interval_cases k1 <;> interval_cases k2 <;> simp_all

noncomputable def k5c_orb (base : Fin 4 → Vec 2) (j : Fin 20) : Vec 2 :=
  rot5k ((k5c_k j : ℕ)) (base (k5c_o j))

lemma k5c_distSq_orb (base : Fin 4 → Vec 2) (j1 j2 : Fin 20) :
    distSq (k5c_orb base j1) (k5c_orb base j2)
      = distSq (base (k5c_o j1))
          (rot5k (((k5c_k j2).val + 5 - (k5c_k j1).val) % 5) (base (k5c_o j2))) := by
  unfold k5c_orb
  have hrot : rot5k ((k5c_k j2 : ℕ)) (base (k5c_o j2))
      = rot5k ((k5c_k j1 : ℕ))
          (rot5k (((k5c_k j2).val + 5 - (k5c_k j1).val) % 5) (base (k5c_o j2))) := by
    have h := k5c_mod_arith (k5c_k j1).val (k5c_k j2).val (k5c_k j1).isLt (k5c_k j2).isLt
    calc rot5k ((k5c_k j2 : ℕ)) (base (k5c_o j2))
        = rot5k (((k5c_k j1 : ℕ) + ((k5c_k j2).val + 5 - (k5c_k j1).val) % 5) % 5)
            (base (k5c_o j2)) := by
          congr 1
          exact h.symm
      _ = rot5k ((k5c_k j1 : ℕ) + ((k5c_k j2).val + 5 - (k5c_k j1).val) % 5)
            (base (k5c_o j2)) := by
          exact (k5c_rot5k_mod ((k5c_k j1 : ℕ) + ((k5c_k j2).val + 5 - (k5c_k j1).val) % 5)
            (base (k5c_o j2))).symm
      _ = rot5k ((k5c_k j1 : ℕ))
            (rot5k (((k5c_k j2).val + 5 - (k5c_k j1).val) % 5) (base (k5c_o j2))) := by
          rw [k5c_rot5k_add]
  rw [hrot, k5c_distSq_rot5k]

lemma k5c_assembly (base : Fin 4 → Vec 2)
    (hdev : ∀ o : Fin 4, distSq (base o) (k5c_anchor o) < (k5c_dev o) ^ 2)
    (hsc : ∀ o : Fin 4, IsStronglyConcaveOnBall (F5 eps5) (base o) (k5c_r o) (k5c_c0 o))
    (hmax : ∀ o : Fin 4, ∀ y : Vec 2, y ≠ base o → distSq y (base o) ≤ (k5c_r o) ^ 2 →
      F5 eps5 y < F5 eps5 (base o)) :
    HasCertifiedModes 2 5 20 := by
  classical
  have hCpos : 0 < k5c_C := by unfold k5c_C; positivity
  have hgd : gmmDensity seedK5M = fun z : Vec 2 => k5c_C * F5 eps5 z := by
    funext z
    rw [seedK5_density z]
    rfl
  refine ⟨seedK5M, k5c_orb base, fun j => k5c_r (k5c_o j),
    fun j => k5c_C * k5c_c0 (k5c_o j), ?_, ?_, ?_, ?_⟩
  · intro j
    exact k5c_r_pos (k5c_o j)
  · intro j1 j2 hne
    rw [k5c_distSq_orb base j1 j2]
    have hm : ((k5c_k j2).val + 5 - (k5c_k j1).val) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hidx : ¬(k5c_o j1 = k5c_o j2 ∧
        (⟨((k5c_k j2).val + 5 - (k5c_k j1).val) % 5, hm⟩ : Fin 5) = 0) := by
      rintro ⟨ho, hm0⟩
      have hmv : ((k5c_k j2).val + 5 - (k5c_k j1).val) % 5 = 0 := by
        have := congrArg Fin.val hm0
        simpa using this
      exact hne (k5c_index_eq j1 j2 ho
        (Fin.ext (k5c_mod_arith_zero _ _ (k5c_k j1).isLt (k5c_k j2).isLt hmv)))
    have hsep := k5c_sep base hdev (k5c_o j1) (k5c_o j2)
      ⟨((k5c_k j2).val + 5 - (k5c_k j1).val) % 5, hm⟩ hidx
    have hb1 := k5c_r_le (k5c_o j1)
    have hb2 := k5c_r_le (k5c_o j2)
    have hp1 := k5c_r_pos (k5c_o j1)
    have hp2 := k5c_r_pos (k5c_o j2)
    have hsq : (k5c_r (k5c_o j1) + k5c_r (k5c_o j2)) ^ 2 < 1 := by nlinarith
    linarith
  · intro j
    rw [hgd]
    exact k5c_sc_rot5k (fun z => k5c_C * F5 eps5 z)
      (fun z => by simp [k5c_F_rot eps5 z]) (base (k5c_o j)) (k5c_r (k5c_o j))
      (k5c_C * k5c_c0 (k5c_o j))
      (k5c_sc_scale k5c_C hCpos (F5 eps5) (base (k5c_o j)) (k5c_r (k5c_o j))
        (k5c_c0 (k5c_o j)) (hsc (k5c_o j))) ((k5c_k j : ℕ))
  · intro j y hy hd
    rw [hgd]
    exact k5c_max_rot5k (fun z => k5c_C * F5 eps5 z)
      (fun z => by simp [k5c_F_rot eps5 z]) (base (k5c_o j)) (k5c_r (k5c_o j))
      (k5c_max_scale k5c_C hCpos (F5 eps5) (base (k5c_o j)) (k5c_r (k5c_o j))
        (hmax (k5c_o j))) ((k5c_k j : ℕ)) y hy hd

lemma k5c_mean5_zero : mean5 (0 : Fin 5) = k5c_pt (313 / 200) 30 := by
  funext i
  fin_cases i
  · simp [mean5, k5c_pt, n5, t5, ang5, r5, s5]
  · simp [mean5, k5c_pt, n5, t5, ang5, r5, s5]

lemma k5c_main3
    (h1c : ∀ x w : Vec 2, distSq x a1v ≤ (1 / 1000 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0
        ≤ -(1 / 150 : ℝ) * distSq w (0 : Vec 2))
    (h1g : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a1v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2)
        < (1 / 150 : ℝ) * (1 / 1000) / 6)
    (h2c : ∀ x w : Vec 2, distSq x a2v ≤ (1 / 100 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0
        ≤ -(1 / 25 : ℝ) * distSq w (0 : Vec 2))
    (h2g : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a2v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2)
        < (1 / 25 : ℝ) * (1 / 100) / 6)
    (h3c : ∀ x w : Vec 2, distSq x a3v ≤ (1 / 1000 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0
        ≤ -(1 / 150 : ℝ) * distSq w (0 : Vec 2))
    (h3g : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a3v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2)
        < (1 / 150 : ℝ) * (1 / 1000) / 6) :
    HasCertifiedModes 2 5 20 := by
  classical
  obtain ⟨p1, hp1_dist, hp1_sc, hp1_max⟩ :=
    certify_mode_ball_2d_closed (F5 eps5) (F5_contDiff eps5) a1v (1 / 1000) (1 / 150)
      (by norm_num) (by norm_num) h1c h1g
  obtain ⟨p2, hp2_dist, hp2_sc, hp2_max⟩ :=
    certify_mode_ball_2d_closed (F5 eps5) (F5_contDiff eps5) a2v (1 / 100) (1 / 25)
      (by norm_num) (by norm_num) h2c h2g
  obtain ⟨p3, hp3_dist, hp3_sc, hp3_max⟩ :=
    certify_mode_ball_2d_closed (F5 eps5) (F5_contDiff eps5) a3v (1 / 1000) (1 / 150)
      (by norm_num) (by norm_num) h3c h3g
  obtain ⟨p4, hp4_dist, hp4_sc, hp4_max⟩ :=
    certify_mode_ball_2d_closed (F5 eps5) (F5_contDiff eps5) (mean5 (0 : Fin 5)) (1 / 2)
      (1 / 1000000000000) (by norm_num) (by norm_num) k5_conc4 k5_grad4
  let base : Fin 4 → Vec 2 :=
    fun o => if o = 0 then p1 else if o = 1 then p2 else if o = 2 then p3 else p4
  have hbase0 : base 0 = p1 := by simp [base]
  have hbase1 : base 1 = p2 := by simp [base]
  have hbase2 : base 2 = p3 := by simp [base]
  have hbase3 : base 3 = p4 := by simp [base]
  have ha0 : k5c_anchor 0 = a1v := by
    funext i; fin_cases i <;> simp [k5c_anchor, k5c_pt, a1v, a1x]
  have ha1 : k5c_anchor 1 = a2v := by
    funext i; fin_cases i <;> simp [k5c_anchor, k5c_pt, a2v, a2x]
  have ha2 : k5c_anchor 2 = a3v := by
    funext i; fin_cases i <;> simp [k5c_anchor, k5c_pt, a3v, a3x]
  have ha3 : k5c_anchor 3 = k5c_pt (313 / 200) 30 := by simp [k5c_anchor]
  have hdev : ∀ o : Fin 4, distSq (base o) (k5c_anchor o) < (k5c_dev o) ^ 2 := by
    intro o
    fin_cases o
    · change distSq (base 0) (k5c_anchor 0) < (k5c_dev 0) ^ 2
      have h := hp1_dist
      have hd0 : k5c_dev 0 = 1 / 1000 / 3 := by simp [k5c_dev]; norm_num
      rw [hbase0, ha0, hd0]
      exact h
    · change distSq (base 1) (k5c_anchor 1) < (k5c_dev 1) ^ 2
      have h := hp2_dist
      have hd1 : k5c_dev 1 = 1 / 100 / 3 := by simp [k5c_dev]; norm_num
      rw [hbase1, ha1, hd1]
      exact h
    · change distSq (base 2) (k5c_anchor 2) < (k5c_dev 2) ^ 2
      have h := hp3_dist
      have hd2 : k5c_dev 2 = 1 / 1000 / 3 := by simp [k5c_dev]; norm_num
      rw [hbase2, ha2, hd2]
      exact h
    · change distSq (base 3) (k5c_anchor 3) < (k5c_dev 3) ^ 2
      have h := hp4_dist
      have hd3 : k5c_dev 3 = 1 / 2 / 3 := by simp [k5c_dev]; norm_num
      rw [hbase3, ha3, hd3, ← k5c_mean5_zero]
      exact h
  have hsc : ∀ o : Fin 4, IsStronglyConcaveOnBall (F5 eps5) (base o) (k5c_r o) (k5c_c0 o) := by
    intro o
    fin_cases o
    · change IsStronglyConcaveOnBall (F5 eps5) (base 0) (k5c_r 0) (k5c_c0 0)
      have h := hp1_sc
      have hr0 : k5c_r 0 = 1 / 1000 / 2 := by simp [k5c_r]; norm_num
      have hc0 : k5c_c0 0 = 1 / 150 := by simp [k5c_c0]
      rw [hbase0, hr0, hc0]
      exact h
    · change IsStronglyConcaveOnBall (F5 eps5) (base 1) (k5c_r 1) (k5c_c0 1)
      have h := hp2_sc
      have hr1 : k5c_r 1 = 1 / 100 / 2 := by simp [k5c_r]; norm_num
      have hc1 : k5c_c0 1 = 1 / 25 := by simp [k5c_c0]
      rw [hbase1, hr1, hc1]
      exact h
    · change IsStronglyConcaveOnBall (F5 eps5) (base 2) (k5c_r 2) (k5c_c0 2)
      have h := hp3_sc
      have hr2 : k5c_r 2 = 1 / 1000 / 2 := by simp [k5c_r]; norm_num
      have hc2 : k5c_c0 2 = 1 / 150 := by simp [k5c_c0]
      rw [hbase2, hr2, hc2]
      exact h
    · change IsStronglyConcaveOnBall (F5 eps5) (base 3) (k5c_r 3) (k5c_c0 3)
      have h := hp4_sc
      have hr3 : k5c_r 3 = 1 / 2 / 2 := by simp [k5c_r]; norm_num
      have hc3 : k5c_c0 3 = 1 / 1000000000000 := by simp [k5c_c0]
      rw [hbase3, hr3, hc3]
      exact h
  have hmax : ∀ o : Fin 4, ∀ y : Vec 2, y ≠ base o → distSq y (base o) ≤ (k5c_r o) ^ 2 →
      F5 eps5 y < F5 eps5 (base o) := by
    intro o
    fin_cases o
    · change ∀ y : Vec 2, y ≠ base 0 → distSq y (base 0) ≤ (k5c_r 0) ^ 2 →
        F5 eps5 y < F5 eps5 (base 0)
      intro y hy hd
      have hr0 : k5c_r 0 = 1 / 1000 / 2 := by simp [k5c_r]; norm_num
      rw [hbase0] at hy ⊢
      rw [hr0] at hd
      exact hp1_max y hy hd
    · change ∀ y : Vec 2, y ≠ base 1 → distSq y (base 1) ≤ (k5c_r 1) ^ 2 →
        F5 eps5 y < F5 eps5 (base 1)
      intro y hy hd
      have hr1 : k5c_r 1 = 1 / 100 / 2 := by simp [k5c_r]; norm_num
      rw [hbase1] at hy ⊢
      rw [hr1] at hd
      exact hp2_max y hy hd
    · change ∀ y : Vec 2, y ≠ base 2 → distSq y (base 2) ≤ (k5c_r 2) ^ 2 →
        F5 eps5 y < F5 eps5 (base 2)
      intro y hy hd
      have hr2 : k5c_r 2 = 1 / 1000 / 2 := by simp [k5c_r]; norm_num
      rw [hbase2] at hy ⊢
      rw [hr2] at hd
      exact hp3_max y hy hd
    · change ∀ y : Vec 2, y ≠ base 3 → distSq y (base 3) ≤ (k5c_r 3) ^ 2 →
        F5 eps5 y < F5 eps5 (base 3)
      intro y hy hd
      have hr3 : k5c_r 3 = 1 / 2 / 2 := by simp [k5c_r]; norm_num
      rw [hbase3] at hy ⊢
      rw [hr3] at hd
      exact hp4_max y hy hd
  exact k5c_assembly base hdev hsc hmax

theorem k5c_core_of
    (hconc1 : ∀ x w : Vec 2, distSq x a1v ≤ (1 / 1000 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
        -(1 / 150 : ℝ) * distSq w (0 : Vec 2))
    (hgrad1 : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a1v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (1 / 150 : ℝ) * (1 / 1000) / 6)
    (hconc2 : ∀ x w : Vec 2, distSq x a2v ≤ (1 / 100 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
        -(1 / 25 : ℝ) * distSq w (0 : Vec 2))
    (hgrad2 : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a2v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (1 / 25 : ℝ) * (1 / 100) / 6)
    (hconc3 : ∀ x w : Vec 2, distSq x a3v ≤ (1 / 1000 : ℝ) ^ 2 →
      deriv (deriv (fun s : ℝ => F5 eps5 (fun i => x i + s * w i))) 0 ≤
        -(1 / 150 : ℝ) * distSq w (0 : Vec 2))
    (hgrad3 : Real.sqrt (∑ i : Fin 2, (deriv (fun t : ℝ => F5 eps5 (fun j : Fin 2 =>
        a3v j + t * ((Pi.single i (1 : ℝ) : Vec 2) j))) 0) ^ 2) <
        (1 / 150 : ℝ) * (1 / 1000) / 6) :
    HasCertifiedModes 2 5 20 :=
  k5c_main3 hconc1 hgrad1 hconc2 hgrad2 hconc3 hgrad3

end GmmDirectSum
