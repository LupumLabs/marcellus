import Navier.CyclicTail.Basic
import Navier.CyclicTail.TwoPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Directed and symmetrized strong stencils on the two transverse Fourier planes. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

def transverse (k : Wave) (u : Vec) : Prop := ∑ i, (k i : ℝ) * u i = 0

/-- The strong stencil paired with a transverse test vector at the output mode. -/
noncomputable def edge (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec) : ℝ :=
  let l := neighbor k j s
  if tail k ∧ tail l then
    3 * ((sign s : ℝ) * (k (j + 1) : ℝ) * ⟪u, v⟫_ℝ + u (j + 1) * v j) / (weight l : ℝ)
  else 0

theorem component_le_weight (k : Wave) (j : Fin 3) : k j ^ 2 ≤ weight k :=
  Finset.single_le_sum (f := fun i => k i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem tail_weight {k : Wave} (hk : tail k) : 9 ≤ weight k := by
  obtain ⟨j, hj⟩ := hk
  refine le_trans ?_ (component_le_weight k j)
  rw [← Int.natAbs_sq]
  have h : (3 : ℤ) ≤ (k j).natAbs := by omega
  exact pow_le_pow_left₀ (by norm_num) h 2

private theorem next_coord (k : Wave) (j : Fin 3) (s : Bool) :
    neighbor k j s (j + 1) = k (j + 1) :=
  if_neg (show j + 1 ≠ j from (by decide : ∀ i : Fin 3, i + 1 ≠ i) j)

private theorem coord_bound (u : Vec) (j : Fin 3) : |u j| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le u j

/-- A uniform one-way bound for absolute convergence before symmetrization. -/
theorem directed (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec)
    (_hu : transverse k u) (_hv : transverse (neighbor k j s) v) :
    |edge k j s u v| ≤ 9 * ‖u‖ * ‖v‖ := by
  let l := neighbor k j s
  by_cases h : tail k ∧ tail l
  · have h₉ : (9 : ℝ) ≤ weight l := by exact_mod_cast tail_weight h.2
    have hb : 0 < (weight l : ℝ) := by linarith
    have hy : |(k (j + 1) : ℝ)| ≤ (weight l : ℝ) := by
      rw [← next_coord k j s]
      have hle := Int.le_self_sq |l (j + 1)|
      rw [sq_abs] at hle
      exact_mod_cast hle.trans (component_le_weight l (j + 1))
    have hs : |(sign s : ℝ)| = 1 := by cases s <;> simp [sign]
    unfold edge
    dsimp only
    rw [if_pos h, abs_div, abs_mul, abs_of_pos hb, div_le_iff₀ hb,
      abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    calc
      _ ≤ 3 * ((|(k (j + 1) : ℝ)| + 1) * (‖u‖ * ‖v‖)) := by
        rw [add_mul, one_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
        rw [abs_mul, abs_mul, abs_mul, hs, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg _))
          (mul_le_mul (coord_bound u _) (coord_bound v _) (abs_nonneg _) (norm_nonneg _))
      _ ≤ 3 * ((3 * (weight l : ℝ)) * (‖u‖ * ‖v‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by unfold l; ring
  · unfold edge
    dsimp only
    rw [if_neg h, abs_zero]
    positivity

private theorem cyclic_sum (j : Fin 3) (f : Fin 3 → ℝ) :
    ∑ i, f i = f j + f (j + 1) + f (j + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j) f, Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft, add_zero]

private theorem transverse_norm (x y z f p q : ℝ) (hu : x * f + y * p + z * q = 0) :
    (y ^ 2 + z ^ 2) * (f ^ 2 + p ^ 2 + q ^ 2) =
      (y * q - z * p) ^ 2 + (x ^ 2 + (y ^ 2 + z ^ 2)) * f ^ 2 := by
  linear_combination (y * p + z * q - x * f) * hu

private theorem transverse_dot (x X y z f p q t P Q : ℝ)
    (hu : x * f + y * p + z * q = 0) (hv : X * t + y * P + z * Q = 0) :
    (y ^ 2 + z ^ 2) * (f * t + p * P + q * Q) =
      (y * q - z * p) * (y * Q - z * P) + (x * X + (y ^ 2 + z ^ 2)) * f * t := by
  linear_combination (y * P + z * Q) * hu - x * f * hv

private theorem transverse_coord (x y z f p q : ℝ) (hu : x * f + y * p + z * q = 0) :
    (y ^ 2 + z ^ 2) * p = -x * y * f - z * (y * q - z * p) := by
  linear_combination y * hu

/-- The common transverse radius cancels after changing coordinates on each plane. -/
private theorem plane_bound {a b x X y z r c f p q t P Q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ha' : a = x ^ 2 + (y ^ 2 + z ^ 2)) (hb' : b = X ^ 2 + (y ^ 2 + z ^ 2))
    (hr : r = (x + X) * y) (hs : (x - X) ^ 2 = 1)
    (hu : x * f + y * p + z * q = 0) (hv : X * t + y * P + z * Q = 0)
    (ht : (a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2 ≤ 2 * a * b * c ^ 2)
    (hd : ((a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2) * c ^ 2 ≤
      a * b * c ^ 4 + (r ^ 2 + a * b * z ^ 2) ^ 2) :
    (r * (f * t + p * P + q * Q) + a * p * t + b * f * P) ^ 2 ≤
      c ^ 2 * (f ^ 2 + p ^ 2 + q ^ 2) * (t ^ 2 + P ^ 2 + Q ^ 2) := by
  by_cases hzero : y ^ 2 + z ^ 2 = 0
  · -- On the shift axis, both longitudinal components vanish.
    have hy : y = 0 := by nlinarith only [hzero, sq_nonneg z]
    have hz : z = 0 := by nlinarith only [hzero, sq_nonneg y]
    have hx : x ≠ 0 := by intro h; rw [ha', hzero, h] at ha; norm_num at ha
    have hX : X ≠ 0 := by intro h; rw [hb', hzero, h] at hb; norm_num at hb
    have hf : f = 0 := by simpa [hy, hz, hx] using hu
    have ht' : t = 0 := by simpa [hy, hz, hX] using hv
    simp only [hr, hy, hf, ht', mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add]
    positivity
  let h := y * q - z * p
  let g := y * Q - z * P
  have coeff : r * (x * X + (y ^ 2 + z ^ 2)) - a * x * y - b * X * y = -r := by
    rw [ha', hb', hr]
    linear_combination -((x + X) * y) * hs
  have compress : (y ^ 2 + z ^ 2) * (r * (f * t + p * P + q * Q) + a * p * t + b * f * P) =
      r * h * g - a * z * h * t - b * z * f * g - r * f * t := by
    unfold h g
    linear_combination r * transverse_dot x X y z f p q t P Q hu hv +
      a * t * transverse_coord x y z f p q hu +
      b * f * transverse_coord X y z t P Q hv + f * t * coeff
  have h₁ := transverse_norm x y z f p q hu
  have h₂ := transverse_norm X y z t P Q hv
  rw [← ha'] at h₁
  rw [← hb'] at h₂
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hzero)
  rw [← mul_pow, compress]
  apply (two_plane a b r z c ha hb hc ht hd h f g t).trans_eq
  unfold h g
  rw [← h₁, ← h₂]
  ring

theorem weight_cyclic (k : Wave) (j : Fin 3) :
    (weight k : ℝ) =
      (k j : ℝ) ^ 2 + ((k (j + 1) : ℝ) ^ 2 + (k (j + 2) : ℝ) ^ 2) := by
  rw [weight, Int.cast_sum, cyclic_sum j]
  simp only [Int.cast_pow, add_assoc]

private theorem restore_weights {a b r c e y I f p t P U V : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : e * y * (a - b) = r)
    (h : |r * I + a * p * t + b * f * P| ≤ c * U * V) :
    |(3 * (e * y * I + p * t) / b + 3 * (-e * y * I + P * f) / a) / 2| ≤
      (3 * c / (2 * a * b)) * U * V := by
  have heq : (3 * (e * y * I + p * t) / b + 3 * (-e * y * I + P * f) / a) / 2 =
      3 / (2 * a * b) * (r * I + a * p * t + b * f * P) := by
    rw [← hr]
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (show 0 < 3 / (2 * a * b) by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- The paired stencil retains the signed cancellation of the first-order terms. -/
theorem signed_edge (k : Wave) (j : Fin 3) (s : Bool) (u v : Vec)
    (hu : transverse k u) (hv : transverse (neighbor k j s) v)
    (hk : tail k) (hl : tail (neighbor k j s)) (c : ℝ) (hc : 0 ≤ c)
    (ht : let l := neighbor k j s
          let a := (weight k : ℝ)
          let b := (weight l : ℝ)
          let r := (((k j + l j) * k (j + 1) : ℤ) : ℝ)
          let z := (k (j + 2) : ℝ)
          (a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2 ≤ 2 * a * b * c ^ 2)
    (hd : let l := neighbor k j s
          let a := (weight k : ℝ)
          let b := (weight l : ℝ)
          let r := (((k j + l j) * k (j + 1) : ℤ) : ℝ)
          let z := (k (j + 2) : ℝ)
          ((a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2) * c ^ 2 ≤
            a * b * c ^ 4 + (r ^ 2 + a * b * z ^ 2) ^ 2) :
    let l := neighbor k j s
    let a := (weight k : ℝ)
    let b := (weight l : ℝ)
    |(edge k j s u v + edge l j (!s) v u) / 2| ≤ (3 * c / (2 * a * b)) * ‖u‖ * ‖v‖ := by
  let l := neighbor k j s
  let r := (((k j + l j) * k (j + 1) : ℤ) : ℝ)
  have ha : 0 < (weight k : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast tail_weight hk)
  have hb : 0 < (weight l : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (by exact_mod_cast tail_weight hl)
  have h₁ : l (j + 1) = k (j + 1) := next_coord k j s
  have h₂ : l (j + 2) = k (j + 2) :=
    if_neg (show j + 2 ≠ j from (by decide : ∀ i : Fin 3, i + 2 ≠ i) j)
  have ha' := weight_cyclic k j
  have hb' := weight_cyclic l j
  rw [h₁, h₂] at hb'
  have hr : r = ((k j : ℝ) + (l j : ℝ)) * (k (j + 1) : ℝ) := by simp [r]
  have hshift : (k j : ℝ) - (l j : ℝ) = (sign s : ℝ) := by simp [l, neighbor]
  have hs : ((k j : ℝ) - (l j : ℝ)) ^ 2 = 1 := by rw [hshift]; cases s <;> simp [sign]
  have hdiff : (sign s : ℝ) * (k (j + 1) : ℝ) * ((weight k : ℝ) - (weight l : ℝ)) = r := by
    rw [← hshift, ha', hb', hr]
    linear_combination ((k j : ℝ) + (l j : ℝ)) * (k (j + 1) : ℝ) * hs
  have hsign : (sign (!s) : ℝ) = -(sign s : ℝ) := by cases s <;> simp [sign]
  dsimp only [edge]
  rw [neighbor_reverse, if_pos ⟨hk, hl⟩, if_pos ⟨hl, hk⟩, next_coord k j s, hsign,
    real_inner_comm u v]
  apply restore_weights ha hb hdiff
  apply abs_le_of_sq_le_sq _ (by positivity)
  change transverse l v at hv
  rw [transverse, cyclic_sum j] at hu hv
  rw [h₁, h₂] at hv
  rw [PiLp.inner_apply, cyclic_sum j, mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, cyclic_sum j, cyclic_sum j]
  simp only [Real.inner_apply]
  exact plane_bound ha hb hc ha' hb' hr hs hu hv ht hd

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.directed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.directed

/-- info: 'Navier.CyclicTail.signed_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.signed_edge
