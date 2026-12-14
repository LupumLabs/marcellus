import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

/-!
#. Two neighboring fast modes in the dissipation metric

Each roll coefficient sees two scalar neighbors after pairing the
opposite wave numbers. Beyond the first two shells, both gaps are at
least three. If one is three, the other is at least seven. This yields
a tail constant of one instead of the bound 2/√3 from the gap alone.
-/

namespace Navier.Shear.Nonlinear.Column.Pair

open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

abbrev Index := ℤ × ℤ

def gap (k : Index) : ℤ := k.1^2 + k.2^2 - 1

def cost (q : Index → ℂ) (k : Index) : ℝ := (gap k : ℝ) * ‖q k‖^2

/-- Full-lattice sums are twice the kinetic energy. -/
structure Tail (q : Index → ℂ) (D : ℝ) : Prop where
  reality : ∀ k, q (-k) = conj (q k)
  support : ∀ k, q k ≠ 0 → 3 ≤ gap k
  finite : HasSum (cost q) (2 * D)

variable {q v : Index → ℂ} {D : ℝ} {h : Index}

private theorem Tail.lower (H : Tail q D) (k : Index) : 3 * ‖q k‖^2 ≤ cost q k := by
  by_cases hk : q k = 0
  · simp [cost, hk]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.support k hk) (sq_nonneg _)

theorem Tail.nonneg (H : Tail q D) : 0 ≤ D := by
  have cap := H.finite.tsum_eq
  have pos : 0 ≤ ∑' k, cost q k :=
    tsum_nonneg fun k => (show 0 ≤ 3 * ‖q k‖^2 by positivity).trans (H.lower k)
  linarith only [cap, pos]

private theorem gaps (i j : ℤ) (hp : 3 ≤ i^2 + (j+1)^2 - 1)
    (hm : 3 ≤ i^2 + (j-1)^2 - 1) :
    (4 ≤ i^2 + (j+1)^2 - 1 ∧ 4 ≤ i^2 + (j-1)^2 - 1) ∨
    7 ≤ i^2 + (j+1)^2 - 1 ∨ 7 ≤ i^2 + (j-1)^2 - 1 := by
  have diff : i^2 + (j+1)^2 - 1 - (i^2 + (j-1)^2 - 1) = 4 * j := by ring
  by_cases hz : j = 0
  · subst j
    norm_num at hp ⊢
    have : i ≤ -2 ∨ 2 ≤ i := by
      by_contra! h
      have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hp
    left
    rcases this with h | h <;> nlinarith
  omega

private theorem neighbors (hh : h = (0,1) ∨ h = (1,0)) (k : Index)
    (hp : 3 ≤ gap (k + h)) (hm : 3 ≤ gap (k - h)) :
    (4 ≤ gap (k + h) ∧ 4 ≤ gap (k - h)) ∨
      7 ≤ gap (k + h) ∨ 7 ≤ gap (k - h) := by
  rcases hh with rfl | rfl
  · simp only [gap, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
      add_zero, sub_zero] at hp hm ⊢
    exact gaps k.1 k.2 hp hm
  simp only [gap, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub,
    add_zero, sub_zero, add_comm _ (k.2 ^ 2)] at hp hm ⊢
  exact gaps k.2 k.1 hp hm

private theorem pair_cost (H : Tail q D) (hh : h = (0,1) ∨ h = (1,0)) (k : Index) :
    (‖q (k + h)‖ + ‖q (k - h)‖)^2 ≤ (cost q (k + h) + cost q (k - h)) / 2 := by
  have a := H.lower (k + h)
  have b := H.lower (k - h)
  by_cases hp : q (k + h) = 0
  · rw [hp, norm_zero] at a ⊢
    linarith only [a, b, sq_nonneg ‖q (k - h)‖]
  by_cases hm : q (k - h) = 0
  · rw [hm, norm_zero] at b ⊢
    linarith only [a, b, sq_nonneg ‖q (k + h)‖]
  have pay (l : Index) (m : ℤ) (hl : m ≤ gap l) : (m : ℝ) * ‖q l‖^2 ≤ cost q l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (sq_nonneg _)
  rcases neighbors hh k (H.support _ hp) (H.support _ hm) with both | high | high
  · have c := pay _ _ both.1
    have d := pay _ _ both.2
    norm_num at c d
    linarith only [c, d, sq_nonneg (‖q (k + h)‖ - ‖q (k - h)‖)]
  · have c := pay _ _ high
    norm_num at c
    linarith only [c, b, sq_nonneg (2 * ‖q (k + h)‖ - ‖q (k - h)‖),
      sq_nonneg ‖q (k + h)‖]
  have c := pay _ _ high
  norm_num at c
  linarith only [a, c, sq_nonneg (‖q (k + h)‖ - 2 * ‖q (k - h)‖),
    sq_nonneg ‖q (k - h)‖]

/-- One component of the low transport coefficient, with the factor i
omitted since it preserves the norm. -/
def tail (v q : Index → ℂ) (h : Index) := ∑' k, conj (v k) * q (k + h)

theorem Tail.summable (H : Tail q D) (hv : Summable fun k => ‖v k‖^2) (h : Index) :
    Summable fun k => conj (v k) * q (k + h) := by
  refine (hv.add ((Equiv.addRight h).summable_iff.mpr H.finite.summable)).of_norm_bounded
    fun k => ?_
  rw [norm_mul, Complex.norm_conj]
  change _ ≤ ‖v k‖^2 + cost q (k + h)
  linarith only [H.lower (k + h), sq_nonneg (‖v k‖ - ‖q (k + h)‖),
    sq_nonneg ‖v k‖, sq_nonneg ‖q (k + h)‖]

/-- The bound holds for either low wave and every real roll component.
The factor one half converts the full sum to the energy convention. -/
theorem Tail.bound (H : Tail q D) (hv : Summable fun k => ‖v k‖^2)
    (hr : ∀ k, v (-k) = conj (v k)) (hh : h = (0,1) ∨ h = (1,0)) :
    ‖tail v q h‖^2 ≤ (∑' k, ‖v k‖^2) * D / 2 := by
  let f (k : Index) := conj (v k) * q (k + h)
  let g (k : Index) := ‖q (k + h)‖ + ‖q (k - h)‖
  have ht : HasSum f (tail v q h) := (H.summable hv h).hasSum
  have ht' := ht.add ((Equiv.neg Index).hasSum_iff.mpr ht)
  have hc := (((Equiv.addRight h).hasSum_iff.mpr H.finite).add
    ((Equiv.subRight h).hasSum_iff.mpr H.finite)).div_const 2
  have term (k : Index) : ‖f k + f (-k)‖ ≤ ‖v k‖ * g k := by
    refine (norm_add_le _ _).trans_eq ?_
    simp only [f, g, norm_mul, Complex.norm_conj, hr, show -k + h = -(k-h) by abel,
      H.reality, mul_add]
  have cap : ‖tail v q h + tail v q h‖^2 ≤
      (∑' k, ‖v k‖^2) * ((2 * D + 2 * D) / 2) := by
    refine le_of_tendsto_of_tendsto' (ht'.norm.pow 2) (Filter.Tendsto.mul hv.hasSum hc) fun s => ?_
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => term k)) 2) ?_
    exact (Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖v k‖) g).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => pair_cost H hh k)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [← two_mul, norm_mul, Complex.norm_ofNat] at cap
  linarith only [cap]

end
end Navier.Shear.Nonlinear.Column.Pair

/-- info: 'Navier.Shear.Nonlinear.Column.Pair.Tail.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Pair.Tail.bound
