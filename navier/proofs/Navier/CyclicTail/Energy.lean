import Navier.CyclicTail.Basic

/-! Signed row bounds on the full Fourier lattice. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def shiftPerm (j : Fin 3) (s : Bool) : Wave ≃ Wave where
  toFun k := neighbor k j s
  invFun k := neighbor k j (!s)
  left_inv k := neighbor_reverse k j s
  right_inv k := by simpa using neighbor_reverse k j (!s)

/-- The smaller endpoint cap pays for the pair, even across a change of row estimate. -/
private theorem pair_nonneg {e f a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (left : |(e + f) / 2| ≤ a * x * y) (right : |(f + e) / 2| ≤ b * y * x) :
    0 ≤ (e + a * x ^ 2) + (f + b * y ^ 2) := by
  rcases le_total a b with h | h
  · linarith only [(abs_le.mp left).1, mul_le_mul_of_nonneg_left (two_mul_le_add_sq x y) ha,
      mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  · linarith only [(abs_le.mp right).1, mul_le_mul_of_nonneg_left (two_mul_le_add_sq x y) hb,
      mul_le_mul_of_nonneg_right h (sq_nonneg x)]

/-- Pair the two orientations of each shift after proving absolute convergence. -/
theorem shift_energy (x : Wave → ℝ) (d cap : Wave → Fin 3 → Bool → ℝ)
    {mass energy δ : ℝ} (parseval : HasSum (fun k => x k ^ 2) mass)
    (stencil : HasSum (fun k => x k ^ 2 + ∑ j, ∑ s, d k j s) energy)
    (directed : ∀ k j s, |d k j s| ≤ 9 * x k * x (neighbor k j s))
    (signed : ∀ k j s, |(d k j s + d (neighbor k j s) j (!s)) / 2| ≤
      cap k j s * x k * x (neighbor k j s))
    (nonneg : ∀ k j s, 0 ≤ cap k j s)
    (rows : ∀ k, ∑ j, ∑ s, cap k j s ≤ δ) : (1 - δ) * mass ≤ energy := by
  let charge := fun j s k => d k j s + cap k j s * x k ^ 2
  have finite (j : Fin 3) (s : Bool) : Summable (charge j s) := by
    have shifted : Summable (fun k => x (neighbor k j s) ^ 2) :=
      (shiftPerm j s).summable_iff.mpr parseval.summable
    refine Summable.of_norm_bounded (((parseval.summable.add shifted).mul_left (9 / 2)).add
      (parseval.summable.mul_left δ)) fun k => ?_
    have bound : cap k j s ≤ δ := calc
      _ ≤ ∑ t, cap k j t :=
        Finset.single_le_sum (fun t _ => nonneg k j t) (Finset.mem_univ s)
      _ ≤ ∑ i, ∑ t, cap k i t := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun t _ => nonneg k i t) (Finset.mem_univ j)
      _ ≤ _ := rows k
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (nonneg k j s) (sq_nonneg (x k)))]
    linarith only [directed k j s, two_mul_le_add_sq (x k) (x (neighbor k j s)),
      mul_le_mul_of_nonneg_right bound (sq_nonneg (x k))]
  have total : HasSum (fun k => ∑ j, ∑ s, charge j s k)
      (∑ j, ∑ s, ∑' k, charge j s k) :=
    hasSum_sum fun j _ => hasSum_sum fun s _ => (finite j s).hasSum
  have positive : 0 ≤ ∑ j, ∑ s, ∑' k, charge j s k := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Fintype.sum_bool]
    refine ((finite j true).hasSum.add
      ((shiftPerm j true).hasSum_iff.mpr (finite j false).hasSum)).nonneg fun k => ?_
    have back := signed (neighbor k j true) j false
    rw [show neighbor (neighbor k j true) j false = k from neighbor_reverse k j true] at back
    exact pair_nonneg (nonneg k j true) (nonneg (neighbor k j true) j false)
      (signed k j true) back
  apply sub_nonneg.mp
  refine positive.trans (hasSum_le ?_ total (stencil.sub (parseval.mul_left (1 - δ))))
  intro k
  simp only [charge, Finset.sum_add_distrib, ← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (rows k) (sq_nonneg (x k))]

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- Polarization of Parseval identifies the energy of the infinite stencil. -/
theorem coercive_of_rows (H : T →L[ℝ] T) (coord : Wave → T →L[ℝ] Vec)
    (edge : Wave → Fin 3 → Bool → Vec → Vec → ℝ) (cap : Wave → Fin 3 → Bool → ℝ)
    (allowed : Wave → Vec → Prop) {δ : ℝ}
    (parseval : ∀ y, HasSum (fun k => ‖coord k y‖ ^ 2) (‖y‖ ^ 2))
    (valid : ∀ k y, allowed k (coord k y))
    (stencil : ∀ y k, ⟪coord k (H y), coord k y⟫_ℝ =
      ‖coord k y‖ ^ 2 + ∑ j, ∑ s, edge k j s (coord k y) (coord (neighbor k j s) y))
    (directed : ∀ k j s u v, allowed k u → allowed (neighbor k j s) v →
      |edge k j s u v| ≤ 9 * ‖u‖ * ‖v‖)
    (signed : ∀ k j s u v, allowed k u → allowed (neighbor k j s) v →
      |(edge k j s u v + edge (neighbor k j s) j (!s) v u) / 2| ≤ cap k j s * ‖u‖ * ‖v‖)
    (nonneg : ∀ k j s, 0 ≤ cap k j s)
    (rows : ∀ k, ∑ j, ∑ s, cap k j s ≤ δ) :
    ∀ y, (1 - δ) * ‖y‖ ^ 2 ≤ ⟪H y, y⟫_ℝ := by
  intro y
  have cross : HasSum (fun k => ⟪coord k (H y), coord k y⟫_ℝ) ⟪H y, y⟫_ℝ := by
    have h := (((parseval (H y + y)).sub (parseval (H y))).sub (parseval y)).div_const 2
    rw [norm_add_sq_real] at h
    convert h using 1 <;> try rfl
    · funext k
      simp only [map_add, norm_add_sq_real]
      ring
    · ring
  simp only [stencil] at cross
  refine shift_energy (fun k => ‖coord k y‖)
    (fun k j s => edge k j s (coord k y) (coord (neighbor k j s) y))
    cap (parseval y) cross (fun k j s => directed k j s _ _ (valid _ y) (valid _ y))
    (fun k j s => ?_) nonneg rows
  rw [neighbor_reverse]
  exact signed k j s _ _ (valid _ y) (valid _ y)

end

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.coercive_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.coercive_of_rows
