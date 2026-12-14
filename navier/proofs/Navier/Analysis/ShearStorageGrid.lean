import Navier.Analysis.ShearLateStorage

/-!
# A storage weight from 64 backward time cells

Clipped affine increments give an absolutely continuous weight on the
whole interval. Only the derivative test omits the knot times.
-/

namespace Navier.Shear.Nonlinear

open Set MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

namespace StorageGrid

private def ramp (u : ℝ) := min (max u 0) 1

private def price (w : ℕ → ℝ) (t : ℝ) (n : ℕ) (s : ℝ) :=
  w 0 + ∑ i ∈ Finset.range n, ramp (64*(t-s)-i) * (w (i+1)-w i)

variable {t s : ℝ} {i : ℕ} (w : ℕ → ℝ)

private theorem ac (t : ℝ) (n : ℕ) :
    AbsolutelyContinuousOnInterval (price w t n) 0 t := by
  have const (r : ℝ) : AbsolutelyContinuousOnInterval (fun _ => r) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  induction n with
  | zero => unfold price; simpa using const (w 0)
  | succ n ih =>
    have lin : LipschitzWith 64 (fun s : ℝ => 64*(t-s)-n) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq, show 64*(t-x)-n-(64*(t-y)-n) = -64*(x-y) by ring,
        abs_mul]
      norm_num
    have h : AbsolutelyContinuousOnInterval (fun s => ramp (64*(t-s)-n)) 0 t :=
      ((lin.max_const 0).min_const 1).lipschitzOnWith.absolutelyContinuousOnInterval
    rw [show price w t (n+1) = price w t n +
      (fun s => ramp (64*(t-s)-n)*(w (n+1)-w n)) by
        funext s; simp only [price, Finset.sum_range_succ, Pi.add_apply, add_assoc]]
    exact ih.add (h.fun_mul (const _))

private theorem range_bound (hw : ∀ i : ℕ, i < 64 →
    0 ≤ w i ∧ w i ≤ w (i+1) ∧ w (i+1) ≤ 47) (t s : ℝ) :
    price w t 64 s ∈ Icc (0 : ℝ) 47 := by
  have h (i : ℕ) (hi : i ∈ Finset.range 64) := sub_nonneg.mpr
    (hw i (Finset.mem_range.mp hi)).2.1
  refine ⟨add_nonneg (hw 0 (by decide)).1 (Finset.sum_nonneg fun i hi =>
    mul_nonneg (le_min (le_max_right _ _) zero_le_one) (h i hi)), ?_⟩
  have cap := Finset.sum_le_sum (s := Finset.range 64) (fun i hi =>
    mul_le_of_le_one_left (h i hi) (show ramp (64*(t-s)-i) ≤ 1 from min_le_right _ _))
  rw [Finset.sum_range_sub] at cap
  unfold price
  linarith only [cap, (hw 63 (by decide)).2.2]

private theorem cell (hi : i < 64) (hs : 64*(t-s)-i ∈ Ioo (0 : ℝ) 1) :
    price w t 64 s = Joint.mix (64*(t-s)-i) (w i) (w (i+1)) := by
  let f := fun j : ℕ => ramp (64*(t-s)-j) * (w (j+1)-w j)
  have left : ∑ j ∈ Finset.range i, f j = w i - w 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : (j:ℝ)+1 ≤ i := by exact_mod_cast (Finset.mem_range.mp hj)
    have full : 1 ≤ 64*(t-s)-j := by linarith only [hs.1, h]
    unfold f ramp
    rw [min_eq_right (full.trans (le_max_left _ _)), one_mul]
  have right : ∑ j ∈ Finset.Ico (i+1) 64, f j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have zero : 64*(t-s)-j ≤ 0 := by linarith only [hs.2, h]
    unfold f ramp
    rw [max_eq_right zero, min_eq_left zero_le_one, zero_mul]
  change w 0 + ∑ j ∈ Finset.range 64, f j = _
  rw [← Finset.sum_range_add_sum_Ico f (show i+1 ≤ 64 from hi),
    right, Finset.sum_range_succ, left]
  unfold f ramp Joint.mix
  rw [max_eq_left hs.1.le, min_eq_left hs.2.le]
  ring

private theorem slope (hi : i < 64) (hs : 64*(t-s)-i ∈ Ioo (0 : ℝ) 1) :
    deriv (price w t 64) s = 64*(w i-w (i+1)) := by
  have d := (((hasDerivAt_id' s).const_sub t).const_mul 64).sub_const (i:ℝ)
  have m := ((d.const_sub 1).mul_const (w i)).add (d.mul_const (w (i+1)))
  have h : HasDerivAt (price w t 64) (-(64 * -1)*w i + 64 * -1*w (i+1)) s := by
    refine m.congr_of_eventuallyEq ?_
    filter_upwards [d.continuousAt (Ioo_mem_nhds hs.1 hs.2)] with u hu
    exact cell w hi hu
  rw [h.deriv]
  ring

private theorem interior (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), ∃ i : ℕ, i < 64 ∧
      64*(t-s)-i ∈ Ioo (0 : ℝ) 1 := by
  have avoid : ∀ᵐ s ∂volume, ∀ i : ℕ, s ≠ t-i/64 :=
    ae_all_iff.mpr fun i => volume.ae_ne _
  filter_upwards [ae_restrict_of_ae avoid, ae_restrict_mem measurableSet_Icc] with s ne hs
  have lo : 0 ≤ 64*(t-s) := by linarith only [hs.2]
  have hi : 64*(t-s) < 64 := by
    refine lt_of_le_of_ne (by linarith only [hs.1, ht.2]) ?_
    intro eq
    apply ne 64
    norm_num
    linarith only [eq]
  let i := ⌊64*(t-s)⌋₊
  refine ⟨i, (Nat.floor_lt lo).mpr (by norm_num; linarith only [hi]), ?_,
    by unfold i; linarith only [Nat.lt_floor_add_one (64*(t-s))]⟩
  refine sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le lo) ?_)
  intro eq
  apply ne i
  unfold i
  linarith only [eq]

end StorageGrid

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} {ε t : ℝ}
  {q : ResidualTrial S C ε t} {a : ObservableTest P q}

open StorageGrid in
theorem LateStorage.of_grid (w : ℕ → ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (radial : q.a ≤ q.μ)
    (hw : ∀ i : ℕ, i < 64 → 0 ≤ w i ∧ w i ≤ w (i+1) ∧ w (i+1) ≤ 47)
    (cells : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : ℕ, i < 64 →
      64*(t-s)-i ∈ Ioo (0 : ℝ) 1 → ∀ x : V,
      Joint.OnCell (t-s) (Joint.mix (64*(t-s)-i) (w i) (w (i+1))) (64*(w i-w (i+1)))
        (P.L x x) (a.B s (P.lift x) (P.lift x)) (‖P.lift x‖^2)) :
    ∃ p, LateStorage a p := by
  refine ⟨StorageGrid.price w t 64, radial, ⟨ac w t 64, ?_, (range_bound w hw t t).1⟩,
    fun s _ => range_bound w hw t s, ?_⟩
  · filter_upwards [interior ht] with s h
    obtain ⟨i, hi, hs⟩ := h
    rw [slope w hi hs]
    linarith only [(hw i hi).2.1]
  · filter_upwards [interior ht, cells] with s h test
    obtain ⟨i, hi, hs⟩ := h
    rw [cell w hi hs, slope w hi hs]
    exact test i hi hs

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.LateStorage.of_grid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.LateStorage.of_grid
