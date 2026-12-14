import Navier.Analysis.ShearColumnReturnGalerkin

/-!
# How many modes are needed to test a finite-range return?

A width-n horizontal compression under jumps of length at most m
needs width n+m in the modified backward solve. Its spill costs only
the next m layers. When vertical frequency zero is absent, the omitted
gap is at least (n+m+1)². Both quadratures and arbitrary phases are
allowed. These are statements about the finite Galerkin price.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band

open SignedReturn Pair Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {S : Band} {n m : ℕ} {T c : ℝ} {V : ℝ → Velocity} {x p r : ℝ → S.Field}
  {f : ℝ → ℝ}

def window (S : Band) (n : ℕ) := S.waves.filter fun j => |j.1| ≤ (n:ℤ)

/-- A support condition on the velocity, not on the scalar solution. -/
def Range (v : Velocity) (m : ℕ) : Prop :=
  ∀ j : Index, (m:ℤ) < |j.1| → v.y j = 0 ∧ v.z j = 0

theorem window_gap (n : ℕ) (line : ∀ j ∈ S.waves, j.2 ≠ 0)
    (j : Index) (hj : j ∈ S.waves) (ho : j ∉ S.window n) :
    ((n:ℝ)+1)^2 ≤ (gap j : ℝ) := by
  have hx : (n:ℤ)+1 ≤ |j.1| := by
    simp [window, hj] at ho
    omega
  have hs := pow_le_pow_left₀ (by omega) hx 2
  rw [sq_abs] at hs
  have hz := sq_pos_of_ne_zero (line j hj)
  have h : ((n:ℤ)+1)^2 ≤ gap j := by unfold gap; omega
  exact_mod_cast h

private theorem outside_zero {y : S.Field} (hy : (S.mask (S.window n)).P y = y)
    (j : S.waves) (ho : (n:ℤ) < |j.val.1|) : y j = 0 := by
  have h := congrArg (fun z : S.Field => z j) hy
  simpa [mask_in, window, not_le.mpr ho] using h.symm

/-- The edge law itself supplies locality. This also controls arbitrary
interference between different velocity harmonics at the same output. -/
theorem transport_zero {v : Velocity} (hv : Range v m) {y : S.Field}
    (hy : (S.mask (S.window n)).P y = y)
    (j : S.waves) (ho : ((n+m:ℕ):ℤ) < |j.val.1|) : S.transport v y j = 0 := by
  change (∑ i : S.waves, v.edge j i * y i) = 0
  apply Finset.sum_eq_zero
  intro i _
  rcases lt_or_ge (n:ℤ) |i.val.1| with h | h
  · rw [outside_zero hy i h, mul_zero]
  have far : (m:ℤ) < |(j.val - i.val).1| := by
    rw [Prod.fst_sub]
    have tri := abs_sub_abs_le_abs_sub j.val.1 i.val.1
    omega
  obtain ⟨a,b⟩ := hv _ far
  simp [Velocity.edge, a, b]

private theorem source_in (S : Band) (n : ℕ) (t : ℝ) :
    (S.mask (S.window n)).P (S.sourceTest t) = S.sourceTest t := by
  ext j
  rw [mask_in]
  split
  · rfl
  rename_i h
  have hz : j.val.1 ≠ 0 := by
    intro he
    exact h (Finset.mem_filter.mpr ⟨j.property, by simp [he]⟩)
  simp only [sourceTest, base, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply]
  split_ifs <;> first | subst j; simp at hz | simp

/-- The source condition for the finite backward solve is automatic
even when the forward compression is narrower. -/
theorem source_fit (trial : (S.mask (S.window n)).Compressed (S.reverseOp V T) S.sourceTest T x f)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) (hv : Range (V (T-t)) m) :
    let r := -(S.mask (S.window n)).Q (S.reverseOp V T t (x t))
    (S.mask (S.window (n+m))).P (S.sourceTest t - (2*c) • r) =
      S.sourceTest t - (2*c) • r := by
  dsimp only
  have hx := trial.resolved t (Ioo_subset_Icc_self ht)
  rw [reverseOp, mask_outside hx, map_sub, source_in, map_smul, map_neg]
  congr 3
  ext j
  rw [mask_in]
  split
  · rfl
  rename_i h
  have ho : ((n+m:ℕ):ℤ) < |j.val.1| := by
    exact lt_of_not_ge fun he => h (Finset.mem_filter.mpr ⟨j.property, he⟩)
  rw [mask_out, transport_zero hv hx j ho]
  simp

/-- The price penalty has support only on the next m layers. -/
theorem spill_zero (dual : S.Modified (S.window n) V T c p r)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hv : Range (V (T-t)) m) (j : S.waves)
    (hj : |j.val.1| ≤ (n:ℤ) ∨ ((n+m:ℕ):ℤ) < |j.val.1|) :
    (S.mask (S.window n)).Q (S.transport (V (T-t)) (p t)) j = 0 := by
  rw [mask_out]
  rcases hj with lo | hi
  · exact if_pos (Finset.mem_filter.mpr ⟨j.property, lo⟩)
  rw [transport_zero hv (dual.resolved t ht) j hi]
  simp

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.window_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.window_gap

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.transport_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.transport_zero

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.source_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.source_fit

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.spill_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.spill_zero
