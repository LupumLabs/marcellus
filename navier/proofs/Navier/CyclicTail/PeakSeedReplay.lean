import Navier.CyclicTail.PeakSigned
import Navier.CyclicTail.PeakSeedStencil

/-!
# Finite coordinates for the center replay

A single frame represents the seed, the propagated coefficients and both
postaction shells. The raw drift table is computed from the keys. No
assumption identifies a finite matrix with the infinite operator.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

open ContinuousLinearMap PeakPropagation Navier.Analysis.MeasuredOrbit
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] (F : Frame ι) {R : ℕ}

namespace Frame

def table (i j : ι) : ℝ := Stencil.row (F.rep i) (F.rep j)
def length (x : ι → ℝ) := Real.sqrt (F.mass x)
def dot (x y : ι → ℝ) := ∑ i, F.gamma i * x i * y i

private theorem length_eq (x : ι → ℝ) : F.length x = ‖F.synth x‖ := by
  rw [length, ← norm_synth_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem dot_eq (x y : ι → ℝ) : F.dot x y = ⟪F.synth x, F.synth y⟫_ℝ :=
  (F.synth_inner x y).symm

private theorem synth_neg (x : ι → ℝ) : F.synth (-x) = -F.synth x := by
  simp [synth, Finset.sum_neg_distrib]

end Frame

/-- A finite polynomial, padded by zero outside its working cube. -/
structure Series (F : Frame ι) (R : ℕ) where
  degree : ℕ
  c : ℕ → ι → ℝ
  stop : c (degree + 1) = 0
  pad : ∀ j ≤ degree, ∀ i, outsideCube R (F.rep i).1 → c j i = 0

namespace Series

variable {F} (p : Series F R)

def path : PeakPropagation.Path where
  degree := p.degree
  coeff j := F.synth (p.c j)
  stop := by simp [p.stop, Frame.synth]

def value : ι → ℝ := ∑ j ∈ Finset.range (p.degree + 1), center ^ j • p.c j

def error (A : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :=
  1.026 * (F.length (x - p.c 0) + ∑ j ∈ Finset.range (p.degree + 1),
    center ^ (j + 1) * (F.length (((j : ℝ) + 1) • p.c (j + 1) + A (p.c j)) / (j + 1 : ℝ)))

theorem value_eq : F.synth p.value = p.path.endpoint := by
  let L : (ι → ℝ) →ₗ[ℝ] Lattice := {
    toFun := F.synth
    map_add' := F.synth_add
    map_smul' := F.synth_smul }
  change L _ = _
  rw [value, map_sum]
  exact Finset.sum_congr rfl fun j _ => F.synth_smul _ _

omit [Fintype ι] in
private theorem padded (i : ι) (hi : outsideCube R (F.rep i).1) : p.value i = 0 := by
  rw [value, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj => by
    rw [Pi.smul_apply, p.pad j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i hi, smul_zero]

private theorem error_eq {A : (ι → ℝ) → ι → ℝ} {D : Lattice →L[ℝ] Lattice}
    (act : ∀ j ≤ p.degree, F.synth (A (p.c j)) = D (F.synth (p.c j))) (x : ι → ℝ) :
    p.error A x = p.path.error D (F.synth x) := by
  unfold error PeakPropagation.Path.error
  rw [Frame.length_eq, Frame.synth_sub]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Frame.length_eq, Frame.synth_add, Frame.synth_smul,
    act j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rfl

end Series

structure Pair (F : Frame ι) (R : ℕ) where
  direct : Series F R
  dual : Series F R

namespace Pair

variable {F} (p : Pair F R)

def pass : GramPass := ⟨p.direct.path, p.dual.path⟩

def error (x : ι → ℝ) :=
  1.026 * p.direct.error (Frame.forward F.table) x +
    p.dual.error (F.backward F.table) p.direct.value

theorem error_eq (cover : F.Covers (R + 1)) (x : ι → ℝ) :
    p.error x = p.pass.error (F.synth x) := by
  have f (j) (h : j ≤ p.direct.degree) :=
    (Stencil.actions F cover _ (p.direct.pad j h)).1
  have b (j) (h : j ≤ p.dual.degree) :=
    (Stencil.actions F cover _ (p.dual.pad j h)).2
  rw [error, p.direct.error_eq (A := Frame.forward F.table) f,
    p.dual.error_eq (A := F.backward F.table) b, Series.value_eq]
  rfl

end Pair

/-- The same finite frame and working radius for every pass. -/
structure Replay (F : Frame ι) (R : ℕ) where
  base : Pair F R
  once : Pair F R
  twice : Pair F R
  correction : Pair F R

namespace Replay

variable {F} (p : Replay F R)

def point : Point := ⟨p.base.pass, p.once.pass, p.twice.pass, p.correction.pass⟩

def first : ι → ℝ :=
  -(F.backward F.table p.base.dual.value + p.once.dual.value)

def second : ι → ℝ :=
  F.backward F.table (F.backward F.table p.base.dual.value) +
    F.backward F.table p.once.dual.value +
    (F.backward F.table p.once.dual.value + p.twice.dual.value)

/-- Each check uses only finite keys, scalar operations and square roots.
The x supplied here is already normalized. -/
def Checks (x z : ι → ℝ) : Prop :=
  let a := F.dot x p.base.dual.value
  let slope := F.dot x p.first
  let rhs := p.first - slope • x
  let shift := a • z - p.correction.dual.value
  p.base.error x ≤ 9 / 10 ^ 14 ∧
  p.once.error (Frame.forward F.table x) ≤ 1 / 10 ^ 12 ∧
  p.twice.error (Frame.forward F.table (Frame.forward F.table x)) ≤ 1 / 10 ^ 11 ∧
  p.correction.error z ≤ 3 / 10 ^ 13 ∧
  a ∈ Set.Icc 1.03220291454789 1.03220291454791 ∧
  F.length (p.base.dual.value - a • x) ≤ 1 / 10 ^ 8 ∧
  |slope| ≤ 0.000005 ∧
  F.length p.first ≤ 0.35299 ∧
  F.length p.second ≤ 2.1749 ∧
  F.dot x p.second ∈ Set.Icc (-1.87499) (-1.87491) ∧
  F.length z ≤ 1.432 ∧
  2 * F.dot rhs z - F.dot z shift ≤ 0.359 ∧
  F.length (rhs - shift) ≤ 1 / 10 ^ 8

private theorem derivatives (cover : F.Covers (R + 2)) :
    F.synth p.first = p.point.first ∧ F.synth p.second = p.point.second := by
  have inner := cover.mono (Nat.le_succ _)
  have base := (F.actions_of_table inner _ p.base.dual.padded F.table (Stencil.row_cast F)).2
  have once := (F.actions_of_table inner _ p.once.dual.padded F.table (Stencil.row_cast F)).2
  have twice := (F.squares_of_table cover _ p.base.dual.padded F.table (Stencil.row_cast F)).2
  constructor
  · rw [first, Frame.synth_neg, Frame.synth_add, base, Series.value_eq, Series.value_eq]
    rfl
  · simp only [second, Frame.synth_add, twice, once, Series.value_eq, Point.second, Point.first,
      combine, point, GramPass.value, Pair.pass, B, map_neg, map_add, neg_add, neg_neg]

/-- The second halo is needed only for the two generator applications.
Each polynomial defect uses the immediately adjacent shell. -/
theorem checks_iff (cover : F.Covers (R + 2)) (x z : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) :
    p.Checks x z ↔ p.point.Checks (F.synth x) (F.synth z) := by
  have inner := cover.mono (Nat.le_succ _)
  have once := (F.actions_of_table inner x pad F.table (Stencil.row_cast F)).1
  have twice := (F.squares_of_table cover x pad F.table (Stencil.row_cast F)).1
  obtain ⟨d, dd⟩ := p.derivatives cover
  simp only [Checks, Pair.error_eq _ inner, Frame.length_eq, Frame.dot_eq, Frame.synth_sub,
    Frame.synth_smul, d, dd, twice, once, Series.value_eq]
  constructor <;>
    rintro ⟨base, one, two, correction, value, residual, slope, first, second, fixed, size,
      energy, solve⟩ <;>
    exact ⟨base, one, two, correction, value, residual, slope, first, second, fixed, size,
      energy, solve⟩

/-- The correction stays in the original coordinates. The two seed
vectors may be zero-padded to the full frame. -/
theorem measurements (cover : F.Covers (R + 2)) (x z : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0) (nonzero : x ≠ 0)
    (checks : p.Checks ((F.length x)⁻¹ • x) z) (count : CenterCount) :
    Measurements candidateGram (F.unitSeed x) (F.synth z) := by
  have normalized (i) (hi : outsideCube R (F.rep i).1) : ((F.length x)⁻¹ • x) i = 0 := by
    rw [Pi.smul_apply, pad i hi, smul_zero]
  have h := (p.checks_iff cover _ z normalized).mp checks
  rw [Frame.synth_smul] at h
  exact measurements_of_seed F x z p.point ((F.mass_pos_iff x).mpr nonzero) h count

/-- The two extra stencil actions require padding on both inputs.
As in `Checks`, x is already normalized. -/
theorem signedCenter (cover : F.Covers (R + 2)) (x z : ι → ℝ)
    (pad : ∀ i, outsideCube R (F.rep i).1 → x i = 0)
    (zpad : ∀ i, outsideCube R (F.rep i).1 → z i = 0)
    (checks : p.Checks x z)
    (gen : F.length (Frame.forward F.table x) ≤ 3.59)
    (par : |F.dot x z| ≤ 0.000001)
    (test : -2 * F.dot (Frame.forward F.table x) p.second +
      6 * (F.dot z p.second - 2 * F.dot (Frame.forward F.table z) p.correction.dual.value)
        ∈ Set.Icc (-2.080) (-2.079)) :
    Navier.Analysis.PeakFrontier.SignedCenter candidateGram B (F.synth x) (F.synth z) := by
  have inner := cover.mono (Nat.le_succ _)
  have hx := (F.actions_of_table inner x pad F.table (Stencil.row_cast F)).1
  have hz := (F.actions_of_table inner z zpad F.table (Stencil.row_cast F)).1
  rw [Frame.length_eq, hx] at gen
  rw [Frame.dot_eq] at par
  simp only [Frame.dot_eq, hx, hz, (p.derivatives cover).2, Series.value_eq] at test
  exact p.point.signedCenter (F.deleted_synth x) (F.deleted_synth z)
    ((p.checks_iff cover x z pad).mp checks) gen par test

end Replay
end
end Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Series.value_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Series.value_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Pair.error_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Pair.error_eq

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.checks_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.checks_iff

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.measurements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.measurements

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.signedCenter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.signedCenter
