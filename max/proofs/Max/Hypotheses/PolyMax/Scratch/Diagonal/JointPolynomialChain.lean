import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialVisible

/-! # A single charge for all coarser components along a path

A point is selected if any component at any coarser precision has
a visible test anywhere in it. This union is measurable without
projecting the set of all possible observation points. Only the finest
roster is billed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialChain

open Electrostatics Resolution Resolution.SplitScale Resolution.Component
open Resolution.BranchCone Resolution.BranchFold Resolution.BranchMoment
open Resolution.BranchPhysical BranchEigen BranchSpectrum
open Level JointTailComponent JointTailRoster JointTailSparse JointTailAxis
open JointPolynomialVisible JointPolynomialPrice JointTailSlice JointWeakFloor
open JointTailNamed RaySurface RayIntegral Set MeasureTheory
open scoped ENNReal Classical
open Conditioned (slope slope_pos scale_eq)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m d r a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ} {x y : Space}

def seen (p : Fin n → Space) (q : Fin n → ℝ) (r : ℕ) (y : Space) :=
  ∃ a ≤ r, ∃ x ∈ cell p q a y, ∃ L W : ℕ, 2*L+4*W+94 ≤ 2^a ∧ Visible p q x L W

def paid (s : Sample p q 0 z) (τ : ℝ) (d r : ℕ) :=
  {y ∈ core s τ d | seen p q r y}

theorem nested (act : ∃ i, q i ≠ 0) (h : a ≤ r) :
    cell p q r y ⊆ cell p q a y :=
  connectedComponentIn_mono y (small_anti act h)

theorem labels (act : ∃ i, q i ≠ 0) (h : a ≤ r) (z : Fin m → Space) :
    roster z (cell p q r y) ⊆ roster z (cell p q a y) :=
  fun _ hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,nested act h (Finset.mem_filter.mp hj).2⟩

theorem fix (act : ∃ i, q i ≠ 0) (hx : x ∈ cell p q r y) :
    seen p q r x ↔ seen p q r y := by
  unfold seen
  apply exists_congr
  intro i
  apply and_congr_right
  intro le
  have eq : cell p q i y = cell p q i x := connectedComponentIn_eq (nested act le hx)
  rw [eq]

theorem measured (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : 2^r+25 ≤ d) :
    MeasurableSet (paid s τ d r) := by
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have mc : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  let U (j : Fin m) := {y | arrives s j y} ∩ { _y : Space | seen p q r (z j)}
  have eq : paid s τ d r = core s τ d ∩ ⋃ j, U j := by
    ext y
    refine and_congr_right fun hy => ?_
    have agree (j) (arr : arrives s j y) : seen p q r y ↔ seen p q r (z j) :=
      fix ⟨0,hq 0⟩ (same hp hq h hd s hy arr ⟨(1,y),arr,rfl⟩)
    constructor
    · obtain ⟨j,arr⟩ := ((RayReached.iff s).mp hy.1.1).2
      exact fun vis => mem_iUnion.mpr ⟨j,arr,(agree j arr).mp vis⟩
    intro inside
    obtain ⟨j,arr,vis⟩ := mem_iUnion.mp inside
    exact (agree j arr).mpr vis
  rw [eq]
  exact mc.inter (MeasurableSet.iUnion fun j =>
    (JointTailNamed.measurable s j).inter (MeasurableSet.const _))

theorem thin (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (hd : 2^r+25 ≤ d) :
    paid s τ d r ⊆ sparse s (core s τ d) r 2 := by
  rintro y ⟨hy,a,le,x,hx,L,W,fine,vis⟩
  have act : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  exact (iff_light hp hq h hd s Subset.rfl hy).mpr
    ((Finset.card_le_card (labels act le z)).trans (JointTailAxis.sub act s fine hx vis))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPolynomialChain
