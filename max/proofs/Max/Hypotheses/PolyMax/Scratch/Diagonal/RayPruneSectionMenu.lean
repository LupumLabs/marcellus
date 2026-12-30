import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailTally

/-! # Pay for all lifts crossing a fixed menu of spherical annuli

One good sphere anywhere in each radial interval suffices. The
paid set is a union over arriving labels with the original starts
and reached positions strictly on opposite sides of the interval.
A position is counted once even if several labels cross. The
remaining integral is over exactly the positions without such a
crossing. Touching a boundary alone does not count as crossing.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMenu

open Electrostatics Level RaySurface RayAngle JointTailNamed JointTailSection
open JointTailTally JointTailSlice RayPruneSectionSupport Set
open Metric (sphere mem_sphere)
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {s : Sample p q 0 z} {τ : ℝ} {C x : Space} {u v t : ℝ}

def crosses (s : Sample p q 0 z) (C : Space) (u v : ℝ) :=
  {y | ∃ j, arrives s j y ∧ ((dist (z j) C < u ∧ v < dist y C) ∨
    (v < dist (z j) C ∧ dist y C < u))}

theorem measurable (s : Sample p q 0 z) (C : Space) (u v : ℝ) :
    MeasurableSet (crosses s C u v) := by
  have left (j) : IsOpen {y | dist (z j) C < u ∧ v < dist y C} :=
    (isOpen_lt (continuous_const (y := dist (z j) C)) (continuous_const (y := u))).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have right (j) : IsOpen {y | v < dist (z j) C ∧ dist y C < u} :=
    (isOpen_lt (continuous_const (y := v)) (continuous_const (y := dist (z j) C))).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have e : crosses s C u v = ⋃ j, {y | arrives s j y} ∩
      ({y | dist (z j) C < u ∧ v < dist y C} ∪
      {y | v < dist (z j) C ∧ dist y C < u}) := by
    ext y
    simp [crosses]
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    (JointTailNamed.measurable s j).inter (((left j).union (right j)).measurableSet)

theorem hit (lo : u ≤ t) (hi : t ≤ v) (hx : x ∈ crosses s C u v) :
    x ∈ collects s (sphere C t) := by
  obtain ⟨j,arr,side⟩ := hx
  refine ⟨j,arr,?_⟩
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨w,y,found,eq⟩ := cross s arr (f := fun y => dist y C - t)
      (by fun_prop) (sub_neg.mpr (a.trans_le lo)) (sub_pos.mpr (hi.trans_lt b))
    exact ⟨w,y,found,mem_sphere.mpr (sub_eq_zero.mp eq)⟩
  obtain ⟨w,y,found,eq⟩ := cross s arr (f := fun y => t - dist y C)
    (by fun_prop) (sub_neg.mpr (hi.trans_lt a)) (sub_pos.mpr (b.trans_le lo))
  exact ⟨w,y,found,mem_sphere.mpr (sub_eq_zero.mp eq).symm⟩

theorem cap (h : Layout p q C t) (a : Plane) : Capped p q (sphere C t) a 2 := by
  simpa [Capped,fiber] using RayPruneSection.two h 0 (dir a)

variable {ι : Type} [Fintype ι] [NeZero n] {c : ι → Space} {r R : ι → ℝ}

def paid (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) (c : ι → Space) (r R : ι → ℝ) :=
  core s τ d ∩ ⋃ i, crosses s (c i) (r i) (R i)

theorem debit (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d : ℕ)
    (ok : ∀ i, ∃ t, r i ≤ t ∧ t ≤ R i ∧ Layout p q (c i) t) :
    let S := paid s τ d c r R
    unpaid s τ d = RayApart.charge p q (core s τ d \ S) + RayApart.charge p q S ∧
      RayApart.charge p q S ≤ ↑(Fintype.card ι * 2) := by
  choose t lo hi valid using ok
  obtain ⟨A⟩ := JointTailSlice.charts hp hq s τ d
  have ms : MeasurableSet (core s τ d) := A.cover ▸ MeasurableSet.iUnion A.measurable
  apply JointTailTally.split (P := fun _ i => sphere (c i) (t i)) hp hq s
    inter_subset_left (ms.inter (MeasurableSet.iUnion fun i => measurable s (c i) (r i) (R i)))
  · intro y hy
    obtain ⟨i,h⟩ := mem_iUnion.mp hy.2
    exact ⟨i,hit (lo i) (hi i) h⟩
  exact fun a _ i => cap (valid i) a

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMenu
