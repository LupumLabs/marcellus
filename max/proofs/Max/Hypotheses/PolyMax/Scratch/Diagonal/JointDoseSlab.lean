import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseScreen

/-! # A one-sided slab test for the actual Coulomb kernel

Project each inverse-square site vector by the same cofactor.
Only sites on the adverse side for their charge sign enter the
width and mass tests. No restriction is placed on the number or
the unsigned mass of sites on the favorable side.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSlab

open Electrostatics SignSpread.EventModel JointWeakDeleteGeneric JointWeakDeleteTips
open JointWeakDeleteMerge JointWeakDeleteSpine JointMixedStar JointMixedSliceMap
open JointMixedMate JointMixedLocus JointMixedLinear JointOrderSpread JointOrderScale
open JointOrderStar JointBridgeSection JointDoseSecant JointDoseForce Set
open JointDoseSign JointDoseBalance Finset
open JointMixedNetwork JointOrderReuse JointDoseColumn JointDoseAverage
open JointDoseOutside JointDoseInventory JointDoseMargin
open JointDoseScreen
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m H : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {i l j : Fin n} {x y z : Space} {k : Axis} {T : Finset Space} {w : Point}
  {F : Finset (Edge n)} {S V : Finset ↥(senders j)}

def contrary (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (x z : Space) :=
  Finset.univ.filter fun l : ↥(senders j) =>
    orient p q i j k x * q l.val * (radial p q l.val k z - radial p q j k z) > 0

def gapAt (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (k : Axis) (z : Space) :=
  |radial p q i k z - radial p q j k z|

structure Slab (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) (δ a b : ℝ) : Prop where
  width : 0 ≤ a
  receiver : orient p q i j k x * (∑ l, q l) * radial p q j k z ≤
    δ * (|q i| * gapAt p q i j k z)
  mass : ∑ l ∈ contrary p q i j k x z, |q l.val| ≤ b * |q i|
  near : ∀ l ∈ contrary p q i j k x z,
    gapAt p q l.val j k z ≤ a * gapAt p q i j k z

variable {δ a b : ℝ}

theorem negative (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (x z : Space) :
    debt univ (inflow p q i j k x z) =
      ∑ l ∈ contrary p q i j k x z, |q l.val| * gapAt p q l.val j k z := by
  rw [debt,contrary,sum_filter]
  apply sum_congr rfl
  intro l _
  have eq : -inflow p q i j k x z l =
      orient p q i j k x * q l.val * (radial p q l.val k z - radial p q j k z) := by
    rw [inflow,site]
    ring
  rw [eq]
  split
  · rename_i high
    rw [max_eq_left high.le,← abs_of_pos high,abs_mul,abs_mul,unit,one_mul,gapAt]
  rename_i low
  exact max_eq_right (not_lt.mp low)

omit [NeZero n] in
theorem scale (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (k : Axis) (z : Space) :
    capacity p q i j k z = |q i| * gapAt p q i j k z := by
  rw [anchor_value,abs_mul,gapAt,abs_sub_comm]

theorem Slab.bound (h : Slab p q i j k x z δ a b) :
    exposure p q i j k x z ≤ (δ + a*b) * capacity p q i j k z := by
  rw [exposure,negative,scale,add_mul]
  apply add_le_add
  · rw [JointDoseOutside.center,hub,← mul_assoc]
    exact h.receiver
  calc
    _ ≤ ∑ l ∈ contrary p q i j k x z, |q l.val| * (a * gapAt p q i j k z) :=
      sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (h.near l hl) (abs_nonneg _)
    _ = (∑ l ∈ contrary p q i j k x z, |q l.val|) * (a * gapAt p q i j k z) :=
      (Finset.sum_mul ..).symm
    _ ≤ (b * |q i|) * (a * gapAt p q i j k z) :=
      mul_le_mul_of_nonneg_right h.mass (mul_nonneg h.width (abs_nonneg _))
    _ = _ := by ring

variable (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (good : Good p q j T m F) (h : Probe p q j T F m i x y k w V)
    (geom : Slab p q i j k x w.2 δ a b)
include r big sub good h geom

theorem level (le : δ + a*b ≤ 1) :
    Screen p q i j k x w.2 1 := by
  exact loose r big sub good h
    (geom.bound.trans (mul_le_of_le_one_left (abs_nonneg _) le))

theorem margin (le : 250001 * (δ + a*b) ≤ 250000) :
    Screen p q i j k x w.2 0 := by
  apply tight r big sub good h
  exact (mul_le_mul_of_nonneg_left geom.bound (by norm_num : (0:ℝ) ≤ 250001)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right le (abs_nonneg _))

theorem protects (le : 250001 * (δ + a*b) ≤ 250000) (skip : ∀ l ∈ V, l.val ≠ i) :
    ∀ l ∈ V, x ∈ saved p q j T F m l.val ∧ y ∈ saved p q j T F m l.val := by
  have bound := JointDoseScreen.both r big sub good h skip (margin r big sub good h geom le)
  intro l hl
  by_contra! no
  refine (not_lt.mpr bound) (card_pos.mpr ⟨l,?_⟩)
  exact mem_filter.mpr ⟨hl,or_iff_not_imp_left.mpr fun hx => no (not_not.mp hx)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseSlab
