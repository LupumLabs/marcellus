import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mhd.Joule.ConductanceUpdateAlgebra

/-!
# Point and interval histories under a conductance reversal

The rational transfer entries in the reversal example are `r = T_ss`, `x = T_as = v_s`
and `a = T_aa = v_a`. The exact step retains the common value `x` in the correction.
The interval history encloses its square within each step and stores independent endpoints
between steps. All operations after initialization use exact rational arithmetic.
-/

namespace Mhd.ConductanceUpdateHistory

structure Point where
  r : ℚ
  x : ℚ
  a : ℚ

def denominator (r delta : ℚ) : ℚ := 1 + delta * r

theorem downdate_guard_iff (r : ℚ) : 0 < denominator r (-1) ↔ r < 1 := by
  simp [denominator, ← sub_eq_add_neg]

theorem downdate_guard_regression :
    denominator 1 (-1) = 0 ∧ denominator 2 (-1) < 0 ∧
    ¬ (0 < denominator 1 (-1) ∨ 0 < denominator 2 (-1)) := by
  norm_num [denominator]

private theorem half_increase_positive : 0 < denominator (1 / 2) 1 := by
  norm_num [denominator]

private theorem third_decrease_positive : 0 < denominator (1 / 3) (-1) := by
  norm_num [denominator]

private theorem half_increase_positive_of_eq {r : ℚ} (hr : r = 1 / 2) : 0 < denominator r 1 := by
  rw [hr]
  exact half_increase_positive

private theorem reversal_decrease_positive {r : ℚ} (up : 0 < denominator r 1) :
    0 < denominator (r / denominator r 1) (-1) := by
  have reciprocal : denominator (r / denominator r 1) (-1) = 1 / denominator r 1 := by
    apply (eq_div_iff up.ne').2
    change (1 + (-1) * (r / denominator r 1)) * denominator r 1 = 1
    rw [neg_one_mul, add_mul, one_mul, neg_mul, div_mul_cancel₀ _ up.ne']
    simp [denominator]
  rw [reciprocal]
  exact div_pos zero_lt_one up

/-- The edit denominator must be positive before a new point can be formed. -/
def Point.step (p : Point) (delta : ℚ) (_positive : 0 < denominator p.r delta) : Point :=
  let d := denominator p.r delta
  ⟨p.r / d, p.x / d, p.a - delta * p.x ^ 2 / d⟩

/-- The downdate denominator is the reciprocal of the positive increase denominator. -/
def Point.cycle (p : Point) (up : 0 < denominator p.r 1) : Point :=
  (p.step 1 up).step (-1) (reversal_decrease_positive up)

private theorem Point.step_congr {p q : Point} {delta : ℚ} (equal : p = q)
    (hp : 0 < denominator p.r delta) (hq : 0 < denominator q.r delta) :
    p.step delta hp = q.step delta hq := by
  subst q
  rfl

theorem point_increase (x a : ℚ) :
    (Point.mk (1 / 2) x a).step 1 half_increase_positive =
      ⟨1 / 3, (2 / 3) * x, a - (2 / 3) * x ^ 2⟩ := by
  simp only [Point.step, denominator, Point.mk.injEq]
  exact ⟨by norm_num, by ring, by ring⟩

theorem point_decrease (x a : ℚ) :
    (Point.mk (1 / 3) ((2 / 3) * x) a).step (-1) third_decrease_positive =
      ⟨1 / 2, x, a + (2 / 3) * x ^ 2⟩ := by
  simp only [Point.step, denominator, Point.mk.injEq]
  exact ⟨by norm_num, by ring, by ring⟩

theorem point_cycle_denominators (x a : ℚ) :
    denominator (Point.mk (1 / 2) x a).r 1 = 3 / 2 ∧
    denominator ((Point.mk (1 / 2) x a).step 1 half_increase_positive).r (-1) = 2 / 3 := by
  rw [point_increase]
  norm_num [denominator]

theorem point_reversal (x a : ℚ) :
    (Point.mk (1 / 2) x a).cycle half_increase_positive = ⟨1 / 2, x, a⟩ := by
  calc
    _ = (Point.mk (1 / 3) ((2 / 3) * x) (a - (2 / 3) * x ^ 2)).step (-1)
        third_decrease_positive := Point.step_congr (point_increase x a) _ _
    _ = _ := by rw [point_decrease, sub_add_cancel]

def anchor : Point := ⟨1 / 2, 1 / 6, 1 / 2⟩

private theorem point_cycle_fixed_of_half {p : Point} (half : p.r = 1 / 2)
    (up : 0 < denominator p.r 1) : p.cycle up = p := by
  obtain ⟨r, x, a⟩ := p
  change r = 1 / 2 at half
  subst r
  exact point_reversal x a

private def pointCycleAtHalf (p : {p : Point // p.r = 1 / 2}) : {p : Point // p.r = 1 / 2} :=
  let up := half_increase_positive_of_eq p.2
  ⟨p.1.cycle up, (congrArg Point.r (point_cycle_fixed_of_half p.2 up)).trans p.2⟩

def pointHistory (n : ℕ) : Point := ((pointCycleAtHalf^[n]) ⟨anchor, rfl⟩).1

theorem point_history (n : ℕ) : pointHistory n = anchor := by
  have fixed : pointCycleAtHalf ⟨anchor, rfl⟩ = ⟨anchor, rfl⟩ :=
    Subtype.ext (point_reversal (1 / 6) (1 / 2))
  exact congrArg Subtype.val (Function.iterate_fixed fixed n)

/-- Heat on the selected unedited edge for the frozen unit current and half-slot weight. -/
def heat (a : ℚ) : ℚ := (1 - a) ^ 2 / 2

theorem anchor_heat : heat anchor.a = 1 / 8 := by norm_num [heat, anchor]

theorem point_history_heat (n : ℕ) : heat (pointHistory n).a = 1 / 8 := by
  rw [point_history, anchor_heat]

namespace FourVertex

open Matrix ConductanceUpdateAlgebra

/-- Edges `(0,1), (2,3), (0,2), (1,3), (0,3), (1,2)` with increasing orientations.
Vertex `3` is grounded, edge `0` is monitored and edge `1` is edited. -/
def incidence : Matrix (Fin 3) (Fin 6) ℚ :=
  !![-1, 0, -1, 0, -1, 0; 1, 0, 0, -1, 0, -1; 0, -1, 1, 0, 0, 1]

/-- The two cross matchings have conductances `2` and `1/2`. Only edge `1` varies. -/
def conductance (c : ℚ) : Fin 6 → ℚ := ![1, c, 2, 2, 1 / 2, 1 / 2]

def frozenCurrent : Fin 6 → ℚ := Pi.single 0 1

def demand : Fin 3 → ℚ := incidence *ᵥ frozenCurrent

def grounded (c : ℚ) : Matrix (Fin 3) (Fin 3) ℚ := incidence * diagonal (conductance c) * incidenceᵀ

/-- The signed probe columns for `a` and `s`, in that order. -/
def probes : Matrix (Fin 3) (Fin 2) ℚ := incidence.submatrix id (Fin.castLE (by decide))

def editedColumn : Matrix (Fin 3) (Fin 1) ℚ := probes.submatrix id (fun _ => 1)

noncomputable def monitorTransfer (c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  transfer (grounded c) probes probes

noncomputable def transferPoint (c : ℚ) : Point :=
  let t := monitorTransfer c
  ⟨t 1 1, t 0 1, t 0 0⟩

theorem transfer_point_eq_full (c : ℚ) :
    let t := transfer (grounded c) incidence incidence
    transferPoint c = ⟨t 1 1, t 0 1, t 0 0⟩ := rfl

theorem conductance_positive {c : ℚ} (hc : 0 < c) (e : Fin 6) : 0 < conductance c e := by
  fin_cases e <;> norm_num [conductance, Matrix.cons_val, hc]

private theorem grounded_entries (c : ℚ) :
    grounded c = !![7 / 2, -1, -2; -1, 7 / 2, -1 / 2; -2, -1 / 2, c + 5 / 2] := by
  ext i j
  rw [grounded, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [incidence, conductance, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem grounded_isUnit {c : ℚ} (hc : 0 < c) : IsUnit (grounded c) := by
  have determinant : (grounded c).det = (45 / 4) * (c + 1) := by
    rw [grounded_entries, Matrix.det_fin_three]
    norm_num [Matrix.cons_val_two]
    ring
  rw [Matrix.isUnit_iff_isUnit_det, determinant, isUnit_iff_ne_zero]
  exact (mul_pos (by norm_num) (add_pos hc zero_lt_one)).ne'

private theorem probes_entries : probes = !![-1, 0; 1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem editedColumn_entries : editedColumn = !![0; 0; -1] := by
  rw [editedColumn, probes_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem updated_eq_grounded (c delta : ℚ) :
    updated (grounded c) editedColumn !![delta] = grounded (c + delta) := by
  rw [updated, grounded_entries c, grounded_entries (c + delta), editedColumn_entries]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two]
  ring

private theorem anchor_right_inverse :
    grounded 1 * !![8 / 15, 1 / 5, 1 / 3; 1 / 5, 11 / 30, 1 / 6; 1 / 3, 1 / 6, 1 / 2] = 1 := by
  rw [grounded_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, Matrix.cons_val_two]

theorem anchor_transfer : monitorTransfer 1 = !![1 / 2, 1 / 6; 1 / 6, 1 / 2] := by
  rw [monitorTransfer, transfer, inv_eq_right_inv anchor_right_inverse, probes_entries]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_two]

theorem anchor_transferPoint : transferPoint 1 = anchor := by
  unfold transferPoint
  rw [anchor_transfer]
  rfl

private theorem transfer_reciprocity (c : ℚ) : monitorTransfer c 1 0 = monitorTransfer c 0 1 := by
  have symmetric : (grounded c)ᵀ = grounded c := by simp [grounded, Matrix.mul_assoc]
  have transferSymmetric : (monitorTransfer c)ᵀ = monitorTransfer c := by
    simp [monitorTransfer, transfer, transpose_nonsing_inv, symmetric, Matrix.mul_assoc]
  exact congrArg (fun t : Matrix (Fin 2) (Fin 2) ℚ => t 0 1) transferSymmetric

private theorem scalar_inverse_entry (m : Matrix (Fin 1) (Fin 1) ℚ) :
    m⁻¹ 0 0 = (m 0 0)⁻¹ := by
  simpa only [Matrix.det_fin_one, Ring.inverse_eq_inv] using Matrix.det_nonsing_inv m

private theorem transfer_point_update {c delta : ℚ} (oldPositive : 0 < c)
    (newPositive : 0 < c + delta) (nonzero : delta ≠ 0)
    (positive : 0 < denominator (transferPoint c).r delta) :
    transferPoint (c + delta) = (transferPoint c).step delta positive := by
  let d : Matrix (Fin 1) (Fin 1) ℚ := !![delta]
  let k := smallMatrix (grounded c) editedColumn d
  let t := monitorTransfer c
  have oldUnit := grounded_isUnit oldPositive
  have newUnit : IsUnit (updated (grounded c) editedColumn d) := by
    rw [updated_eq_grounded]
    exact grounded_isUnit newPositive
  have editUnit : IsUnit d := by
    simpa only [d, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one_of, isUnit_iff_ne_zero]
      using nonzero
  have smallEntry : k 0 0 = denominator (t 1 1) delta / delta := by
    simp only [k, smallMatrix, Matrix.add_apply, scalar_inverse_entry]
    change delta⁻¹ + t 1 1 = denominator (t 1 1) delta / delta
    apply (eq_div_iff nonzero).2
    rw [add_mul, inv_mul_cancel₀ nonzero]
    unfold denominator
    ring
  have denominatorNonzero : denominator (t 1 1) delta ≠ 0 := positive.ne'
  have scalarInverse : k⁻¹ 0 0 = delta / denominator (t 1 1) delta := by
    rw [scalar_inverse_entry, smallEntry, inv_div]
  have entries (i j : Fin 2) :
      monitorTransfer (c + delta) i j = t i j - t i 1 *
        (delta / denominator (t 1 1) delta) * t 1 j := by
    have update := updated_transfer oldUnit newUnit editUnit probes probes
    rw [updated_eq_grounded] at update
    have entry := congrArg (fun v : Matrix (Fin 2) (Fin 2) ℚ => v i j) update
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one] at entry
    change monitorTransfer (c + delta) i j = t i j - t i 1 * (k⁻¹ 0 0) * t 1 j at entry
    rwa [scalarInverse] at entry
  have scaled (x : ℚ) :
      x - x * (delta / denominator (t 1 1) delta) * t 1 1 = x / denominator (t 1 1) delta := by
    let den := denominator (t 1 1) delta
    change x - x * (delta / den) * t 1 1 = x / den
    apply (eq_div_iff denominatorNonzero).2
    calc
      _ = x * den - x * ((delta / den) * den) * t 1 1 := by ring
      _ = x := by
        rw [div_mul_cancel₀ _ denominatorNonzero]
        dsimp [den, denominator]
        ring
  change Point.mk (monitorTransfer (c + delta) 1 1) (monitorTransfer (c + delta) 0 1)
      (monitorTransfer (c + delta) 0 0) = (Point.mk (t 1 1) (t 0 1) (t 0 0)).step delta positive
  simp only [Point.step, Point.mk.injEq]
  refine ⟨(entries 1 1).trans (scaled _), (entries 0 1).trans (scaled _), ?_⟩
  have reciprocal : t 1 0 = t 0 1 := transfer_reciprocity c
  rw [entries 0 0, reciprocal]
  ring

theorem transfer_edited_diagonal {c : ℚ} (hc : 0 < c) : (transferPoint c).r = 1 / (c + 1) := by
  by_cases isAnchor : c = 1
  · rw [isAnchor, anchor_transferPoint]
    norm_num [anchor]
  have material : (1 : ℚ) + (c - 1) = c := by ring
  have anchorDenominator : denominator (transferPoint 1).r (c - 1) = (c + 1) / 2 := by
    rw [anchor_transferPoint]
    simp only [anchor, denominator]
    ring
  have positive : 0 < denominator (transferPoint 1).r (c - 1) := by
    rw [anchorDenominator]
    exact div_pos (add_pos hc zero_lt_one) (by norm_num)
  have step := transfer_point_update (c := 1) (delta := c - 1) (by norm_num)
    (by rwa [material]) (sub_ne_zero.mpr isAnchor) positive
  rw [material] at step
  rw [step]
  change (transferPoint 1).r / denominator (transferPoint 1).r (c - 1) = 1 / (c + 1)
  rw [anchorDenominator, anchor_transferPoint]
  change (1 / 2 : ℚ) / ((c + 1) / 2) = 1 / (c + 1)
  rw [div_eq_mul_inv (1 / 2 : ℚ) ((c + 1) / 2), inv_div]
  ring

theorem transfer_denominator_positive {c delta : ℚ} (oldPositive : 0 < c)
    (newPositive : 0 < c + delta) : 0 < denominator (transferPoint c).r delta := by
  have positive : 0 < c + 1 := add_pos oldPositive zero_lt_one
  have ratio : denominator (1 / (c + 1)) delta = (c + delta + 1) / (c + 1) := by
    apply (eq_div_iff positive.ne').2
    change (1 + delta * (1 / (c + 1))) * (c + 1) = c + delta + 1
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ positive.ne', mul_one]
    ring
  rw [transfer_edited_diagonal oldPositive, ratio]
  exact div_pos (add_pos newPositive zero_lt_one) positive

/-- The one-column transfer update gives a checked scalar step on the grounded fixture. -/
theorem transfer_point_step {c delta : ℚ} (oldPositive : 0 < c) (newPositive : 0 < c + delta)
    (nonzero : delta ≠ 0) :
    transferPoint (c + delta) = (transferPoint c).step delta
      (transfer_denominator_positive oldPositive newPositive) :=
  transfer_point_update oldPositive newPositive nonzero
    (transfer_denominator_positive oldPositive newPositive)

def materialCycle (c : ℚ) : ℚ := (c + 1) + (-1)

theorem transfer_point_cycle {c : ℚ} (hc : 0 < c) :
    transferPoint (materialCycle c) = (transferPoint c).cycle
      (transfer_denominator_positive hc (add_pos hc zero_lt_one)) := by
  have increased : 0 < c + 1 := add_pos hc zero_lt_one
  have returned : 0 < (c + 1) + (-1) := by simpa using hc
  have first := transfer_point_step hc increased (by norm_num : (1 : ℚ) ≠ 0)
  have second := transfer_point_step increased returned (by norm_num : (-1 : ℚ) ≠ 0)
  rw [materialCycle, second]
  unfold Point.cycle
  exact Point.step_congr first _ _

def materialHistory (n : ℕ) : ℚ := (materialCycle^[n]) 1

theorem material_history (n : ℕ) : materialHistory n = 1 :=
  Function.iterate_fixed (by norm_num [materialCycle] : materialCycle 1 = 1) n

theorem transfer_point_history (n : ℕ) : transferPoint (materialHistory n) = pointHistory n := by
  rw [material_history, point_history, anchor_transferPoint]

/-- The unit current on `a` supplies its own signed probe as the demand. -/
theorem frozen_drops (c : ℚ) :
    signedDrop (grounded c) incidence demand 0 = (transferPoint c).a ∧
    signedDrop (grounded c) incidence demand 1 = (transferPoint c).x := by
  rw [demand, ← transfer_action]
  simp only [frozenCurrent, mulVec_single_one]
  exact ⟨rfl, transfer_reciprocity c⟩

noncomputable def correctedCurrent (c : ℚ) : Fin 6 → ℚ :=
  frozenCurrent - diagonal (conductance c) *ᵥ signedDrop (grounded c) incidence demand

/-- The selected edge contributes one half-slot over one unit of time. -/
noncomputable def selectedHeat (c : ℚ) : ℚ :=
  1 * (1 / 2) * (correctedCurrent c 0) ^ 2 / conductance c 0

theorem selected_heat_eq_heat (c : ℚ) : selectedHeat c = heat (transferPoint c).a := by
  simp only [selectedHeat, correctedCurrent, Pi.sub_apply, mulVec_diagonal, (frozen_drops c).1]
  norm_num [frozenCurrent, conductance, heat]
  ring

theorem selected_heat_history (n : ℕ) : selectedHeat (materialHistory n) = 1 / 8 := by
  rw [selected_heat_eq_heat, transfer_point_history, point_history_heat]

private def reversedOrientation : Matrix (Fin 6) (Fin 6) ℚ := diagonal ![1, -1, 1, 1, 1, 1]

/-- Reverse only the edited edge `s`, leaving the frozen unit current on `a`. -/
def reversedIncidence : Matrix (Fin 3) (Fin 6) ℚ := incidence * reversedOrientation

def reversedGrounded (c : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  reversedIncidence * diagonal (conductance c) * reversedIncidenceᵀ

theorem reversed_grounded (c : ℚ) : reversedGrounded c = grounded c := by
  have material : reversedOrientation * diagonal (conductance c) * reversedOrientationᵀ =
      diagonal (conductance c) := by
    simp only [reversedOrientation, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [Matrix.cons_val]
  calc
    reversedGrounded c = incidence * (reversedOrientation * diagonal (conductance c) *
        reversedOrientationᵀ) * incidenceᵀ := by
      simp [reversedGrounded, reversedIncidence, Matrix.mul_assoc]
    _ = grounded c := by rw [material, grounded]

theorem reversed_demand : reversedIncidence *ᵥ frozenCurrent = demand := by
  rw [reversedIncidence, ← mulVec_mulVec, demand, frozenCurrent]
  norm_num [reversedOrientation, diagonal_mulVec_single]

noncomputable def reversedTransferPoint (c : ℚ) : Point :=
  let t := transfer (reversedGrounded c) reversedIncidence reversedIncidence
  ⟨t 1 1, t 0 1, t 0 0⟩

theorem reversed_transfer_point (c : ℚ) :
    reversedTransferPoint c = ⟨(transferPoint c).r, -(transferPoint c).x, (transferPoint c).a⟩ := by
  have flipped : transfer (grounded c) reversedIncidence reversedIncidence =
      reversedOrientation * transfer (grounded c) incidence incidence * reversedOrientation := by
    simp [reversedIncidence, transfer, reversedOrientation, Matrix.mul_assoc]
  simp [reversedTransferPoint, reversed_grounded, flipped, transfer_point_eq_full, reversedOrientation]

theorem reversed_transfer_denominator_positive {c delta : ℚ} (oldPositive : 0 < c)
    (newPositive : 0 < c + delta) : 0 < denominator (reversedTransferPoint c).r delta := by
  rw [reversed_transfer_point]
  exact transfer_denominator_positive oldPositive newPositive

theorem reversed_transfer_point_step {c delta : ℚ} (oldPositive : 0 < c)
    (newPositive : 0 < c + delta) (nonzero : delta ≠ 0) :
    reversedTransferPoint (c + delta) = (reversedTransferPoint c).step delta
      (reversed_transfer_denominator_positive oldPositive newPositive) := by
  simp only [Point.step]
  rw [reversed_transfer_point, transfer_point_step oldPositive newPositive nonzero,
    reversed_transfer_point c]
  simp [Point.step, neg_div]

end FourVertex

structure Endpoints where
  lower : ℚ
  upper : ℚ

def Endpoints.closed (i : Endpoints) : Set ℚ := Set.Icc i.lower i.upper

def Endpoints.add (i j : Endpoints) : Endpoints := ⟨i.lower + j.lower, i.upper + j.upper⟩

def Endpoints.sub (i j : Endpoints) : Endpoints := ⟨i.lower - j.upper, i.upper - j.lower⟩

/-- Division of both endpoints by a positive scalar. -/
def Endpoints.divPositive (i : Endpoints) (d : ℚ) (_positive : 0 < d) : Endpoints :=
  ⟨i.lower / d, i.upper / d⟩

/-- The square's minimum occurs at the point nearest zero and its maximum at an endpoint. -/
def Endpoints.square (i : Endpoints) : Endpoints :=
  ⟨if 0 ≤ i.lower then i.lower ^ 2 else if i.upper ≤ 0 then i.upper ^ 2 else 0,
    max (i.lower ^ 2) (i.upper ^ 2)⟩

private theorem sq_le_sq_of_nonpos {x y : ℚ} (hxy : x ≤ y) (hy : y ≤ 0) : y ^ 2 ≤ x ^ 2 := by
  have bound := (sq_le_sq₀ (neg_nonneg.mpr hy) (neg_nonneg.mpr (hxy.trans hy))).mpr (neg_le_neg hxy)
  simpa only [neg_sq] using bound

theorem Endpoints.square_encloses {i : Endpoints} {x : ℚ} (hx : x ∈ i.closed) :
    x ^ 2 ∈ i.square.closed := by
  constructor
  · change (if 0 ≤ i.lower then i.lower ^ 2 else if i.upper ≤ 0 then i.upper ^ 2 else 0) ≤ x ^ 2
    by_cases lower : 0 ≤ i.lower
    · rw [if_pos lower]
      exact (sq_le_sq₀ lower (lower.trans hx.1)).mpr hx.1
    · rw [if_neg lower]
      by_cases upper : i.upper ≤ 0
      · rw [if_pos upper]
        exact sq_le_sq_of_nonpos hx.2 upper
      · rw [if_neg upper]
        exact sq_nonneg x
  · change x ^ 2 ≤ max (i.lower ^ 2) (i.upper ^ 2)
    by_cases nonneg : 0 ≤ x
    · exact ((sq_le_sq₀ nonneg (nonneg.trans hx.2)).mpr hx.2).trans (le_max_right _ _)
    · exact (sq_le_sq_of_nonpos hx.1 (le_of_not_ge nonneg)).trans (le_max_left _ _)

/-- Both square endpoints are attained on every ordered input interval. -/
theorem Endpoints.square_endpoints_attained (i : Endpoints) (order : i.lower ≤ i.upper) :
    (∃ x ∈ i.closed, x ^ 2 = i.square.lower) ∧ (∃ x ∈ i.closed, x ^ 2 = i.square.upper) := by
  constructor
  · by_cases lower : 0 ≤ i.lower
    · exact ⟨i.lower, ⟨le_rfl, order⟩, by simp [Endpoints.square, lower]⟩
    · by_cases upper : i.upper ≤ 0
      · exact ⟨i.upper, ⟨order, le_rfl⟩, by simp [Endpoints.square, lower, upper]⟩
      · exact ⟨0, ⟨le_of_not_ge lower, le_of_not_ge upper⟩, by simp [Endpoints.square, lower, upper]⟩
  · rcases le_total (i.lower ^ 2) (i.upper ^ 2) with ordered | ordered
    · exact ⟨i.upper, ⟨order, le_rfl⟩, by simp [Endpoints.square, max_eq_right ordered]⟩
    · exact ⟨i.lower, ⟨le_rfl, order⟩, by simp [Endpoints.square, max_eq_left ordered]⟩

private theorem Endpoints.add_encloses {i j : Endpoints} {x y : ℚ}
    (hx : x ∈ i.closed) (hy : y ∈ j.closed) : x + y ∈ (i.add j).closed :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem Endpoints.sub_encloses {i j : Endpoints} {x y : ℚ}
    (hx : x ∈ i.closed) (hy : y ∈ j.closed) : x - y ∈ (i.sub j).closed :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem Endpoints.divPositive_encloses {i : Endpoints} {x d : ℚ}
    (hd : 0 < d) (hx : x ∈ i.closed) : x / d ∈ (i.divPositive d hd).closed :=
  ⟨div_le_div_of_nonneg_right hx.1 hd.le, div_le_div_of_nonneg_right hx.2 hd.le⟩

structure EndpointState where
  r : ℚ
  x : Endpoints
  a : Endpoints

def EndpointState.Encloses (b : EndpointState) (p : Point) : Prop :=
  p.r = b.r ∧ p.x ∈ b.x.closed ∧ p.a ∈ b.a.closed

def EndpointState.increase (p : EndpointState) (positive : 0 < denominator p.r 1) : EndpointState :=
  let d := denominator p.r 1
  ⟨p.r / d, p.x.divPositive d positive, p.a.sub (p.x.square.divPositive d positive)⟩

def EndpointState.decrease (p : EndpointState) (positive : 0 < denominator p.r (-1)) : EndpointState :=
  let d := denominator p.r (-1)
  ⟨p.r / d, p.x.divPositive d positive, p.a.add (p.x.square.divPositive d positive)⟩

/-- A positive increase denominator gives a positive denominator for the reversing downdate. -/
def EndpointState.cycle (p : EndpointState) (up : 0 < denominator p.r 1) : EndpointState :=
  (p.increase up).decrease (reversal_decrease_positive up)

private theorem EndpointState.decrease_congr {p q : EndpointState} (equal : p = q)
    (hp : 0 < denominator p.r (-1)) (hq : 0 < denominator q.r (-1)) :
    p.decrease hp = q.decrease hq := by
  subst q
  rfl

theorem EndpointState.increase_encloses {b : EndpointState} {p : Point}
    (inside : b.Encloses p) (hd : 0 < denominator b.r 1) :
    (b.increase hd).Encloses (p.step 1 (by rwa [inside.1])) := by
  obtain ⟨hr, hx, ha⟩ := inside
  have correction := Endpoints.divPositive_encloses hd (Endpoints.square_encloses hx)
  refine ⟨?_, ?_, ?_⟩
  · simp only [increase, Point.step, hr]
  · simpa only [increase, Point.step, hr] using Endpoints.divPositive_encloses hd hx
  · simpa only [increase, Point.step, hr, one_mul] using Endpoints.sub_encloses ha correction

theorem EndpointState.decrease_encloses {b : EndpointState} {p : Point}
    (inside : b.Encloses p) (hd : 0 < denominator b.r (-1)) :
    (b.decrease hd).Encloses (p.step (-1) (by rwa [inside.1])) := by
  obtain ⟨hr, hx, ha⟩ := inside
  have correction := Endpoints.divPositive_encloses hd (Endpoints.square_encloses hx)
  refine ⟨?_, ?_, ?_⟩
  · simp only [decrease, Point.step, hr]
  · simpa only [decrease, Point.step, hr] using Endpoints.divPositive_encloses hd hx
  · simpa only [decrease, Point.step, hr, neg_one_mul, neg_div, sub_neg_eq_add] using
      Endpoints.add_encloses ha correction

def reversedAnchorBox : EndpointState := ⟨1 / 2, ⟨-43 / 256, -42 / 256⟩, ⟨1 / 2, 1 / 2⟩⟩

theorem reversed_anchor_enclosed : reversedAnchorBox.Encloses (FourVertex.reversedTransferPoint 1) := by
  rw [FourVertex.reversed_transfer_point, FourVertex.anchor_transferPoint]
  norm_num [reversedAnchorBox, EndpointState.Encloses, anchor, Endpoints.closed]

theorem reversed_anchor_increase :
    (reversedAnchorBox.increase half_increase_positive).a = ⟨47303 / 98304, 47388 / 98304⟩ ∧
    (FourVertex.reversedTransferPoint 2).a = 13 / 27 ∧
    (reversedAnchorBox.increase half_increase_positive).Encloses (FourVertex.reversedTransferPoint 2) := by
  have step := FourVertex.reversed_transfer_point_step (c := 1) (delta := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have stepAtTwo := (congrArg FourVertex.reversedTransferPoint (show (2 : ℚ) = 1 + 1 by norm_num)).trans step
  refine ⟨?_, ?_, ?_⟩
  · norm_num [reversedAnchorBox, EndpointState.increase, denominator, Endpoints.square,
      Endpoints.divPositive, Endpoints.sub, max_def]
  · rw [stepAtTwo]
    simp only [Point.step]
    rw [FourVertex.reversed_transfer_point, FourVertex.anchor_transferPoint]
    norm_num [anchor, denominator]
  · rw [stepAtTwo]
    exact EndpointState.increase_encloses reversed_anchor_enclosed half_increase_positive

theorem crossing_zero_increase :
    ((EndpointState.mk (1 / 2) ⟨-1 / 4, 1 / 8⟩ ⟨1 / 2, 1 / 2⟩).increase
      half_increase_positive).a = ⟨11 / 24, 1 / 2⟩ := by
  norm_num [EndpointState.increase, denominator, Endpoints.square, Endpoints.divPositive,
    Endpoints.sub, max_def]

def crossBox : Endpoints := ⟨42 / 256, 43 / 256⟩

theorem anchor_cross_strict : crossBox.lower < anchor.x ∧ anchor.x < crossBox.upper := by
  norm_num [crossBox, anchor]

private theorem three_halves_positive : (0 : ℚ) < 3 / 2 := by norm_num

def correctionBox : Endpoints := crossBox.square.divPositive (3 / 2) three_halves_positive

def radiusIncrement : ℚ := 85 / 98304

theorem correction_width : correctionBox.upper - correctionBox.lower = radiusIncrement := by
  norm_num [correctionBox, crossBox, Endpoints.square, Endpoints.divPositive, max_def, radiusIncrement]

theorem endpoint_increase (a : Endpoints) :
    (EndpointState.mk (1 / 2) crossBox a).increase half_increase_positive =
      ⟨1 / 3, crossBox.divPositive (3 / 2) three_halves_positive, a.sub correctionBox⟩ := by
  norm_num [EndpointState.increase, denominator, correctionBox]

theorem endpoint_decrease (a : Endpoints) :
    (EndpointState.mk (1 / 3) (crossBox.divPositive (3 / 2) three_halves_positive) a).decrease
      third_decrease_positive =
      ⟨1 / 2, crossBox, a.add correctionBox⟩ := by
  norm_num [EndpointState.decrease, denominator, correctionBox, crossBox,
    Endpoints.divPositive, Endpoints.square, max_def]

/-- The second step uses the same correction range as a fresh interval. -/
theorem endpoint_cycle (a : Endpoints) :
    (EndpointState.mk (1 / 2) crossBox a).cycle half_increase_positive =
      ⟨1 / 2, crossBox, ⟨a.lower - radiusIncrement, a.upper + radiusIncrement⟩⟩ := by
  calc
    _ = (EndpointState.mk (1 / 3) (crossBox.divPositive (3 / 2) three_halves_positive)
        (a.sub correctionBox)).decrease third_decrease_positive :=
      EndpointState.decrease_congr (endpoint_increase a) _ _
    _ = _ := by
      rw [endpoint_decrease]
      simp only [Endpoints.sub, Endpoints.add, EndpointState.mk.injEq, Endpoints.mk.injEq, true_and]
      rw [← correction_width]
      exact ⟨by ring, by ring⟩

def endpointAnchor : EndpointState := ⟨1 / 2, crossBox, ⟨1 / 2, 1 / 2⟩⟩

private theorem endpoint_cycle_of_anchor {b : EndpointState} (r : b.r = 1 / 2) (x : b.x = crossBox)
    (up : 0 < denominator b.r 1) :
    b.cycle up = ⟨1 / 2, crossBox,
      ⟨b.a.lower - radiusIncrement, b.a.upper + radiusIncrement⟩⟩ := by
  obtain ⟨radius, cross, a⟩ := b
  change radius = 1 / 2 at r
  change cross = crossBox at x
  subst radius
  subst cross
  exact endpoint_cycle a

private def endpointCycleAtAnchor (b : {b : EndpointState // b.r = 1 / 2 ∧ b.x = crossBox}) :
    {b : EndpointState // b.r = 1 / 2 ∧ b.x = crossBox} :=
  let up := half_increase_positive_of_eq b.2.1
  ⟨b.1.cycle up, by rw [endpoint_cycle_of_anchor b.2.1 b.2.2 up]; exact ⟨rfl, rfl⟩⟩

private def endpointTrajectory (n : ℕ) : {b : EndpointState // b.r = 1 / 2 ∧ b.x = crossBox} :=
  (endpointCycleAtAnchor^[n]) ⟨endpointAnchor, ⟨rfl, rfl⟩⟩

def endpointHistory (n : ℕ) : EndpointState := (endpointTrajectory n).1

private theorem endpoint_history_succ (n : ℕ) :
    endpointHistory n.succ = ⟨1 / 2, crossBox,
      ⟨(endpointHistory n).a.lower - radiusIncrement, (endpointHistory n).a.upper + radiusIncrement⟩⟩ := by
  change ((endpointCycleAtAnchor^[n.succ]) ⟨endpointAnchor, ⟨rfl, rfl⟩⟩).1 = _
  rw [Function.iterate_succ_apply']
  change (endpointCycleAtAnchor (endpointTrajectory n)).1 = _
  exact endpoint_cycle_of_anchor (endpointTrajectory n).2.1 (endpointTrajectory n).2.2 _

theorem endpoint_history (n : ℕ) :
    endpointHistory n = ⟨1 / 2, crossBox,
      ⟨1 / 2 - (n : ℚ) * radiusIncrement, 1 / 2 + (n : ℚ) * radiusIncrement⟩⟩ := by
  induction n with
  | zero => simp [endpointHistory, endpointTrajectory, endpointAnchor]
  | succ n ih =>
    rw [endpoint_history_succ, ih]
    simp only [EndpointState.mk.injEq, Endpoints.mk.injEq, Nat.cast_succ, true_and]
    exact ⟨by ring, by ring⟩

theorem endpoint_cycle_denominators (n : ℕ) :
    let r := (endpointHistory n).r
    denominator r 1 = 3 / 2 ∧ denominator (r / denominator r 1) (-1) = 2 / 3 := by
  rw [endpoint_history]
  norm_num [denominator]

theorem endpoint_history_encloses_point (n : ℕ) :
    (pointHistory n).r = (endpointHistory n).r ∧
    (pointHistory n).x ∈ (endpointHistory n).x.closed ∧
    (pointHistory n).a ∈ (endpointHistory n).a.closed := by
  rw [point_history, endpoint_history]
  have spread : 0 ≤ (n : ℚ) * radiusIncrement :=
    mul_nonneg (Nat.cast_nonneg _) (by norm_num [radiusIncrement])
  exact ⟨rfl, ⟨anchor_cross_strict.1.le, anchor_cross_strict.2.le⟩,
    ⟨sub_le_self _ spread, le_add_of_nonneg_right spread⟩⟩

theorem endpoint_history_nested {m n : ℕ} (order : m ≤ n) :
    (endpointHistory m).a.closed ⊆ (endpointHistory n).a.closed := by
  rw [endpoint_history m, endpoint_history n]
  intro a ha
  have spread : (m : ℚ) * radiusIncrement ≤ (n : ℚ) * radiusIncrement :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr order) (by norm_num [radiusIncrement])
  exact ⟨(sub_le_sub_left spread (1 / 2)).trans ha.1, ha.2.trans (add_le_add_right spread _)⟩

/-- Enclose the heat by squaring the signed residual current interval and halving it. -/
def Endpoints.heatRange (i : Endpoints) : Endpoints :=
  ((Endpoints.mk 1 1).sub i).square.divPositive 2 (by norm_num)

theorem Endpoints.heatRange_encloses {i : Endpoints} {a : ℚ}
    (ha : a ∈ i.closed) : heat a ∈ i.heatRange.closed := by
  have unit : (1 : ℚ) ∈ (Endpoints.mk 1 1).closed := ⟨le_rfl, le_rfl⟩
  exact Endpoints.divPositive_encloses (by norm_num)
    (Endpoints.square_encloses (Endpoints.sub_encloses unit ha))

theorem heat_range_signed_regression :
    (Endpoints.mk 2 3).heatRange = ⟨1 / 2, 2⟩ ∧
    (Endpoints.mk (1 / 2) 2).heatRange = ⟨0, 1 / 2⟩ := by
  norm_num [Endpoints.heatRange, Endpoints.sub, Endpoints.square, Endpoints.divPositive, max_def]

theorem endpoint_heatRange_encloses {n : ℕ} {a : ℚ}
    (ha : a ∈ (endpointHistory n).a.closed) : heat a ∈ (endpointHistory n).a.heatRange.closed :=
  Endpoints.heatRange_encloses ha

/-- The request `[0, 13/100]` contains the full heat enclosure with strict clearance. -/
theorem heat_pair_eleven :
    0 < (endpointHistory 11).a.heatRange.lower ∧
    (endpointHistory 11).a.heatRange.upper < 13 / 100 := by
  rw [endpoint_history]
  norm_num [Endpoints.heatRange, Endpoints.sub, Endpoints.square, Endpoints.divPositive,
    max_def, radiusIncrement]

theorem heat_request_through_eleven {n : ℕ} (hn : n ≤ 11) :
    Set.MapsTo heat (endpointHistory n).a.closed (Set.Ioo 0 (13 / 100)) := by
  intro a ha
  have bounds := endpoint_heatRange_encloses (endpoint_history_nested hn ha)
  exact ⟨heat_pair_eleven.1.trans_le bounds.1, bounds.2.trans_lt heat_pair_eleven.2⟩

/-- The pair-12 heat enclosure crosses the upper request boundary strictly. -/
theorem heat_pair_twelve :
    0 < (endpointHistory 12).a.heatRange.lower ∧
    (endpointHistory 12).a.heatRange.lower < 13 / 100 ∧
    (13 / 100 : ℚ) < (endpointHistory 12).a.heatRange.upper := by
  rw [endpoint_history]
  norm_num [Endpoints.heatRange, Endpoints.sub, Endpoints.square, Endpoints.divPositive,
    max_def, radiusIncrement]

/-- At pair 12 the exact graph heat still meets the request and its enclosure crosses the ceiling. -/
theorem graph_heat_pair_twelve :
    FourVertex.selectedHeat (FourVertex.materialHistory 12) ∈ Set.Icc 0 (13 / 100) ∧
    FourVertex.selectedHeat (FourVertex.materialHistory 12) ∈ (endpointHistory 12).a.heatRange.closed ∧
    (13 / 100 : ℚ) < (endpointHistory 12).a.heatRange.upper := by
  refine ⟨?_, ?_, heat_pair_twelve.2.2⟩
  · rw [FourVertex.selected_heat_history]
    exact ⟨by norm_num, by norm_num⟩
  · rw [FourVertex.selected_heat_eq_heat, FourVertex.transfer_point_history]
    exact endpoint_heatRange_encloses (endpoint_history_encloses_point 12).2.2

theorem heat_pair_twelve_unresolved :
    (∃ a ∈ (endpointHistory 12).a.closed, heat a ∈ Set.Icc 0 (13 / 100)) ∧
    (∃ a ∈ (endpointHistory 12).a.closed, (13 / 100 : ℚ) < heat a) := by
  constructor
  · refine ⟨(pointHistory 12).a, (endpoint_history_encloses_point 12).2.2, ?_⟩
    rw [point_history_heat]
    exact ⟨by norm_num, by norm_num⟩
  · refine ⟨(endpointHistory 12).a.lower, ?_, ?_⟩
    · rw [endpoint_history]
      exact ⟨le_rfl, by norm_num [radiusIncrement]⟩
    · rw [endpoint_history]
      norm_num [heat, radiusIncrement]

/-- Every checked word can agree while an omitted positive conductance is different. -/
theorem omitted_edge_agreement_counterexample {Edge : Type*} [DecidableEq Edge]
    (listed : List Edge) {missing : Edge} (omitted : missing ∉ listed)
    (material : Edge → ℚ) (positive : ∀ e, 0 < material e) :
    ∃ other : Edge → ℚ, (∀ e, 0 < other e) ∧
      (∀ e ∈ listed, other e = material e) ∧ material missing < other missing := by
  refine ⟨fun e => if e = missing then material e + 1 else material e, ?_, ?_, ?_⟩
  · intro e
    change 0 < (if e = missing then material e + 1 else material e)
    split
    · exact (positive e).trans (lt_add_of_pos_right _ (by norm_num))
    · exact positive e
  · intro e he
    have different : e ≠ missing := by
      rintro rfl
      exact omitted he
    exact if_neg different
  · simp

/-- info: 'Mhd.ConductanceUpdateHistory.downdate_guard_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downdate_guard_iff

/-- info: 'Mhd.ConductanceUpdateHistory.downdate_guard_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms downdate_guard_regression

/-- info: 'Mhd.ConductanceUpdateHistory.point_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms point_reversal

/-- info: 'Mhd.ConductanceUpdateHistory.point_history_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms point_history_heat

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.conductance_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.conductance_positive

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.grounded_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.grounded_isUnit

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.anchor_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.anchor_transfer

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.transfer_denominator_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.transfer_denominator_positive

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.transfer_point_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.transfer_point_step

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.transfer_point_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.transfer_point_cycle

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.frozen_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.frozen_drops

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.selected_heat_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.selected_heat_history

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.reversed_grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.reversed_grounded

/-- info: 'Mhd.ConductanceUpdateHistory.FourVertex.reversed_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourVertex.reversed_demand

/-- info: 'Mhd.ConductanceUpdateHistory.Endpoints.square_endpoints_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Endpoints.square_endpoints_attained

/-- info: 'Mhd.ConductanceUpdateHistory.EndpointState.increase_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndpointState.increase_encloses

/-- info: 'Mhd.ConductanceUpdateHistory.EndpointState.decrease_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndpointState.decrease_encloses

/-- info: 'Mhd.ConductanceUpdateHistory.reversed_anchor_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reversed_anchor_increase

/-- info: 'Mhd.ConductanceUpdateHistory.crossing_zero_increase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms crossing_zero_increase

/-- info: 'Mhd.ConductanceUpdateHistory.heat_range_signed_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_range_signed_regression

/-- info: 'Mhd.ConductanceUpdateHistory.endpoint_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_history

/-- info: 'Mhd.ConductanceUpdateHistory.endpoint_cycle_denominators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_cycle_denominators

/-- info: 'Mhd.ConductanceUpdateHistory.endpoint_history_encloses_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_history_encloses_point

/-- info: 'Mhd.ConductanceUpdateHistory.endpoint_heatRange_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_heatRange_encloses

/-- info: 'Mhd.ConductanceUpdateHistory.heat_request_through_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_request_through_eleven

/-- info: 'Mhd.ConductanceUpdateHistory.heat_pair_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_pair_twelve

/-- info: 'Mhd.ConductanceUpdateHistory.graph_heat_pair_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms graph_heat_pair_twelve

/-- info: 'Mhd.ConductanceUpdateHistory.heat_pair_twelve_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms heat_pair_twelve_unresolved

/-- info: 'Mhd.ConductanceUpdateHistory.omitted_edge_agreement_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms omitted_edge_agreement_counterexample

end Mhd.ConductanceUpdateHistory
