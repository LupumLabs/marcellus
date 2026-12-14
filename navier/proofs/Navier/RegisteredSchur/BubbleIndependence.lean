import Navier.RegisteredSchur.RectangularField
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Exact coefficient extraction for the registered scalar bubbles

A first-component tensor test extracts one coefficient of the physical
gradient. Its normal factor pairs with the derivative of the scalar edge
mode, and its tangential factor transfers a derivative by integration by
parts. Both one-dimensional pairings are diagonal.
-/

namespace Navier.RegisteredSchur.BubbleIndependence

open Polynomial TraceSchur RegisteredTrace RectangularField
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
  (coarsePair)

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-- Differentiating an endpoint-vanishing scalar mode selects its predecessor
with the registered increasing-coordinate normalization. -/
theorem edge_derivative {k : ℕ} (hk : 2 ≤ k) :
    (edgeMode k).derivative = (2 * (2 * ((k-1 : ℕ) : ℝ) + 1)) • mode (k-1) := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  have h := congrArg (fun f : ℝ[X] => f.derivative) (primitive_is_registered i)
  change (primitive (i+1)).derivative = ((1/2 : ℝ) • edgeMode (i+2)).derivative at h
  rw [primitive_derivative,derivative_smul] at h
  rw [show i+2-1=i+1 by omega, ← smul_smul, h, smul_smul]
  norm_num

theorem derivative_pair {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    pairOn 0 1 (edgeMode k).derivative (mode (j-1)) = if k=j then 2 else 0 := by
  change coarsePair _ _ = _
  rw [edge_derivative hk,map_smul,LinearMap.smul_apply,smul_eq_mul,mode_gram]
  by_cases h : k=j
  · subst j; simp only [if_true]; field_simp
  · simp only [h,show k-1≠j-1 by omega,if_false,mul_zero]

theorem pair_derivative {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) :
    pairOn 0 1 (edgeMode k) (mode (j-1)).derivative = if k=j then -2 else 0 := by
  have h := pair_by_parts 0 1 (edgeMode k) (mode (j-1))
  obtain ⟨h₀,h₁⟩ := edgeMode_at_endpoints hk
  rw [derivative_pair hk hj,h₀,h₁,zero_mul,zero_mul,sub_zero] at h
  split_ifs at h ⊢ <;> linarith

/-- Gradient of the source bubble on its registered intact cell. -/
def bubble (p : ℕ) (i : BubbleIndex p) : PatchField :=
  onCell i.1 (gradient unitSquare (edgeMode i.2.val.1.val) (edgeMode i.2.val.2.val))

private def cellTest (i j : ℕ) : Field := (-1/4 : ℝ) • WithLp.toLp 2
  (tensor unitSquare (mode (i-1)) (mode (j-1)).derivative, 0)

/-- A broken L² test supported on the same cell with only its first component
nonzero. It can test any registered bubble order. -/
def coefficientTest (p : ℕ) (i : BubbleIndex p) : PatchField :=
  onCell i.1 (cellTest i.2.val.1.val i.2.val.2.val)

private theorem cell_pair {k l i j : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    ⟪gradient unitSquare (edgeMode k) (edgeMode l),cellTest i j⟫ =
      if k=i ∧ l=j then 1 else 0 := by
  rw [cellTest,real_inner_smul_right]
  simp only [gradient,WithLp.prod_inner_apply,inner_zero_right,add_zero,inner_tensor,
    Rectangle.inter_self,tensorPair]
  change -1/4 * (axisPair 0 1 (edgeMode k).derivative (mode (i-1)) *
    axisPair 0 1 (edgeMode l) (mode (j-1)).derivative) = _
  rw [axisPair_eq_pairOn zero_le_one,axisPair_eq_pairOn zero_le_one,derivative_pair hk hi,
    pair_derivative hl hj]
  split_ifs <;> simp_all
  norm_num

private theorem index_eq {p : ℕ} (u v : BubbleIndex p) : u=v ↔ u.1=v.1 ∧
    u.2.val.1.val=v.2.val.1.val ∧ u.2.val.2.val=v.2.val.2.val := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hc,hi,hj⟩
    exact Prod.ext hc (Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj)))

/-- The physical Gram pairing with the coefficient test is a Kronecker delta,
including the distinct-cell and restricted-index cases. -/
theorem coefficient_pair {p : ℕ} (u v : BubbleIndex p) :
    ⟪bubble p u,coefficientTest p v⟫ = if u=v then 1 else 0 := by
  rw [bubble,coefficientTest,inner_onCell,cell_pair u.2.property.1 u.2.property.2.1
    v.2.property.1 v.2.property.2.1]
  by_cases hc : u.1=v.1 <;> simp [index_eq,hc]

theorem bubble_linearIndependent (p : ℕ) : LinearIndependent ℝ (bubble p) := by
  rw [linearIndependent_iff']
  intro s c hz i hi
  have h := congrArg (fun u : PatchField => ⟪u,coefficientTest p i⟫) hz
  simpa [sum_inner,real_inner_smul_left,coefficient_pair,hi] using h

theorem bubble_gram_posDef (p : ℕ) : (Matrix.gram ℝ (bubble p)).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (bubble_linearIndependent p)

theorem bubble_gram_det_ne_zero (p : ℕ) : (Matrix.gram ℝ (bubble p)).det ≠ 0 :=
  Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (bubble_linearIndependent p)

/-- The literal inverse of the registered bubble Gram solves every coupling
right-hand side with no rank hypothesis. -/
theorem bubble_gram_solve {e : Type*} (p : ℕ) (E : Matrix (BubbleIndex p) e ℝ) :
    Matrix.gram ℝ (bubble p) * ((Matrix.gram ℝ (bubble p))⁻¹ * E) = E :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (bubble_gram_det_ne_zero p))

end
end Navier.RegisteredSchur.BubbleIndependence

/-- info: 'Navier.RegisteredSchur.BubbleIndependence.coefficient_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.BubbleIndependence.coefficient_pair

/-- info: 'Navier.RegisteredSchur.BubbleIndependence.bubble_gram_solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.BubbleIndependence.bubble_gram_solve
