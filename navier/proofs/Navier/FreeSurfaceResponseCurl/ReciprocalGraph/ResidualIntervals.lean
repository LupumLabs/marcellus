import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.FiniteRows

/-! The common interval trace enters both raw rows before the exact LDLᵀ
residual norm is bounded. The native common-denominator representation
denotes these same signed real interval operations. -/

namespace Navier.FreeSurfaceResponseCurl.ReciprocalGraph

open scoped RealInnerProductSpace BigOperators
open NavierReciprocalGraphDecisionSource (weight weight_words)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section

variable {ν κ : Type} [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]

local notation "V" => Coordinates ν
local notation "H" => Coordinates κ
local notation "Z" => EnergyState V H

structure Trace (ν κ : Type) where
  matrix : Matrix κ ν ℝ
  intervals : κ → ν → Bounds
  contained : ∀ h v, (intervals h v).Contains (matrix h v)

def momentumIntervals (s : Metric V H) (K : V →L[ℝ] V) (trace : Trace ν κ)
    (D : ℝ) (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z) (j : Fin 2) (v : ν) : Bounds :=
  let z := stages j
  let d := inverseTableau (fun i => stages i - old) j
  (Bounds.sum Finset.univ (fun h => Bounds.scale (D * (s.stiffness z.snd) h) (trace.intervals h v))).shift
    (s.mass d.fst v + D * (K z.fst v - wind j v))

def heightIntervals (trace : Trace ν κ) (D : ℝ) (old : Z) (stages : Fin 2 → Z) (j : Fin 2) (h : κ) : Bounds :=
  let d := inverseTableau (fun i => stages i - old) j
  (Bounds.sum Finset.univ (fun v => Bounds.scale (-D * (stages j).fst v) (trace.intervals h v))).shift (d.snd h)

theorem raw_rows_enclosed (s : Metric V H) (K : V →L[ℝ] V) (trace : Trace ν κ)
    (D : ℝ) (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z) (j : Fin 2) :
    let r := s.rawResidual K (rowMap trace.matrix) D old wind stages j
    (∀ v, (momentumIntervals s K trace D old wind stages j v).Contains (r.fst v)) ∧
      (∀ h, (heightIntervals trace D old stages j h).Contains (r.snd h)) := by
  let z := stages j
  let d := inverseTableau (fun i => stages i - old) j
  constructor
  · intro v
    have encloses := Bounds.shift_contains
      (Bounds.sum_contains (is := Finset.univ) fun h _ =>
        Bounds.scale_contains (trace.contained h v) (D * (s.stiffness z.snd) h))
        (s.mass d.fst v + D * (K z.fst v - wind j v))
    have value : (s.rawResidual K (rowMap trace.matrix) D old wind stages j).fst v =
        (∑ h, trace.matrix h v * (D * (s.stiffness z.snd) h)) +
          (s.mass d.fst v + D * (K z.fst v - wind j v)) := by
      change s.mass d.fst v + D * (K z.fst v + (rowMap trace.matrix).adjoint (s.stiffness z.snd) v - wind j v) = _
      rw [rowMap_adjoint, show (∑ h, trace.matrix h v * (D * (s.stiffness z.snd) h)) =
          D * ∑ h, trace.matrix h v * (s.stiffness z.snd) h by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring]
      ring
    rw [value]
    exact encloses
  · intro h
    have encloses := Bounds.shift_contains
      (Bounds.sum_contains (is := Finset.univ) fun v _ =>
        Bounds.scale_contains (trace.contained h v) (-D * z.fst v))
      (d.snd h)
    have value : (s.rawResidual K (rowMap trace.matrix) D old wind stages j).snd h =
        (∑ v, trace.matrix h v * (-D * z.fst v)) + d.snd h := by
      change d.snd h - D * rowMap trace.matrix z.fst h = _
      rw [rowMap_apply, show (∑ v, trace.matrix h v * (-D * z.fst v)) =
          -D * ∑ v, trace.matrix h v * z.fst v by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring]
      ring
    rw [value]
    exact encloses

section Forward

variable [LinearOrder ν]

private def predecessors (i : ν) : Finset ν := Finset.univ.filter (· < i)

def forwardInterval (lower : Matrix ν ν ℝ) (source result : ν → Bounds) (i : ν) : Bounds :=
  (source i).sub (Bounds.sum (predecessors i) (fun j => Bounds.scale (lower i j) (result j)))

private theorem triangular_sum (lower : Matrix ν ν ℝ)
    (diag : ∀ i, lower i i = 1) (triangular : ∀ i j, i < j → lower i j = 0) (y : V) (i : ν) :
    (∑ j, lower i j * y j) = (∑ j ∈ predecessors i, lower i j * y j) + y i := by
  unfold predecessors
  rw [Finset.sum_filter,
    ← show (∑ j, if j = i then y j else 0) = y i by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with before | same | after
  · simp [before, ne_of_lt before]
  · subst j
    simp [diag]
  · simp [triangular i j after, not_lt_of_ge after.le, ne_of_gt after]

/-- The interval forward substitution bounds the exact triangular solution
when the accepted factor has a unit diagonal. -/
theorem forward_intervals_enclose [WellFoundedLT ν] (lower : Matrix ν ν ℝ)
    (diag : ∀ i, lower i i = 1) (triangular : ∀ i j, i < j → lower i j = 0)
    (r y : V) (forward : rowMap lower y = r) (source result : ν → Bounds)
    (base : ∀ i, (source i).Contains (r i))
    (check : ∀ i, result i = forwardInterval lower source result i) :
    ∀ i, (result i).Contains (y i) := by
  intro i
  apply wellFounded_lt.induction i
  intro k previous
  have row := congrArg (fun x : V => x k) forward
  rw [rowMap_apply, triangular_sum lower diag triangular] at row
  have h := Bounds.sum_contains (is := predecessors k) fun j member =>
    Bounds.scale_contains (previous j (Finset.mem_filter.mp member).2) (lower k j)
  have sums : (∑ j ∈ predecessors k, y j * lower k j) =
      ∑ j ∈ predecessors k, lower k j * y j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [sums] at h
  rw [check k, forwardInterval]
  rw [show y k = r k - (∑ j ∈ predecessors k, lower k j * y j) by linarith only [row]]
  exact Bounds.sub_contains (base k) h

def budgetUpper (c : κ → ℝ) (pivots : ν → ℝ)
    (forward : Fin 2 → ν → Bounds) (height : Fin 2 → κ → Bounds) : ℝ :=
  ∑ j, weight j * ((∑ i, (forward j i).squareUpper / pivots i) + ∑ h, c h * (height j h).squareUpper)

theorem residual_budget_enclosed [WellFoundedLT ν]
    (upper : V ≃L[ℝ] V) (pivots : ν → ℝ) (c : κ → ℝ)
    (pivotsPos : ∀ i, 0 < pivots i) (cPos : ∀ i, 0 < c i)
    (lower : Matrix ν ν ℝ) (diag : ∀ i, lower i i = 1)
    (triangular : ∀ i j, i < j → lower i j = 0)
    (factor : upper.toContinuousLinearMap.adjoint = rowMap lower)
    (K : V →L[ℝ] V) (trace : Trace ν κ) (D : ℝ) (old : Z) (wind : Fin 2 → V) (stages : Fin 2 → Z)
    (forward : Fin 2 → ν → Bounds)
    (check : ∀ j i, forward j i =
      forwardInterval lower (momentumIntervals (finiteMetric upper pivots c pivotsPos cPos)
        K trace D old wind stages j) (forward j) i) :
    (finiteMetric upper pivots c pivotsPos cPos).budget K (rowMap trace.matrix) D old wind stages ≤
      budgetUpper c pivots forward (heightIntervals trace D old stages) := by
  let s := finiteMetric upper pivots c pivotsPos cPos
  let r := fun j => s.rawResidual K (rowMap trace.matrix) D old wind stages j
  have row (j : Fin 2) : s.normSquare (r j) ≤
      (∑ i, (forward j i).squareUpper / pivots i) +
        (∑ h, c h * (heightIntervals trace D old stages j h).squareUpper) := by
    let y := upper.symm.toContinuousLinearMap.adjoint (r j).fst
    have solved : upper.toContinuousLinearMap.adjoint y = (r j).fst := by
      apply ext_inner_left ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (upper v) (upper.symm.toContinuousLinearMap.adjoint (r j).fst) = _
      simp [ContinuousLinearMap.adjoint_inner_right]
    have raw := raw_rows_enclosed s K trace D old wind stages j
    have box := forward_intervals_enclose lower diag triangular (r j).fst y
      (factor ▸ solved) _ (forward j) raw.1 (check j)
    rw [← Metric.riesz_norm_square, WithLp.prod_norm_sq_eq_of_L2]
    change ‖s.dual (r j).fst‖ ^ 2 + ‖s.height (r j).snd‖ ^ 2 ≤ _
    rw [finiteMetric_dual _ _ _ _ _ _ y solved, finiteMetric_primal]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun h _ => ?_)
    · exact div_le_div_of_nonneg_right (Bounds.square_le_upper (box i)) (pivotsPos i).le
    · exact mul_le_mul_of_nonneg_left (Bounds.square_le_upper (raw.2 h)) (cPos h).le
  unfold budgetUpper
  change s.budget K (rowMap trace.matrix) D old wind stages ≤ _
  unfold Metric.budget
  rw [Fin.sum_univ_two, weight_words.1, weight_words.2]
  exact add_le_add (mul_le_mul_of_nonneg_left (row 0) (by norm_num))
    (mul_le_mul_of_nonneg_left (row 1) (by norm_num))

end Forward
end
end Navier.FreeSurfaceResponseCurl.ReciprocalGraph
