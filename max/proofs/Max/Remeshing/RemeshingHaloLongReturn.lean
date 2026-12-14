import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# A long copied return path forces a unit edge value

Triangulate each unit square in the strip by its northeast diagonal. The copied
edges are the two rails and the far rung, forming a return path between the
endpoints of the writable near rung when the strip has positive length. A nodal
gradient assigns increments of magnitude `1 / (2n + 1)` along the copied path.
The signed sums around both triangles of each square force the near rung to one
in every closed lift, although the copied coefficient energy tends to zero.

The copy selector is prescribed directly on this triangulation. The trace
comes from the explicit nodal potential below.
-/

namespace Max.RemeshingHaloLongReturn

open scoped BigOperators

set_option autoImplicit false

variable {n : ℕ}

/-- The second coordinate is the height, with `false` at zero and `true` at one. -/
abbrev Vertex (n : ℕ) := Fin (n + 1) × Bool

inductive Edge (n : ℕ)
  | bottom (i : Fin n)
  | top (i : Fin n)
  | rung (i : Fin (n + 1))
  | diagonal (i : Fin n)
  deriving DecidableEq, Fintype

abbrev Cochain (n : ℕ) := Edge n → ℚ

/-- Rails point east, rungs point north, and the diagonals point northeast. -/
def endpoints : Edge n → Vertex n × Vertex n
  | .bottom i => ((i.castSucc, false), (i.succ, false))
  | .top i => ((i.castSucc, true), (i.succ, true))
  | .rung i => ((i, false), (i, true))
  | .diagonal i => ((i.castSucc, false), (i.succ, true))

/-- The lower and upper triangles of square `i`, in counterclockwise order. -/
def triangleVertices (i : Fin n) : Bool → Fin 3 → Vertex n
  | false => ![(i.castSucc, false), (i.succ, false), (i.succ, true)]
  | true => ![(i.castSucc, false), (i.succ, true), (i.castSucc, true)]

/-- A signed boundary entry traverses its edge forward when the flag is `true`. -/
def triangleBoundary (i : Fin n) : Bool → Fin 3 → Edge n × Bool
  | false => ![(.bottom i, true), (.rung i.succ, true), (.diagonal i, false)]
  | true => ![(.diagonal i, true), (.top i, false), (.rung i.castSucc, false)]

theorem triangle_boundary_endpoints (i : Fin n) (upper : Bool) (k : Fin 3) :
    (let entry := triangleBoundary i upper k
     let ends := endpoints entry.1
     if entry.2 then ends else ends.swap) =
      (triangleVertices i upper k, triangleVertices i upper (k + 1)) := by
  cases upper <;> fin_cases k <;> rfl

def circulation (x : Cochain n) (i : Fin n) (upper : Bool) : ℚ :=
  ∑ k : Fin 3, let entry := triangleBoundary i upper k
    if entry.2 then x entry.1 else -x entry.1

theorem circulation_lower (x : Cochain n) (i : Fin n) :
    circulation x i false = x (.bottom i) + x (.rung i.succ) - x (.diagonal i) := by
  simp [circulation, triangleBoundary, Fin.sum_univ_three, sub_eq_add_neg]

theorem circulation_upper (x : Cochain n) (i : Fin n) :
    circulation x i true = x (.diagonal i) - x (.top i) - x (.rung i.castSucc) := by
  simp [circulation, triangleBoundary, Fin.sum_univ_three, sub_eq_add_neg]

def Closed (x : Cochain n) : Prop := ∀ i upper, circulation x i upper = 0

def gradient (u : Vertex n → ℚ) : Cochain n :=
  fun e => u (endpoints e).2 - u (endpoints e).1

theorem gradient_closed (u : Vertex n → ℚ) : Closed (gradient u) := by
  intro i upper
  cases upper
  · rw [circulation_lower]
    simp only [gradient, endpoints]
    ring
  · rw [circulation_upper]
    simp only [gradient, endpoints]
    ring

private theorem closed_square {x : Cochain n} (closed : Closed x) (i : Fin n) :
    x (.rung i.castSucc) - x (.rung i.succ) = x (.bottom i) - x (.top i) := by
  have lower := closed i false
  have upper := closed i true
  rw [circulation_lower] at lower
  rw [circulation_upper] at upper
  linarith only [lower, upper]

/-- Summing the original triangle equations cancels each diagonal and interior rung. -/
theorem near_rung_eq_return_sum {x : Cochain n} (closed : Closed x) :
    x (.rung 0) = x (.rung (Fin.last n)) +
      ∑ i : Fin n, (x (.bottom i) - x (.top i)) := by
  have sumSquares : (∑ i : Fin n, (x (.rung i.castSucc) - x (.rung i.succ))) =
      ∑ i : Fin n, (x (.bottom i) - x (.top i)) :=
    Finset.sum_congr rfl (fun i _ => closed_square closed i)
  rw [Finset.sum_sub_distrib] at sumSquares
  have first := Fin.sum_univ_succ (fun i : Fin (n + 1) => x (.rung i))
  have last := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => x (.rung i))
  linarith only [sumSquares, first, last]

abbrev CopyIndex (n : ℕ) := (Fin n × Bool) ⊕ Unit

/-- The prescribed copy rows are the bottom rail, the top rail, and the far rung. -/
def copiedEdge : CopyIndex n → Edge n
  | .inl (i, false) => .bottom i
  | .inl (i, true) => .top i
  | .inr () => .rung (Fin.last n)

/-- For a positive-length strip the near rung is writable. -/
theorem near_rung_writable (positive : 0 < n) (i : CopyIndex n) :
    copiedEdge i ≠ .rung 0 := by
  rcases i with ⟨i, upper⟩ | ⟨⟩
  · cases upper <;> simp [copiedEdge]
  · simpa [copiedEdge, Fin.ext_iff] using positive.ne'

def trace (x : Cochain n) : CopyIndex n → ℚ := fun i => x (copiedEdge i)

/-- A closed lift of a given trace is unique. -/
theorem closed_lift_unique {x y : Cochain n} (closedX : Closed x) (closedY : Closed y)
    (copies : trace x = trace y) : x = y := by
  have bottom (i : Fin n) : x (.bottom i) = y (.bottom i) := congrFun copies (.inl (i, false))
  have top (i : Fin n) : x (.top i) = y (.top i) := congrFun copies (.inl (i, true))
  have far : x (.rung (Fin.last n)) = y (.rung (Fin.last n)) := congrFun copies (.inr ())
  have rungs (i : Fin (n + 1)) : x (.rung i) = y (.rung i) := by
    induction i using Fin.induction with
    | zero =>
      rw [near_rung_eq_return_sum closedX, near_rung_eq_return_sum closedY, far]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by rw [bottom i, top i])
    | succ i previous =>
      have squareX := closed_square closedX i
      have squareY := closed_square closedY i
      rw [previous, bottom i, top i] at squareX
      linarith only [squareX, squareY]
  funext e
  cases e with
  | bottom i => exact bottom i
  | top i => exact top i
  | rung i => exact rungs i
  | diagonal i =>
    have lowerX := closedX i false
    have lowerY := closedY i false
    rw [circulation_lower, bottom i, rungs i.succ] at lowerX
    rw [circulation_lower] at lowerY
    linarith only [lowerX, lowerY]

def coefficientEnergy (x : Cochain n) : ℚ := ∑ e : Edge n, (x e) ^ 2

private def edgeEnumeration (n : ℕ) : ((Fin n ⊕ Fin n) ⊕ (Fin (n + 1) ⊕ Fin n)) ≃ Edge n where
  toFun
    | .inl (.inl i) => .bottom i
    | .inl (.inr i) => .top i
    | .inr (.inl i) => .rung i
    | .inr (.inr i) => .diagonal i
  invFun
    | .bottom i => .inl (.inl i)
    | .top i => .inl (.inr i)
    | .rung i => .inr (.inl i)
    | .diagonal i => .inr (.inr i)
  left_inv := by
    rintro ((i | i) | (i | i)) <;> rfl
  right_inv := by
    intro e
    cases e <;> rfl

private theorem coefficient_energy_split (x : Cochain n) :
    coefficientEnergy x = ((∑ i : Fin n, (x (.bottom i)) ^ 2) +
      ∑ i : Fin n, (x (.top i)) ^ 2) + ((∑ i : Fin (n + 1), (x (.rung i)) ^ 2) +
      ∑ i : Fin n, (x (.diagonal i)) ^ 2) := by
  simpa only [coefficientEnergy, Fintype.sum_sum_type, edgeEnumeration, Equiv.coe_fn_mk] using
    ((edgeEnumeration n).sum_comp fun e => (x e) ^ 2).symm

def traceEnergy (x : Cochain n) : ℚ := ∑ i : CopyIndex n, (trace x i) ^ 2

/-- The reciprocal of the number of edges in the copied return path. -/
def increment (n : ℕ) : ℚ := 1 / (2 * (n : ℚ) + 1)

private theorem length_pos (n : ℕ) : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity

/-- Position along the copied return path, divided by its length. -/
def returnPotential (n : ℕ) (v : Vertex n) : ℚ :=
  (if v.2 then 2 * (n : ℚ) + 1 - (v.1.val : ℚ) else (v.1.val : ℚ)) * increment n

def returnGradient (n : ℕ) : Cochain n := gradient (returnPotential n)

theorem return_gradient_bottom (i : Fin n) : returnGradient n (.bottom i) = increment n := by
  simp [returnGradient, gradient, endpoints, returnPotential, Fin.val_succ]
  ring

theorem return_gradient_top (i : Fin n) : returnGradient n (.top i) = -increment n := by
  simp [returnGradient, gradient, endpoints, returnPotential, Fin.val_succ]
  ring

private theorem return_gradient_rung (i : Fin (n + 1)) :
    returnGradient n (.rung i) = (2 * ((n : ℚ) - (i.val : ℚ)) + 1) * increment n := by
  simp [returnGradient, gradient, endpoints, returnPotential]
  ring

private theorem return_gradient_diagonal (i : Fin n) :
    returnGradient n (.diagonal i) = 2 * ((n : ℚ) - (i.val : ℚ)) * increment n := by
  simp [returnGradient, gradient, endpoints, returnPotential, Fin.val_succ]
  ring

theorem return_gradient_far (n : ℕ) : returnGradient n (.rung (Fin.last n)) = increment n := by
  simp [return_gradient_rung]

theorem return_gradient_near (n : ℕ) : returnGradient n (.rung 0) = 1 := by
  simp [return_gradient_rung, increment, (length_pos n).ne']

/-- Every copied coefficient has magnitude equal to one path increment. -/
theorem return_trace_energy (n : ℕ) : traceEnergy (returnGradient n) = 1 / (2 * (n : ℚ) + 1) := by
  have entry (i : CopyIndex n) : (trace (returnGradient n) i) ^ 2 = increment n ^ 2 := by
    rcases i with ⟨i, flag⟩ | ⟨⟩
    · cases flag <;> simp [trace, copiedEdge, return_gradient_bottom, return_gradient_top]
    · simp [trace, copiedEdge, return_gradient_far]
  simp only [traceEnergy, entry, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, nsmul_eq_mul, increment]
  field_simp [(length_pos n).ne']

/-- Exact copies and closedness force the near-rung value to be one. -/
theorem lift_near_rung {x : Cochain n} (closed : Closed x)
    (copies : trace x = trace (returnGradient n)) : x (.rung 0) = 1 := by
  have fixed := closed_lift_unique closed (gradient_closed (returnPotential n)) copies
  exact (congrFun fixed (.rung 0)).trans (return_gradient_near n)

/-- The rung and diagonal numerators are the odd and even integers along the strip. -/
private theorem rung_diagonal_square_sum (n : ℕ) :
    (∑ i : Fin (n + 1), (2 * ((n : ℚ) - (i.val : ℚ)) + 1) ^ 2) +
      (∑ i : Fin n, (2 * ((n : ℚ) - (i.val : ℚ))) ^ 2) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 2) * (4 * (n : ℚ) + 3) / 6 := by
  induction n with
  | zero => norm_num [Fin.sum_univ_succ]
  | succ n previous =>
    rw [Fin.sum_univ_succ (fun i : Fin (n + 2) => (2 * (((n + 1 : ℕ) : ℚ) - (i.val : ℚ)) + 1) ^ 2),
      Fin.sum_univ_succ (fun i : Fin (n + 1) => (2 * (((n + 1 : ℕ) : ℚ) - (i.val : ℚ))) ^ 2)]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero,
      add_sub_add_right_eq_sub]
    linear_combination previous

/-- The unique gradient lift attains this exact coefficient energy. -/
theorem lift_energy_exact {x : Cochain n} (closed : Closed x)
    (copies : trace x = trace (returnGradient n)) :
    coefficientEnergy x = (2 * (n : ℚ) + 2) * (4 * (n : ℚ) + 3) / (6 * (2 * (n : ℚ) + 1)) +
      2 * (n : ℚ) / (2 * (n : ℚ) + 1) ^ 2 := by
  have closedReturn : Closed (returnGradient n) := gradient_closed (returnPotential n)
  rw [closed_lift_unique closed closedReturn copies, coefficient_energy_split]
  simp only [return_gradient_bottom, return_gradient_top, return_gradient_rung,
    return_gradient_diagonal, neg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_pow _ (increment n) 2, ← Finset.sum_mul]
  rw [← add_mul, ← add_mul, rung_diagonal_square_sum]
  unfold increment
  field_simp [(length_pos n).ne']
  ring

theorem lift_energy_lower_bound {x : Cochain n} (closed : Closed x)
    (copies : trace x = trace (returnGradient n)) : 1 ≤ coefficientEnergy x := by
  have rung : (x (.rung 0)) ^ 2 ≤ coefficientEnergy x :=
    Finset.single_le_sum (fun e _ => sq_nonneg (x e)) (Finset.mem_univ (Edge.rung 0))
  simpa [lift_near_rung closed copies] using rung

/-- The obstruction persists for every energy with a positive coefficient lower bound. -/
theorem lift_coercive_mass_lower_bound {x : Cochain n} (closed : Closed x)
    (copies : trace x = trace (returnGradient n)) (mass : Cochain n → ℚ)
    {a : ℚ} (nonnegative : 0 ≤ a) (coercive : ∀ v, a * coefficientEnergy v ≤ mass v) :
    a ≤ mass x := by
  have lower := mul_le_mul_of_nonneg_left (lift_energy_lower_bound closed copies) nonnegative
  exact (by simpa only [mul_one] using lower : a ≤ a * coefficientEnergy x).trans (coercive x)

/-- On positive-length strips the copied trace can have arbitrarily small energy,
while every closed lift requires at least one unit of coefficient energy. -/
theorem arbitrarily_small_trace (ε : ℚ) (positive : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Closed (returnGradient n) ∧ traceEnergy (returnGradient n) < ε ∧
      ∀ x : Cochain n, Closed x → trace x = trace (returnGradient n) → 1 ≤ coefficientEnergy x := by
  obtain ⟨n, large⟩ := exists_nat_gt (1 / ε)
  have nPosQ : (0 : ℚ) < (n : ℚ) := (one_div_pos.mpr positive).trans large
  have nPos : 0 < n := by exact_mod_cast nPosQ
  have inverse_lt : 1 / ε < 2 * (n : ℚ) + 1 := large.trans (by linarith only [nPosQ])
  refine ⟨n, nPos, gradient_closed _, ?_, fun _ => lift_energy_lower_bound⟩
  rw [return_trace_energy]
  exact (div_lt_iff₀ (length_pos n)).2
    (by simpa only [mul_comm ε] using (div_lt_iff₀ positive).1 inverse_lt)

end Max.RemeshingHaloLongReturn

/-- info: 'Max.RemeshingHaloLongReturn.triangle_boundary_endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloLongReturn.triangle_boundary_endpoints

/-- info: 'Max.RemeshingHaloLongReturn.lift_energy_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloLongReturn.lift_energy_exact

/-- info: 'Max.RemeshingHaloLongReturn.arbitrarily_small_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingHaloLongReturn.arbitrarily_small_trace
