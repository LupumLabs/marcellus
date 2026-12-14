import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-! # Exact period-three LC motif

This is the normalized two-device recurrence in a fixed five-coordinate line basis.
The geometry checks prove coverage and publication for the rows used here. The
general event ledger, convergence estimates, and native implementation are separate. -/

namespace Max.AsynchronousPortMotif

open Matrix
open scoped Matrix

set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Span where
  start : ℚ
  stop : ℚ
  deriving DecidableEq

def Span.length (s : Span) : ℚ := s.stop - s.start

def cNodes : Fin 4 → ℚ := ![0, 1, 2, 3]
def lNodes : Fin 5 → ℚ := ![0, 3 / 4, 7 / 4, 11 / 4, 3]

def cCell (i : Fin 3) : Span := ⟨cNodes i.castSucc, cNodes i.succ⟩
def lCell (i : Fin 4) : Span := ⟨lNodes i.castSucc, lNodes i.succ⟩

def cHistory : Fin 2 → Span := ![⟨-2, -1⟩, ⟨-1, 0⟩]
def lHistory : Fin 3 → Span := ![⟨-2, -5 / 4⟩, ⟨-5 / 4, -1 / 4⟩, ⟨-1 / 4, 0⟩]

def delayOverlap (receiving sending : Span) : ℚ :=
  max 0 (min (receiving.stop - 2) sending.stop - max (receiving.start - 2) sending.start)

def cSources : Fin 3 → List Span :=
  ![[lHistory 0, lHistory 1], [lHistory 1, lHistory 2], [lCell 0, lCell 1]]

def lSources : Fin 4 → List Span :=
  ![[cHistory 0], [cHistory 0, cHistory 1], [cHistory 1, cCell 0], [cCell 0]]

/-- The selected opposite packets are disjoint, cover the whole shifted receiving cell,
and have already committed by the open. -/
def CausalRow (receiving : Span) (sending : List Span) : Prop :=
  0 < receiving.length ∧
  sending.Pairwise (fun a b => a.stop ≤ b.start) ∧
  (sending.map (delayOverlap receiving)).sum = receiving.length ∧
  ∀ s ∈ sending, 0 < delayOverlap receiving s ∧ s.stop ≤ receiving.start

theorem capacitor_rows_causal (i : Fin 3) : CausalRow (cCell i) (cSources i) := by
  fin_cases i <;> unfold CausalRow <;> decide +kernel

theorem inductor_rows_causal (i : Fin 4) : CausalRow (lCell i) (lSources i) := by
  fin_cases i <;> unfold CausalRow <;> decide +kernel

theorem nonnested :
    (∀ i, lNodes i ≠ 1) ∧ (∀ i, cNodes i ≠ 3 / 4) := by decide +kernel

/-- Retained basis order: two capacitor fragments, then three inductor fragments. -/
def retained : Fin 5 → Span :=
  ![cHistory 0, cHistory 1, lHistory 0, lHistory 1, lHistory 2]

/-- Physical sources at the next macro boundary in the same order.
The first retained inductor coordinate is clipped. -/
def retainedSources : Fin 5 → Span :=
  ![cCell 1, cCell 2, lCell 1, lCell 2, lCell 3]

private def clipAndTranslate (s : Span) : Span := ⟨max 1 s.start - 3, s.stop - 3⟩

theorem retained_periodic (i : Fin 5) : clipAndTranslate (retainedSources i) = retained i := by
  revert i
  decide +kernel

def weights (i : Fin 5) : ℚ := (retained i).length
def Q : Matrix (Fin 5) (Fin 5) ℚ := diagonal weights

theorem weights_eq : weights = ![1, 1, 3 / 4, 1, 1 / 4] := by
  funext i
  revert i
  decide +kernel

/-- Constant and first-order coefficients in the physical step scale. -/
abbrev Jet (V : Type) := V × V

section Replay

variable {V : Type} [AddCommGroup V] [Module ℚ V]

private def mean (receiving : Span) (sending : List Span) (amplitudes : List (Jet V)) : Jet V :=
  ((sending.zip amplitudes).map fun (s, a) =>
    (delayOverlap receiving s / receiving.length) • a).sum

/-- Multiplication by a scalar jet modulo the square of the step scale. -/
private def scaleJet (r : ℚ × ℚ) (x : Jet V) : Jet V :=
  (r.1 • x.1, r.1 • x.2 + r.2 • x.1)

private def capEq (q p : Jet V) : Jet V := (1 / 2 : ℚ) • (q + p)
private def indEq (q p : Jet V) : Jet V := (1 / 2 : ℚ) • (q - p)

/-- The state is updated on the close. The normalized cell length ℓ gives
midpoint jets (1,-ℓ), (1,-ℓ/2), and (0,2ℓ) for r, c, and k.
The output is c y − r a for the capacitor and its negative for the inductor. -/
private def midpoint (capacitor : Bool) (cell : Span) (state input : Jet V) : Jet V × Jet V :=
  let ℓ := cell.length
  let reflected := scaleJet (1, -ℓ / 2) state - scaleJet (1, -ℓ) input
  (scaleJet (1, -ℓ) state + scaleJet (0, 2 * ℓ) input,
    if capacitor then reflected else -reflected)

/-- Chronological closes and their frozen inputs. The input order is physical
q, p, then the five retained signed outgoing amplitudes. -/
def replay (x : Fin 7 → Jet V) : Fin 7 → Jet V :=
  let c0In := mean (cCell 0) (cSources 0) [x 4, x 5]
  let l0In := mean (lCell 0) (lSources 0) [x 2]
  let l0 := midpoint false (lCell 0) (x 1) l0In
  let l1In := mean (lCell 1) (lSources 1) [x 2, x 3]
  let c0 := midpoint true (cCell 0) (x 0) c0In
  let c1In := mean (cCell 1) (cSources 1) [x 5, x 6]
  let l1 := midpoint false (lCell 1) l0.1 l1In
  let l2In := mean (lCell 2) (lSources 2) [x 3, c0.2]
  let c1 := midpoint true (cCell 1) c0.1 c1In
  let c2In := mean (cCell 2) (cSources 2) [l0.2, l1.2]
  let l2 := midpoint false (lCell 2) l1.1 l2In
  let l3In := mean (lCell 3) (lSources 3) [c0.2]
  let c2 := midpoint true (cCell 2) c1.1 c2In
  let l3 := midpoint false (lCell 3) l2.1 l3In
  ![c2.1, l3.1, c1.2, c2.2, l1.2, l2.2, l3.2]

/-- Change from the retained signed waves to their deviations from equilibrium. -/
def relativeReplay (x : Fin 7 → Jet V) : Fin 7 → Jet V :=
  let c := capEq (x 0) (x 1)
  let l := indEq (x 0) (x 1)
  let next := replay ![x 0, x 1, x 2 + c, x 3 + c, x 4 + l, x 5 + l, x 6 + l]
  let cNext := capEq (next 0) (next 1)
  let lNext := indEq (next 0) (next 1)
  ![next 0, next 1, next 2 - cNext, next 3 - cNext,
    next 4 - lNext, next 5 - lNext, next 6 - lNext]

end Replay

private def coefficients (i : Fin 7) : Jet (Fin 7 → ℚ) :=
  (fun j => if i = j then 1 else 0, 0)

/-- Coefficients computed by running each packet with its symbolic input row. -/
def replayConstant : Matrix (Fin 7) (Fin 7) ℚ :=
  fun i j => (relativeReplay coefficients i).1 j

def replaySlope : Matrix (Fin 7) (Fin 7) ℚ :=
  fun i j => (relativeReplay coefficients i).2 j

/-- Frozen fast return in the retained-fragment basis. -/
def M0 : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, 0, 0, -3 / 4, -1 / 4;
     -13 / 16, -3 / 16, 0, 0, 0;
     1 / 4, 3 / 4, 0, 0, 0;
     0, 1 / 4, -9 / 16, -3 / 16, 0;
     0, 0, -3 / 4, -1 / 4, 0]

def C1 : Matrix (Fin 5) (Fin 2) ℚ :=
  !![-3 / 2, 0;
     -29 / 32, -1;
     1 / 4, 3 / 2;
     -3 / 4, 9 / 8;
     -11 / 8, 1]

def Z : Matrix (Fin 5) (Fin 2) ℚ :=
  !![-3 / 4, -241 / 748;
     -1 / 4, -465 / 748;
     -1 / 8, 713 / 748;
     -5 / 8, 273 / 748;
     -9 / 8, 145 / 748]

theorem frozen_fast_replay :
    ∀ i j : Fin 5, replayConstant (Fin.natAdd 2 i) (Fin.natAdd 2 j) = M0 i j := by
  decide +kernel

theorem frozen_slow_replay :
    (∀ (i : Fin 2) (j : Fin 7), replayConstant (Fin.castAdd 5 i) j = if i.val = j.val then 1 else 0) ∧
    (∀ (i : Fin 5) (j : Fin 2), replayConstant (Fin.natAdd 2 i) (Fin.castAdd 5 j) = 0) := by
  decide +kernel

theorem first_order_replay :
    (∀ i j : Fin 2, replaySlope (Fin.castAdd 5 i) (Fin.castAdd 5 j) = (!![0, -3; 3, 0] : Matrix _ _ ℚ) i j) ∧
    (∀ (i : Fin 5) (j : Fin 2), replaySlope (Fin.natAdd 2 i) (Fin.castAdd 5 j) = C1 i j) := by
  decide +kernel

theorem corrector : (1 - M0) * Z = C1 := by
  rw [← Matrix.mulᵣ_eq]
  ext i j
  revert i j
  decide +kernel

private def laplace : {n : Nat} → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n + 1, a =>
      FinVec.sum fun j => (-1) ^ (j : Nat) * a 0 j *
        laplace (n := n) (a.submatrix Fin.succ j.succAbove)

private theorem laplace_eq {n : Nat} (a : Matrix (Fin n) (Fin n) ℚ) : laplace a = a.det := by
  induction n with
  | zero => rw [laplace, Matrix.det_fin_zero]
  | succ n ih => simp only [laplace, FinVec.sum_eq, ih, Matrix.det_succ_row_zero]

theorem det_I_minus_M0 : (1 - M0).det = 187 / 128 := by
  rw [← laplace_eq]
  decide +kernel

theorem nonresonance : (1 - M0).det ≠ 0 := by
  rw [det_I_minus_M0]
  norm_num

noncomputable section

/-- The physical line credit divided by the physical step scale. -/
def energy (x : Fin 5 → ℝ) : ℝ := ∑ i, (weights i : ℝ) * x i ^ 2

def advance (x : Fin 5 → ℝ) : Fin 5 → ℝ := (M0.map (fun a => (a : ℝ))) *ᵥ x

private theorem succ_two₃ : (2 : Fin 3).succ = (3 : Fin 4) := rfl
private theorem succ_two₄ : (2 : Fin 4).succ = (3 : Fin 5) := rfl
private theorem succ_three₄ : (3 : Fin 4).succ = (4 : Fin 5) := rfl

private theorem vec_two {α : Type} (a b c d e : α) : ![a, b, c, d, e] (2 : Fin 5) = c := rfl
private theorem vec_three {α : Type} (a b c d e : α) : ![a, b, c, d, e] (3 : Fin 5) = d := rfl
private theorem vec_four {α : Type} (a b c d e : α) : ![a, b, c, d, e] (4 : Fin 5) = e := rfl

private theorem energy_explicit (x : Fin 5 → ℝ) :
    energy x = x 0 ^ 2 + x 1 ^ 2 + 3 / 4 * x 2 ^ 2 + x 3 ^ 2 + 1 / 4 * x 4 ^ 2 := by
  norm_num [energy, weights_eq, Fin.sum_univ_succ, succ_two₃, succ_two₄, succ_three₄]
  ring

private theorem advance_explicit (x : Fin 5 → ℝ) :
    advance x = ![-3 / 4 * x 3 - 1 / 4 * x 4,
      -13 / 16 * x 0 - 3 / 16 * x 1,
      1 / 4 * x 0 + 3 / 4 * x 1,
      1 / 4 * x 1 - 9 / 16 * x 2 - 3 / 16 * x 3,
      -3 / 4 * x 2 - 1 / 4 * x 3] := by
  funext i
  fin_cases i <;>
    norm_num [advance, M0, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      succ_two₃, succ_two₄, succ_three₄] <;> ring

/-- The real quadratic form of the one-period defect, from its four nonzero LDL terms. -/
theorem one_period_defect (x : Fin 5 → ℝ) :
    energy x - energy (advance x) =
      75 / 256 * (x 0 - x 1) ^ 2 +
      3 / 16 * (x 1 + 3 / 4 * x 2 + 1 / 4 * x 3) ^ 2 +
      3 / 16 * (x 2 - x 3) ^ 2 + 3 / 16 * (x 3 - x 4) ^ 2 := by
  simp only [energy_explicit, advance_explicit]
  norm_num [vec_two, vec_three, vec_four]
  ring

theorem one_period_contraction (x : Fin 5 → ℝ) : energy (advance x) ≤ energy x := by
  apply sub_nonneg.mp
  rw [one_period_defect]
  positivity

private def strictForms (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![x 0 - 18099 / 37187 * x 1 + 2808 / 37187 * x 2 - 10764 / 37187 * x 3 - 3900 / 37187 * x 4,
    x 1 + 128840499 / 272303428 * x 2 - 35093967 / 272303428 * x 3 - 6503400 / 68075857 * x 4,
    x 2 - 831678325 / 2382901119 * x 3 + 8501240 / 88255597 * x 4,
    x 3 - 17043122088 / 54512594141 * x 4, x 4]

/-- The reported 255/256 two-period defect, checked on a symbolic real vector. -/
theorem two_period_defect (x : Fin 5 → ℝ) :
    255 / 256 * energy x - energy (advance (advance x)) =
      37187 / 65536 * (strictForms x 0) ^ 2 +
      68075857 / 152317952 * (strictForms x 1) ^ 2 +
      35743516785 / 139419355136 * (strictForms x 2) ^ 2 +
      381588158987 / 813363581952 * (strictForms x 3) ^ 2 +
      8165332368835 / 55820896400384 * (strictForms x 4) ^ 2 := by
  simp only [energy_explicit, advance_explicit]
  norm_num [strictForms, vec_two, vec_three, vec_four]
  ring

theorem two_period_contraction (x : Fin 5 → ℝ) :
    energy (advance (advance x)) ≤ 255 / 256 * energy x := by
  apply sub_nonneg.mp
  rw [two_period_defect]
  positivity

end

end Max.AsynchronousPortMotif
