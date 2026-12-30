import Navier.StatisticsCapture.Survey
import Navier.StatisticsCapture.Population
import Navier.DragCapture.Reduction
import Navier.ExactSumCapture.GroupGrid

/-! The stored faces of a component and the physical cells each have
one entry per cell. The mean and centred numerator use the same count. -/

namespace Navier.StatisticsCapture

open Aeneas Aeneas.Std Result WP NavierStatisticsCapture
open Navier.ProbeCapture (cp)
open Navier.TraceCapture (cmp Extrema)
open Navier.ExactSumCapture
open Navier.DragCapture (Reduces serialPlan)
open Navier.SourceProofs.Word (exponent)
open RealModel (mean m2 spatial)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

def rows : List Row → List U64 → Result (List U64)
  | [], before => ok before
  | x :: xs, before => do
    let next ← kernel.visit_row cp collect x before
    rows xs next

theorem all_rows (xs : List Row) (before : List U64) :
    rows xs before = ok (before ++ (xs.map (·.val)).flatten) := by
  induction xs generalizing before with
  | nil => simp [rows]
  | cons x xs ih =>
    obtain ⟨_, run, rfl⟩ := spec_imp_exists (visit_row x before)
    simp only [rows, run, bind_tc_ok, ih, List.map_cons, List.flatten_cons, List.append_assoc]

theorem full_sum (xs : List U64) (finite : FiniteInputs xs) (size : xs.length < 2^192) :
    Worker.Represents (serial xs).run (xs.map realValue).sum := by
  obtain ⟨w, a, run, good, exact⟩ := serial_exact xs finite (finite_capacity xs finite size)
  rw [Worker.Represents, run, spec_ok]
  exact ⟨good, exact⟩

theorem face_sum (xs : List Row) (us : List U64) (same : us.Perm (xs.map (·.val)).flatten)
    (finite : FiniteInputs us) (size : us.length < 2^192) :
    Worker.Represents (do let seen ← rows xs []; (serial seen).run)
      (us.map realValue).sum := by
  simp only [all_rows, List.nil_append, bind_tc_ok, (same.map realValue).sum_eq]
  exact full_sum _ (fun x h => finite x (same.mem_iff.mpr h)) (same.length_eq ▸ size)

def one : U64 := 4607182418800017408#u64

private theorem unit_value : realValue one = 1 := by
  have valid : Navier.Semantics.BinaryEncoding.Valid .binary64 1022 (2^52) := by
    unfold Navier.Semantics.BinaryEncoding.Valid
    decide
  rw [Navier.ExactRoundCapture.encoded_value valid (word := one) rfl (by decide),
    show negative one = false by decide]
  norm_num [Navier.ExactRoundCapture.signedBy, Navier.ExactRoundCapture.spacing]

def square (x : U64) := Contribution.triple one x x

theorem square_sum (xs : List U64) (finite : FiniteInputs xs) (size : xs.length < 2^192) :
    Worker.Represents (serialPlan (xs.map square)).run
      ((xs.map realValue).map fun x => x^2).sum := by
  have valid : Navier.DragCapture.finite (xs.map square) := by
    intro t h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨by decide, finite x hx, finite x hx⟩
  obtain ⟨live, small, n, eq⟩ := (Reduces.serial _).exact valid
  let p := serialPlan (xs.map square)
  have count : p.terms.length < 2^192 := by rw [n, List.length_map]; exact size
  obtain ⟨w, v, call, good, sum⟩ := p.exact_sum live (p.capacity live small count)
  rw [Worker.Represents, call, spec_ok]
  refine ⟨good, ?_⟩
  change (stored v w : ℝ) / 2^4352 = _
  rw [sum, p.denotes live, eq]
  simp [List.map_map, Function.comp_def, Contribution.real, square, unit_value, pow_two]

/-- The scan supplies the same observations to both fixed-point sums.
The algebraic numerator is formed before dividing by the count squared. -/
theorem scalar (first : U64) (rest : Row)
    (finite : FiniteInputs (first :: rest.val)) (size : (first :: rest.val).length < 2^192) :
    kernel.scan_scalar cp cmp collect first rest [] ⦃ report =>
      let xs := report.2
      let ys := xs.map realValue
      let n := (ys.length : ℝ)
      let s := ys.sum
      let q := (ys.map fun x => x^2).sum
      Extrema (first :: rest.val) report.1.1 report.1.2 ∧ xs = first :: rest.val ∧
      Worker.Represents (serial xs).run s ∧
      Worker.Represents (serialPlan (xs.map square)).run q ∧
      s / n = mean ys ∧ (n * q - s * s) / (n*n) = m2 ys / n ⦄ := by
  obtain ⟨⟨p, xs⟩, run, same, limits⟩ := spec_imp_exists (scan first rest)
  change xs = first :: rest.val at same
  subst xs
  rw [run, spec_ok]
  refine ⟨limits, rfl, full_sum _ finite size, square_sum _ finite size, rfl, ?_⟩
  dsimp only
  rw [spatial, div_mul_eq_div_div, mul_div_cancel_left₀ _ (by simp; positivity)]

end

/-- info: 'Navier.StatisticsCapture.scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar

/-- info: 'Navier.StatisticsCapture.face_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_sum

end Navier.StatisticsCapture
