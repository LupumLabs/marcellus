import Navier.StaggeredCapture.BinaryDivergence
import Navier.PeakCapture.Maximum

/-! Cell observations and the peak of the ordinary divergence on a finite mesh. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

namespace BinaryDivergence

variable {A C : Type} [Fintype A]

/-- Axis order matters to the rounded sum. The cutoff only extends
the input past the range read by the captured loop. -/
def incident (m : Mesh A C) (order : Fin (Fintype.card A) ≃ A)
    (g : A → U64) (u : A → C → U64) (i : C) (j : ℕ) : Axis :=
  if h : j < Fintype.card A then
    let a := order ⟨j, h⟩
    ⟨g a, u a i, u a (m.next a i)⟩
  else ⟨0#u64, 0#u64, 0#u64⟩

/-- The adapter supplies one physical cell per row slot. Both incident
faces use the same axis, including at a periodic or fixed seam. -/
structure Evaluation (m : Mesh A C) (g : A → U64) (u : A → C → U64) where
  order : Fin (Fintype.card A) ≃ A
  word : C → U64
  spacing : ∀ a, realValue (g a) = m.g a
  row : ∀ i, Applied (Fintype.card A) (incident m order g u i) (word i)

variable {m : Mesh A C} {g : A → U64} {u : A → C → U64}

namespace Evaluation

variable (r : Evaluation m g u)

def value (i : C) := realValue (r.word i)

def cost (i : C) :=
  ∑ j ∈ Finset.range (Fintype.card A), charge (incident m r.order g u i) j

def Finite := ∀ i, exponent (r.word i) < 2047

theorem exact_sum (i : C) :
    ∑ j ∈ Finset.range (Fintype.card A), (incident m r.order g u i j).exact =
      m.divergence (fun a j => realValue (u a j)) i := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv r.order
  intro j
  simp [incident, j.isLt, Axis.exact, r.spacing]

theorem error (finite : r.Finite) (i : C) :
    |r.value i - m.divergence (fun a j => realValue (u a j)) i| ≤ r.cost i := by
  rw [← r.exact_sum]
  exact (r.row i).error (finite i)

theorem agree (q : Evaluation m g u) (order : r.order = q.order) : r.word = q.word := by
  funext i
  apply (r.row i).same
  rw [order]
  exact q.row i

end Evaluation

/-- The dense slice reduced by `largest` visits the measured words
in some bijective order. -/
def Maximum (words : C → U64) (p : U64) : Prop :=
  ∃ (xs : Slice U64) (cell : Fin xs.val.length ≃ C),
    (∀ j, xs.val.get j = words (cell j)) ∧ PeakCapture.run xs = ok p

namespace Maximum

variable {words : C → U64} {p : U64}

private theorem visits (xs : Slice U64) (cell : Fin xs.val.length ≃ C)
    (atSlot : ∀ j, xs.val.get j = words (cell j)) (x : U64) :
    x ∈ xs.val ↔ ∃ i, words i = x := by
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨cell j, (atSlot j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨cell.symm i, by rw [atSlot, cell.apply_symm_apply]⟩

theorem finite (peak : Maximum words p) :
    exponent p < 2047 ↔ ∀ i, exponent (words i) < 2047 := by
  obtain ⟨xs, cell, atSlot, run⟩ := peak
  have spec := PeakCapture.run_spec xs
  rw [run, spec_ok] at spec
  simp only [spec.finite, visits xs cell atSlot, forall_exists_index, forall_apply_eq_imp_iff]

theorem le_iff (peak : Maximum words p) (fp : exponent p < 2047) {b : ℝ} (hb : 0 ≤ b) :
    realValue p ≤ b ↔ ∀ i, |realValue (words i)| ≤ b := by
  obtain ⟨xs, cell, atSlot, run⟩ := peak
  have spec := PeakCapture.run_spec xs
  rw [run, spec_ok] at spec
  simp only [spec.le_iff fp hb, visits xs cell atSlot, forall_exists_index,
    forall_apply_eq_imp_iff]

theorem upper (peak : Maximum words p) (fp : exponent p < 2047) (i : C) :
    |realValue (words i)| ≤ realValue p := by
  obtain ⟨xs, cell, atSlot, run⟩ := peak
  have spec := PeakCapture.run_spec xs
  rw [run, spec_ok] at spec
  exact spec.upper fp _ ((visits xs cell atSlot _).mpr ⟨i, rfl⟩)

end Maximum

private theorem triangle (x y : ℝ) : |x| ≤ |x - y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

namespace Evaluation

variable (r : Evaluation m g u) {p : U64} (h : Maximum r.word p)

include h

theorem peak_safe :
    exponent p < 2047 ↔
      ∀ i a, a < Fintype.card A → Safe (incident m r.order g u i) a := by
  simp only [h.finite, (r.row _).finite_iff]

theorem cell_bound (fp : exponent p < 2047) (i : C) :
    |m.divergence (fun a j => realValue (u a j)) i| ≤ realValue p + r.cost i := by
  have diff := r.error (h.finite.mp fp) i
  rw [abs_sub_comm] at diff
  exact (triangle _ (r.value i)).trans
    ((add_le_add diff (h.upper fp i)).trans_eq (add_comm _ _))

variable [Fintype C] [Nonempty C]

omit h in
def maximum (f : C → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

omit h in
private theorem below (f : C → ℝ) (i : C) : f i ≤ maximum f :=
  Finset.le_sup' f (Finset.mem_univ i)

/-- A global allowance using just the peak and the worst row cost.
For a single cell the local allowance suffices. -/
theorem peak_error (fp : exponent p < 2047) :
    |realValue p - maximum (fun i => |m.divergence (fun a j => realValue (u a j)) i|)| ≤
      maximum r.cost := by
  let d := m.divergence (fun a j => realValue (u a j))
  let largest := maximum (fun i => |d i|)
  have upper (i : C) : |r.value i| ≤ largest + maximum r.cost := by
    refine (triangle _ (d i)).trans ?_
    rw [add_comm]
    exact add_le_add (below (fun j => |d j|) i)
      ((r.error (h.finite.mp fp) i).trans (below _ i))
  have peak_le : realValue p ≤ largest + maximum r.cost := by
    obtain ⟨i⟩ := ‹Nonempty C›
    exact (h.le_iff fp ((abs_nonneg _).trans (upper i))).mpr upper
  have exact_le : largest ≤ realValue p + maximum r.cost := by
    apply Finset.sup'_le
    exact fun i _ => (r.cell_bound h fp i).trans (add_le_add le_rfl (below _ i))
  change |realValue p - largest| ≤ _
  rw [abs_le]
  constructor <;> linarith

end Evaluation

end BinaryDivergence

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Evaluation.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Evaluation.error

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Evaluation.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Evaluation.agree

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Maximum.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Maximum.le_iff

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Evaluation.peak_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Evaluation.peak_safe

/-- info: 'Navier.StaggeredCapture.BinaryDivergence.Evaluation.peak_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryDivergence.Evaluation.peak_error

end
end Navier.StaggeredCapture
