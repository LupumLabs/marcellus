import Navier.StepEnvelopeCapture.Spatial.Peak
import Navier.RK3Capture.GroupReports

/-! The driven ledger reads the single rounding of force, lift and
drag. Its final conversion has a separate error. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.RK3Capture NavierRK3Capture rk3
open Navier.StaggeredCapture (Mesh Walls work pairing)
open Navier.ExactRoundCapture (errorBound)
open Finset
open Worker (Acc)

namespace Push

/-- A successful moving-face write. A nonfinite push cannot enter a
finite driven-work report. -/
structure Reading where
  input : Input
  mode : Mode
  offset : Acc
  compatible : Compatible mode offset
  word : U64
  finite : Word.exponent word < 2047
  actual : report (written input mode offset) zeroWords = ok word

def Reading.exact (r : Reading) : ℝ := r.input.push r.mode - Extrema.value r.offset

theorem Reading.correct (r : Reading) :
    Correct r.exact (decide (r.exact < 0)) r.word := by
  obtain ⟨x, call, good, repr⟩ := spec_imp_exists (written_spec _ _ _ r.compatible)
  obtain ⟨word, correct, runs⟩ := same_total call call good repr
  rwa [Result.ok.inj ((runs zeroWords).1.symm.trans r.actual)] at correct

theorem Reading.observed (r : Reading) (m : Applied) {w : U64}
    (seen : Observed r.mode r.offset r.input m w) :
    r.word = w ∧ |realValue r.word| ≤ m.sample.value := by
  have eq := Result.ok.inj (r.actual.symm.trans (seen.written zeroWords))
  exact ⟨eq, by rw [eq]; exact seen.bound (eq ▸ r.finite)⟩

variable {A C : Type} (r : Stage → A → C → Reading)

def speed (s : Stage) (a : A) (i : C) := (r s a i).input.speed.value

def force (s : Stage) (a : A) (i : C) := realValue (r s a i).word

def net (s : Stage) (a : A) (i : C) := (r s a i).exact

/-- An indexed observer call supplies all three operands together. -/
inductive Work : Plan → List (Stage × A × C) → Prop
  | zero : Work .zero []
  | add {p xs} (prior : Work p xs) (s : Stage) (a : A) (i : C) :
    Work (.product p (.triple (Weighted.weight s) (r s a i).word (r s a i).input.speed.bits))
      (xs ++ [(s,a,i)])
  | merge {p q xs ys} (left : Work p xs) (right : Work q ys) :
    Work (.merge p q) (xs ++ ys)

theorem charged {p xs} (h : Work r p xs) :
    Navier.StaggeredCapture.Spatial.Applied p
      (xs.map (Weighted.atFace (speed r) (force r))) := by
  induction h with
  | zero => exact .zero
  | add _ s a i ih =>
    rw [List.map_append, List.map_singleton]
    exact .add ih _ _ _ ⟨(Weighted.weight_spec s).1, (r s a i).finite, (r s a i).input.speed.finite⟩
  | merge _ _ left right =>
    rw [List.map_append]
    exact .merge left right

variable [Fintype A] [Fintype C] {m : Mesh A C} (walls : Walls m)

theorem positions {xs} (all : List.Perm xs (Weighted.required (fun a i => !walls.cut a i))) :
    (xs.map (Weighted.atFace (speed r) (force r))).Perm
      (Weighted.visits walls (speed r) (force r)) := by
  apply (all.map _).trans
  simp only [Weighted.required, Weighted.visits, Navier.StaggeredCapture.Spatial.rows,
    List.map_flatMap, List.map_map, Bool.not_eq_true']
  exact List.Perm.refl _

theorem driven {p q xs ys} (left : Work r p xs) (right : Work r q ys)
    (closed : ∀ s, walls.Closed (speed r s))
    (all : List.Perm xs (Weighted.required (fun a i => !walls.cut a i)))
    (same : ys.Perm xs) (count : xs.length < 2^64)
    (dt volume : U64) (ht : Word.exponent dt < 2047) (hv : Word.exponent volume < 2047) :
    Weighted.Reports p.run q.run dt volume (fun s => work (speed r s) (force r s)) :=
  Weighted.driven walls (speed r) (force r) closed dt volume ht hv p q _ _
    (charged r left) (charged r right) (by rwa [List.length_map]) (positions r walls all)
    (positions r walls (same.trans all))

def error (s : Stage) : ℝ :=
  ∑ a, ∑ i, |speed r s a i| * errorBound (net r s a i)

theorem work_error (s : Stage) :
    |work (speed r s) (force r s) - work (speed r s) (net r s)| ≤ error r s := by
  simp only [work, pairing, error, ← sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((r s a i).correct.error (r s a i).finite) (abs_nonneg _)

/-- Bound the observed word against work of the exact post-pressure
push. The three local errors need neither common signs nor independence. -/
theorem integrated_error (dt volume : ℝ) (ht : 0 ≤ dt) (hv : 0 ≤ volume)
    {word : U64} {sign : Bool}
    (actual : Correct (volume * integrate dt (fun s => work (speed r s) (force r s))) sign word)
    (live : Word.exponent word < 2047) :
    |realValue word - volume * integrate dt (fun s => work (speed r s) (net r s))| ≤
      errorBound (volume * integrate dt (fun s => work (speed r s) (force r s))) +
        volume * integrate dt (error r) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (actual.error live) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  apply mul_le_mul_of_nonneg_left _ hv
  simp only [integrate, ← sub_div, ← mul_sub]
  rw [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by norm_num : (0:ℝ) < 6)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ ht
  rw [add_sub_add_comm, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  apply add_le_add ((abs_add_le _ _).trans (add_le_add (work_error r .First) (work_error r .Second)))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left (work_error r .Third) (by norm_num)

end Push

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.Reading.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.Reading.correct

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.Reading.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.Reading.observed

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.driven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.driven

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.integrated_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.integrated_error

end
end Navier.StepEnvelopeCapture.Spatial
