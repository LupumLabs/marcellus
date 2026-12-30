import Navier.StepEnvelopeCapture.Axes
import Navier.StepSignificandCapture.Distance

/-! Both branches of the per-drag, per-axis acceleration scan. A
nonfinite stencil product has no finite rounded contribution. Its
mathematical product still enters the maximum. -/

namespace Navier.StepEnvelopeCapture

open Aeneas Aeneas.Std Result WP NavierStepEnvelopeCapture NavierStepSignificandCapture
open Navier.StepReciprocalCapture Navier.SourceProofs
open Navier.StepSignificandCapture.Drag (velocity Nearest fast_path)

set_option autoImplicit false
noncomputable section

def separation (v u : U64) : Result Amount := do
  let p ← significand.distance v u
  if p.1 = 0#u64 then ok .zero else upper 0 p

theorem separation_spec (v u : U64) (hv : Word.exponent v < 2047) (hu : Word.exponent u < 2047) :
    separation v u ⦃ a => Covers a |velocity v - velocity u| ⦄ := by
  obtain ⟨p, run, bound⟩ := spec_imp_exists (StepSignificandCapture.distance_spec v u hv hu)
  simp only [separation, run, bind_tc_ok]
  rcases bound with ⟨eq, rfl⟩ | hi
  · simp [Covers, eq]
  · have nz : p.1 ≠ 0#u64 := by
      obtain ⟨m, norm, _⟩ := hi
      have enc := norm.encoded
      unfold bit at enc
      scalar_tac
    rw [if_neg nz]
    exact ceiling_upper p 0 _ (by rw [zero_add]; exact hi)

structure Pull where
  rate : Positive
  target : U64
  fluid : U64
  targetFinite : Word.exponent target < 2047
  fluidFinite : Word.exponent fluid < 2047
  applied : Option Magnitude

namespace Pull

def mathematical (x : Pull) : ℝ := x.rate.value * |velocity x.target - velocity x.fluid|

theorem nonneg (x : Pull) : 0 ≤ x.mathematical := mul_nonneg x.rate.pos.le (abs_nonneg _)

def value (x : Pull) : ℝ :=
  max x.mathematical ((x.applied.map Magnitude.value).getD 0)

def update (h : Hints) (peak : Amount) (x : Pull) : Result Amount := do
  let distance ← separation x.target x.fluid
  envelope.drag_pull (arithmetic h) peak (.finite x.rate) distance (x.applied.map Magnitude.stored)

theorem update_spec (h : Hints) (x : Pull) {p : Amount} {a : ℝ} (ha : 0 ≤ a) (hp : Covers p a) :
    update h p x ⦃ b => Covers b (max a x.value) ⦄ := by
  obtain ⟨v, call, distance⟩ := spec_imp_exists
    (separation_spec x.target x.fluid x.targetFinite x.fluidFinite)
  obtain ⟨f, multiply, exactPull⟩ := spec_imp_exists
    (mul_spec x.rate x.rate.pos.le (abs_nonneg _) le_rfl distance)
  obtain ⟨q, choose, bound⟩ := spec_imp_exists (max_spec ha x.nonneg hp exactPull)
  simp only [update, call, envelope.drag_pull, arithmetic, multiply, choose, bind_tc_ok,
    value, ← max_assoc]
  induction x.applied with
  | none =>
    simp only [Option.map_none, Option.getD_none, spec_ok, max_eq_left (ha.trans (le_max_left _ _))]
    exact bound
  | some y =>
    exact max_spec (ha.trans (le_max_left _ _)) y.nonneg bound y.covers

/-- Assumptions at the boundary to the binary64 scan in `highest_drag`. -/
def Reported (raw : U64) (x : Pull) : Prop :=
  ∃ (d r : U64) (m : Magnitude), x.applied = some m ∧ m.value = seconds r ∧
    Nearest |velocity x.target - velocity x.fluid| d ∧
    Nearest (x.rate.value * seconds d) r ∧ r.val ≤ raw.val

def peak (xs : List Pull) : ℝ := xs.foldl (fun a x => max a x.value) 0

theorem peak_nonneg (xs : List Pull) : 0 ≤ peak xs := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton ys y ih =>
    simp only [peak, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ih.trans (le_max_left _ _)

theorem rescan (h : Hints) (xs : List Pull) :
    xs.foldlM (update h) Amount.zero ⦃ a => Covers a (peak xs) ⦄ := by
  induction xs using List.reverseRecOn with
  | nil =>
    change ok Amount.zero ⦃ a => Covers a 0 ⦄
    rw [spec_ok]
    exact le_rfl
  | append_singleton ys y ih =>
    obtain ⟨p, run, bound⟩ := spec_imp_exists ih
    obtain ⟨b, add, le⟩ := spec_imp_exists (update_spec h y (peak_nonneg ys) bound)
    simp only [List.foldlM_append, run, List.foldlM_cons, add, bind_tc_ok, List.foldlM_nil,
      peak, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ok b ⦃ a => Covers a (max (peak ys) y.value) ⦄
    rw [spec_ok]
    exact le

end Pull

namespace Pull

theorem peak_le (xs : List Pull) {b : ℝ} (pos : 0 ≤ b) (all : ∀ x ∈ xs, x.value ≤ b) :
    peak xs ≤ b := by
  induction xs using List.reverseRecOn with
  | nil => exact pos
  | append_singleton ys y ih =>
    simp only [peak, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact max_le (ih (fun x hx => all x (List.mem_append_left _ hx))) (all y (by simp))

def compute (h : Hints) (raw : U64) (xs : List Pull) : Result Amount := do
  let padded ← significand.drag_ceiling raw
  match padded with
  | some b => decode b
  | none => xs.foldlM (update h) Amount.zero

/-- No error assumption on overflow or subnormal peaks. The fast path
requires nearest rounding only for a finite reported maximum. -/
theorem compute_spec (h : Hints) (raw : U64) (xs : List Pull)
    (reported : bit ≤ raw.val → raw.val + 2 < infinity → ∀ x ∈ xs, Reported raw x) :
    compute h raw xs ⦃ t => Covers t (peak xs) ⦄ := by
  obtain ⟨result, run, valid⟩ := spec_imp_exists (fast_path raw)
  have guard := StepSignificandCapture.Drag.guard_spec raw
  rw [run, spec_ok] at guard
  simp only [compute, run, bind_tc_ok]
  induction result with
  | none => exact rescan h xs
  | some b =>
    obtain ⟨lo, eq, _⟩ := guard
    obtain ⟨live, upper⟩ := valid
    obtain ⟨m, load, val⟩ := magnitude b live
    change decode b ⦃ t => Covers t (peak xs) ⦄
    rw [load, spec_ok]
    apply m.covers.weaken
    rw [val]
    apply peak_le xs (duration_nonneg b)
    intro x mem
    obtain ⟨d, r, y, someY, applied, sub, mul, le⟩ := reported lo (eq ▸ live) x mem
    have both := upper x.target x.fluid d r x.rate.value x.rate.pos.le sub mul le
    simp only [value, someY, Option.map_some, Option.getD_some, applied]
    exact max_le both.1 both.2

end Pull

theorem square_up (h : Hints) {a : Amount} {x : ℝ} (hx : 0 ≤ x) (ha : Covers a x) :
    squareRoot h .Up a ⦃ b => Covers b (Real.sqrt x) ⦄ := by
  induction a with
  | zero =>
    rw [le_antisymm (show x ≤ 0 from ha) hx, Real.sqrt_zero, squareRoot, spec_ok]
    exact le_rfl
  | overflow => simp [squareRoot, Covers]
  | finite a =>
    obtain ⟨b, run, high⟩ := square_spec h .Up a
    rw [run, spec_ok]
    exact Real.sqrt_le_iff.mpr ⟨b.pos.le, (show x ≤ a.value from ha).trans high⟩

def dragChange (h : Hints) (raw : U64) (xs : List Pull) (spacing : Positive) :
    Result Amount := do
  let peak ← Pull.compute h raw xs
  let term ← quotient peak (.finite spacing)
  squareRoot h .Up term

theorem drag_change (h : Hints) (raw : U64) (xs : List Pull) (spacing : Positive)
    (reported : bit ≤ raw.val → raw.val + 2 < infinity → ∀ x ∈ xs, Pull.Reported raw x) :
    dragChange h raw xs spacing
      ⦃ b => Covers b (Real.sqrt (Pull.peak xs / spacing.value)) ⦄ := by
  obtain ⟨a, run, covers⟩ := spec_imp_exists (Pull.compute_spec h raw xs reported)
  obtain ⟨q, divide, bound⟩ := spec_imp_exists (div_spec spacing (Pull.peak_nonneg xs) covers le_rfl)
  simp only [dragChange, run, divide, bind_tc_ok]
  exact square_up h (div_nonneg (Pull.peak_nonneg xs) spacing.pos.le) bound

end

/-- info: 'Navier.StepEnvelopeCapture.separation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separation_spec

/-- info: 'Navier.StepEnvelopeCapture.Pull.rescan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pull.rescan

/-- info: 'Navier.StepEnvelopeCapture.Pull.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Pull.compute_spec

/-- info: 'Navier.StepEnvelopeCapture.drag_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms drag_change

end Navier.StepEnvelopeCapture
