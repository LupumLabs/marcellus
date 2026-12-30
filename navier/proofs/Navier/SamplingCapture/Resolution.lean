import Navier.SamplingCapture.Clock
import Navier.SamplingCapture.Search

/-! Resolution and restart on the original physical clock. The comparison
callback uses a single nearest-even rounding of origin + k * interval. -/

namespace Navier.SamplingCapture

open Aeneas Aeneas.Std Result WP NavierSamplingCapture
open Navier.ExactRoundCapture
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section
open scoped Classical

private def cmp : core.cmp.PartialOrd ℝ ℝ where
  partialEqInst := { eq := fun a b => ok (decide (a = b)) }
  partial_cmp := fun a b => ok (some (if a < b then .lt else if b < a then .gt else .eq))
  gt := fun a b => ok (decide (b < a))

def Resolved (origin gap h : ℝ) : Prop :=
  h < gap ∨ (gap = h ∧ ∃ m : ℕ, origin = m * h)

/-- The remainder callback only needs to decide alignment at equal spacing. -/
theorem resolves_spec {T : Type} (fn : core.ops.function.FnOnce T Unit Bool) (ctx : T)
    (origin gap h : ℝ)
    (test : gap = h → ∃ b, fn.call_once ctx () = ok b ∧ (b = true ↔ ∃ m : ℕ, origin = m * h)) :
    grid.resolves cmp fn gap h ctx ⦃ b => b = true ↔ Resolved origin gap h ⦄ := by
  simp only [grid.resolves, cmp, bind_tc_ok, decide_eq_true_eq, Resolved]
  by_cases gt : h < gap
  · simp [gt, spec_ok]
  by_cases eq : gap = h
  · obtain ⟨b, call, iff⟩ := test eq
    simp [eq, call, spec_ok, iff]
  simp [gt, eq, spec_ok]

/-- The adjacent subtraction is exact even for subnormal spacing. -/
theorem spacing_exact (w : U64) (finite : exponent w < 2047) :
    exponent (nearestEven (spacing (scale w)) false) < 2047 ∧
    realValue (nearestEven (spacing (scale w)) false) = spacing (scale w) := by
  have bound : scale w ≤ 2045 := by unfold scale; omega
  have pos := spacing_pos (scale w)
  have small : spacing (scale w) < overflow := by
    unfold overflow
    linarith [spacing_mono bound, spacing_pos 2045]
  have h := round_clock (k := scale w) pos.le small (by linarith)
  exact ⟨h.1, h.2.2 1 (by simp)⟩

/-- The search callback adds one before converting. Even the last legal
index of a full u32 range has an exact binary64 conversion. -/
theorem index_spec (i count : U32) (remaining : i.val < count.val) :
    i + 1#u32 ⦃ j => j.val = i.val + 1 ∧
      exponent (nearestEven j.val false) < 2047 ∧
      realValue (nearestEven j.val false) = (i.val : ℝ) + 1 ⦄ := by
  obtain ⟨j, add, hj⟩ := spec_imp_exists (U32.add_spec (x := i) (y := 1#u32) (by scalar_tac))
  change j.val = i.val + 1 at hj
  have cap : j.val < 2^32 := j.hBounds
  have fits := integer j.val (cap.trans (show 2^32 < (2 : ℕ)^53 by decide))
  rw [add, spec_ok]
  exact ⟨hj, fits.1, by rw [fits.2, hj, Nat.cast_add, Nat.cast_one]⟩

variable (origin gap : ℝ)

def exactTime (i : ℕ) : ℝ := origin + i * gap

def clock (i : ℕ) : U64 := nearestEven (exactTime origin gap i) false

def target (i : ℕ) : ℝ := realValue (clock origin gap (i + 1))

def width (n : ℕ) := spacing (scale (clock origin gap n))

/-- No rounded target can be lost to a tie, including at a binade boundary. -/
theorem separated {n : ℕ} (start : 0 ≤ origin) (positive : 0 < gap)
    (finite : exponent (clock origin gap n) < 2047)
    (resolved : Resolved origin gap (width origin gap n)) :
    (∀ i, i ≤ n → exponent (clock origin gap i) < 2047 ∧
      |exactTime origin gap i - realValue (clock origin gap i)| ≤ width origin gap n / 2) ∧
    (∀ i, 0 < i → i ≤ n → origin < realValue (clock origin gap i)) ∧
    (∀ i j, i < j → j ≤ n →
      realValue (clock origin gap i) < realValue (clock origin gap j)) := by
  let k := scale (clock origin gap n)
  have nonneg (i : ℕ) : 0 ≤ exactTime origin gap i := by unfold exactTime; positivity
  have small : exactTime origin gap n < overflow := by
    have h := (nearestEven_correct _ false).finite.mp finite
    rwa [abs_of_nonneg (nonneg n)] at h
  have top := below _ (nonneg n) finite
  have facts (i : ℕ) (hi : i ≤ n) := by
    have le : exactTime origin gap i ≤ exactTime origin gap n :=
      add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) positive.le) _
    exact round_clock (k := k) (nonneg i) (le.trans_lt small) (le.trans_lt top)
  have error (i : ℕ) (hi : i ≤ n) :
      |exactTime origin gap i - realValue (clock origin gap i)| ≤ width origin gap n / 2 :=
    by linarith only [show 2 * |exactTime origin gap i - realValue (clock origin gap i)| ≤
      width origin gap n from (facts i hi).2.1]
  have aligned (eq : gap = width origin gap n) (m : ℕ) (base : origin = m * width origin gap n)
      (i : ℕ) (hi : i ≤ n) : realValue (clock origin gap i) = exactTime origin gap i := by
    apply (facts i hi).2.2 (m + i)
    change origin + i * gap = ↑(m + i) * width origin gap n
    rw [Nat.cast_add, add_mul, ← base, ← eq]
  have delta (i j : ℕ) (lt : i < j) : exactTime origin gap i + gap ≤ exactTime origin gap j := by
    have nat : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    unfold exactTime
    linarith [mul_le_mul_of_nonneg_right nat positive.le]
  refine ⟨fun i hi => ⟨(facts i hi).1, error i hi⟩, ?_, ?_⟩
  · intro i pi hi
    have lower := delta 0 i pi
    simp only [exactTime, Nat.cast_zero, zero_mul, add_zero] at lower
    rcases resolved with gt | ⟨eq, m, base⟩
    · have h := (abs_le.mp (error i hi)).2
      unfold exactTime at h
      linarith
    rw [aligned eq m base i hi, exactTime]
    linarith
  · intro i j lt hj
    have hi := lt.le.trans hj
    have lower := delta i j lt
    rcases resolved with gt | ⟨eq, m, base⟩
    · linarith [(abs_le.mp (error i hi)).1, (abs_le.mp (error j hj)).2]
    rw [aligned eq m base i hi, aligned eq m base j hj]
    linarith

/-- A resumed run exposes exactly the future suffix. The index is relative
to the original origin, even when a step ends between targets. -/
theorem resume_spec {T : Type} (fn : core.ops.function.Fn T U32 Bool) (ctx : T)
    (start count : U32) (time : ℝ) (order : start.val ≤ count.val)
    (pos : 0 ≤ origin) (positive : 0 < gap)
    (finite : exponent (clock origin gap count.val) < 2047)
    (resolved : Resolved origin gap (width origin gap count.val))
    (compares : Compares fn ctx (fun i => target origin gap i ≤ time) start count) :
    grid.first_after fn start count ctx ⦃ r =>
      start.val ≤ r.val ∧ r.val ≤ count.val ∧
      ∀ i, start.val ≤ i → i < count.val → (r.val ≤ i ↔ time < target origin gap i) ⦄ := by
  have strict := (separated origin gap pos positive finite resolved).2.2
  have down (i j : ℕ) (_ : start.val ≤ i) (le : i ≤ j) (hj : j < count.val)
      (h : target origin gap j ≤ time) : target origin gap i ≤ time := by
    rcases le.eq_or_lt with rfl | lt
    · exact h
    exact (strict (i + 1) (j + 1) (by omega) hj).le.trans h
  obtain ⟨r, eq, lo, hi, cut⟩ :=
    spec_imp_exists (first_after_spec fn ctx _ start count order compares down)
  rw [eq, spec_ok]
  refine ⟨lo, hi, fun i a b => ?_⟩
  exact (not_lt.symm.trans (not_congr (cut i a b)).symm).trans not_le

end

/-- info: 'Navier.SamplingCapture.resolves_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms resolves_spec

/-- info: 'Navier.SamplingCapture.spacing_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spacing_exact

/-- info: 'Navier.SamplingCapture.index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms index_spec

/-- info: 'Navier.SamplingCapture.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms separated

/-- info: 'Navier.SamplingCapture.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms resume_spec

end Navier.SamplingCapture
