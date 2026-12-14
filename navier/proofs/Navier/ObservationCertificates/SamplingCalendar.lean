import Navier.ObservationCertificates.ScalarRecurrence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted calendars at a common cursor

Past observations have natural ages and scalar weights. A continuation gives successive forward
gaps and weights. The fixed lag function is indexed in the source's original time units. The
completed quadratic form is defined by its full pair sum, independently of the update rule.
-/

namespace Navier.ObservationCertificates.SamplingCalendar

open scoped BigOperators

variable {F : Type*} [Field F]

abbrev Calendar (F : Type*) := List (ℕ × F)

/-- Integrate a test function against the signed atomic weights of a calendar. -/
def weightedSum : Calendar F → (ℕ → F) → F
  | [], _ => 0
  | (a, w) :: p, f => w * f a + weightedSum p f

theorem weightedSum_add (p : Calendar F) (f h : ℕ → F) :
    weightedSum p (fun a => f a + h a) = weightedSum p f + weightedSum p h := by
  induction p with
  | nil => simp [weightedSum]
  | cons e p ih => simp only [weightedSum, ih]; ring

theorem weightedSum_mul (p : Calendar F) (v : F) (f : ℕ → F) :
    weightedSum p (fun a => v * f a) = v * weightedSum p f := by
  induction p with
  | nil => simp [weightedSum]
  | cons e p ih => simp only [weightedSum, ih]; ring

/-- The full weighted covariance form, including diagonal and coincident observations. -/
def quadratic (γ : ℕ → F) (p : Calendar F) : F :=
  weightedSum p fun a => weightedSum p fun b => γ (Nat.dist a b)

/-- Covariance of the past sum with one future observation at offset k. -/
def signature (γ : ℕ → F) (p : Calendar F) (k : ℕ) : F :=
  weightedSum p fun a => γ (a + k)

/-- Advance the common cursor g source steps without taking an observation. -/
def age (g : ℕ) (p : Calendar F) : Calendar F := p.map fun e => (e.1 + g, e.2)

theorem weightedSum_age (g : ℕ) (p : Calendar F) (f : ℕ → F) :
    weightedSum (age g p) f = weightedSum p (fun a => f (a + g)) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change e.2 * f (e.1 + g) + weightedSum (age g p) f = _
    rw [ih]
    rfl

theorem quadratic_age (γ : ℕ → F) (g : ℕ) (p : Calendar F) :
    quadratic γ (age g p) = quadratic γ p := by
  simp only [quadratic, weightedSum_age, Nat.dist_add_add_right]

theorem signature_age (γ : ℕ → F) (g : ℕ) (p : Calendar F) (k : ℕ) :
    signature γ (age g p) k = signature γ p (g + k) := by
  simp only [signature, weightedSum_age, Nat.add_assoc]

/-- Advance by the given gap and take the indicated weighted observation at the new cursor. -/
def observe (p : Calendar F) (e : ℕ × F) : Calendar F := (0, e.2) :: age e.1 p

theorem quadratic_cons_zero (γ : ℕ → F) (p : Calendar F) (w : F) :
    quadratic γ ((0, w) :: p) =
      quadratic γ p + 2 * w * signature γ p 0 + w ^ 2 * γ 0 := by
  simp only [quadratic, signature, weightedSum, Nat.dist_zero_left, Nat.dist_zero_right,
    Nat.add_zero, weightedSum_add, weightedSum_mul]
  ring

theorem quadratic_observe (γ : ℕ → F) (p : Calendar F) (e : ℕ × F) :
    quadratic γ (observe p e) =
      quadratic γ p + 2 * e.2 * signature γ p e.1 + e.2 ^ 2 * γ 0 := by
  simp only [observe, quadratic_cons_zero, quadratic_age, signature_age, Nat.add_zero]

theorem signature_observe (γ : ℕ → F) (p : Calendar F) (e : ℕ × F) (k : ℕ) :
    signature γ (observe p e) k = e.2 * γ k + signature γ p (e.1 + k) := by
  change e.2 * γ (0 + k) + signature γ (age e.1 p) k = _
  rw [Nat.zero_add, signature_age]

/-- Interpret the continuation in chronological order. Zero gaps and signed weights are allowed. -/
def extend (p future : Calendar F) : Calendar F := future.foldl observe p

omit [Field F] in
theorem extend_append (p u v : Calendar F) : extend p (u ++ v) = extend (extend p u) v :=
  List.foldl_append

/-- Absolute forward dates of all observations, measured from the initial cursor. -/
def dates : Calendar F → Calendar F
  | [] => []
  | (g, w) :: u => age g ((0, w) :: dates u)

theorem weightedSum_zero (p : Calendar F) : weightedSum p (fun _ => 0) = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [weightedSum, ih]

/-- Concatenation has exactly one cross term: every future weight tests the past signature
at its absolute forward offset from the common cursor. -/
theorem quadratic_extend (γ : ℕ → F) (p u : Calendar F) :
    quadratic γ (extend p u) = quadratic γ p +
      2 * weightedSum (dates u) (signature γ p) + quadratic γ (dates u) := by
  induction u generalizing p with
  | nil => simp [extend, dates, quadratic, weightedSum]
  | cons e u ih =>
    change quadratic γ (extend (observe p e) u) = _
    rw [ih, quadratic_observe]
    have cross : weightedSum (dates u) (signature γ (observe p e)) =
        e.2 * weightedSum (dates u) γ +
          weightedSum (dates u) (fun a => signature γ p (a + e.1)) := by
      have hf : signature γ (observe p e) =
          fun a => e.2 * γ a + signature γ p (a + e.1) := by
        funext a
        rw [signature_observe, Nat.add_comm e.1]
      rw [hf, weightedSum_add, weightedSum_mul]
    rw [cross]
    simp only [dates, weightedSum_age, weightedSum, Nat.zero_add, quadratic_age,
      quadratic_cons_zero, signature, Nat.add_zero]
    ring

theorem quadratic_from_empty (γ : ℕ → F) (u : Calendar F) :
    quadratic γ (extend [] u) = quadratic γ (dates u) := by
  rw [quadratic_extend]
  change 0 + 2 * weightedSum (dates u) (fun _ => 0) + _ = _
  rw [weightedSum_zero, mul_zero, zero_add, zero_add]

/-- Observational equivalence in the completed quadratic form under all common continuations. -/
def ContinuationEq (γ : ℕ → F) (p q : Calendar F) : Prop :=
  ∀ u, quadratic γ (extend p u) = quadratic γ (extend q u)

theorem ContinuationEq.extend {γ : ℕ → F} {p q : Calendar F} (h : ContinuationEq γ p q)
    (u : Calendar F) : ContinuationEq γ (extend p u) (extend q u) := by
  intro v
  simpa only [← extend_append] using h (u ++ v)

private theorem preserve_signature {γ : ℕ → F} {p q : Calendar F}
    (v : quadratic γ p = quadratic γ q) (s : ∀ k, signature γ p k = signature γ q k)
    (u : Calendar F) : quadratic γ (extend p u) = quadratic γ (extend q u) := by
  induction u generalizing p q with
  | nil => exact v
  | cons e u ih =>
    apply ih (p := observe p e) (q := observe q e)
    · rw [quadratic_observe, quadratic_observe, v, s]
    · intro k
      rw [signature_observe, signature_observe, s]

/-- The empty continuation fixes the completed variance; the unit singleton at every forward
offset recovers the entire cross-covariance signature. Together these tests suffice. -/
theorem continuationEq_iff [CharZero F] (γ : ℕ → F) (p q : Calendar F) :
    ContinuationEq γ p q ↔
      quadratic γ p = quadratic γ q ∧ ∀ k, signature γ p k = signature γ q k := by
  constructor
  · intro h
    have hv : quadratic γ p = quadratic γ q := h []
    refine ⟨hv, fun k => ?_⟩
    have ht : quadratic γ (observe p (k, 1)) = quadratic γ (observe q (k, 1)) := h [(k, 1)]
    simpa [quadratic_observe, hv] using ht
  · rintro ⟨v, s⟩ u
    exact preserve_signature v s u

/-- A monic forward recurrence with the supplied d lower coefficients in increasing lag order. -/
def Recurs {d : ℕ} (c : Fin d → F) (f : ℕ → F) : Prop :=
  ∀ n, f (n + d) = ∑ i, c i * f (n + i.val)

theorem signature_recurs {d : ℕ} {c : Fin d → F} {γ : ℕ → F} (step : Recurs c γ)
    (p : Calendar F) : Recurs c (signature γ p) := by
  induction p with
  | nil => intro n; simp [signature, weightedSum]
  | cons e p ih =>
    intro n
    change e.2 * γ (e.1 + (n + d)) + signature γ p (n + d) =
      ∑ i, c i * (e.2 * γ (e.1 + (n + i.val)) + signature γ p (n + i.val))
    rw [← Nat.add_assoc, step, ih]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, Nat.add_assoc, mul_left_comm]

theorem Recurs.eq_of_initial {d : ℕ} {c : Fin d → F} {f h : ℕ → F}
    (hf : Recurs c f) (hh : Recurs c h) (initial : ∀ i : Fin d, f i = h i) :
    ∀ k, f k = h k := by
  intro k
  apply ScalarRecurrence.eq_of_common_recurrence (start := 0) (coeff := c)
    (fun n _ => hf n) (fun n _ => hh n) _ (Nat.zero_le k)
  simpa only [Nat.zero_add] using initial

/-- With a recurrence for the fixed covariance sequence, its first d cross probes are complete.
The degree is allowed to depend on the source law and readout. -/
theorem continuationEq_iff_probes [CharZero F] {d : ℕ} {c : Fin d → F} {γ : ℕ → F}
    (step : Recurs c γ) (p q : Calendar F) :
    ContinuationEq γ p q ↔ quadratic γ p = quadratic γ q ∧
      ∀ i : Fin d, signature γ p i = signature γ q i := by
  rw [continuationEq_iff]
  exact ⟨fun ⟨v, s⟩ => ⟨v, fun i => s i⟩, fun ⟨v, s⟩ =>
    ⟨v, (signature_recurs step p).eq_of_initial (signature_recurs step q) s⟩⟩

end Navier.ObservationCertificates.SamplingCalendar

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.quadratic_extend'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.quadratic_extend

/-- info: 'Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_probes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.SamplingCalendar.continuationEq_iff_probes
