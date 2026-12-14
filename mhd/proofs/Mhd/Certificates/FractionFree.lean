import Mhd.Certificates.PositiveDefinite

/-!
Fraction-free elimination for the upper-triangle convention of `PositiveDefinite`.
A successful check certifies the same strict pivot test. Candidates can be supplied
as successive row-major upper triangles or recomputed by integer division.
Only the multiplication identities below are used to justify the elimination.
-/

namespace Mhd.Certificates.FractionFree

open PositiveDefinite (quad)

variable {n : ℕ}

private def numerator (a : Fin (n + 1) → Fin (n + 1) → ℤ) (i j : Fin n) : ℤ :=
  a 0 0 * a i.succ j.succ - a 0 i.succ * a 0 j.succ

/-- Enumerate by zero and successor, matching the indices produced by elimination.
This lets kernel reduction reuse evaluations of the original matrix entries. -/
private def forAll : {k : ℕ} → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f 0 && forAll (fun i : Fin k => f i.succ)

private theorem forAll_true {f : Fin n → Bool} : forAll f = true ↔ ∀ i, f i = true := by
  induction n with
  | zero => simp [forAll]
  | succ n ih => rw [forAll, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Validate one elimination, including the signs of both scaling factors. -/
def stepCheck (previous : ℤ) (a : Fin (n + 1) → Fin (n + 1) → ℤ)
    (q : Fin n → Fin n → ℤ) : Bool :=
  decide (0 < previous) && decide (0 < a 0 0) &&
    forAll fun i => forAll fun j => decide (i ≤ j → previous * q i j = numerator a i j)

/-- Multiplication by the positive previous pivot recovers the division-free
Schur step on exactly the entries used in the real quadratic form. -/
theorem step_sound {previous : ℤ} {a : Fin (n + 1) → Fin (n + 1) → ℤ}
    {q : Fin n → Fin n → ℤ} (h : stepCheck previous a q = true)
    (hq : PositiveDefinite.check q = true) : PositiveDefinite.check a = true := by
  simp only [stepCheck, Bool.and_eq_true, forAll_true, decide_eq_true_eq] at h
  rw [PositiveDefinite.check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.1.2, PositiveDefinite.check_iff.mpr ?_⟩
  intro x hx
  change 0 < quad (numerator a) x
  have he : quad (numerator a) x = (previous : ℝ) * quad q x := by
    unfold quad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← h.2 _ _ min_le_max, Int.cast_mul]
    simp only [mul_assoc]
  rw [he]
  exact mul_pos (Int.cast_pos.mpr h.1.1) (PositiveDefinite.quad_pos hq x hx)

/-- Number of entries in a single upper triangle. -/
private def triangle (n : ℕ) : ℕ := n * (n + 1) / 2

/-- One upper triangle per successor matrix, in decreasing dimension. -/
def traceLength : ℕ → ℕ
  | 0 => 0
  | k + 1 => triangle k + traceLength k

private abbrev Trace (n : ℕ) := {t : List ℤ // t.length = traceLength n}

private def tail (qs : Trace (n + 1)) : Trace n :=
  ⟨qs.val.drop (triangle n), by
    rw [List.length_drop, qs.property, traceLength, Nat.add_sub_cancel_left]⟩

private theorem index_lt (i j : Fin n) :
    triangle n - triangle (n - i.val) + (j.val - i.val) < triangle n := by
  have hm : triangle (n - i.val) ≤ triangle n :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le ..) (Nat.succ_le_succ (Nat.sub_le ..)))
  have ht : n - i.val ≤ triangle (n - i.val) := by
    unfold triangle
    have h := Nat.mul_le_mul_left (n - i.val) (show 2 ≤ n - i.val + 1 by omega)
    omega
  omega

/-- Row-major upper triangle. There are `triangle (n - i)` entries from row `i`
onwards. Only accesses with `i ≤ j` are used by the checker. -/
private def fromTrace (qs : Trace (n + 1)) (i j : Fin n) : ℤ :=
  qs.val[triangle n - triangle (n - i.val) + (j.val - i.val)]'(by
    rw [qs.property, traceLength]
    exact lt_of_lt_of_le (index_lt i j) (Nat.le_add_right ..))

private def next (previous : ℤ) (a : Fin (n + 1) → Fin (n + 1) → ℤ)
    (qs : Option (Trace (n + 1))) : Fin n → Fin n → ℤ :=
  match qs with
  | some t => fromTrace t
  | none => fun i j => numerator a i j / previous

private def run : {k : ℕ} → ℤ → (Fin k → Fin k → ℤ) → Option (Trace k) → Bool
  | 0, _, _, _ => true
  | _ + 1, previous, a, qs =>
    let q := next previous a qs
    stepCheck previous a q && run (a 0 0) q (qs.map tail)

private theorem run_sound {previous : ℤ} {a : Fin n → Fin n → ℤ} {qs : Option (Trace n)}
    (h : run previous a qs = true) : PositiveDefinite.check a = true := by
  induction n generalizing previous with
  | zero => rfl
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    exact step_sound h.1 (ih h.2)

/-- Check a nonempty matrix against an exact-length flat quotient trace,
starting with divisor one. Lower-triangle entries of the input are ignored. -/
def check (a : Fin n → Fin n → ℤ) (qs : List ℤ) : Bool :=
  if h : qs.length = traceLength n then decide (n ≠ 0) && run 1 a (some ⟨qs, h⟩)
  else false

theorem check_sound {a : Fin n → Fin n → ℤ} {qs : List ℤ} (h : check a qs = true) :
    PositiveDefinite.check a = true := by
  unfold check at h
  split at h
  · exact run_sound (Bool.and_eq_true _ _ ▸ h).2
  · contradiction

/-- Recompute the quotients and subject them to the same exact checks. -/
def recompute (a : Fin n → Fin n → ℤ) : Bool :=
  decide (n ≠ 0) && run 1 a none

theorem recompute_sound {a : Fin n → Fin n → ℤ} (h : recompute a = true) :
    PositiveDefinite.check a = true :=
  run_sound (Bool.and_eq_true _ _ ▸ h).2

end Mhd.Certificates.FractionFree
