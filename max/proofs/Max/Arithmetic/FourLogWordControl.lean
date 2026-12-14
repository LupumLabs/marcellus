import Max.Arithmetic.FourLogWordSearch

/-!
. Saturated Bézout families with exponents (1, 1).
The replay domain can have holes, even with just one ready shift.
Coordinate crossings suffice only under the hypotheses in short_covers.
-/

namespace Max.Arithmetic.FourLogWordControl

open FourLogProjection FourLogDescent FourLogProducer FourLogMinors FourLogSaturation
open FourLogWidth FourLogReplay FourLogSeed FourLogPinned FourLogExponentScan

set_option autoImplicit false

private def anchored (c d : Vector4) (hc : content c d = 1) (hi : Independent c d) :
    Seed c d c :=
  ⟨d, hi, hc, spans_of_content hi ⟨1, 1, 0, one_ne_zero, by simp [combine]⟩
    ⟨1, 0, 1, one_ne_zero, by simp [combine]⟩ hc⟩

def unit : Fin 4 → ℕ := fun _ => 1

def gapTarget : Vector4 := ![3 * 2 ^ 62, 2 ^ 61, 1, 0]
def gapMate : Vector4 := ![3 * 2 ^ 62, 5 * 2 ^ 61, 1, 1]

def gapSeed : Seed gapTarget gapMate gapTarget :=
  anchored _ _ (by decide) ⟨2, 3, by decide⟩

def gap : Family := gapSeed.family 1 1

private lemma one : Eligible 1 1 1 := by unfold Eligible; decide

private lemma coeff : Int.gcdA 1 1 = 1 ∧ Int.gcdB 1 1 = 0 := by
  change Nat.gcdA 1 1 = 1 ∧ Nat.gcdB 1 1 = 0
  simp [Nat.gcdA, Nat.gcdB, Nat.xgcd, Nat.xgcdAux_rec (show 0 < 1 by decide)]

theorem gap_candidate (k : ℤ) : Candidate gapTarget gapMate gapTarget (gap.eval k) :=
  (gapSeed.family_spec one k).1

-- The (0,1) product peaks at shifts 2 and 3. Its minor stays fixed.
theorem gap_cross (k : ℤ) :
    (gap.eval k).u 0 * (gap.eval k).v 1 = 3 * 2 ^ 123 * k * (5 - k) := by
  simp [gap, gapSeed, anchored, Seed.family, Family.eval, combine, gapTarget, gapMate,
    coeff.1, coeff.2]
  ring

theorem gap_ready (k : ℤ) :
    Ready unit (gap.eval k) ↔ k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 := by
  constructor
  · intro ok
    have bound := ok.safe.cross 0 1 (by decide)
    rw [fits, gap_cross] at bound
    have lo : 0 ≤ k := by
      by_contra! h
      have : k ≤ -1 := by omega
      nlinarith only [bound.1, this, sq_nonneg (k + 1)]
    have hi : k ≤ 5 := by
      by_contra! h
      have : 6 ≤ k := by omega
      nlinarith only [bound.1, this, sq_nonneg (k - 6)]
    by_contra miss
    have lower : 2 ≤ k := by omega
    have upper : k ≤ 3 := by omega
    nlinarith only [bound.2, mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr upper)]
  · simp only [gap, Seed.family, coeff.1, coeff.2, ready_iff, storable_iff, safe_iff]
    rintro (rfl | rfl | rfl | rfl) <;> decide

/-- In the gap only one of the twelve products fails. The exponents are
both one, so storing the columns also checks reconstruction products. -/
theorem gap_fits :
    (∀ i, fits (gapTarget i) ∧ fits (gapMate i)) ∧ (gap.eval 1).product unit < 2 ^ 128 ∧
    (∀ k ∈ ([2, 3] : List ℤ), Storable (gap.eval k) ∧ Ordered (gap.eval k) ∧
      cost unit (gap.eval k).u < 2 ^ 128 ∧ cost unit (gap.eval k).v < 2 ^ 128 ∧
      ∀ i j, i ≠ j → (fits ((gap.eval k).u i * (gap.eval k).v j) ↔ i ≠ 0 ∨ j ≠ 1)) := by
  simp only [gap, Seed.family, coeff.1, coeff.2, storable_iff]
  refine ⟨by decide, by decide, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl) <;> decide

def loneTarget : Vector4 := ![2 ^ 61, 2 ^ 61, 1, 1]
def loneMate : Vector4 := ![2 ^ 61, 8 * 2 ^ 61, 2 ^ 64, 1]

def loneSeed : Seed loneTarget loneMate loneTarget :=
  anchored _ _ (by decide) ⟨0, 1, by decide⟩

def lone : Family := loneSeed.family 1 1

theorem lone_candidate (k : ℤ) : Candidate loneTarget loneMate loneTarget (lone.eval k) :=
  (loneSeed.family_spec one k).1

def sparse : Fin 4 → ℕ := ![1, 1, 0, 1]

theorem lone_inputs :
    ∀ i, fits (loneTarget i) ∧ fits (loneMate i) ∧ (sparse i = 0 ↔ i = 2) := by decide

-- Three off-diagonal products alone pin the shift.
theorem lone_unique {h : Fin 4 → ℕ} {k : ℤ} (ok : Ready h (lone.eval k)) : k = 4 := by
  have l := (ok.safe.cross 2 1 (by decide)).1
  have r := (ok.safe.cross 0 2 (by decide)).2
  have q := (ok.safe.cross 0 1 (by decide)).1
  simp [lone, loneSeed, anchored, Seed.family, Family.eval, combine, loneTarget, loneMate,
    coeff.1, coeff.2] at l r q
  have lo : 4 ≤ k := by
    by_contra! h
    have : k ≤ 3 := by omega
    nlinarith only [l, this, sq_nonneg (k - 3)]
  have hi : k ≤ 10 := by
    by_contra! h
    have : 11 ≤ k := by omega
    nlinarith only [q, this, sq_nonneg (k - 11)]
  by_contra miss
  have lower : 5 ≤ k := by omega
  nlinarith only [r, lower, mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr hi)]

/-- With positive weights the only ready point costs too much for a word.
Setting one weight to zero brings it within budget. -/
theorem missed :
    let ks := shifts lone.a lone.b lone.u lone.v
    ks.length = 17 ∧ (∀ h k, k ∈ ks → ¬ Ready h (lone.eval k)) ∧
      Ready unit (lone.eval 4) ∧ 2 ^ 128 ≤ (lone.eval 4).product unit ∧
      Ready sparse (lone.eval 4) ∧ (lone.eval 4).product sparse < 2 ^ 128 := by
  intro ks
  have missing : 4 ∉ ks := by
    simp only [ks, lone, Seed.family, coeff.1, coeff.2]
    decide
  refine ⟨?_, fun _ _ hk ok => missing (lone_unique ok ▸ hk), ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [ks, lone, Seed.family, coeff.1, coeff.2, ready_iff, storable_iff, safe_iff]
    decide

private lemma signs_coeff {x y : ℤ} (he : Eligible 1 x y) :
    Int.gcdA x y = x ∧ Int.gcdB x y = 0 := by
  obtain ⟨hx, hy, hb, _⟩ := he
  obtain rfl | rfl : x = 1 ∨ x = -1 := by omega
  all_goals obtain rfl | rfl : y = 1 ∨ y = -1 := by omega
  · exact coeff
  · exact ⟨coeff.1, (congrArg Neg.neg coeff.2).trans neg_zero⟩
  · exact ⟨congrArg Neg.neg coeff.1, coeff.2⟩
  · exact ⟨congrArg Neg.neg coeff.1, (congrArg Neg.neg coeff.2).trans neg_zero⟩

private def overflow (t : Terms) : Bool :=
  decide (∃ i j, i ≠ j ∧ 2 ^ 127 < (t.u i * t.v j).natAbs)

private lemma overflow_signs {x y : ℤ} (he : Eligible 1 x y) :
    let f := loneSeed.family x y
    (shifts f.a f.b f.u f.v).all (fun k => overflow (f.eval k)) = true := by
  simp only [Seed.family, (signs_coeff he).1, (signs_coeff he).2]
  obtain ⟨hx, hy, hb, _⟩ := he
  obtain rfl | rfl : x = 1 ∨ x = -1 := by omega
  all_goals obtain rfl | rfl : y = 1 ∨ y = -1 := by omega
  all_goals decide

/-- Scanning all four signed pairs at cap one still misses the witness. -/
theorem missed_signs {x y : ℤ} (he : Eligible 1 x y) (h : Fin 4 → ℕ) :
    let f := loneSeed.family x y
    ∀ k ∈ shifts f.a f.b f.u f.v, ¬ Ready h (f.eval k) ∧ ¬ Ready h (f.eval k).swap := by
  intro f k hk
  have ov := List.all_eq_true.mp (overflow_signs he) k hk
  change overflow (f.eval k) = true at ov
  simp only [overflow, decide_eq_true_eq] at ov
  obtain ⟨i, j, ne, bad⟩ := ov
  have ban : ¬ fits ((f.eval k).u i * (f.eval k).v j) := by unfold fits; omega
  refine ⟨fun hr => ban (hr.safe.cross i j ne), fun hr => ban ?_⟩
  rw [mul_comm]
  exact hr.safe.cross j i ne.symm

-- The search with word boundaries recovers the sole ready product.
#guard
  match loneSeed.wordPair sparse 1 1, loneSeed.wordPair unit 1 1 with
  | some t, some u =>
    t.product sparse == (lone.eval 4).product sparse && u.product unit == (lone.eval 4).product unit
  | _, _ => false

-- One zero weight forces the extended pool, even with a word-sized cap.
#guard
  let j := (lone.eval 4).product sparse
  match loneSeed.searchWords sparse 1 j 4, loneSeed.searchWords sparse 1 (j - 1) 4 with
  | .found t, .infeasible => t.product sparse == j
  | _, _ => false

-- With positive weights the cheapest shift hits exactly +2^127 in one cross
-- product. A more expensive coordinate shift works for the same pair.
#guard
  let c : Vector4 := ![2 ^ 62, 3 * 2 ^ 62, 1, 0]
  let d : Vector4 := ![-(2 ^ 62), 4 * 2 ^ 62, 0, 1]
  let s := anchored c d (by decide) ⟨2, 3, by decide⟩
  let cheap := s.forPair unit 1 1
  let next := (s.family 1 1).eval 1
  let j := next.product unit
  match s.budgetPair unit j 1 1 with
  | some t => cheap.u 0 * cheap.v 1 == 2 ^ 127 && cheap.product unit < j &&
      j < 2 ^ 128 && t.product unit == j && decide (Ready unit t)
  | none => false

end Max.Arithmetic.FourLogWordControl
