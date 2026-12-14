import Max.BackwardEuler.BackwardEulerWindowArithmetic
import Max.BackwardEuler.BackwardEulerWordCaptureDecode

/-! # Integer dot products and coverage in the extracted Euler window verifier -/

namespace Max.BackwardEulerWindowSpectrum

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic (fractionValid fractionValue fractionValue_nonneg mul_spec new_spec
  ratioValue same_spec whole_spec)
open Max.GuardFaceEulerWordCapture (add_int mul_int widen_i64)
open Max.SwitchedQuadraticReadCapture (RowPass bind_ok_iff index_of_ok loop_post pass_increment scan_ok
  usize_add_of_ok usize_mul_of_ok)
open scoped BigOperators

set_option autoImplicit false

/-- The natural degree decoded from a slot in a frame or a grouped certificate. -/
def degreeAt (degrees : Slice U64) (i : ℕ) : ℕ :=
  (degrees.val[i]?.map UScalar.val).getD 0

/-- A signed coordinate of a column in the submitted column-major frame. -/
def coordinateAt (vectors : Slice I32) (i : ℕ) : ℤ :=
  (vectors.val[i]?.map IScalar.val).getD 0

theorem degreeAt_of_index {degrees : Slice U64} {i : Usize} {x : U64}
    (run : degrees.index_usize i = ok x) : degreeAt degrees i.val = x.val := by
  simp [degreeAt, index_of_ok run]

private theorem coordinateAt_of_index {vectors : Slice I32} {i : Usize} {x : I32}
    (run : vectors.index_usize i = ok x) : coordinateAt vectors i.val = x.val := by
  simp [coordinateAt, index_of_ok run]

private theorem widen_i32 (x : I32) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem dot_value (body : Usize × I128 → Result (ControlFlow (Usize × I128) I128))
    (n : Usize) (term : ℕ → ℤ)
    (step : ∀ i total c, body (i, total) = ok c →
      match c with
      | cont (j, next) => i.val < n.val ∧ j.val = i.val + 1 ∧ next.val = total.val + term i.val
      | done out => n.val ≤ i.val ∧ out = total)
    {out : I128} (run : loop body (0#usize, 0#i128) = ok out) :
    out.val = ∑ j ∈ Finset.range n.val, term j := by
  let inv (q : Usize × I128) := q.1.val ≤ n.val ∧ q.2.val = ∑ j ∈ Finset.range q.1.val, term j
  refine loop_post body (fun q => n.val - q.1.val) inv (fun z => z.val = _) ?_ ?_ _ ?_ out run
  · rintro ⟨i, total⟩ ⟨j, next⟩ prior continuation
    obtain ⟨inside, inc, add⟩ := step i total _ continuation
    change (j.val ≤ n.val ∧ next.val = ∑ k ∈ Finset.range j.val, term k) ∧
      n.val - j.val < n.val - i.val
    exact ⟨⟨by omega, by rw [inc, Finset.sum_range_succ, add, prior.2]⟩, by omega⟩
  · rintro ⟨i, total⟩ z prior finish
    obtain ⟨outside, rfl⟩ := step i total _ finish
    have eq : i.val = n.val := Nat.le_antisymm prior.1 outside
    simpa only [eq] using prior.2
  · simp [inv]

/-- The successful signed accumulation uses the submitted generator row and frame column. -/
theorem eigen_dot_value {s : Slice I64} {n row start : Usize} {vectors : Slice I32} {out : I128}
    (run : check_eigenvector_loop0_loop0 s n vectors start row 0#usize 0#i128 = ok out) :
    out.val = ∑ j ∈ Finset.range n.val,
      BackwardEulerWordCapture.numerator s (row.val * n.val + j) * coordinateAt vectors (start.val + j) := by
  refine dot_value (fun q => check_eigenvector_loop0_loop0.body s n vectors start row q.1 q.2) n
    (fun j => BackwardEulerWordCapture.numerator s (row.val * n.val + j) * coordinateAt vectors (start.val + j)) ?_ run
  intro i total c step
  by_cases inside : i < n
  · simp only [check_eigenvector_loop0_loop0.body, if_pos inside, lift, bind_tc_ok, bind_ok_iff] at step
    obtain ⟨_, rowRun, _, slotRun, _, entryRun, _, offsetRun, _, coordRun, _, termRun,
      _, sumRun, _, inc, step⟩ := step
    cases step
    refine ⟨inside, by simpa using usize_add_of_ok inc, ?_⟩
    have entry := BackwardEulerWordCapture.numerator_of_index entryRun
    rw [usize_add_of_ok slotRun, usize_mul_of_ok rowRun] at entry
    have coord := coordinateAt_of_index coordRun
    rw [usize_add_of_ok offsetRun] at coord
    simp only [add_int sumRun, mul_int termRun, widen_i64, widen_i32, entry, coord]
  · simp only [check_eigenvector_loop0_loop0.body, if_neg inside] at step
    cases step
    exact ⟨le_of_not_gt inside, rfl⟩

/-- The successful inner-product scan computes the integer dot product of two columns. -/
theorem basis_dot_value {vectors : Slice I32} {n left right : Usize} {out : I128}
    (run : basis_dot vectors n left right = ok out) :
    out.val = ∑ j ∈ Finset.range n.val, coordinateAt vectors (left.val + j) * coordinateAt vectors (right.val + j) := by
  refine dot_value (fun q => basis_dot_loop.body vectors n left right q.1 q.2) n
    (fun j => coordinateAt vectors (left.val + j) * coordinateAt vectors (right.val + j)) ?_ run
  intro i total c step
  by_cases inside : i < n
  · simp only [basis_dot_loop.body, if_pos inside, lift, bind_tc_ok, bind_ok_iff] at step
    obtain ⟨_, leftOffset, _, leftRun, _, rightOffset, _, rightRun, _, termRun,
      _, sumRun, _, inc, step⟩ := step
    cases step
    refine ⟨inside, by simpa using usize_add_of_ok inc, ?_⟩
    have l := coordinateAt_of_index leftRun
    have r := coordinateAt_of_index rightRun
    rw [usize_add_of_ok leftOffset] at l
    rw [usize_add_of_ok rightOffset] at r
    simp only [add_int sumRun, mul_int termRun, widen_i32, l, r]
  · simp only [basis_dot_loop.body, if_neg inside] at step
    cases step
    exact ⟨le_of_not_gt inside, rfl⟩

def columnDot (vectors : Slice I32) (n left right : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, coordinateAt vectors (left * n + j) * coordinateAt vectors (right * n + j)

/-- A passing column has nonzero squared norm and zero dot product with each earlier column. -/
theorem basis_column_of_check {vectors : Slice I32} {n column : Usize}
    (run : check_basis_column vectors n column = ok true) :
    columnDot vectors n.val column.val column.val ≠ 0 ∧
      ∀ prior < column.val, columnDot vectors n.val prior column.val = 0 := by
  simp only [check_basis_column, bind_ok_iff] at run
  obtain ⟨start, offset, dot, product, run⟩ := run
  have startValue := usize_mul_of_ok offset
  have self := basis_dot_value product
  rw [startValue] at self
  by_cases zero : dot = 0#i128
  · simp [zero] at run
  simp only [if_neg zero] at run
  refine ⟨fun eq => zero (IScalar.eq_of_val_eq (self.trans eq)), ?_⟩
  let inv (p : Usize) := ∀ j < p.val, columnDot vectors n.val j column.val = 0
  refine loop_post (check_basis_column_loop.body vectors n column start)
    (fun p => column.val - p.val) inv (fun b => b = true → ∀ j < column.val, columnDot vectors n.val j column.val = 0)
    ?_ ?_ 0#usize (by simp [inv]) true run rfl
  · intro p next prior step
    by_cases inside : p < column
    · simp only [check_basis_column_loop.body, if_pos inside, bind_ok_iff] at step
      obtain ⟨_, offset, dot, product, step⟩ := step
      by_cases zero : dot = 0#i128
      · simp only [zero] at step
        obtain ⟨_, inc, step⟩ := bind_ok_iff.mp step
        cases step
        have nextVal : next.val = p.val + 1 := by simpa using usize_add_of_ok inc
        have atPos : columnDot vectors n.val p.val column.val = 0 := by
          simpa [columnDot, zero, startValue, usize_mul_of_ok offset] using (basis_dot_value product).symm
        refine ⟨?_, by change p.val < column.val at inside; omega⟩
        intro j hj
        by_cases eq : j = p.val
        · simpa only [eq] using atPos
        · exact prior j (by change j < next.val at hj; omega)
      · simp [zero] at step
    · simp [check_basis_column_loop.body, inside] at step
  · intro p b prior finish becomesTrue j hj
    subst b
    by_cases inside : p < column
    · simp only [check_basis_column_loop.body, if_pos inside, bind_ok_iff] at finish
      obtain ⟨_, _, dot, _, finish⟩ := finish
      by_cases zero : dot = 0#i128 <;> simp [zero, bind_ok_iff] at finish
    · exact prior j (hj.trans_le (Nat.le_of_not_gt inside))

private theorem contains_degree_true {degrees : Slice U64} {target : U64}
    (run : contains_degree degrees target = ok true) :
    ∃ i : Fin degrees.val.length, degreeAt degrees i.val = target.val := by
  refine loop_post (contains_degree_loop.body degrees target) (fun i => degrees.val.length - i.val)
    (fun _ => True) (fun b => b = true → ∃ i : Fin degrees.val.length, degreeAt degrees i.val = target.val)
    ?_ ?_ 0#usize trivial true run rfl
  · intro i next _ step
    by_cases inside : i < degrees.len
    · simp only [contains_degree_loop.body, if_pos inside, bind_ok_iff] at step
      obtain ⟨x, read, step⟩ := step
      by_cases hit : x = target
      · simp [hit] at step
      · simp only [if_neg hit, bind_ok_iff] at step
        obtain ⟨_, inc, step⟩ := step
        cases step
        have incValue : next.val = i.val + 1 := by simpa using usize_add_of_ok inc
        change i.val < degrees.val.length at inside
        exact ⟨trivial, by omega⟩
    · simp [contains_degree_loop.body, inside] at step
  · intro i b _ finish becomesTrue
    subst b
    by_cases inside : i < degrees.len
    · simp only [contains_degree_loop.body, if_pos inside, bind_ok_iff] at finish
      obtain ⟨x, read, finish⟩ := finish
      by_cases hit : x = target
      · exact ⟨⟨i.val, inside⟩, hit ▸ degreeAt_of_index read⟩
      · simp [hit, bind_ok_iff] at finish
    · simp [contains_degree_loop.body, inside] at finish

/-- Grouped coverage means each nonzero submitted frame degree occurs in the tested list. -/
theorem grouped_degrees_of_cover {spectrum tested : Slice U64}
    (run : grouped_cover spectrum tested = ok (.Ok ())) (i : Fin spectrum.val.length) :
    degreeAt spectrum i.val = 0 ∨ ∃ j : Fin tested.val.length, degreeAt tested j.val = degreeAt spectrum i.val := by
  refine scan_ok spectrum.val.length (fun k => degreeAt spectrum k = 0 ∨
    ∃ j : Fin tested.val.length, degreeAt tested j.val = degreeAt spectrum k)
    (grouped_cover_loop.body spectrum tested) ?_ 0#usize run i.val (Nat.zero_le _) i.isLt
  intro k inside c step
  have inside' : k < spectrum.len := inside
  simp only [grouped_cover_loop.body, if_pos inside', bind_ok_iff] at step
  obtain ⟨x, read, step⟩ := step
  by_cases zero : x = 0#u64
  · simp only [zero] at step
    exact pass_increment (Or.inl (by simpa [zero] using degreeAt_of_index read)) step
  · have nz : (x != 0#u64) = true := by simp [zero]
    simp only [nz, if_true] at step
    obtain ⟨b, member, step⟩ := bind_ok_iff.mp step
    cases b
    · obtain rfl : c = done (.Err .UncoveredSpectrum) := by simpa using step.symm
      trivial
    · obtain ⟨j, hj⟩ := contains_degree_true member
      exact pass_increment (Or.inr ⟨j, hj.trans (degreeAt_of_index read).symm⟩) step

private theorem prefix_has_succ (value : ℕ → ℕ) (k d : ℕ) :
    (∃ j < k + 1, value j = d) ↔ (∃ j < k, value j = d) ∨ value k = d := by
  constructor
  · rintro ⟨j, hj, eq⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inl ⟨j, h, eq⟩
    · exact Or.inr eq
  · rintro (⟨j, hj, eq⟩ | eq)
    · exact ⟨j, by omega, eq⟩
    · exact ⟨k, Nat.lt_succ_self _, eq⟩

/-- A successful two-rate scan covers each nonzero degree and records exact occurrence of both tested degrees. -/
theorem two_rate_degrees_of_cover {degrees : Slice U64} {lower upper : U64} {both : Bool}
    (ord : lower.val < upper.val) (run : two_rate_cover degrees lower upper = ok (.Ok both)) :
    (∀ i : Fin degrees.val.length, degreeAt degrees i.val = 0 ∨
      degreeAt degrees i.val = lower.val ∨ degreeAt degrees i.val = upper.val) ∧
    (both = true ↔ (∃ i : Fin degrees.val.length, degreeAt degrees i.val = lower.val) ∧
      (∃ i : Fin degrees.val.length, degreeAt degrees i.val = upper.val)) := by
  let covered (i : ℕ) := degreeAt degrees i = 0 ∨ degreeAt degrees i = lower.val ∨ degreeAt degrees i = upper.val
  let seen (k d : ℕ) := ∃ j < k, degreeAt degrees j = d
  let inv (q : Bool × Bool × Usize) := q.2.2.val ≤ degrees.val.length ∧
    (∀ i < q.2.2.val, covered i) ∧
    (q.1 = true ↔ seen q.2.2.val lower.val) ∧ (q.2.1 = true ↔ seen q.2.2.val upper.val)
  let post (r : core.result.Result Bool window.Error) := ∀ b, r = .Ok b →
    (∀ i < degrees.val.length, covered i) ∧
      (b = true ↔ seen degrees.val.length lower.val ∧ seen degrees.val.length upper.val)
  have result := loop_post (fun q : Bool × Bool × Usize =>
    two_rate_cover_loop.body degrees lower upper q.1 q.2.1 q.2.2)
    (fun q => degrees.val.length - q.2.2.val) inv post
    (next := ?advanceLoop) (finish := ?finishLoop) (false, false, 0#usize) (hs := ?startLoop) (.Ok both) run both rfl
  refine ⟨fun i => result.1 i.val i.isLt, ?_⟩
  have present (d : ℕ) : seen degrees.val.length d ↔ ∃ i : Fin degrees.val.length, degreeAt degrees i.val = d :=
    ⟨fun ⟨i, hi, eq⟩ => ⟨⟨i, hi⟩, eq⟩, fun ⟨i, eq⟩ => ⟨i, i.isLt, eq⟩⟩
  rw [← present, ← present]
  exact result.2
  case advanceLoop =>
    rintro ⟨lo, hi, k⟩ ⟨lo', hi', k'⟩ ⟨bound, cover, lSeen, uSeen⟩ step
    change ∀ i < k.val, covered i at cover
    by_cases inside : k < degrees.len
    · simp only [two_rate_cover_loop.body, if_pos inside, bind_ok_iff] at step
      obtain ⟨x, read, step⟩ := step
      have value := degreeAt_of_index read
      have inside' : k.val < degrees.val.length := inside
      have advance (lo' hi' : Bool) {next : Usize} (inc : k + 1#usize = ok next)
          (atPos : covered k.val)
          (low : lo' = true ↔ lo = true ∨ x.val = lower.val)
          (high : hi' = true ↔ hi = true ∨ x.val = upper.val) :
          inv (lo', hi', next) ∧ degrees.val.length - next.val < degrees.val.length - k.val := by
        have nextVal : next.val = k.val + 1 := by simpa using usize_add_of_ok inc
        refine ⟨⟨by change next.val ≤ _; omega, ?_, ?_, ?_⟩, by omega⟩
        · intro j hj
          by_cases eq : j = k.val
          · simpa only [eq] using atPos
          · exact cover j (by change j < next.val at hj; omega)
        · simpa only [seen, nextVal, prefix_has_succ, value, ← lSeen] using low
        · simpa only [seen, nextVal, prefix_has_succ, value, ← uSeen] using high
      by_cases eqLower : x = lower
      · simp only [if_pos eqLower, bind_ok_iff] at step
        obtain ⟨next, inc, step⟩ := step
        cases step
        exact advance true hi inc (Or.inr (Or.inl (eqLower ▸ value))) (by simp [eqLower])
          (by simp [eqLower, ord.ne])
      · simp only [if_neg eqLower] at step
        by_cases eqUpper : x = upper
        · simp only [if_pos eqUpper, bind_ok_iff] at step
          obtain ⟨next, inc, step⟩ := step
          cases step
          exact advance lo true inc (Or.inr (Or.inr (eqUpper ▸ value))) (by simp [eqUpper, ord.ne'])
            (by simp [eqUpper])
        · simp only [if_neg eqUpper] at step
          by_cases zero : x = 0#u64
          · simp only [zero] at step
            obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
            cases step
            exact advance lo hi inc (Or.inl (by simpa [zero] using value))
              (by simp [show x.val ≠ lower.val from fun h => eqLower (UScalar.eq_of_val_eq h)])
              (by simp [show x.val ≠ upper.val from fun h => eqUpper (UScalar.eq_of_val_eq h)])
          · simp [zero] at step
    · cases lo <;> simp [two_rate_cover_loop.body, inside] at step
  case finishLoop =>
    rintro ⟨lo, hi, k⟩ r ⟨bound, cover, lSeen, uSeen⟩ finish b rfl
    by_cases inside : k < degrees.len
    · simp only [two_rate_cover_loop.body, if_pos inside, bind_ok_iff] at finish
      obtain ⟨x, _, finish⟩ := finish
      by_cases eqLower : x = lower
      · simp [eqLower, bind_ok_iff] at finish
      · simp only [if_neg eqLower] at finish
        by_cases eqUpper : x = upper
        · simp [eqUpper, bind_ok_iff] at finish
        · simp only [if_neg eqUpper] at finish
          by_cases zero : x = 0#u64 <;> simp [zero, bind_ok_iff] at finish
    · have last : k.val = degrees.val.length := Nat.le_antisymm bound (Nat.le_of_not_gt inside)
      refine ⟨by simpa only [last] using cover, ?_⟩
      rw [← last, ← lSeen, ← uSeen]
      cases lo <;> simp_all [two_rate_cover_loop.body]
  case startLoop => simp [inv, seen]

private theorem unsigned_cast {x : I128} (nonneg : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℚ) = (x.val : ℚ) := by
  have value : ((IScalar.hcast .U128 x).val : ℤ) = x.val :=
    IScalar.hcast_inBounds_spec .U128 x ⟨nonneg, by scalar_tac⟩
  exact_mod_cast value

private theorem abs_of_magnitude {x : I128} {m : U128} (run : magnitude x = ok m) :
    (m.val : ℚ) = |(x.val : ℚ)| := by
  unfold magnitude at run
  by_cases sign : x < 0#i128
  · simp only [if_pos sign] at run
    obtain ⟨z, neg, eq⟩ := bind_ok_iff.mp run
    obtain rfl := Result.ok.inj eq
    have value := IScalar.tryMk_eq .I128 (-x.val)
    change IScalar.tryMk .I128 (-x.val) = ok z at neg
    rw [neg] at value
    have zValue : z.val = -x.val := value.1
    have h : x.val < 0 := (IScalar.lt_equiv _ _).mp sign
    rw [unsigned_cast (by omega), zValue, Int.cast_neg, abs_of_neg (by exact_mod_cast h)]
  · simp only [if_neg sign] at run
    cases run
    have h : 0 ≤ x.val := le_of_not_gt (fun h => sign ((IScalar.lt_equiv _ _).mpr h))
    rw [unsigned_cast h, abs_of_nonneg (by exact_mod_cast h)]

private theorem signed_ratio {dot coord : I128} {denominator : U32} {rate : Fraction}
    (sign : dot.val = 0 ∨ (dot.val < 0 ↔ coord.val < 0))
    (eq : |(dot.val : ℚ)| / denominator.val = fractionValue rate * |(coord.val : ℚ)|) :
    (dot.val : ℚ) / denominator.val = fractionValue rate * (coord.val : ℚ) := by
  have denom : 0 ≤ (denominator.val : ℚ) := Nat.cast_nonneg _
  have rateNonneg := fractionValue_nonneg rate
  have magnitudes : |(dot.val : ℚ) / denominator.val| = |fractionValue rate * (coord.val : ℚ)| := by
    rwa [abs_div, abs_mul, abs_of_nonneg denom, abs_of_nonneg rateNonneg]
  rcases sign with zero | sign
  · simp only [zero, Int.cast_zero, zero_div, abs_zero] at magnitudes ⊢
    exact (abs_eq_zero.mp magnitudes.symm).symm
  · by_cases negative : dot.val < 0
    · have d : (dot.val : ℚ) ≤ 0 := by exact_mod_cast negative.le
      have c : (coord.val : ℚ) ≤ 0 := by exact_mod_cast (sign.mp negative).le
      rwa [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg d denom),
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos rateNonneg c), neg_inj] at magnitudes
    · have d : 0 ≤ (dot.val : ℚ) := by exact_mod_cast le_of_not_gt negative
      have c : 0 ≤ (coord.val : ℚ) := by exact_mod_cast le_of_not_gt (mt sign.mpr negative)
      rwa [abs_of_nonneg (div_nonneg d denom), abs_of_nonneg (mul_nonneg rateNonneg c)] at magnitudes

private theorem eigen_row_pass {dot coord : I128} {denominator : U32} {rate : Fraction}
    {row : Usize} {c : ControlFlow Usize (core.result.Result Unit window.Error)}
    (valid : fractionValid rate) (sign : dot.val = 0 ∨ (dot.val < 0 ↔ coord.val < 0))
    (run : (do
      let m ← magnitude dot
      let left ← Fraction.new ⟨m, UScalar.cast .U128 denominator⟩
      match left with
      | none => ok (done (.Err .InvalidSpectrum))
      | some left =>
        let m ← magnitude coord
        let whole ← Fraction.whole m
        let right ← Fraction.mul rate whole
        match right with
        | none => ok (done (.Err .ArithmeticLimit))
        | some right =>
          let b ← Fraction.same left right
          if b then let next ← row + 1#usize; ok (cont next)
          else ok (done (.Err .InvalidSpectrum))) = ok c) :
    RowPass row ((dot.val : ℚ) / denominator.val = fractionValue rate * (coord.val : ℚ)) c := by
  simp only [bind_ok_iff] at run
  obtain ⟨m, leftAbs, left, leftRun, run⟩ := run
  cases left with
  | none => cases run; trivial
  | some left =>
    simp only [bind_ok_iff] at run
    obtain ⟨m', rightAbs, whole, wholeRun, right, rightRun, run⟩ := run
    cases right with
    | none => cases run; trivial
    | some right =>
      obtain ⟨b, sameRun, run⟩ := bind_ok_iff.mp run
      cases b with
      | false => cases run; trivial
      | true =>
        refine pass_increment (signed_ratio sign ?_) run
        have eq := same_spec sameRun
        rw [(new_spec leftRun).2, (mul_spec valid (whole_spec wholeRun).1 rightRun).2,
          (whole_spec wholeRun).2] at eq
        simpa [ratioValue, abs_of_magnitude leftAbs, abs_of_magnitude rightAbs] using eq

private theorem eigen_rows_of_check {generator : Generator} {n : Usize} {vectors : Slice I32}
    {start : Usize} {rate : Fraction} (valid : fractionValid rate)
    (run : check_eigenvector generator n vectors start rate = ok (.Ok ())) :
    ∀ row < n.val, ((∑ j ∈ Finset.range n.val,
      BackwardEulerWordCapture.numerator generator.numerators (row * n.val + j) *
        coordinateAt vectors (start.val + j) : ℤ) : ℚ) / generator.denominator.val =
      fractionValue rate * (coordinateAt vectors (start.val + row) : ℚ) := by
  intro row inside
  refine scan_ok n.val (fun r => ((∑ j ∈ Finset.range n.val,
    BackwardEulerWordCapture.numerator generator.numerators (r * n.val + j) *
      coordinateAt vectors (start.val + j) : ℤ) : ℚ) / generator.denominator.val =
    fractionValue rate * (coordinateAt vectors (start.val + r) : ℚ))
    (check_eigenvector_loop0.body generator.numerators generator.denominator n vectors start rate)
    ?_ 0#usize run row (Nat.zero_le _) inside
  intro r inside c step
  have inside' : r < n := inside
  simp only [check_eigenvector_loop0.body, if_pos inside', lift, bind_tc_ok, bind_ok_iff] at step
  obtain ⟨dot, dotRun, slot, slotRun, cell, cellRun, step⟩ := step
  have cellValue := coordinateAt_of_index cellRun
  rw [usize_add_of_ok slotRun] at cellValue
  rw [← eigen_dot_value dotRun, cellValue, ← widen_i32 cell]
  by_cases zero : dot = 0#i128
  · apply eigen_row_pass valid (Or.inl (by simp [zero]))
    have isZero : (dot != 0#i128) = false := by simp [zero]
    simp only [isZero, Bool.false_eq_true, if_false] at step
    exact step
  · have nonzero : (dot != 0#i128) = true := by simp [zero]
    simp only [nonzero, if_true] at step
    have dotNeg : dot < 0#i128 ↔ dot.val < 0 := IScalar.lt_equiv _ _
    have coordNeg : IScalar.cast .I128 cell < 0#i128 ↔ (IScalar.cast .I128 cell).val < 0 :=
      IScalar.lt_equiv _ _
    by_cases dn : dot < 0#i128 <;> by_cases cn : IScalar.cast .I128 cell < 0#i128
    · apply eigen_row_pass valid (Or.inr (iff_of_true (dotNeg.mp dn) (coordNeg.mp cn)))
      simp only [dn, cn, decide_true, bne_self_eq_false, Bool.false_eq_true, if_false] at step
      exact step
    · simp [dn, cn] at step
      cases step
      trivial
    · simp [dn, cn] at step
      cases step
      trivial
    · apply eigen_row_pass valid (Or.inr (iff_of_false (mt dotNeg.mpr dn) (mt coordNeg.mpr cn)))
      simp only [dn, cn, decide_false, bne_self_eq_false, Bool.false_eq_true, if_false] at step
      exact step

/-- The checked integer columns are nonzero, mutually orthogonal and satisfy every eigenvector row equation. -/
structure CheckedIntegerFrame (g : Generator) (n : ℕ) (frame : SpectralFrame) (spacing : ℚ) : Prop where
  nonzero : ∀ c < n, columnDot frame.vectors n c c ≠ 0
  orthogonal : ∀ c < n, ∀ p < c, columnDot frame.vectors n p c = 0
  eigen : ∀ c < n, ∀ r < n, ((∑ j ∈ Finset.range n,
    BackwardEulerWordCapture.numerator g.numerators (r * n + j) *
      coordinateAt frame.vectors (c * n + j) : ℤ) : ℚ) / g.denominator.val =
    (degreeAt frame.degrees c : ℚ) * spacing * (coordinateAt frame.vectors (c * n + r) : ℚ)

/-- Successful frame replay supplies the complete integer frame of size `n`. -/
theorem integer_frame_of_check {g : Generator} {n : Usize} {frame : SpectralFrame} {spacing : Fraction}
    (valid : fractionValid spacing) (run : check_frame g n frame spacing = ok (.Ok ())) :
    CheckedIntegerFrame g n.val frame (fractionValue spacing) := by
  let column (c : ℕ) := columnDot frame.vectors n.val c c ≠ 0 ∧
    (∀ p < c, columnDot frame.vectors n.val p c = 0) ∧
    ∀ r < n.val, ((∑ j ∈ Finset.range n.val,
      BackwardEulerWordCapture.numerator g.numerators (r * n.val + j) *
        coordinateAt frame.vectors (c * n.val + j) : ℤ) : ℚ) / g.denominator.val =
    (degreeAt frame.degrees c : ℚ) * fractionValue spacing * (coordinateAt frame.vectors (c * n.val + r) : ℚ)
  have columns (c : ℕ) (inside : c < n.val) : column c := by
    refine scan_ok n.val column
      (check_frame_loop.body g.numerators g.denominator n frame.degrees frame.vectors spacing)
      ?_ 0#usize run c (Nat.zero_le _) inside
    intro k inside flow step
    have inside' : k < n := inside
    simp only [check_frame_loop.body, if_pos inside', bind_ok_iff] at step
    obtain ⟨start, startRun, b, basisRun, step⟩ := step
    cases b with
    | false => cases step; trivial
    | true =>
      simp only [if_true, lift, bind_tc_ok, bind_ok_iff] at step
      obtain ⟨degree, read, whole, wholeRun, rate, rateRun, step⟩ := step
      cases rate with
      | none => cases step; trivial
      | some rate =>
        obtain ⟨out, eigenRun, step⟩ := bind_ok_iff.mp step
        cases out with
        | Err error => cases step; trivial
        | Ok _ =>
          obtain ⟨nonzero, orthogonal⟩ := basis_column_of_check basisRun
          have rateValue := mul_spec valid (whole_spec wholeRun).1 rateRun
          have eigen := eigen_rows_of_check rateValue.1 eigenRun
          refine pass_increment ⟨nonzero, orthogonal, fun r hr => ?_⟩ step
          have row := eigen r hr
          rw [rateValue.2, (whole_spec wholeRun).2, usize_mul_of_ok startRun] at row
          simpa only [U64.cast_U128_val_eq, degreeAt_of_index read,
            mul_comm (fractionValue spacing)] using row
  exact ⟨fun c h => (columns c h).1, fun c h => (columns c h).2.1, fun c h => (columns c h).2.2⟩

end Max.BackwardEulerWindowSpectrum
