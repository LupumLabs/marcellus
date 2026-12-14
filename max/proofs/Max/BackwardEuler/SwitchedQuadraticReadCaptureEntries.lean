import Max.Generated.SwitchedQuadraticReadSource
import Max.BackwardEuler.SwitchedQuadraticReadCaptureLoop

/-! Integer semantics of the captured dot product and generator entry traversals. -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxSwitchedQuadraticReadSource.switched_quadratic_read

set_option autoImplicit false

/-- The range of a signed 128-bit numerator. -/
def FitsI128 (value : ℤ) : Prop := I128.min ≤ value ∧ value ≤ I128.max

private theorem checked_mul_of_none {x y : I128} (h : I128.checked_mul x y = none) :
    ¬ FitsI128 (x.val * y.val) := by
  have spec := I128.checked_mul_bv_spec x y
  change core.num.checked_mul_IScalar x y = none at h
  rw [h] at spec
  exact spec

private theorem checked_add_of_none {x y : I128} (h : I128.checked_add x y = none) :
    ¬ FitsI128 (x.val + y.val) := by
  have spec := I128.checked_add_bv_spec x y
  change core.num.checked_add_IScalar x y = none at h
  rw [h] at spec
  exact spec

private theorem checked_sub_of_none {x y : I128} (h : I128.checked_sub x y = none) :
    ¬ FitsI128 (x.val - y.val) := by
  have spec := I128.checked_sub_bv_spec x y
  change core.num.checked_sub_IScalar x y = none at h
  rw [h] at spec
  exact spec

private abbrev State := I128 × Usize

private def ArithmeticStep (n : ℕ) (term : ℕ → ℤ) (overflow : ℕ → ℤ → Prop) (s : State) :
    ControlFlow State (Option I128) → Prop
  | cont q => s.2.val < n ∧ q.2.val = s.2.val + 1 ∧ q.1.val = s.1.val + term s.2.val
  | done none => s.2.val < n ∧ overflow s.2.val s.1.val
  | done (some z) => s.2.val = n ∧ z.val = s.1.val

private theorem arithmetic_loop_none
    (body : State → Result (ControlFlow State (Option I128)))
    (n : ℕ) (term : ℕ → ℤ) (overflow : ℕ → ℤ → Prop)
    (step : ∀ s c, s.2.val ≤ n → body s = ok c → ArithmeticStep n term overflow s c)
    (run : loop body (0#i128, 0#usize) = ok none) :
    ∃ k < n, overflow k (∑ j ∈ Finset.range k, term j) := by
  let inv := fun s : State => s.2.val ≤ n ∧ s.1.val = ∑ j ∈ Finset.range s.2.val, term j
  let post := fun o : Option I128 => o = none → ∃ k < n, overflow k (∑ j ∈ Finset.range k, term j)
  apply loop_post body (fun s => n - s.2.val) inv post ?_ ?_ _ ?_ none run rfl
  · intro s q hs h
    obtain ⟨more, inc, subtotal⟩ := step s (cont q) hs.1 h
    exact ⟨⟨by omega, by rw [inc, Finset.sum_range_succ, subtotal, hs.2]⟩, by omega⟩
  · intro s o hs h
    rintro rfl
    obtain ⟨more, bad⟩ := step s (done none) hs.1 h
    exact ⟨s.2.val, more, hs.2 ▸ bad⟩
  · simp [inv]

/-- The integer product at a position in two strided spans. -/
def dotTerm (left : Slice I128) (leftSpan : Span) (right : Slice I128) (rightSpan : Span)
    (k : ℕ) : ℤ :=
  wordAt left (leftSpan.start.val + k * leftSpan.stride.val) *
    wordAt right (rightSpan.start.val + k * rightSpan.stride.val)

private theorem dot_step (left : Slice I128) (leftSpan : Span) (right : Slice I128)
    (rightSpan : Span) (count : Usize) (s : State) (c : ControlFlow State (Option I128))
    (bounded : s.2.val ≤ count.val)
    (run : dot_loop.body left leftSpan right rightSpan count s.1 s.2 = ok c) :
    ArithmeticStep count.val (dotTerm left leftSpan right rightSpan)
      (fun k total =>
        ¬ FitsI128 (dotTerm left leftSpan right rightSpan k) ∨
        ¬ FitsI128 (total + dotTerm left leftSpan right rightSpan k)) s c := by
  rcases s with ⟨total, k⟩
  change k.val ≤ count.val at bounded
  by_cases finish : count.val ≤ k.val
  · simp only [dot_loop.body, ge_iff_le, UScalar.le_equiv, finish, if_true] at run
    obtain rfl : c = done (some total) := (Result.ok.inj run).symm
    exact ⟨Nat.le_antisymm bounded finish, rfl⟩
  · have more := Nat.lt_of_not_ge finish
    simp only [dot_loop.body, ge_iff_le, UScalar.le_equiv, finish, if_false, lift, bind_tc_ok] at run
    obtain ⟨leftOffset, leftOffsetRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨leftIndex, leftIndexRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨x, xRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨rightOffset, rightOffsetRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨rightIndex, rightIndexRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨y, yRun, run⟩ := bind_ok_iff.mp run
    have xValue := wordAt_of_index xRun
    rw [usize_add_of_ok leftIndexRun, usize_mul_of_ok leftOffsetRun] at xValue
    have yValue := wordAt_of_index yRun
    rw [usize_add_of_ok rightIndexRun, usize_mul_of_ok rightOffsetRun] at yValue
    have termValue : x.val * y.val = dotTerm left leftSpan right rightSpan k.val := by
      rw [dotTerm, xValue, yValue]
    cases productRun : I128.checked_mul x y with
    | none =>
      simp only [productRun] at run
      obtain rfl : c = done none := (Result.ok.inj run).symm
      exact ⟨more, Or.inl (termValue ▸ checked_mul_of_none productRun)⟩
    | some product =>
      simp only [productRun] at run
      have productValue := (checked_mul_of_some productRun).trans termValue
      cases sumRun : I128.checked_add total product with
      | none =>
        simp only [sumRun] at run
        obtain rfl : c = done none := (Result.ok.inj run).symm
        exact ⟨more, Or.inr (productValue ▸ checked_add_of_none sumRun)⟩
      | some sum =>
        simp only [sumRun] at run
        obtain ⟨next, nextRun, run⟩ := bind_ok_iff.mp run
        obtain rfl : c = cont (sum, next) := (Result.ok.inj run).symm
        exact ⟨more, usize_add_of_ok nextRun, by rw [checked_add_of_some sumRun, productValue]⟩

/-- Every word returned by the captured strided dot product is the exact integer sum. -/
theorem dot_of_ok {left right : Slice I128} {leftSpan rightSpan : Span} {count : Usize} {z : I128}
    (run : dot left leftSpan right rightSpan count = ok (some z)) :
    z.val = ∑ k ∈ Finset.range count.val,
      wordAt left (leftSpan.start.val + k * leftSpan.stride.val) *
        wordAt right (rightSpan.start.val + k * rightSpan.stride.val) := by
  refine sum_loop_ok (fun s : State => dot_loop.body left leftSpan right rightSpan count s.1 s.2)
    (fun s => s.2.val) (fun s => s.1.val) count.val (dotTerm left leftSpan right rightSpan)
    ?_ (0#i128, 0#usize) rfl rfl run
  intro s c bounded stepRun
  have step := dot_step left leftSpan right rightSpan count s c bounded stepRun
  rcases c with q | (_ | z)
  · exact step
  · trivial
  · exact step

/-- A returned `none` identifies a dot-product term or prefix sum outside the word range. -/
theorem dot_none_of_ok {left right : Slice I128} {leftSpan rightSpan : Span} {count : Usize}
    (run : dot left leftSpan right rightSpan count = ok none) :
    ∃ k < count.val, ¬ FitsI128 (dotTerm left leftSpan right rightSpan k) ∨
      ¬ FitsI128 (∑ j ∈ Finset.range (k + 1), dotTerm left leftSpan right rightSpan j) := by
  simp only [Finset.sum_range_succ]
  exact arithmetic_loop_none
    (fun s : State => dot_loop.body left leftSpan right rightSpan count s.1 s.2)
    count.val (dotTerm left leftSpan right rightSpan) _
    (dot_step left leftSpan right rightSpan count) run

/-- The `L V` product at inner index `k`, for the column beginning at `start`. -/
def generatorLeftTerm (generator columns : Slice I128) (start n a b : Usize) (k : ℕ) : ℤ :=
  wordAt generator (a.val * n.val + k) * wordAt columns (start.val + k * n.val + b.val)

/-- The `V Lᵀ` product at inner index `k`, for the column beginning at `start`. -/
def generatorRightTerm (generator columns : Slice I128) (start n a b : Usize) (k : ℕ) : ℤ :=
  wordAt columns (start.val + a.val * n.val + k) * wordAt generator (b.val * n.val + k)

private def generatorTerm (generator columns : Slice I128) (start n a b : Usize) (k : ℕ) : ℤ :=
  -generatorLeftTerm generator columns start n a b k -
    generatorRightTerm generator columns start n a b k

private theorem generator_entry_step (generator columns : Slice I128) (start n a b : Usize)
    (s : State) (c : ControlFlow State (Option I128)) (bounded : s.2.val ≤ n.val)
    (run : generator_entry_loop.body generator columns start n a b s.1 s.2 = ok c) :
    ArithmeticStep n.val (generatorTerm generator columns start n a b)
      (fun k total =>
        let left := generatorLeftTerm generator columns start n a b k
        let right := generatorRightTerm generator columns start n a b k
        ¬ FitsI128 left ∨ ¬ FitsI128 (total - left) ∨
          ¬ FitsI128 right ∨ ¬ FitsI128 (total - left - right)) s c := by
  rcases s with ⟨total, k⟩
  change k.val ≤ n.val at bounded
  by_cases finish : n.val ≤ k.val
  · simp only [generator_entry_loop.body, ge_iff_le, UScalar.le_equiv, finish, if_true] at run
    obtain rfl : c = done (some total) := (Result.ok.inj run).symm
    exact ⟨Nat.le_antisymm bounded finish, rfl⟩
  · have more := Nat.lt_of_not_ge finish
    simp only [generator_entry_loop.body, ge_iff_le, UScalar.le_equiv, finish, if_false, lift,
      bind_tc_ok] at run
    obtain ⟨rowA, rowARun, run⟩ := bind_ok_iff.mp run
    obtain ⟨genAK, genAKRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨leftGen, leftGenRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨rowK, rowKRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨columnK, columnKRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨columnKB, columnKBRun, run⟩ := bind_ok_iff.mp run
    obtain ⟨leftColumn, leftColumnRun, run⟩ := bind_ok_iff.mp run
    have leftGenValue := wordAt_of_index leftGenRun
    rw [usize_add_of_ok genAKRun, usize_mul_of_ok rowARun] at leftGenValue
    have leftColumnValue := wordAt_of_index leftColumnRun
    rw [usize_add_of_ok columnKBRun, usize_add_of_ok columnKRun, usize_mul_of_ok rowKRun]
      at leftColumnValue
    have leftValue : leftGen.val * leftColumn.val =
        generatorLeftTerm generator columns start n a b k.val := by
      rw [generatorLeftTerm, leftGenValue, leftColumnValue]
    cases leftRun : I128.checked_mul leftGen leftColumn with
    | none =>
      simp only [leftRun] at run
      obtain rfl : c = done none := (Result.ok.inj run).symm
      exact ⟨more, Or.inl (leftValue ▸ checked_mul_of_none leftRun)⟩
    | some left =>
      simp only [leftRun] at run
      have leftExact := (checked_mul_of_some leftRun).trans leftValue
      cases partialRun : I128.checked_sub total left with
      | none =>
        simp only [partialRun] at run
        obtain rfl : c = done none := (Result.ok.inj run).symm
        exact ⟨more, Or.inr (Or.inl (leftExact ▸ checked_sub_of_none partialRun))⟩
      | some subtotal =>
        simp only [partialRun] at run
        have partialValue := checked_sub_of_some partialRun
        rw [leftExact] at partialValue
        obtain ⟨columnA, columnARun, run⟩ := bind_ok_iff.mp run
        obtain ⟨columnAK, columnAKRun, run⟩ := bind_ok_iff.mp run
        obtain ⟨rightColumn, rightColumnRun, run⟩ := bind_ok_iff.mp run
        obtain ⟨rowB, rowBRun, run⟩ := bind_ok_iff.mp run
        obtain ⟨genBK, genBKRun, run⟩ := bind_ok_iff.mp run
        obtain ⟨rightGen, rightGenRun, run⟩ := bind_ok_iff.mp run
        have rightColumnValue := wordAt_of_index rightColumnRun
        rw [usize_add_of_ok columnAKRun, usize_add_of_ok columnARun, usize_mul_of_ok rowARun]
          at rightColumnValue
        have rightGenValue := wordAt_of_index rightGenRun
        rw [usize_add_of_ok genBKRun, usize_mul_of_ok rowBRun] at rightGenValue
        have rightValue : rightColumn.val * rightGen.val =
            generatorRightTerm generator columns start n a b k.val := by
          rw [generatorRightTerm, rightColumnValue, rightGenValue]
        cases rightRun : I128.checked_mul rightColumn rightGen with
        | none =>
          simp only [rightRun] at run
          obtain rfl : c = done none := (Result.ok.inj run).symm
          exact ⟨more, Or.inr (Or.inr (Or.inl (rightValue ▸ checked_mul_of_none rightRun)))⟩
        | some right =>
          simp only [rightRun] at run
          have rightExact := (checked_mul_of_some rightRun).trans rightValue
          cases sumRun : I128.checked_sub subtotal right with
          | none =>
            simp only [sumRun] at run
            obtain rfl : c = done none := (Result.ok.inj run).symm
            have bad := checked_sub_of_none sumRun
            rw [partialValue, rightExact] at bad
            exact ⟨more, Or.inr (Or.inr (Or.inr bad))⟩
          | some sum =>
            simp only [sumRun] at run
            obtain ⟨next, nextRun, run⟩ := bind_ok_iff.mp run
            obtain rfl : c = cont (sum, next) := (Result.ok.inj run).symm
            refine ⟨more, usize_add_of_ok nextRun, ?_⟩
            change sum.val = total.val + generatorTerm generator columns start n a b k.val
            rw [checked_sub_of_some sumRun, partialValue, rightExact, generatorTerm]
            omega

/-- Every word returned by the captured generator traversal is the corresponding integer entry
of `-L V - V Lᵀ`. -/
theorem generator_entry_of_ok {generator columns : Slice I128} {start n a b : Usize} {z : I128}
    (run : generator_entry generator columns start n (a, b) = ok (some z)) :
    z.val = ∑ k ∈ Finset.range n.val,
      (-(wordAt generator (a.val * n.val + k) * wordAt columns (start.val + k * n.val + b.val)) -
        wordAt columns (start.val + a.val * n.val + k) * wordAt generator (b.val * n.val + k)) := by
  refine sum_loop_ok (fun s : State => generator_entry_loop.body generator columns start n a b s.1 s.2)
    (fun s => s.2.val) (fun s => s.1.val) n.val (generatorTerm generator columns start n a b)
    ?_ (0#i128, 0#usize) rfl rfl run
  intro s c bounded stepRun
  have step := generator_entry_step generator columns start n a b s c bounded stepRun
  rcases c with q | (_ | z)
  · exact step
  · trivial
  · exact step

/-- A returned `none` identifies an out-of-range product or either intermediate subtraction in
the generator traversal. -/
theorem generator_entry_none_of_ok {generator columns : Slice I128} {start n a b : Usize}
    (run : generator_entry generator columns start n (a, b) = ok none) :
    ∃ k < n.val,
      let left := generatorLeftTerm generator columns start n a b k
      let right := generatorRightTerm generator columns start n a b k
      let total := ∑ j ∈ Finset.range k,
        (-generatorLeftTerm generator columns start n a b j -
          generatorRightTerm generator columns start n a b j)
      ¬ FitsI128 left ∨ ¬ FitsI128 (total - left) ∨
        ¬ FitsI128 right ∨ ¬ FitsI128 (total - left - right) := by
  exact arithmetic_loop_none
    (fun s : State => generator_entry_loop.body generator columns start n a b s.1 s.2)
    n.val (generatorTerm generator columns start n a b) _
    (generator_entry_step generator columns start n a b) run

end Max.SwitchedQuadraticReadCapture
