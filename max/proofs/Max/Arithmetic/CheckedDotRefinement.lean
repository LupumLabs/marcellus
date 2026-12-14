import Max.Generated.MaxArithClosureSource
import Mathlib.Algebra.BigOperators.Fin

/-! Exact success and overflow conditions for signed row and column products. -/

namespace Max.Arithmetic.CheckedDotRefinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource

set_option autoImplicit false

variable {N : Usize}

def partialSum (f : ℕ → ℤ) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, f j

/-- A dot product must fit at every step, including prefixes later cancelled. -/
def Fits (f : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ k ≤ n, I128.min ≤ partialSum f k ∧ partialSum f k ≤ I128.max

def Exact (f : ℕ → ℤ) (n : ℕ) (o : Option I128) : Prop :=
  match o with
  | some z => Fits f n ∧ z.val = partialSum f n
  | none => ¬ Fits f n

theorem widen (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  simpa only [lift, WP.spec_ok] using IScalar.cast_inBounds_spec .I128 x (by scalar_tac)

theorem widen_unsigned (x : U64) : (UScalar.hcast .I128 x).val = x.val := by
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x (by scalar_tac)

/-- The first factor may be either a signed entry or an unsigned scale. -/
theorem product (x : I128) (y : I64) (hx : |x.val| < 2 ^ 64) :
    ∃ t : I128, x * IScalar.cast .I128 y = ok t ∧ t.val = x.val * y.val := by
  have hy : |y.val| ≤ 2 ^ 63 := by
    have h := y.hBounds
    simp only [IScalarTy.numBits] at h
    rw [abs_le]
    omega
  have ht := mul_le_mul (Int.le_sub_one_of_lt hx) hy (abs_nonneg _) (by decide)
  rw [← abs_mul, abs_le] at ht
  have hfit : I128.min ≤ x.val * y.val ∧ x.val * y.val ≤ I128.max := by
    rw [I128.min_eq, I128.max_eq]
    omega
  apply spec_imp_exists
  rw [← widen y] at hfit ⊢
  exact I128.mul_spec hfit.1 hfit.2

private theorem signed_product (x y : I64) :
    ∃ t : I128, IScalar.cast .I128 x * IScalar.cast .I128 y = ok t ∧ t.val = x.val * y.val := by
  have hx := x.hBounds
  simp only [IScalarTy.numBits] at hx
  simpa only [widen] using product (IScalar.cast .I128 x) y (by rw [widen, abs_lt]; omega)

private abbrev Body :=
  I128 × Usize → Result (ControlFlow (I128 × Usize) (Option I128))

private def advance (s t : I128) (i : Usize) :
    Result (ControlFlow (I128 × Usize) (Option I128)) := do
  match I128.checked_add s t with
  | none => ok (done none)
  | some z => let j ← i + 1#usize
              ok (cont (z, j))

private theorem run (body : Body) (n : Usize) (f : ℕ → ℤ)
    (step : ∀ (s : I128) (i : Usize), i.val < n.val →
      ∃ t : I128, t.val = f i.val ∧ body (s, i) = advance s t i)
    (stop : ∀ s : I128, body (s, n) = ok (done (some s)))
    (s : I128) (i : Usize) (hi : i.val ≤ n.val)
    (hs : s.val = partialSum f i.val) (hf : Fits f i.val) :
    ∃ o, loop body (s, i) = ok o ∧ Exact f n.val o := by
  rw [loop.eq_1]
  rcases hi.eq_or_lt with he | h
  · have := UScalar.eq_of_val_eq he
    subst i
    rw [stop]
    exact ⟨some s, rfl, hf, hs⟩
  obtain ⟨t, ht, hb⟩ := step s i h
  have hp : partialSum f (i.val + 1) = s.val + t.val := by
    rw [hs, ht, partialSum, Finset.sum_range_succ]
    rfl
  have hadd := I128.checked_add_bv_spec s t
  change (match I128.checked_add s t with
    | some z => _
    | none => _) at hadd
  rw [hb, advance]
  cases ha : I128.checked_add s t with
  | none =>
    rw [ha] at hadd
    refine ⟨none, rfl, fun hf' => hadd ?_⟩
    simpa only [hp] using hf' _ h
  | some z =>
    rw [ha] at hadd
    have hfit : i.val + (1#usize).val ≤ Usize.max :=
      (Nat.succ_le_of_lt h).trans (by scalar_tac)
    obtain ⟨j, hj, hv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) hfit)
    change j.val = i.val + 1 at hv
    have hf' : Fits f j.val := by
      intro k hk
      by_cases hki : k ≤ i.val
      · exact hf k hki
      rw [show k = i.val + 1 by omega, hp]
      exact ⟨hadd.1, hadd.2.1⟩
    simp only [hj, bind_tc_ok]
    exact run body n f step stop z j (by omega) (by rw [hv, hp, hadd.2.2.1]) hf'
termination_by n.val - i.val
decreasing_by omega

private theorem initial (f : ℕ → ℤ) : Fits f 0 := by
  intro k hk
  rw [Nat.eq_zero_of_le_zero hk, partialSum, Finset.range_zero, Finset.sum_empty,
    I128.min_eq, I128.max_eq]
  decide

def rowTerm (a b : Slice I64) (j : ℕ) : ℤ :=
  (a.val[j]?.getD 0#i64).val * (b.val[j]?.getD 0#i64).val

private theorem index_slice (a : Slice I64) (i : Usize) (hi : i.val < a.length) :
    a.index_usize i = ok (a.val[i.val]?.getD 0#i64) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

/-- Total checked inner product. Unequal lengths fail before reading either slice. -/
theorem checked_dot_spec (a b : Slice I64) :
    ∃ o, quadratic.checked_dot_i64 a b = ok o ∧
      if a.length = b.length then Exact (rowTerm a b) a.length o else o = none := by
  have ne (x y : Usize) : x ≠ y ↔ x.val ≠ y.val :=
    not_congr ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩
  simp only [quadratic.checked_dot_i64, bne_iff_ne, ne, Slice.len_val]
  by_cases hab : a.length = b.length
  case neg => simp [hab]
  rw [if_neg (not_not.mpr hab)]
  simp only [if_pos hab]
  apply run (fun (s, i) => quadratic.checked_dot_i64_loop.body a b s i) a.len
    (rowTerm a b) _ _ 0#i128 0#usize (Nat.zero_le _) (by simp [partialSum]) (initial _)
  · intro s i hi
    rw [Slice.len_val] at hi
    have hi' : i.val < b.length := hab ▸ hi
    obtain ⟨t, ht, tv⟩ := signed_product (a.val[i.val]?.getD 0#i64) (b.val[i.val]?.getD 0#i64)
    refine ⟨t, tv, ?_⟩
    simp only [quadratic.checked_dot_i64_loop.body, UScalar.lt_equiv, Slice.len_val, hi,
      if_true, index_slice _ _ hi, index_slice _ _ hi', lift, bind_tc_ok, ht]
    rfl
  · intro s
    simp [quadratic.checked_dot_i64_loop.body]

def entry {α : Type} [Inhabited α] (a : Array α N) (i : ℕ) : α :=
  a.val[i]?.getD default

theorem index_array {α : Type} [Inhabited α] (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (entry a i.val) := by
  have hlen : i.val < a.val.length := by simpa only [Array.length_eq] using hi
  simp [entry, Array.index_usize, List.getElem?_eq_getElem hlen]

def columnTerm (A : Array (Array I64 N) N) (r : Array I64 N) (j i : ℕ) : ℤ :=
  (entry r i).val * (entry (entry A i) j).val

theorem column_product_spec (A : Array (Array I64 N) N) (r : Array I64 N)
    (j : Usize) (hj : j.val < N.val) :
    ∃ o, terminal.column_product A r j = ok o ∧ Exact (columnTerm A r j.val) N.val o := by
  apply run (fun (s, i) => terminal.column_product_loop.body A r j s i) N
    (columnTerm A r j.val) _ _ 0#i128 0#usize (Nat.zero_le _) (by simp [partialSum]) (initial _)
  · intro s i hi
    obtain ⟨t, ht, tv⟩ := signed_product (entry r i.val) (entry (entry A i.val) j.val)
    refine ⟨t, tv, ?_⟩
    simp only [terminal.column_product_loop.body, UScalar.lt_equiv, hi, if_true,
      index_array _ _ hi, index_array _ _ hj, lift, bind_tc_ok, ht]
    rfl
  · intro s
    simp [terminal.column_product_loop.body]

end Max.Arithmetic.CheckedDotRefinement
