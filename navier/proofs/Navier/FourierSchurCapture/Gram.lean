import Navier.CheckedLoop
import Navier.FourierSchurCapture.Funs
import Navier.SignedFourierGram

/-!
A successful Aeneas execution gives exact values for every checked operation.
The inner loop sums signed products. The next loop takes their absolute values
only after a whole dot product, and the outer loop checks all columns.
-/

namespace Navier.FourierSchurCapture

open Aeneas Aeneas.Std Result ControlFlow
open Navier.CheckedLoop
open NavierFourierSchurCapture hom_poly.schur hom_poly.kernel

set_option autoImplicit false
set_option warningAsError true

variable {m n : ℕ} {A : Fin m → Fin n → ℤ} {entries : Slice I64}

namespace Gram

theorem signed {ty : IScalarTy} {x : ℤ} {out : IScalar ty}
    (run : IScalar.tryMk ty x = ok out) : out.val = x := by
  have h := IScalar.tryMk_eq ty x
  rw [run] at h
  exact h.1

theorem next_val {i j : Usize} (run : i + 1#usize = ok j) : j.val = i.val + 1 :=
  unsigned run

def before {n : ℕ} (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < j

@[simp] theorem before_zero {n : ℕ} : before 0 = (∅ : Finset (Fin n)) := by
  ext i
  simp [before]

@[simp] theorem before_full (n : ℕ) : before n = (Finset.univ : Finset (Fin n)) := by
  ext i
  simp [before]

theorem sum_before_succ {n : ℕ} {α : Type} [AddCommMonoid α] (f : Fin n → α)
    {j : ℕ} (hj : j < n) :
    (∑ i ∈ before (j + 1), f i) = (∑ i ∈ before j, f i) + f ⟨j, hj⟩ := by
  have step : before (j + 1) = insert (⟨j, hj⟩ : Fin n) (before j) := by
    ext i
    simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [step, Finset.sum_insert (by simp [before]), add_comm]

def Matches (A : Fin m → Fin n → ℤ) (entries : Slice I64) : Prop :=
  ∀ (k : Fin m) (i : Fin n),
    (entries.val[i.val * m + k.val]?).map (fun x => x.val) = some (A k i)

theorem read_entry (ha : Matches A entries) {rows i k offset pos : Usize}
    {x : I64} (hm : rows.val = m) (hi : i.val < n) (hk : k.val < m)
    (mul : i * rows = ok offset) (add : offset + k = ok pos)
    (read : entries.index_usize pos = ok x) :
    (IScalar.cast .I128 x).val = A ⟨k.val, hk⟩ ⟨i.val, hi⟩ := by
  have hpos : pos.val = i.val * m + k.val := by
    have hp : pos.val = offset.val + k.val := unsigned add
    have ho : offset.val = i.val * rows.val := unsigned mul
    rw [hp, ho, hm]
  have hs := ha ⟨k.val, hk⟩ ⟨i.val, hi⟩
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hpos] at read
  split at read
  · cases read
  · rename_i y hy
    cases read
    simp only [hy, Option.map_some, Option.some.injEq] at hs
    rw [IScalar.val_mod_pow_greater_numBits _ _ (by decide), hs]

/-- It suffices to visit all nonzero products, even when the range is empty. -/
theorem dot_range_exact (ha : Matches A entries) {rows i j start stop : Usize} {out : I128}
    (hm : rows.val = m) (hi : i.val < n) (hj : j.val < n)
    (bound : stop.val ≤ m)
    (cover : ∀ k, A k ⟨i.val, hi⟩ * A k ⟨j.val, hj⟩ ≠ 0 →
      start.val ≤ k.val ∧ k.val < stop.val)
    (run : dot_range entries rows i j start stop = ok out) :
    out.val = ∑ k, A k ⟨i.val, hi⟩ * A k ⟨j.val, hj⟩ := by
  let term (k : Fin m) := A k ⟨i.val, hi⟩ * A k ⟨j.val, hj⟩
  unfold dot_range dot_range_loop at run
  refine loop_of_ok run (fun s => s.2.val = ∑ k ∈ before s.1.val, term k) ?_ ?_
  · symm
    apply Finset.sum_eq_zero
    intro k mem
    by_contra nz
    exact (cover k nz).1.not_gt (Finset.mem_filter.mp mem).2
  rintro ⟨k, sum⟩ prior flow call
  dsimp only at prior call
  by_cases more : k < stop
  · have hk : k.val < m := lt_of_lt_of_le ((UScalar.lt_equiv _ _).mp more) bound
    simp only [dot_range_loop.body, if_pos more, lift, bind_tc_ok] at call
    obtain ⟨_, baseI, call⟩ := bind_ok_of_ok call
    obtain ⟨_, indexI, call⟩ := bind_ok_of_ok call
    obtain ⟨x, hx, call⟩ := bind_ok_of_ok call
    obtain ⟨_, baseJ, call⟩ := bind_ok_of_ok call
    obtain ⟨_, indexJ, call⟩ := bind_ok_of_ok call
    obtain ⟨y, hy, call⟩ := bind_ok_of_ok call
    obtain ⟨prod, mul, call⟩ := bind_ok_of_ok call
    obtain ⟨total, add, call⟩ := bind_ok_of_ok call
    obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
    have step := next_val adv
    have prod_val : prod.val = term ⟨k.val, hk⟩ := by
      have val : prod.val = (IScalar.cast .I128 x).val * (IScalar.cast .I128 y).val := signed mul
      rw [val, read_entry ha hm hi hk baseI indexI hx,
        read_entry ha hm hj hk baseJ indexJ hy]
    have total_val : total.val = sum.val + prod.val := signed add
    cases Result.ok.inj call
    dsimp only
    rw [total_val, prior, prod_val, step, sum_before_succ _ hk]
  · have doneK : stop.val ≤ k.val := le_of_not_gt ((UScalar.lt_equiv _ _).not.mp more)
    simp only [dot_range_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro same
    subst out
    refine prior.trans (Finset.sum_subset (Finset.subset_univ _) ?_)
    intro l mem outside
    by_contra nz
    exact outside (Finset.mem_filter.mpr ⟨mem, lt_of_lt_of_le (cover l nz).2 doneK⟩)

theorem dot_exact (ha : Matches A entries) {rows i j : Usize} {out : I128}
    (hm : rows.val = m) (hi : i.val < n) (hj : j.val < n)
    (run : dot entries rows i j = ok out) :
    out.val = ∑ k, A k ⟨i.val, hi⟩ * A k ⟨j.val, hj⟩ := by
  unfold dot at run
  exact dot_range_exact ha hm hi hj hm.le (fun k _ => ⟨Nat.zero_le _, hm ▸ k.isLt⟩) run

end Gram

open Gram

private theorem magnitude_exact {x y : I128}
    (run : (if x < 0#i128 then -. x else ok x) = ok y) :
    (IScalar.hcast .U128 y).val = x.val.natAbs := by
  have val : y.val = ↑x.val.natAbs := by
    split at run
    · rename_i neg
      have h : x.val < 0 := (IScalar.lt_equiv _ _).mp neg
      have : y.val = -x.val := signed run
      omega
    · rename_i nonneg
      have h : ¬x.val < 0 := (IScalar.lt_equiv _ _).not.mp nonneg
      cases Result.ok.inj run
      omega
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega), val]
  · exact Int.toNat_natCast _
  · have max := y.hBounds.2
    change y.val < (2 : ℤ) ^ 127 at max
    change y.val < (2 : ℤ) ^ 128
    omega

private theorem row_sound (ha : Matches A entries) {rows cols i : Usize} {budget : U128}
    (hm : rows.val = m) (hn : cols.val = n) (hi : i.val < n)
    (run : row_fits entries rows cols i budget = ok true) :
    SignedFourierGram.row A ⟨i.val, hi⟩ ≤ budget.val := by
  let term (j : Fin n) := (∑ k, A k ⟨i.val, hi⟩ * A k j).natAbs
  unfold row_fits row_fits_loop at run
  refine loop_of_ok run (fun s => s.2.val ≤ n ∧ s.1.val ≤ budget.val ∧
    s.1.val = ∑ j ∈ before s.2.val, term j) ?_ ?_
  · simp
  rintro ⟨total, j⟩ ⟨inside, bound, prior⟩ flow call
  dsimp only at inside bound prior call
  by_cases more : j < cols
  · have hj : j.val < n := hn ▸ (UScalar.lt_equiv _ _).mp more
    simp only [row_fits_loop.body, if_pos more, lift, bind_tc_ok] at call
    obtain ⟨x, hx, call⟩ := bind_ok_of_ok call
    obtain ⟨y, hy, call⟩ := bind_ok_of_ok call
    obtain ⟨total', add, call⟩ := bind_ok_of_ok call
    by_cases excess : total' > budget
    · rw [if_pos excess] at call
      cases Result.ok.inj call
      intro h
      cases h
    rw [if_neg excess] at call
    obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
    have step := next_val adv
    have val : total'.val = total.val + (IScalar.hcast .U128 y).val := unsigned add
    cases Result.ok.inj call
    refine ⟨by dsimp; omega, (UScalar.le_equiv _ _).mp (le_of_not_gt excess), ?_⟩
    dsimp only
    rw [val, prior, magnitude_exact hy, dot_exact ha hm hi hj hx, step, sum_before_succ _ hj]
  · have doneJ : j.val = n := by
      have := (UScalar.lt_equiv _ _).not.mp more
      omega
    simp only [row_fits_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro _
    simpa only [doneJ, before_full, term, SignedFourierGram.row] using prior.symm.trans_le bound

private theorem rows_sound (ha : Matches A entries) {rows cols : Usize} {budget : U128}
    (hm : rows.val = m) (hn : cols.val = n)
    (run : check_gram_loop entries rows cols budget 0#usize = ok HomStatus.Ok) :
    ∀ i, SignedFourierGram.row A i ≤ budget.val := by
  unfold check_gram_loop at run
  refine loop_of_ok run (fun cursor => ∀ i : Fin n, i.val < cursor.val →
    SignedFourierGram.row A i ≤ budget.val) ?_ ?_
  · simp
  intro cursor prior flow call
  by_cases more : cursor < cols
  · have here : cursor.val < n := hn ▸ (UScalar.lt_equiv _ _).mp more
    simp only [check_gram_loop.body, if_pos more] at call
    obtain ⟨b, checked, call⟩ := bind_ok_of_ok call
    cases b with
    | false =>
      cases Result.ok.inj call
      intro h
      cases h
    | true =>
      simp only [if_true] at call
      obtain ⟨next, adv, call⟩ := bind_ok_of_ok call
      have step := next_val adv
      cases Result.ok.inj call
      intro i hi
      by_cases earlier : i.val < cursor.val
      · exact prior i earlier
      have same : i = ⟨cursor.val, here⟩ := Fin.ext (by dsimp; omega)
      rw [same]
      exact row_sound ha hm hn here checked
  · simp only [check_gram_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro _ i
    have := (UScalar.lt_equiv _ _).not.mp more
    exact prior i (by omega)

/-- An accepted call bounds every absolute row sum of the signed Gram matrix. -/
theorem check_gram_sound (A : Fin m → Fin n → ℤ) (entries : Slice I64)
    (rows cols : Usize) (cap : U64) (hm : rows.val = m) (hn : cols.val = n)
    (hA : ∀ (k : Fin m) (i : Fin n),
      (entries.val[i.val * m + k.val]?).map (fun x => x.val) = some (A k i))
    (ok : check_gram entries rows cols cap = Result.ok HomStatus.Ok) :
    ∀ i, SignedFourierGram.row A i ≤ cap.val ^ 2 := by
  simp only [check_gram, lift, bind_tc_ok] at ok
  split at ok
  · cases ok
  split_ifs at ok <;> try cases ok
  obtain ⟨fits, _, ok⟩ := bind_ok_of_ok ok
  split at ok
  · obtain ⟨budget, mul, run⟩ := bind_ok_of_ok ok
    have val : budget.val = (UScalar.cast .U128 cap).val * (UScalar.cast .U128 cap).val :=
      unsigned mul
    rw [U64.cast_U128_val_eq, ← sq] at val
    rw [← val]
    exact rows_sound hA hm hn run
  · cases ok

end Navier.FourierSchurCapture

/-- info: 'Navier.FourierSchurCapture.check_gram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FourierSchurCapture.check_gram_sound
