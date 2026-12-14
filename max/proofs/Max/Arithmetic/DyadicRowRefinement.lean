import Max.Arithmetic.DyadicEvaluation
import Max.Arithmetic.DyadicResidueRefinement
import Mathlib.Data.Int.ModEq

/-!. From the wrapping row checker to divisibility for arbitrary integer lifts. -/

namespace Max.Arithmetic.DyadicRowRefinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource
open CertVerdict DyadicResidueRefinement DyadicEvaluation InterpolationJetRank

set_option autoImplicit false

variable {n K L : ℕ}

/-- The untruncated dot product of the first `k` words of each slice. -/
def dot (a b : Slice U128) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (a.val[i]?.getD 0#u128).val * (b.val[i]?.getD 0#u128).val

private lemma addition (a b : U128) :
    (core.num.U128.wrapping_add a b).val ≡ a.val + b.val [MOD 2 ^ 128] := by
  rw [core.num.U128.wrapping_add_val_eq, UScalar.size]
  change _ % 2 ^ 128 ≡ _ [MOD 2 ^ 128]
  exact Nat.mod_modEq _ _

private lemma index (a : Slice U128) (i : Usize) (h : i.val < a.length) :
    a.index_usize i = ok (a.val[i.val]?.getD 0#u128) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private lemma loop_spec (a b : Slice U128) (sum : U128) (i : Usize)
    (hab : a.length = b.length) (hi : i.val ≤ a.length)
    (hs : sum.val ≡ dot a b i.val [MOD 2 ^ 128]) :
    ∃ r, dyadic.row_sum_loop a b sum i = ok r ∧
      r.val ≡ dot a b a.length [MOD 2 ^ 128] := by
  by_cases h : i.val < a.length
  · have h' : i.val < b.length := hab ▸ h
    have hfit : i.val + (1#usize).val ≤ Usize.max :=
      (Nat.succ_le_of_lt h).trans a.length_ineq
    obtain ⟨j, hj, hjv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) hfit)
    change j.val = i.val + 1 at hjv
    let m := core.num.U128.wrapping_mul (a.val[i.val]?.getD 0#u128) (b.val[i.val]?.getD 0#u128)
    let t := core.num.U128.wrapping_add sum m
    have hstep : t.val ≡ dot a b j.val [MOD 2 ^ 128] := by
      rw [hjv, dot, Finset.sum_range_succ]
      exact (addition sum m).trans (hs.add (product _ _))
    obtain ⟨r, hr, hrm⟩ := loop_spec a b t j hab (by omega) hstep
    refine ⟨r, ?_, hrm⟩
    change loop _ (sum, i) = _
    rw [loop.eq_1]
    simp only [dyadic.row_sum_loop.body, UScalar.lt_equiv, Slice.len_val, h, if_true,
      index a i h, index b i h', lift, bind_tc_ok, hj]
    exact hr
  · refine ⟨sum, ?_, by rwa [show a.length = i.val from by omega]⟩
    change loop _ (sum, i) = _
    rw [loop.eq_1]
    simp only [dyadic.row_sum_loop.body, UScalar.lt_equiv, Slice.len_val, h, if_false]
termination_by a.length - i.val
decreasing_by omega

private lemma hword {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨UScalar.val_eq_of_eq, UScalar.eq_of_val_eq⟩

private lemma zero_test {sum : U128} {v : ℕ} (hs : sum.val ≡ v [MOD 2 ^ 128])
    (d : U32) (hp : 0 < d.val) (hd : d.val ≤ 128) :
    dyadic.congruent sum 0#u128 d = ok (decide (2 ^ d.val ∣ v)) := by
  rw [congruent _ _ _ hp hd]
  have hm := hs.of_dvd (pow_dvd_pow 2 hd)
  apply congrArg ok
  apply decide_eq_decide.mpr
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨hm.symm.trans, hm.trans⟩

/-- Exact verdict, including malformed slices, capacity limits and depth zero. -/
theorem verify_spec (a b : Slice U128) (d : U32) :
    dyadic.verify_dyadic_row a b d = ok (
      if a.length = 0 then Reject
      else if a.length ≠ b.length then Reject
      else if a.length > 18 then Overflow
      else if d.val > 128 then Overflow
      else if 2 ^ d.val ∣ dot a b a.length then Accept () else Reject) := by
  have hlen : a.len ≠ b.len ↔ a.length ≠ b.length := not_congr (hword _ _)
  have hn : a.len > 18#usize ↔ a.length > 18 := UScalar.lt_equiv _ _
  have hd : d > core.num.U128.BITS ↔ d.val > 128 := UScalar.lt_equiv _ _
  have hz : d = 0#u32 ↔ d.val = 0 := hword _ _
  simp only [dyadic.verify_dyadic_row, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq,
    bne_iff_ne, hlen, hn, hd, hz]
  by_cases hzero : a.length = 0
  · simp only [hzero, if_true]
  rw [if_neg hzero, if_neg hzero]
  by_cases hab : a.length = b.length
  case neg => rw [if_pos hab, if_pos hab]
  rw [if_neg (not_not.mpr hab), if_neg (not_not.mpr hab)]
  by_cases hlarge : a.length > 18
  · rw [if_pos hlarge, if_pos hlarge]
  rw [if_neg hlarge, if_neg hlarge]
  by_cases hdepth : d.val > 128
  · rw [if_pos hdepth, if_pos hdepth]
  rw [if_neg hdepth, if_neg hdepth]
  obtain ⟨sum, hrun, hsum⟩ :=
    loop_spec a b 0#u128 0#usize hab (Nat.zero_le _) (by simp [dot, Nat.ModEq])
  rw [dyadic.row_sum, hrun, bind_tc_ok]
  by_cases hdz : d.val = 0
  · simp [hdz]
  have hbound : d.val ≤ 128 := le_of_not_gt hdepth
  rw [if_neg hdz, zero_test hsum _ (Nat.pos_of_ne_zero hdz) hbound, bind_tc_ok]
  simp only [decide_eq_true_eq]
  split <;> rfl

/-- A normalized bit consumes one more bit than divisibility alone. -/
theorem parity_spec (a b : Slice U128) (d : U32) :
    dyadic.verify_dyadic_row_parity a b d = ok (
      if a.length = 0 then Reject
      else if a.length ≠ b.length then Reject
      else if a.length > 30 then Overflow
      else if d.val ≥ 128 then Overflow
      else if 2 ^ d.val ∣ dot a b a.length then
        Accept (decide (¬ 2 ^ (d.val + 1) ∣ dot a b a.length))
      else Reject) := by
  have hlen : a.len ≠ b.len ↔ a.length ≠ b.length := not_congr (hword _ _)
  have hn : a.len > 30#usize ↔ a.length > 30 := UScalar.lt_equiv _ _
  have hd : d ≥ core.num.U128.BITS ↔ d.val ≥ 128 := UScalar.le_equiv _ _
  have hz : d ≠ 0#u32 ↔ d.val ≠ 0 := not_congr (hword _ _)
  simp only [dyadic.verify_dyadic_row_parity, core.slice.Slice.is_empty, bind_tc_ok,
    decide_eq_true_eq, bne_iff_ne, hlen, hn, hd, hz]
  by_cases hzero : a.length = 0
  · simp only [hzero, if_true]
  rw [if_neg hzero, if_neg hzero]
  by_cases hab : a.length = b.length
  case neg => rw [if_pos hab, if_pos hab]
  rw [if_neg (not_not.mpr hab), if_neg (not_not.mpr hab)]
  by_cases hlarge : a.length > 30
  · rw [if_pos hlarge, if_pos hlarge]
  rw [if_neg hlarge, if_neg hlarge]
  by_cases hdepth : d.val ≥ 128
  · rw [if_pos hdepth, if_pos hdepth]
  rw [if_neg hdepth, if_neg hdepth]
  obtain ⟨sum, hrun, hsum⟩ :=
    loop_spec a b 0#u128 0#usize hab (Nat.zero_le _) (by simp [dot, Nat.ModEq])
  obtain ⟨j, hj, hjv⟩ := spec_imp_exists (U32.add_spec (x := d) (y := 1#u32)
    (by simp [U32.max, U32.numBits]; omega))
  change j.val = d.val + 1 at hjv
  rw [dyadic.row_sum, hrun, bind_tc_ok]
  have test := zero_test hsum j (by omega) (by omega)
  rw [hjv] at test
  by_cases hd0 : d.val = 0
  · simp [hd0, hj, test, bind_tc_ok, Nat.dvd_iff_mod_eq_zero]
  rw [if_pos hd0, zero_test hsum _ (by omega) (by omega), bind_tc_ok]
  simp [hj, test, bind_tc_ok, apply_ite ok]

/-- The slice stores the low 128 bits of each entry, in order. -/
structure Represents (s : Slice U128) (v : Fin n → ℤ) : Prop where
  length : s.length = n
  residue : ∀ i : Fin n, ((s.val[i.val]?.getD 0#u128).val : ℤ) ≡ v i [ZMOD 2 ^ 128]

private lemma dot_congruent {a b : Slice U128} {u v : Fin n → ℤ}
    (ha : Represents a u) (hb : Represents b v) :
    (dot a b n : ℤ) ≡ ∑ i, u i * v i [ZMOD 2 ^ 128] := by
  rw [dot, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Int.modEq_iff_dvd,
    ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [Nat.cast_mul]
  exact ((ha.residue i).mul (hb.residue i)).dvd

/-- Every accepted check proves divisibility on any integer lifts of the two slices. -/
theorem pow_dvd_dot_of_accept {a b : Slice U128} {d : U32} {u v : Fin n → ℤ}
    (ha : Represents a u) (hb : Represents b v)
    (haccept : dyadic.verify_dyadic_row a b d = ok (Accept ())) :
    (2 : ℤ) ^ d.val ∣ ∑ i, u i * v i := by
  rw [verify_spec, ha.length, hb.length] at haccept
  have h : d.val ≤ 128 ∧ 2 ^ d.val ∣ dot a b n := by
    split_ifs at haccept <;> cases haccept
    exact ⟨le_of_not_gt (by assumption), by assumption⟩
  have hm := (dot_congruent ha hb).of_dvd (pow_dvd_pow (2 : ℤ) h.1)
  exact hm.dvd_iff.mp (by exact_mod_cast h.2)

/-- All generator checks must use the same bases and row transform. -/
theorem pow_dvd_det_of_accept (g U : ℤ) (rows : Fin n → Row K L)
    (H : Matrix (Fin n) (Fin n) ℤ) (depth : Fin n → U32)
    (coefficients : Fin n → Slice U128)
    (column : Fin (K * L) → Fin K → Fin L → Slice U128)
    (hodd : Odd H.det)
    (hcoeff : ∀ i, Represents (coefficients i) (H i))
    (hcolumn : ∀ x y z, Represents (column x y z) (fun r => entry g U x y z (rows r)))
    (haccept : ∀ i x y z,
      dyadic.verify_dyadic_row (coefficients i) (column x y z) (depth i) = ok (Accept ()))
    (x y z : Fin n → ℕ) :
    (2 : ℤ) ^ (∑ i, (depth i).val) ∣
      (Matrix.of fun i j => entry g U (x j) (y j) (z j) (rows i)).det := by
  apply pow_dvd_det_of_box g U rows H (fun i => (depth i).val) hodd _ x y z
  intro i a b c
  exact pow_dvd_dot_of_accept (hcoeff i) (hcolumn a b c) (haccept i a b c)

/-- The reported bit represents the whole dot product to one bit beyond
the requested row depth, for arbitrary signed lifts of both slices. -/
theorem parity_of_accept {a b : Slice U128} {d : U32} {u v : Fin n → ℤ} {bit : Bool}
    (ha : Represents a u) (hb : Represents b v)
    (ok : dyadic.verify_dyadic_row_parity a b d = ok (Accept bit)) :
    (∑ i, u i * v i) ≡ 2 ^ d.val * (if bit then 1 else 0 : ℤ) [ZMOD 2 ^ (d.val + 1)] := by
  rw [parity_spec, ha.length, hb.length] at ok
  have valid : d.val < 128 ∧ 2 ^ d.val ∣ dot a b n ∧
      decide (¬ 2 ^ (d.val + 1) ∣ dot a b n) = bit := by
    split_ifs at ok <;> cases ok
    exact ⟨lt_of_not_ge (by assumption), by assumption, rfl⟩
  obtain ⟨lt, dvd, rfl⟩ := valid
  refine ((dot_congruent ha hb).of_dvd (pow_dvd_pow (2 : ℤ)
    (show d.val + 1 ≤ 128 by omega))).symm.trans ?_
  by_cases next : 2 ^ (d.val + 1) ∣ dot a b n
  · simp only [next, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
    exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast next)
  · simp only [next, not_false_eq_true, decide_true, ↓reduceIte, mul_one]
    have lo : (2 : ℤ) ^ d.val ∣ dot a b n := by exact_mod_cast dvd
    have hi : ¬ (2 : ℤ) ^ (d.val + 1) ∣ dot a b n := by exact_mod_cast next
    obtain ⟨q, hq⟩ := lo
    rw [hq, pow_succ, Int.mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ d.val ≠ 0)] at hi
    have odd := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hi)
    obtain ⟨k, hk⟩ := odd
    rw [hq, hk, Int.modEq_iff_dvd, pow_succ]
    exact ⟨-k, by ring⟩

end Max.Arithmetic.DyadicRowRefinement
