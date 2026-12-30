import Navier.ExactSumCapture.Products

/-! The signed product and the running sum share one binary point.
The shift buffer can gain a high word. Only its used prefix is read. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

theorem binary_position (e : I32) :
    ∃ p : I64,
      (64#i64 * UScalar.hcast .I64 kulisch.ZERO_WORD) = ok 4352#i64 ∧
      core.convert.num.FromI64I32.from e + 4352#i64 = ok p ∧ p.val = e.val + 4352 := by
  have cast : UScalar.hcast .I64 kulisch.ZERO_WORD = 68#i64 := by
    unfold kulisch.ZERO_WORD
    apply IScalar.eq_of_val_eq
    have spec := UScalar.hcast_inBounds_spec .I64 68#usize (by scalar_tac)
    simp only [lift, spec_ok] at spec
    exact spec.trans (by simp)
  obtain ⟨p, call, val⟩ := spec_imp_exists
    (I64.add_spec (x := core.convert.num.FromI64I32.from e) (y := 4352#i64)
      (by rw [core.convert.num.FromI64I32.from_val_eq]; scalar_tac)
      (by rw [core.convert.num.FromI64I32.from_val_eq]; scalar_tac))
  exact ⟨p, by rw [cast]; rfl, call, by rw [val, core.convert.num.FromI64I32.from_val_eq]; rfl⟩

theorem shift_amount (e : I32) (p : I64) (eq : p.val = e.val + 4352)
    (low : -4352 ≤ e.val) :
    ∃ r q, let index := IScalar.hcast .Usize p
      index % 64#usize = ok r ∧ UScalar.cast .U32 r = offset e ∧
      index / 64#usize = ok q ∧ q.val = position e / 64 := by
  let index := IScalar.hcast .Usize p
  have loc : index.val = position e := by
    have cast := IScalar.hcast_inBounds_spec .Usize p (by scalar_tac)
    simp only [lift, spec_ok] at cast
    unfold position
    rw [← eq, ← cast, Int.toNat_natCast]
  obtain ⟨r, rem, offsetEq⟩ := spec_imp_exists
    (Usize.rem_spec index (y := 64#usize) (by scalar_tac))
  obtain ⟨start, div, idx⟩ := spec_imp_exists
    (Usize.div_spec index (y := 64#usize) (by scalar_tac))
  refine ⟨r, start, rem, ?_, div, by rw [idx, loc]; rfl⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, offset, UScalar.ofNatCore_val_eq, offsetEq, loc]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 64)).trans (by decide))

variable {n : Usize}

def placed (xs : Storage) (w : Window) (p : kulisch.Product n) :=
  kulisch.insert xs w p.limbs.to_slice p.exponent p.negative

def Added (z : ℤ) (r : kulisch.Insertion × Storage) : Prop :=
  ∃ w : Window, r.1 = .Stored w ∧ Canonical r.2 w ∧ stored r.2 w = z

/-- The extra digit from the shift is included in the room test. -/
theorem insert_spec (xs : Storage) (w : Window) (p : kulisch.Product n)
    (valid : Valid xs w) (size : n.val ≤ 4) (low : -4352 ≤ p.exponent.val)
    (room : position p.exponent / 64 + (n.val + 1) ≤ 135) :
    placed xs w p ⦃ r => Added (stored xs w + encoded p) r ⦄ := by
  obtain ⟨bit, origin, add, loc⟩ := binary_position p.exponent
  obtain ⟨r, start, rem, cast, div, index⟩ := shift_amount p.exponent bit loc low
  have offsetEq : (offset p.exponent).val = position p.exponent % 64 := UScalar.ofNatCore_val_eq _
  have length : p.limbs.to_slice.val.length = n.val := p.limbs.length_eq
  obtain ⟨⟨data, len⟩, shift, short, valueEq, _⟩ := spec_imp_exists
    (shift_spec p.limbs.to_slice (offset p.exponent) (length.le.trans size) (by rw [offsetEq]; omega))
  change len.val ≤ p.limbs.to_slice.val.length + 1 at short
  rw [length] at short
  change value data.val len.val = value p.limbs.val p.limbs.to_slice.val.length *
    2 ^ (offset p.exponent).val at valueEq
  rw [length, offsetEq] at valueEq
  have total : direction p.negative * (value data.val len.val : ℤ) * base ^ start.val =
      encoded p := by
    rw [valueEq, index, mul_assoc, base, ← Nat.cast_pow, ← Nat.cast_mul, mul_assoc, ← pow_mul,
      ← pow_add, Nat.mod_add_div, Nat.cast_mul, ← mul_assoc]
    simp only [encoded, coefficient, digits, Nat.cast_pow, Nat.cast_ofNat]
  have pos : ¬ bit < 0#i64 := by scalar_tac
  simp! only [placed, kulisch.insert, lift, origin, add, if_neg pos, rem, cast, shift, bind_tc_ok]
  by_cases zero : len = 0#usize
  · rw [if_pos zero, spec_ok]
    have empty : encoded p = 0 := by rw [← total, zero]; simp [value]
    exact ⟨w, rfl, valid.1, by simp [empty]⟩
  obtain ⟨stop, plus, endEq⟩ := spec_imp_exists
    (Usize.add_spec (x := start) (y := len) (by scalar_tac))
  have safe : ¬stop ≥ kulisch.EXACT_WORDS := by unfold kulisch.EXACT_WORDS; scalar_tac
  obtain ⟨s, pick, region, width⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len } data.to_slice
      (by change len.val ≤ data.val.length; rw [data.length_eq]; scalar_tac))
  have selected : s = packet data len := by
    apply Subtype.ext
    change s.val = data.val.take len.val
    simpa [List.slice, Array.to_slice] using region
  change s.val.length = len.val at width
  obtain ⟨⟨v, ys⟩, call, canonical, eq⟩ := spec_imp_exists
    (update_spec xs w start s 0#u64 p.negative valid (Or.inl rfl) (by omega))
  simp! only [if_neg zero, div, plus, if_neg safe, Array.index_SliceIndexRangeToUsizeSlice,
    pick, call, bind_tc_ok, spec_ok]
  refine ⟨v, rfl, canonical, ?_⟩
  rw [selected, packet_value _ _ (by omega), total] at eq
  exact eq


/-- Only a stored result can be used as another finite accumulator.
Validity of its guard is established from the sum budget. -/
def unpackInsertion : kulisch.Insertion × Storage → Result (Window × Storage)
  | (.Stored w, xs) => ok (w, xs)
  | _ => fail .panic

def commitProduct (xs : Storage) (w : Window) (p : kulisch.Product n) :
    Result (Window × Storage) := do
  let result ← placed xs w p
  unpackInsertion result

theorem commit_spec (xs : Storage) (w : Window) (p : kulisch.Product n)
    (valid : Valid xs w) (size : n.val ≤ 3) (low : -4352 ≤ p.exponent.val)
    (high : p.exponent.val ≤ 4095) :
    commitProduct xs w p ⦃ r =>
      Canonical r.2 r.1 ∧ stored r.2 r.1 = stored xs w + encoded p ⦄ := by
  obtain ⟨⟨tag, ys⟩, run, v, result, canonical, eq⟩ := spec_imp_exists
    (insert_spec xs w p valid (by omega) low (by unfold position; omega))
  change tag = .Stored v at result
  subst tag
  simp only [commitProduct, run, unpackInsertion, bind_tc_ok, spec_ok]
  exact ⟨canonical, eq⟩

/-- The zero-factor shortcut has exactly the same representation. -/
theorem zero_product (xs : Storage) (w : Window) (p : kulisch.Product n)
    (valid : Valid xs w) (size : n.val ≤ 3) (low : -4352 ≤ p.exponent.val)
    (high : p.exponent.val ≤ 4095) (zero : encoded p = 0) :
    commitProduct xs w p = ok (w, xs) := by
  obtain ⟨⟨v, ys⟩, run, canonical, eq⟩ :=
    spec_imp_exists (commit_spec xs w p valid size low high)
  obtain ⟨rfl, rfl⟩ := canonical_unique canonical valid.1 (by simpa [zero] using eq)
  exact run

inductive Contribution
  | pair (x y : U64) (weight : kulisch.Weight)
  | triple (x y z : U64)

namespace Contribution

def finite : Contribution → Prop
  | .pair x y _ => exponent x < 2047 ∧ exponent y < 2047
  | .triple x y z => exponent x < 2047 ∧ exponent y < 2047 ∧ exponent z < 2047

def integer : Contribution → ℤ
  | .pair x y wt => productUnits [x,y] / 2 ^ discount wt
  | .triple x y z => productUnits [x,y,z]

def real : Contribution → ℝ
  | .pair x y wt => realValue x * realValue y / 2 ^ discount wt
  | .triple x y z => realValue x * realValue y * realValue z

def add (xs : Storage) (w : Window) : Contribution → Result (Window × Storage)
  | .pair x y weight => do
    let p ← kulisch.pair x y weight
    commitProduct xs w p
  | .triple x y z => do
    let p ← kulisch.triple x y z
    commitProduct xs w p

theorem add_spec (xs : Storage) (w : Window) (t : Contribution) (hw : Valid xs w)
    (finite : t.finite) :
    t.add xs w ⦃ r => Canonical r.2 r.1 ∧ stored r.2 r.1 = stored xs w + t.integer ∧
      (t.integer : ℝ) / 2 ^ 4352 = t.real ⦄ := by
  induction t with
  | pair x y wt =>
    obtain ⟨p, run, lo, hi, eq⟩ := spec_imp_exists (pair_encoded x y wt finite.1 finite.2)
    have value := pair_real x y wt finite.1 finite.2
    rw [run, spec_ok] at value
    have integerEq : productUnits [x,y] / 2 ^ discount wt = encoded p := by
      rw [← eq, Int.mul_ediv_cancel _ (by positivity)]
    obtain ⟨r, insert, canonical, placed⟩ := spec_imp_exists
      (commit_spec xs w p hw (by decide) (by omega) (by omega))
    simp only [add, run, bind_tc_ok, insert, spec_ok, integer, integerEq, real]
    exact ⟨canonical, placed, value⟩
  | triple x y z =>
    obtain ⟨p, run, lo, hi, eq⟩ := spec_imp_exists
      (triple_spec x y z finite.1 finite.2.1 finite.2.2)
    have value := triple_real x y z finite.1 finite.2.1 finite.2.2
    rw [run, spec_ok] at value
    obtain ⟨r, insert, canonical, placed⟩ := spec_imp_exists
      (commit_spec xs w p hw (by decide) (by omega) (by omega))
    simp only [add, run, bind_tc_ok, insert, spec_ok, integer, ← eq, real]
    exact ⟨canonical, placed, value⟩

end Contribution


theorem Contribution.bound (t : Contribution) (ht : t.finite) :
    t.integer.natAbs ≤ 2 ^ 8448 := by
  cases t with
  | pair x y wt =>
    obtain ⟨hx, hy⟩ := ht
    have big := product_bound [x,y] (by simp) (by simp [hx, hy])
    obtain ⟨p, _, _, _, eq⟩ := spec_imp_exists (pair_encoded x y wt hx hy)
    rw [← eq, Int.natAbs_mul] at big
    rw [integer, ← eq, Int.mul_ediv_cancel _ (by positivity)]
    exact le_trans (Nat.le_mul_of_pos_right _ (by simp)) big
  | triple x y z =>
    obtain ⟨hx, hy, hz⟩ := ht
    exact product_bound [x,y,z] (by simp) (by simp [hx,hy,hz])

end
/-- info: 'Navier.ExactSumCapture.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms insert_spec

/-- info: 'Navier.ExactSumCapture.commit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commit_spec

/-- info: 'Navier.ExactSumCapture.zero_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_product

/-- info: 'Navier.ExactSumCapture.Contribution.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Contribution.add_spec

/-- info: 'Navier.ExactSumCapture.Contribution.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Contribution.bound

end Navier.ExactSumCapture
