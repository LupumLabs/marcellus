import Mathlib.Tactic
import Navier.HomPolyCapture.Types
import Navier.HomPolyCapture.Funs
import Navier.HomPolyCapture.Soundness
import Navier.HomPolyCapture.Refinement

/-!
# Multi-Limb Fixed-Width Arithmetic Refinement for `NavierHomPolyCapture`

Provides direct `@[step]` WP functional-refinement proofs connecting the
Aeneas-extracted 256-bit and 512-bit fixed-width limb kernels in
`Navier.HomPolyCapture.Funs` to positional base-`2^64` arithmetic over `ℕ`, `ℤ`,
and `ℚ`, strictly within Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Positional limb algebra (`limbVal`, `prefixVal`, `u512Val`):**
   single-limb update preservation, 128-bit split `lo + 2^64 * hi = s`, and
   lexicographic-to-value comparison bridges.
2. **Core multi-limb `@[step]` WP specifications:**
   - `u512_is_zero_spec`
   - `cmp_mag4_spec`
   - `u512_cmp_spec`
   - `add_mag4_spec`
   - `sub_mag4_ge_spec`
   - `u512_add_spec`
   - `mul_mag4_propagate_carry_spec`, `mul_mag4_row_spec`, `mul_mag4_full_spec`
3. **End-to-end Rust-to-`ℚ` refinement:**
   - `check_relative_gap_le_sound_end_to_end`
-/

namespace Navier.HomPolyCapture.ArithRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520

open Aeneas Aeneas.Std Result ControlFlow WP NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement

/-! ## 1. Positional Base-`2^64` Limb Algebra -/

/-- Value of limb `k` of a fixed-length `Array U64 n` (0 when out of range). -/
def limbVal {n : Usize} (a : Array U64 n) (k : ℕ) : ℕ :=
  (a.val[k]?.map (·.val)).getD 0

/-- Positional value of the lowest `m` limbs (`0 .. m - 1`) in base `2^64`. -/
def prefixVal {n : Usize} (a : Array U64 n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, limbVal a k * 2 ^ (64 * k)

/-- Positional value of an 8-limb 512-bit unsigned integer. -/
def u512Val (limbs : Array U64 8#usize) : ℕ :=
  prefixVal limbs 8

theorem limbVal_eq_getElem {n : Usize} (a : Array U64 n) {k : ℕ} (hk : k < a.val.length) :
    limbVal a k = (a.val[k]'hk).val := by
  simp [limbVal, List.getElem?_eq_getElem hk]

theorem limbVal_lt {n : Usize} (a : Array U64 n) (k : ℕ) :
    limbVal a k < 2 ^ 64 := by
  by_cases hk : k < a.val.length
  · rw [limbVal_eq_getElem a hk]
    have := (a.val[k]'hk).hBounds
    omega
  · simp [limbVal, List.getElem?_eq_none (Nat.not_lt.mp hk)]

theorem limbVal_repeat_zero {n : Usize} (k : ℕ) :
    limbVal (Array.repeat n 0#u64) k = 0 := by
  by_cases hk : k < (Array.repeat n 0#u64).val.length
  · rw [limbVal_eq_getElem _ hk]
    have hget : (Array.repeat n 0#u64).val[k]'hk = 0#u64 := by
      simp [Array.repeat]
    rw [hget]
    rfl
  · unfold limbVal
    rw [List.getElem?_eq_none (Nat.not_lt.mp hk)]
    rfl

theorem prefixVal_repeat_zero {n : Usize} (m : ℕ) :
    prefixVal (Array.repeat n 0#u64) m = 0 := by
  unfold prefixVal
  exact Finset.sum_eq_zero fun k _ => by rw [limbVal_repeat_zero, zero_mul]

theorem prefixVal_succ {n : Usize} (a : Array U64 n) (m : ℕ) :
    prefixVal a (m + 1) = prefixVal a m + limbVal a m * 2 ^ (64 * m) := by
  unfold prefixVal
  rw [Finset.sum_range_succ]

theorem prefixVal_lt {n : Usize} (a : Array U64 n) (m : ℕ) :
    prefixVal a m < 2 ^ (64 * m) := by
  induction m with
  | zero => simp [prefixVal]
  | succ m ih =>
    rw [prefixVal_succ]
    have hl : limbVal a m ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt (limbVal_lt a m)
    have hmul : limbVal a m * 2 ^ (64 * m) ≤ (2 ^ 64 - 1) * 2 ^ (64 * m) :=
      Nat.mul_le_mul_right _ hl
    have hexp : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    rw [hexp]
    have hpow_pos : 1 ≤ 2 ^ (64 * m) := Nat.one_le_pow _ _ (by norm_num)
    have hsub : (2 ^ 64 - 1) * 2 ^ (64 * m) + 2 ^ (64 * m) = 2 ^ 64 * 2 ^ (64 * m) := by
      rw [Nat.sub_mul, one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by norm_num))
    omega

theorem mag4Val_eq_prefixVal (a : Array U64 4#usize) :
    mag4Val a = prefixVal a 4 := by
  unfold mag4Val prefixVal limbVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private theorem limbVal_mul_pow_le_prefixVal {n : Usize} (a : Array U64 n) {m k : ℕ} (hk : k < m) :
    limbVal a k * 2 ^ (64 * k) ≤ prefixVal a m := by
  unfold prefixVal
  exact Finset.single_le_sum (f := fun j => limbVal a j * 2 ^ (64 * j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)

theorem mag4Val_lt (a : Array U64 4#usize) : mag4Val a < 2 ^ 256 := by
  rw [mag4Val_eq_prefixVal]
  simpa using prefixVal_lt a 4

theorem u512Val_lt (a : Array U64 8#usize) : u512Val a < 2 ^ 512 := by
  unfold u512Val
  simpa using prefixVal_lt a 8

theorem array_update_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < a.val.length) :
    ∃ a', Array.update a i v = ok a' ∧ a'.val = a.val.set i.val v := by
  have hspec := Array.update_spec a i v (by simpa [Array.length] using hi)
  obtain ⟨a', hcall, hval⟩ := spec_imp_exists hspec
  refine ⟨a', hcall, ?_⟩
  simpa [Array.set] using congrArg Subtype.val hval

theorem limbVal_set_same {n : Usize} {a a' : Array U64 n} {k : ℕ} {v : U64}
    (hk : k < a.val.length) (hset : a'.val = a.val.set k v) :
    limbVal a' k = v.val := by
  have hk' : k < a'.val.length := by rw [hset, List.length_set]; exact hk
  rw [limbVal_eq_getElem a' hk']
  simp [hset]

theorem limbVal_set_ne {n : Usize} {a a' : Array U64 n} {k j : ℕ} {v : U64}
    (hne : j ≠ k) (hset : a'.val = a.val.set k v) :
    limbVal a' j = limbVal a j := by
  by_cases hj : j < a.val.length
  · have hj' : j < a'.val.length := by rw [hset, List.length_set]; exact hj
    rw [limbVal_eq_getElem a' hj', limbVal_eq_getElem a hj]
    simp [hset, hne.symm]
  · have hj' : ¬ j < a'.val.length := by rw [hset, List.length_set]; exact hj
    simp [limbVal, List.getElem?_eq_none (Nat.not_lt.mp hj),
      List.getElem?_eq_none (Nat.not_lt.mp hj')]

theorem prefixVal_set_lt {n : Usize} {a a' : Array U64 n} {m k : ℕ} {v : U64}
    (hkm : k < m) (hk : k < a.val.length) (hset : a'.val = a.val.set k v) :
    prefixVal a' m + limbVal a k * 2 ^ (64 * k) =
      prefixVal a m + v.val * 2 ^ (64 * k) := by
  unfold prefixVal
  have hmem : k ∈ Finset.range m := Finset.mem_range.mpr hkm
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hsum_eq :
      ∑ x ∈ (Finset.range m).erase k, limbVal a' x * 2 ^ (64 * x) =
      ∑ x ∈ (Finset.range m).erase k, limbVal a x * 2 ^ (64 * x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [limbVal_set_ne (Finset.ne_of_mem_erase hx) hset]
  rw [hsum_eq, limbVal_set_same hk hset]
  ring

theorem prefixVal_set_eq_of_ge {n : Usize} {a a' : Array U64 n} {m k : ℕ} {v : U64}
    (hmk : m ≤ k) (hset : a'.val = a.val.set k v) :
    prefixVal a' m = prefixVal a m := by
  unfold prefixVal
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxm : x < m := Finset.mem_range.mp hx
  rw [limbVal_set_ne (by omega) hset]

theorem u128_split_64 (s : U128) :
    (UScalar.cast .U64 s).val + (s.val >>> 64) * 2 ^ 64 = s.val := by
  have hcast : (UScalar.cast .U64 s).val = s.val % 2 ^ 64 := by
    simp [UScalarTy.numBits, UScalar.cast_val_eq]
  rw [hcast, Nat.shiftRight_eq_div_pow, mul_comm]
  exact Nat.mod_add_div s.val (2 ^ 64)

theorem u128_shr64_eq_div (s : U128) :
    (s >>> 64#i32) ⦃ z => z.val = s.val / 2 ^ 64 ∧ z.val < 2 ^ 64 ⦄ := by
  have hs := U128.ShiftRight_IScalar_spec s 64#i32 (by scalar_tac) (by scalar_tac)
  obtain ⟨z, hcall, hz, _⟩ := spec_imp_exists hs
  rw [hcall, WP.spec_ok]
  have hdiv : z.val = s.val / 2 ^ 64 := by
    rw [hz, Nat.shiftRight_eq_div_pow]
    rfl
  have hlt : s.val < 2 ^ 128 := by have := s.hBounds; omega
  refine ⟨hdiv, ?_⟩
  rw [hdiv]
  exact Nat.div_lt_of_lt_mul (by norm_num at hlt ⊢; omega)

private theorem lift_ok {α : Type} (x : α) : lift x = Result.ok x := rfl

private theorem usize_add_one_spec (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    i + 1#usize ⦃ i1 => i1.val = i.val + 1 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem usize_sub_one_spec (i : Usize) (h : 0 < i.val) :
    i - 1#usize ⦃ i1 => i1.val + 1 = i.val ⦄ := by
  have h1 := Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h1v : (1#usize).val = 1 := by scalar_tac
    omega

private theorem usize_add_four_spec (i : Usize) (h : i.val + 4 ≤ Usize.max) :
    i + 4#usize ⦃ i1 => i1.val = i.val + 4 ⦄ := by
  have h1 := Usize.add_spec (x := i) (y := 4#usize) (by scalar_tac)
  exact spec_mono h1 fun z hz => by
    have h4v : (4#usize).val = 4 := by scalar_tac
    omega

/-! ## 2. `u512_is_zero`, `cmp_mag4`, and `u512_cmp` -/

theorem prefixVal_eq_zero_iff {n : Usize} (a : Array U64 n) (m : ℕ) :
    prefixVal a m = 0 ↔ ∀ k < m, limbVal a k = 0 := by
  unfold prefixVal
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h k hk
    have hk0 := h k (Finset.mem_range.mpr hk)
    rcases mul_eq_zero.mp hk0 with hl | hp
    · exact hl
    · exact absurd hp (by positivity)
  · intro h k hk
    rw [h k (Finset.mem_range.mp hk), zero_mul]

/-- Exact total refinement of `hom_poly.kernel.u512_is_zero`. -/
@[step]
theorem u512_is_zero_spec (a : hom_poly.kernel.U512) :
    hom_poly.kernel.u512_is_zero a ⦃ b => b = true ↔ u512Val a.limbs = 0 ⦄ := by
  unfold hom_poly.kernel.u512_is_zero hom_poly.kernel.u512_is_zero_loop
  have hlen : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, i) : Bool × Usize) => 8 - i.val)
    (inv := fun ((all_zero, i) : Bool × Usize) =>
      i.val ≤ 8 ∧ (all_zero = true ↔ ∀ k < i.val, limbVal a.limbs k = 0))
    (post := fun b => b = true ↔ u512Val a.limbs = 0)
    _ (true, 0#usize) ?_ ?_
  · rintro ⟨all_zero, i⟩ ⟨hi_le, hinv⟩
    unfold hom_poly.kernel.u512_is_zero_loop.body
    dsimp only
    by_cases hlt : i < 8#usize
    · rw [if_pos hlt]
      have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hlt
      rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
      set limb := a.limbs.val[i.val]'(by omega)
      have hlimb_eq : limbVal a.limbs i.val = limb.val := limbVal_eq_getElem a.limbs (by omega)
      have hnext := usize_add_one_spec i (by scalar_tac)
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
      by_cases hnz : limb ≠ 0#u64
      · have hne : (limb != 0#u64) = true := bne_iff_ne.mpr hnz
        rw [if_pos hne, bind_tc_ok, hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        simp only [Bool.false_eq_true, false_iff, not_forall]
        refine ⟨i.val, by omega, ?_⟩
        rw [hlimb_eq]
        intro h0
        apply hnz
        exact UScalar.eq_of_val_eq (by simpa using h0)
      · push Not at hnz
        have hne : (limb != 0#u64) = false := by simp [hnz]
        rw [if_neg (by simp [hne]), bind_tc_ok, hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        constructor
        · intro hz k hk
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < i.val + 1)) with hkl | rfl
          · exact (hinv.mp hz) k hkl
          · rw [hlimb_eq, hnz]; rfl
        · intro hall
          exact hinv.mpr fun k hk => hall k (by omega)
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hi_eq : i.val = 8 := by
        have : ¬ i.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [u512Val, prefixVal_eq_zero_iff]
      rw [hi_eq] at hinv
      exact hinv
  · exact ⟨by scalar_tac, by simp⟩

/-- Lexicographic limb comparison at index `k` determines prefix ordering. -/
private theorem prefixVal_lt_of_limb_lt {n : Usize} (a b : Array U64 n) (k : ℕ)
    (hk : limbVal a k < limbVal b k) :
    prefixVal a (k + 1) < prefixVal b (k + 1) := by
  rw [prefixVal_succ, prefixVal_succ]
  have ha := prefixVal_lt a k
  have hmul : (limbVal a k + 1) * 2 ^ (64 * k) ≤ limbVal b k * 2 ^ (64 * k) :=
    Nat.mul_le_mul_right _ hk
  rw [add_mul, one_mul] at hmul
  omega

/-- Generic descending limb-comparison loop specification for fixed width `N`. -/
private theorem prefixVal_eq_of_tail_eq {n : Usize} (a b : Array U64 n) (idx m : ℕ)
    (hidx : idx ≤ m)
    (heq : ∀ k, idx ≤ k → k < m → limbVal a k = limbVal b k) :
    (prefixVal a m < prefixVal b m ↔ prefixVal a idx < prefixVal b idx) ∧
    (prefixVal a m = prefixVal b m ↔ prefixVal a idx = prefixVal b idx) ∧
    (prefixVal b m < prefixVal a m ↔ prefixVal b idx < prefixVal a idx) := by
  have hsplit : ∀ (x : Array U64 n),
      prefixVal x m = prefixVal x idx +
        ∑ k ∈ Finset.Ico idx m, limbVal x k * 2 ^ (64 * k) := by
    intro x
    unfold prefixVal
    have hdisj : Disjoint (Finset.range idx) (Finset.Ico idx m) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have := Finset.mem_range.mp hk1
      have := (Finset.mem_Ico.mp hk2).1
      omega
    have hunion : Finset.range idx ∪ Finset.Ico idx m = Finset.range m := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have htail :
      ∑ k ∈ Finset.Ico idx m, limbVal a k * 2 ^ (64 * k) =
      ∑ k ∈ Finset.Ico idx m, limbVal b k * 2 ^ (64 * k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    rw [heq k h1 h2]
  rw [hsplit a, hsplit b, htail]
  omega

/-- Exact total refinement of `hom_poly.kernel.cmp_mag4`. -/
@[step]
theorem cmp_mag4_spec (a b : Array U64 4#usize) :
    hom_poly.kernel.cmp_mag4 a b ⦃ ord =>
      (ord.val = -1 ↔ mag4Val a < mag4Val b)
      ∧ (ord.val = 0 ↔ mag4Val a = mag4Val b)
      ∧ (ord.val = 1 ↔ mag4Val b < mag4Val a) ⦄ := by
  unfold hom_poly.kernel.cmp_mag4 hom_poly.kernel.cmp_mag4_loop
  have hlena : a.val.length = 4 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 4 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, idx) : I8 × Usize) => idx.val)
    (inv := fun ((ord, idx) : I8 × Usize) =>
      idx.val ≤ 4
      ∧ (ord.val = -1 ∨ ord.val = 0 ∨ ord.val = 1)
      ∧ (ord.val = -1 → prefixVal a 4 < prefixVal b 4)
      ∧ (ord.val = 1 → prefixVal b 4 < prefixVal a 4)
      ∧ (ord.val = 0 → ∀ k, idx.val ≤ k → k < 4 → limbVal a k = limbVal b k))
    (post := fun (ord : I8) =>
      (ord.val = -1 ↔ mag4Val a < mag4Val b)
      ∧ (ord.val = 0 ↔ mag4Val a = mag4Val b)
      ∧ (ord.val = 1 ↔ mag4Val b < mag4Val a))
    _ (0#i8, 4#usize) ?_ ?_
  · rintro ⟨ord, idx⟩ ⟨hidx_le, hord_vals, hlt_imp, hgt_imp, heq_imp⟩
    unfold hom_poly.kernel.cmp_mag4_loop.body
    dsimp only
    by_cases hpos : idx > 0#usize
    · rw [if_pos hpos]
      have hidx_pos : 0 < idx.val := (UScalar.lt_equiv _ _).mp hpos
      have hsub := usize_sub_one_spec idx hidx_pos
      obtain ⟨idx1, hsub_call, hidx1_val⟩ := spec_imp_exists hsub
      rw [hsub_call, bind_tc_ok]
      by_cases hord0 : ord = 0#i8
      · rw [if_pos hord0]
        have hord0_val : ord.val = 0 := by rw [hord0]; rfl
        have htail_eq := heq_imp hord0_val
        rw [array_index_usize_eq a idx1 (by omega), bind_tc_ok,
          array_index_usize_eq b idx1 (by omega), bind_tc_ok]
        set va := a.val[idx1.val]'(by omega)
        set vb := b.val[idx1.val]'(by omega)
        have hva : limbVal a idx1.val = va.val := limbVal_eq_getElem a (by omega)
        have hvb : limbVal b idx1.val = vb.val := limbVal_eq_getElem b (by omega)
        have hbridge := prefixVal_eq_of_tail_eq a b (idx1.val + 1) 4 (by omega)
          (fun k hk1 hk2 => htail_eq k (by omega) hk2)
        by_cases hlt : va < vb
        · rw [if_pos hlt, WP.spec_ok]
          dsimp only
          have hlt_nat : limbVal a idx1.val < limbVal b idx1.val := by
            rw [hva, hvb]; exact (UScalar.lt_equiv _ _).mp hlt
          have hp_lt : prefixVal a 4 < prefixVal b 4 :=
            hbridge.1.mpr (prefixVal_lt_of_limb_lt a b idx1.val hlt_nat)
          refine ⟨⟨by omega, Or.inl (by scalar_tac), fun _ => hp_lt, ?_, ?_⟩, by omega⟩
          · intro h; exfalso; scalar_tac
          · intro h; exfalso; scalar_tac
        · rw [if_neg hlt]
          by_cases hgt : va > vb
          · rw [if_pos hgt, WP.spec_ok]
            dsimp only
            have hgt_nat : limbVal b idx1.val < limbVal a idx1.val := by
              rw [hva, hvb]; exact (UScalar.lt_equiv _ _).mp hgt
            have hp_gt : prefixVal b 4 < prefixVal a 4 :=
              hbridge.2.2.mpr (prefixVal_lt_of_limb_lt b a idx1.val hgt_nat)
            refine ⟨⟨by omega, Or.inr (Or.inr (by scalar_tac)), ?_, fun _ => hp_gt, ?_⟩, by omega⟩
            · intro h; exfalso; scalar_tac
            · intro h; exfalso; scalar_tac
          · rw [if_neg hgt, WP.spec_ok]
            dsimp only
            have heq_limb : limbVal a idx1.val = limbVal b idx1.val := by
              have h1 : ¬ va.val < vb.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              have h2 : ¬ vb.val < va.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
              rw [hva, hvb]; omega
            refine ⟨⟨by omega, hord_vals, hlt_imp, hgt_imp, ?_⟩, by omega⟩
            intro _ k hk1 hk2
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
            · exact heq_limb
            · exact htail_eq k (by omega) hk2
      · rw [if_neg hord0, WP.spec_ok]
        dsimp only
        have hord_ne0 : ord.val ≠ 0 := fun h => hord0 (IScalar.eq_of_val_eq (by simpa using h))
        refine ⟨⟨by omega, hord_vals, hlt_imp, hgt_imp, ?_⟩, by omega⟩
        intro h; exact absurd h hord_ne0
    · rw [if_neg hpos, WP.spec_ok]
      dsimp only
      have hidx0 : idx.val = 0 := by
        have : ¬ 0 < idx.val := fun h => hpos ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [mag4Val_eq_prefixVal, mag4Val_eq_prefixVal]
      have heq_all : ord.val = 0 → prefixVal a 4 = prefixVal b 4 := by
        intro h0
        unfold prefixVal
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [heq_imp h0 k (by omega) (Finset.mem_range.mp hk)]
      rcases hord_vals with h | h | h
      · have hlt := hlt_imp h
        exact ⟨⟨fun _ => hlt, fun _ => h⟩, ⟨fun h0 => by omega, fun heq => by omega⟩,
          ⟨fun h1 => by omega, fun hgt => by omega⟩⟩
      · have heq := heq_all h
        exact ⟨⟨fun h1 => by omega, fun hlt => by omega⟩, ⟨fun _ => heq, fun _ => h⟩,
          ⟨fun h1 => by omega, fun hgt => by omega⟩⟩
      · have hgt := hgt_imp h
        exact ⟨⟨fun h1 => by omega, fun hlt => by omega⟩, ⟨fun h0 => by omega, fun heq => by omega⟩,
          ⟨fun _ => hgt, fun _ => h⟩⟩
  · exact ⟨by scalar_tac, Or.inr (Or.inl (by scalar_tac)),
      fun h => by exfalso; scalar_tac,
      fun h => by exfalso; scalar_tac,
      fun _ k hk1 hk2 => by scalar_tac⟩

/-- Exact total refinement of `hom_poly.kernel.u512_cmp`. -/
@[step]
theorem u512_cmp_spec (a b : hom_poly.kernel.U512) :
    hom_poly.kernel.u512_cmp a b ⦃ ord =>
      (ord.val = -1 ↔ u512Val a.limbs < u512Val b.limbs)
      ∧ (ord.val = 0 ↔ u512Val a.limbs = u512Val b.limbs)
      ∧ (ord.val = 1 ↔ u512Val b.limbs < u512Val a.limbs) ⦄ := by
  unfold hom_poly.kernel.u512_cmp hom_poly.kernel.u512_cmp_loop
  have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
  have hlenb : b.limbs.val.length = 8 := by have := b.limbs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, idx) : I8 × Usize) => idx.val)
    (inv := fun ((ord, idx) : I8 × Usize) =>
      idx.val ≤ 8
      ∧ (ord.val = -1 ∨ ord.val = 0 ∨ ord.val = 1)
      ∧ (ord.val = -1 → prefixVal a.limbs 8 < prefixVal b.limbs 8)
      ∧ (ord.val = 1 → prefixVal b.limbs 8 < prefixVal a.limbs 8)
      ∧ (ord.val = 0 → ∀ k, idx.val ≤ k → k < 8 → limbVal a.limbs k = limbVal b.limbs k))
    (post := fun (ord : I8) =>
      (ord.val = -1 ↔ u512Val a.limbs < u512Val b.limbs)
      ∧ (ord.val = 0 ↔ u512Val a.limbs = u512Val b.limbs)
      ∧ (ord.val = 1 ↔ u512Val b.limbs < u512Val a.limbs))
    _ (0#i8, 8#usize) ?_ ?_
  · rintro ⟨ord, idx⟩ ⟨hidx_le, hord_vals, hlt_imp, hgt_imp, heq_imp⟩
    unfold hom_poly.kernel.u512_cmp_loop.body
    dsimp only
    by_cases hpos : idx > 0#usize
    · rw [if_pos hpos]
      have hidx_pos : 0 < idx.val := (UScalar.lt_equiv _ _).mp hpos
      have hsub := usize_sub_one_spec idx hidx_pos
      obtain ⟨idx1, hsub_call, hidx1_val⟩ := spec_imp_exists hsub
      rw [hsub_call, bind_tc_ok]
      by_cases hord0 : ord = 0#i8
      · rw [if_pos hord0]
        have hord0_val : ord.val = 0 := by rw [hord0]; rfl
        have htail_eq := heq_imp hord0_val
        rw [array_index_usize_eq a.limbs idx1 (by omega), bind_tc_ok,
          array_index_usize_eq b.limbs idx1 (by omega), bind_tc_ok]
        set va := a.limbs.val[idx1.val]'(by omega)
        set vb := b.limbs.val[idx1.val]'(by omega)
        have hva : limbVal a.limbs idx1.val = va.val := limbVal_eq_getElem a.limbs (by omega)
        have hvb : limbVal b.limbs idx1.val = vb.val := limbVal_eq_getElem b.limbs (by omega)
        have hbridge := prefixVal_eq_of_tail_eq a.limbs b.limbs (idx1.val + 1) 8 (by omega)
          (fun k hk1 hk2 => htail_eq k (by omega) hk2)
        by_cases hlt : va < vb
        · rw [if_pos hlt, WP.spec_ok]
          dsimp only
          have hlt_nat : limbVal a.limbs idx1.val < limbVal b.limbs idx1.val := by
            rw [hva, hvb]; exact (UScalar.lt_equiv _ _).mp hlt
          have hp_lt : prefixVal a.limbs 8 < prefixVal b.limbs 8 :=
            hbridge.1.mpr (prefixVal_lt_of_limb_lt a.limbs b.limbs idx1.val hlt_nat)
          refine ⟨⟨by omega, Or.inl (by scalar_tac), fun _ => hp_lt, ?_, ?_⟩, by omega⟩
          · intro h; exfalso; scalar_tac
          · intro h; exfalso; scalar_tac
        · rw [if_neg hlt]
          by_cases hgt : va > vb
          · rw [if_pos hgt, WP.spec_ok]
            dsimp only
            have hgt_nat : limbVal b.limbs idx1.val < limbVal a.limbs idx1.val := by
              rw [hva, hvb]; exact (UScalar.lt_equiv _ _).mp hgt
            have hp_gt : prefixVal b.limbs 8 < prefixVal a.limbs 8 :=
              hbridge.2.2.mpr (prefixVal_lt_of_limb_lt b.limbs a.limbs idx1.val hgt_nat)
            refine ⟨⟨by omega, Or.inr (Or.inr (by scalar_tac)), ?_, fun _ => hp_gt, ?_⟩, by omega⟩
            · intro h; exfalso; scalar_tac
            · intro h; exfalso; scalar_tac
          · rw [if_neg hgt, WP.spec_ok]
            dsimp only
            have heq_limb : limbVal a.limbs idx1.val = limbVal b.limbs idx1.val := by
              have h1 : ¬ va.val < vb.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              have h2 : ¬ vb.val < va.val := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
              rw [hva, hvb]; omega
            refine ⟨⟨by omega, hord_vals, hlt_imp, hgt_imp, ?_⟩, by omega⟩
            intro _ k hk1 hk2
            rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
            · exact heq_limb
            · exact htail_eq k (by omega) hk2
      · rw [if_neg hord0, WP.spec_ok]
        dsimp only
        have hord_ne0 : ord.val ≠ 0 := fun h => hord0 (IScalar.eq_of_val_eq (by simpa using h))
        refine ⟨⟨by omega, hord_vals, hlt_imp, hgt_imp, ?_⟩, by omega⟩
        intro h; exact absurd h hord_ne0
    · rw [if_neg hpos, WP.spec_ok]
      dsimp only
      have hidx0 : idx.val = 0 := by
        have : ¬ 0 < idx.val := fun h => hpos ((UScalar.lt_equiv _ _).mpr h)
        omega
      unfold u512Val
      have heq_all : ord.val = 0 → prefixVal a.limbs 8 = prefixVal b.limbs 8 := by
        intro h0
        unfold prefixVal
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [heq_imp h0 k (by omega) (Finset.mem_range.mp hk)]
      rcases hord_vals with h | h | h
      · have hlt := hlt_imp h
        exact ⟨⟨fun _ => hlt, fun _ => h⟩, ⟨fun h0 => by omega, fun heq => by omega⟩,
          ⟨fun h1 => by omega, fun hgt => by omega⟩⟩
      · have heq := heq_all h
        exact ⟨⟨fun h1 => by omega, fun hlt => by omega⟩, ⟨fun _ => heq, fun _ => h⟩,
          ⟨fun h1 => by omega, fun hgt => by omega⟩⟩
      · have hgt := hgt_imp h
        exact ⟨⟨fun h1 => by omega, fun hlt => by omega⟩, ⟨fun h0 => by omega, fun heq => by omega⟩,
          ⟨fun _ => hgt, fun _ => h⟩⟩
  · exact ⟨by scalar_tac, Or.inr (Or.inl (by scalar_tac)),
      fun h => by exfalso; scalar_tac,
      fun h => by exfalso; scalar_tac,
      fun _ k hk1 hk2 => by scalar_tac⟩

/-! ## 3. `add_mag4`, `sub_mag4_ge`, and `u512_add` -/

/-- Exact total refinement of `hom_poly.kernel.add_mag4`. -/
@[step]
theorem add_mag4_spec (a b : Array U64 4#usize) :
    hom_poly.kernel.add_mag4 a b ⦃ o =>
      match o with
      | none => 2 ^ 256 ≤ mag4Val a + mag4Val b
      | some r => mag4Val r = mag4Val a + mag4Val b ⦄ := by
  unfold hom_poly.kernel.add_mag4
  have hlena : a.val.length = 4 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 4 := by have := b.property; scalar_tac
  have hloop :
      hom_poly.kernel.add_mag4_loop a b (Array.repeat 4#usize 0#u64) 0#u128 0#usize ⦃ p =>
        mag4Val p.1 + p.2.val * 2 ^ 256 = mag4Val a + mag4Val b ⦄ := by
    unfold hom_poly.kernel.add_mag4_loop
    refine loop.spec_decr_nat
      (measure := fun ((_, _, i) : Array U64 4#usize × U128 × Usize) => 4 - i.val)
      (inv := fun ((out, carry, i) : Array U64 4#usize × U128 × Usize) =>
        i.val ≤ 4 ∧ carry.val ≤ 1
        ∧ prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
            prefixVal a i.val + prefixVal b i.val)
      (post := fun (p : Array U64 4#usize × U128) =>
        mag4Val p.1 + p.2.val * 2 ^ 256 = mag4Val a + mag4Val b)
      _ (Array.repeat 4#usize 0#u64, 0#u128, 0#usize) ?_ ?_
    · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_le, hinv⟩
      unfold hom_poly.kernel.add_mag4_loop.body
      dsimp only
      have hleno : out.val.length = 4 := by have := out.property; scalar_tac
      by_cases hlt : i < 4#usize
      · rw [if_pos hlt]
        have hi_lt : i.val < 4 := (UScalar.lt_equiv _ _).mp hlt
        rw [array_index_usize_eq a i (by omega), bind_tc_ok]
        set ai := a.val[i.val]'(by omega)
        have hai_eq : limbVal a i.val = ai.val := limbVal_eq_getElem a (by omega)
        rw [lift_ok, bind_tc_ok]
        rw [array_index_usize_eq b i (by omega), bind_tc_ok]
        set bi := b.val[i.val]'(by omega)
        have hbi_eq : limbVal b i.val = bi.val := limbVal_eq_getElem b (by omega)
        rw [lift_ok, bind_tc_ok]
        have hca : (UScalar.cast .U128 ai).val = ai.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai (by decide)]
        have hcb : (UScalar.cast .U128 bi).val = bi.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bi (by decide)]
        have hai_lt : ai.val < 2 ^ 64 := by have := ai.hBounds; omega
        have hbi_lt : bi.val < 2 ^ 64 := by have := bi.hBounds; omega
        have hadd1 := U128.add_spec (x := UScalar.cast .U128 ai) (y := UScalar.cast .U128 bi)
          (by rw [hca, hcb]; scalar_tac)
        obtain ⟨s1, hs1_call, hs1_val⟩ := spec_imp_exists hadd1
        rw [hs1_call, bind_tc_ok]
        have hadd2 := U128.add_spec (x := s1) (y := carry) (by rw [hs1_val, hca, hcb]; scalar_tac)
        obtain ⟨sum, hsum_call, hsum_val⟩ := spec_imp_exists hadd2
        rw [hsum_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 sum) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨carry1, hshr_call, hshr_div, _⟩ := spec_imp_exists (u128_shr64_eq_div sum)
        rw [hshr_call, bind_tc_ok]
        have hnext := usize_add_one_spec i (by scalar_tac)
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hsum_eq : sum.val = limbVal a i.val + limbVal b i.val + carry.val := by
          rw [hsum_val, hs1_val, hca, hcb, hai_eq, hbi_eq]
        have hc1_le : carry1.val ≤ 1 := by
          rw [hshr_div, hsum_eq]
          have : limbVal a i.val + limbVal b i.val + carry.val < 2 * 2 ^ 64 := by
            have := limbVal_lt a i.val; have := limbVal_lt b i.val; omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
        have hsplit : (UScalar.cast .U64 sum).val + carry1.val * 2 ^ 64 = sum.val := by
          have h := u128_split_64 sum
          rw [Nat.shiftRight_eq_div_pow] at h
          rw [hshr_div]; exact h
        refine ⟨⟨by omega, hc1_le, ?_⟩, by omega⟩
        rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
        rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set]
        have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        rw [hexp]
        have hmul_step :
            (UScalar.cast .U64 sum).val * 2 ^ (64 * i.val) +
              carry1.val * (2 ^ 64 * 2 ^ (64 * i.val)) =
            (limbVal a i.val + limbVal b i.val + carry.val) * 2 ^ (64 * i.val) := by
          rw [← hsum_eq, ← hsplit]; ring
        linarith [hmul_step, hinv]
      · rw [if_neg hlt, WP.spec_ok]
        dsimp only
        have hi4 : i.val = 4 := by
          have : ¬ i.val < 4 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        rw [mag4Val_eq_prefixVal, mag4Val_eq_prefixVal, mag4Val_eq_prefixVal]
        simpa [hi4] using hinv
    · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
  obtain ⟨⟨out1, carry⟩, hcall, hpost⟩ := spec_imp_exists hloop
  dsimp only at hpost
  simp only []
  rw [hcall, bind_tc_ok]
  change (if (carry != 0#u128) = true then ok none else ok (some out1)) ⦃ _ ⦄
  by_cases hnz : carry ≠ 0#u128
  · have hb : (carry != 0#u128) = true := bne_iff_ne.mpr hnz
    rw [if_pos hb, WP.spec_ok]
    have hc_pos : 1 ≤ carry.val := by
      have : carry.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have hmul : 2 ^ 256 ≤ carry.val * 2 ^ 256 := Nat.le_mul_of_pos_left _ hc_pos
    omega
  · push Not at hnz
    have hb : (carry != 0#u128) = false := by simp [hnz]
    rw [if_neg (by simp [hb]), WP.spec_ok]
    have hc0 : carry.val = 0 := by rw [hnz]; rfl
    simpa [hc0] using hpost

/-- Exact total refinement of `hom_poly.kernel.sub_mag4_ge`. -/
@[step]
theorem sub_mag4_ge_spec (a b : Array U64 4#usize) (hge : mag4Val b ≤ mag4Val a) :
    hom_poly.kernel.sub_mag4_ge a b ⦃ r => mag4Val r + mag4Val b = mag4Val a ⦄ := by
  unfold hom_poly.kernel.sub_mag4_ge hom_poly.kernel.sub_mag4_ge_loop
  dsimp only
  have hlena : a.val.length = 4 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 4 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, i) : Array U64 4#usize × U128 × Usize) => 4 - i.val)
    (inv := fun ((out, borrow, i) : Array U64 4#usize × U128 × Usize) =>
      i.val ≤ 4 ∧ borrow.val ≤ 1
      ∧ prefixVal out i.val + prefixVal b i.val =
          prefixVal a i.val + borrow.val * 2 ^ (64 * i.val))
    (post := fun (r : Array U64 4#usize) => mag4Val r + mag4Val b = mag4Val a)
    _ (Array.repeat 4#usize 0#u64, 0#u128, 0#usize) ?_ ?_
  · rintro ⟨out, borrow, i⟩ ⟨hi_le, hb_le, hinv⟩
    unfold hom_poly.kernel.sub_mag4_ge_loop.body
    dsimp only
    have hleno : out.val.length = 4 := by have := out.property; scalar_tac
    by_cases hlt : i < 4#usize
    · rw [if_pos hlt]
      have hi_lt : i.val < 4 := (UScalar.lt_equiv _ _).mp hlt
      rw [array_index_usize_eq a i (by omega), bind_tc_ok]
      set ai_u := a.val[i.val]'(by omega)
      have hai_eq : limbVal a i.val = ai_u.val := limbVal_eq_getElem a (by omega)
      rw [lift_ok, bind_tc_ok]
      rw [array_index_usize_eq b i (by omega), bind_tc_ok]
      set bi_u := b.val[i.val]'(by omega)
      have hbi_eq : limbVal b i.val = bi_u.val := limbVal_eq_getElem b (by omega)
      rw [lift_ok, bind_tc_ok]
      have hca : (UScalar.cast .U128 ai_u).val = ai_u.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai_u (by decide)]
      have hcb : (UScalar.cast .U128 bi_u).val = bi_u.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bi_u (by decide)]
      have hai_lt : ai_u.val < 2 ^ 64 := by have := ai_u.hBounds; omega
      have hbi_lt : bi_u.val < 2 ^ 64 := by have := bi_u.hBounds; omega
      have hbi_add := U128.add_spec (x := UScalar.cast .U128 bi_u) (y := borrow)
        (by rw [hcb]; scalar_tac)
      obtain ⟨bi, hbi_call, hbi_val⟩ := spec_imp_exists hbi_add
      rw [hbi_call, bind_tc_ok]
      have hnext := usize_add_one_spec i (by scalar_tac)
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
      have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
        rw [mul_add, mul_one, pow_add, mul_comm]
      by_cases hcmp : UScalar.cast .U128 ai_u ≥ bi
      · rw [if_pos hcmp]
        have hcmp_nat : bi.val ≤ (UScalar.cast .U128 ai_u).val := (UScalar.le_equiv _ _).mp hcmp
        have hsub := U128.sub_spec (x := UScalar.cast .U128 ai_u) (y := bi) hcmp_nat
        obtain ⟨diff, hdiff_call, hdiff_val⟩ := spec_imp_exists hsub
        rw [hdiff_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 diff) (by omega)
        rw [hupd_call, bind_tc_ok, bind_tc_ok]
        change (do let i4 ← i + 1#usize; ok (cont (out1, 0#u128, i4))) ⦃ _ ⦄
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hdiff_lt : diff.val < 2 ^ 64 := by omega
        have hcast_d : (UScalar.cast .U64 diff).val = diff.val := by
          simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 diff hdiff_lt
        refine ⟨⟨by omega, by scalar_tac, ?_⟩, by omega⟩
        rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
        rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set,
          hcast_d, hai_eq, hbi_eq]
        have hd_eq : diff.val + bi_u.val + borrow.val = ai_u.val := by omega
        have h0val : (0#u128).val = 0 := rfl
        rw [h0val, zero_mul, add_zero]
        have hstep : (diff.val + bi_u.val + borrow.val) * 2 ^ (64 * i.val) =
            ai_u.val * 2 ^ (64 * i.val) := by rw [hd_eq]
        linarith [hstep, hinv]
      · rw [if_neg hcmp]
        have hcmp_lt : (UScalar.cast .U128 ai_u).val < bi.val := by
          have : ¬ bi.val ≤ (UScalar.cast .U128 ai_u).val := fun h => hcmp ((UScalar.le_equiv _ _).mpr h)
          omega
        have hshl := U128.ShiftLeft_IScalar_spec 1#u128 64#i32 (by scalar_tac) (by scalar_tac)
        obtain ⟨base128, hshl_call, hshl_val, _⟩ := spec_imp_exists hshl
        have hbase_eq : base128.val = 2 ^ 64 := by
          rw [hshl_val]
          have h1 : (1#u128).val = 1 := rfl
          have h64 : (64#i32).toNat = 64 := by decide
          rw [h1, h64, Nat.shiftLeft_eq]
          norm_num [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
        rw [hshl_call, bind_tc_ok]
        have hadd := U128.add_spec (x := base128) (y := UScalar.cast .U128 ai_u)
          (by rw [hbase_eq, hca]; scalar_tac)
        obtain ⟨top, htop_call, htop_val⟩ := spec_imp_exists hadd
        rw [htop_call, bind_tc_ok]
        have hsub := U128.sub_spec (x := top) (y := bi) (by rw [htop_val, hbase_eq, hca, hbi_val, hcb]; omega)
        obtain ⟨diff, hdiff_call, hdiff_val⟩ := spec_imp_exists hsub
        rw [hdiff_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 diff) (by omega)
        rw [hupd_call, bind_tc_ok, bind_tc_ok]
        change (do let i4 ← i + 1#usize; ok (cont (out1, 1#u128, i4))) ⦃ _ ⦄
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hdiff_lt : diff.val < 2 ^ 64 := by
          rw [hdiff_val.1, htop_val, hbase_eq, hca]; omega
        have hcast_d : (UScalar.cast .U64 diff).val = diff.val := by
          simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 diff hdiff_lt
        refine ⟨⟨by omega, by scalar_tac, ?_⟩, by omega⟩
        rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
        rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set,
          hcast_d, hai_eq, hbi_eq]
        have h1val : (1#u128).val = 1 := rfl
        rw [h1val, one_mul, hexp]
        have hd_eq : diff.val + bi_u.val + borrow.val = 2 ^ 64 + ai_u.val := by
          rw [hdiff_val.1, htop_val, hbase_eq, hca, hbi_val, hcb]; omega
        have hstep : (diff.val + bi_u.val + borrow.val) * 2 ^ (64 * i.val) =
            (2 ^ 64 + ai_u.val) * 2 ^ (64 * i.val) := by rw [hd_eq]
        linarith [hstep, hinv]
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hi4 : i.val = 4 := by
        have : ¬ i.val < 4 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [hi4] at hinv
      rw [mag4Val_eq_prefixVal, mag4Val_eq_prefixVal] at hge
      rw [mag4Val_eq_prefixVal, mag4Val_eq_prefixVal, mag4Val_eq_prefixVal]
      have hout_lt : prefixVal out 4 < 2 ^ 256 := by simpa using prefixVal_lt out 4
      have hb0 : borrow.val = 0 := by
        by_contra hnz
        have : 1 ≤ borrow.val := by omega
        have : 2 ^ 256 ≤ borrow.val * 2 ^ 256 := Nat.le_mul_of_pos_left _ this
        omega
      simpa [hb0] using hinv
  · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩

/-- Exact total refinement of `hom_poly.kernel.u512_add`. -/
@[step]
theorem u512_add_spec (a b : hom_poly.kernel.U512) :
    hom_poly.kernel.u512_add a b ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ u512Val a.limbs + u512Val b.limbs
      | some r => u512Val r.limbs = u512Val a.limbs + u512Val b.limbs ⦄ := by
  unfold hom_poly.kernel.u512_add
  have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
  have hlenb : b.limbs.val.length = 8 := by have := b.limbs.property; scalar_tac
  have hloop :
      hom_poly.kernel.u512_add_loop a b (Array.repeat 8#usize 0#u64) 0#u128 0#usize ⦃ p =>
        u512Val p.1 + p.2.val * 2 ^ 512 = u512Val a.limbs + u512Val b.limbs ⦄ := by
    unfold hom_poly.kernel.u512_add_loop
    refine loop.spec_decr_nat
      (measure := fun ((_, _, i) : Array U64 8#usize × U128 × Usize) => 8 - i.val)
      (inv := fun ((out, carry, i) : Array U64 8#usize × U128 × Usize) =>
        i.val ≤ 8 ∧ carry.val ≤ 1
        ∧ prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
            prefixVal a.limbs i.val + prefixVal b.limbs i.val)
      (post := fun (p : Array U64 8#usize × U128) =>
        u512Val p.1 + p.2.val * 2 ^ 512 = u512Val a.limbs + u512Val b.limbs)
      _ (Array.repeat 8#usize 0#u64, 0#u128, 0#usize) ?_ ?_
    · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_le, hinv⟩
      unfold hom_poly.kernel.u512_add_loop.body
      dsimp only
      have hleno : out.val.length = 8 := by have := out.property; scalar_tac
      by_cases hlt : i < 8#usize
      · rw [if_pos hlt]
        have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hlt
        rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
        set ai := a.limbs.val[i.val]'(by omega)
        have hai_eq : limbVal a.limbs i.val = ai.val := limbVal_eq_getElem a.limbs (by omega)
        rw [lift_ok, bind_tc_ok]
        rw [array_index_usize_eq b.limbs i (by omega), bind_tc_ok]
        set bi := b.limbs.val[i.val]'(by omega)
        have hbi_eq : limbVal b.limbs i.val = bi.val := limbVal_eq_getElem b.limbs (by omega)
        rw [lift_ok, bind_tc_ok]
        have hca : (UScalar.cast .U128 ai).val = ai.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai (by decide)]
        have hcb : (UScalar.cast .U128 bi).val = bi.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bi (by decide)]
        have hai_lt : ai.val < 2 ^ 64 := by have := ai.hBounds; omega
        have hbi_lt : bi.val < 2 ^ 64 := by have := bi.hBounds; omega
        have hadd1 := U128.add_spec (x := UScalar.cast .U128 ai) (y := UScalar.cast .U128 bi)
          (by rw [hca, hcb]; scalar_tac)
        obtain ⟨s1, hs1_call, hs1_val⟩ := spec_imp_exists hadd1
        rw [hs1_call, bind_tc_ok]
        have hadd2 := U128.add_spec (x := s1) (y := carry) (by rw [hs1_val, hca, hcb]; scalar_tac)
        obtain ⟨sum, hsum_call, hsum_val⟩ := spec_imp_exists hadd2
        rw [hsum_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 sum) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨carry1, hshr_call, hshr_div, _⟩ := spec_imp_exists (u128_shr64_eq_div sum)
        rw [hshr_call, bind_tc_ok]
        have hnext := usize_add_one_spec i (by scalar_tac)
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hsum_eq : sum.val = limbVal a.limbs i.val + limbVal b.limbs i.val + carry.val := by
          rw [hsum_val, hs1_val, hca, hcb, hai_eq, hbi_eq]
        have hc1_le : carry1.val ≤ 1 := by
          rw [hshr_div, hsum_eq]
          have : limbVal a.limbs i.val + limbVal b.limbs i.val + carry.val < 2 * 2 ^ 64 := by
            have := limbVal_lt a.limbs i.val; have := limbVal_lt b.limbs i.val; omega
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
        have hsplit : (UScalar.cast .U64 sum).val + carry1.val * 2 ^ 64 = sum.val := by
          have h := u128_split_64 sum
          rw [Nat.shiftRight_eq_div_pow] at h
          rw [hshr_div]; exact h
        refine ⟨⟨by omega, hc1_le, ?_⟩, by omega⟩
        rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
        rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set]
        have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        rw [hexp]
        have hmul_step :
            (UScalar.cast .U64 sum).val * 2 ^ (64 * i.val) +
              carry1.val * (2 ^ 64 * 2 ^ (64 * i.val)) =
            (limbVal a.limbs i.val + limbVal b.limbs i.val + carry.val) * 2 ^ (64 * i.val) := by
          rw [← hsum_eq, ← hsplit]; ring
        linarith [hmul_step, hinv]
      · rw [if_neg hlt, WP.spec_ok]
        dsimp only
        have hi8 : i.val = 8 := by
          have : ¬ i.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        unfold u512Val
        simpa [hi8] using hinv
    · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
  obtain ⟨⟨out1, carry⟩, hcall, hpost⟩ := spec_imp_exists hloop
  dsimp only at hpost
  simp only []
  rw [hcall, bind_tc_ok]
  change (if (carry != 0#u128) = true then ok none else ok (some ({ limbs := out1 } : hom_poly.kernel.U512))) ⦃ _ ⦄
  by_cases hnz : carry ≠ 0#u128
  · have hb : (carry != 0#u128) = true := bne_iff_ne.mpr hnz
    rw [if_pos hb, WP.spec_ok]
    have hc_pos : 1 ≤ carry.val := by
      have : carry.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have hmul : 2 ^ 512 ≤ carry.val * 2 ^ 512 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · push Not at hnz
    have hb : (carry != 0#u128) = false := by simp [hnz]
    rw [if_neg (by simp [hb]), WP.spec_ok]
    have hc0 : carry.val = 0 := by rw [hnz]; rfl
    simpa [hc0] using hpost

/-! ## 4. Full 4-Limb x 4-Limb -> 8-Limb Multiplication (`mul_mag4_full`) -/

/-- Exact total refinement of `hom_poly.kernel.mul_mag4_propagate_carry` when the
updated total remains strictly below `2^512`. -/
@[step]
theorem mul_mag4_propagate_carry_spec
    (acc : Array U64 8#usize) (start : Usize) (carry : U128)
    (hstart : start.val ≤ 8) (hcarry : carry.val < 2 ^ 64)
    (hfit : u512Val acc + carry.val * 2 ^ (64 * start.val) < 2 ^ 512) :
    hom_poly.kernel.mul_mag4_propagate_carry acc start carry ⦃ res =>
      u512Val res = u512Val acc + carry.val * 2 ^ (64 * start.val) ⦄ := by
  unfold hom_poly.kernel.mul_mag4_propagate_carry hom_poly.kernel.mul_mag4_propagate_carry_loop
  refine loop.spec_decr_nat
    (measure := fun ((_, _, k) : Array U64 8#usize × U128 × Usize) => 8 - k.val)
    (inv := fun ((a, c, k) : Array U64 8#usize × U128 × Usize) =>
      k.val ≤ 8 ∧ c.val < 2 ^ 64
      ∧ u512Val a + c.val * 2 ^ (64 * k.val) = u512Val acc + carry.val * 2 ^ (64 * start.val))
    (post := fun (res : Array U64 8#usize) =>
      u512Val res = u512Val acc + carry.val * 2 ^ (64 * start.val))
    _ (acc, carry, start) ?_ ?_
  · rintro ⟨a, c, k⟩ ⟨hk_le, hc_lt, hinv⟩
    unfold hom_poly.kernel.mul_mag4_propagate_carry_loop.body
    dsimp only
    have hlena : a.val.length = 8 := by have := a.property; scalar_tac
    by_cases hcnz : c ≠ 0#u128
    · have hcb : (c != 0#u128) = true := bne_iff_ne.mpr hcnz
      rw [if_pos hcb]
      by_cases hklt : k < 8#usize
      · rw [if_pos hklt]
        have hk_lt : k.val < 8 := (UScalar.lt_equiv _ _).mp hklt
        rw [array_index_usize_eq a k (by omega), bind_tc_ok]
        set ak := a.val[k.val]'(by omega)
        have hak_eq : limbVal a k.val = ak.val := limbVal_eq_getElem a (by omega)
        have hak_lt : ak.val < 2 ^ 64 := by have := ak.hBounds; omega
        have hca : (UScalar.cast .U128 ak).val = ak.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ak (by decide)]
        rw [lift_ok, bind_tc_ok]
        have hadd := U128.add_spec (x := UScalar.cast .U128 ak) (y := c)
          (by rw [hca]; scalar_tac)
        obtain ⟨cur, hcur_call, hcur_val⟩ := spec_imp_exists hadd
        rw [hcur_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨a1, hupd_call, hupd_set⟩ := array_update_eq a k (UScalar.cast .U64 cur) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨c1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div cur)
        rw [hshr_call, bind_tc_ok]
        have hnext := usize_add_one_spec k (by scalar_tac)
        obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists hnext
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hsplit : (UScalar.cast .U64 cur).val + c1.val * 2 ^ 64 = cur.val := by
          have h := u128_split_64 cur
          rw [Nat.shiftRight_eq_div_pow] at h
          rw [hshr_div]; exact h
        have hcur_eq : cur.val = limbVal a k.val + c.val := by
          rw [hcur_val, hca, hak_eq]
        have hupd_val := prefixVal_set_lt (m := 8) hk_lt (by omega) hupd_set
        have hexp : 2 ^ (64 * (k.val + 1)) = 2 ^ 64 * 2 ^ (64 * k.val) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
        unfold u512Val at hinv ⊢
        rw [hk1_val, hexp]
        have hstep :
            (UScalar.cast .U64 cur).val * 2 ^ (64 * k.val) +
              c1.val * (2 ^ 64 * 2 ^ (64 * k.val)) =
            (limbVal a k.val + c.val) * 2 ^ (64 * k.val) := by
          rw [← hcur_eq, ← hsplit]; ring
        linarith [hupd_val, hstep, hinv]
      · rw [if_neg hklt, WP.spec_ok]
        dsimp only
        have hk8 : k.val = 8 := by
          have : ¬ k.val < 8 := fun h => hklt ((UScalar.lt_equiv _ _).mpr h)
          omega
        have hc_pos : 1 ≤ c.val := by
          have : c.val ≠ 0 := fun h => hcnz (UScalar.eq_of_val_eq (by simpa using h))
          omega
        have : 2 ^ 512 ≤ c.val * 2 ^ 512 := Nat.le_mul_of_pos_left _ hc_pos
        rw [hk8] at hinv
        omega
    · push Not at hcnz
      have hcb : (c != 0#u128) = false := by simp [hcnz]
      rw [if_neg (by simp [hcb]), WP.spec_ok]
      dsimp only
      have hc0 : c.val = 0 := by rw [hcnz]; rfl
      simpa [hc0] using hinv
  · exact ⟨hstart, hcarry, rfl⟩

/-- Exact total refinement of one schoolbook row `hom_poly.kernel.mul_mag4_row`,
using `mac_fits` and positional value preservation. -/
@[step]
theorem mul_mag4_row_spec
    (acc : Array U64 8#usize) (a_i : U64) (b : Array U64 4#usize) (i : Usize)
    (hi : i.val < 4)
    (hfit : u512Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) < 2 ^ 512) :
    hom_poly.kernel.mul_mag4_row acc a_i b i ⦃ res =>
      u512Val res = u512Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) ⦄ := by
  unfold hom_poly.kernel.mul_mag4_row
  have hlenb : b.val.length = 4 := by have := b.property; scalar_tac
  have hai_lt : a_i.val < 2 ^ 64 := by have := a_i.hBounds; omega
  have hloop :
      hom_poly.kernel.mul_mag4_row_loop acc a_i b i 0#u128 0#usize ⦃ p =>
        p.2.val < 2 ^ 64
        ∧ u512Val p.1 + p.2.val * 2 ^ (64 * (i.val + 4)) =
            u512Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val) ⦄ := by
    unfold hom_poly.kernel.mul_mag4_row_loop
    refine loop.spec_decr_nat
      (measure := fun ((_, _, j) : Array U64 8#usize × U128 × Usize) => 4 - j.val)
      (inv := fun ((a, carry, j) : Array U64 8#usize × U128 × Usize) =>
        j.val ≤ 4 ∧ carry.val < 2 ^ 64
        ∧ u512Val a + carry.val * 2 ^ (64 * (i.val + j.val)) =
            u512Val acc + a_i.val * prefixVal b j.val * 2 ^ (64 * i.val))
      (post := fun (p : Array U64 8#usize × U128) =>
        p.2.val < 2 ^ 64
        ∧ u512Val p.1 + p.2.val * 2 ^ (64 * (i.val + 4)) =
            u512Val acc + a_i.val * mag4Val b * 2 ^ (64 * i.val))
      _ (acc, 0#u128, 0#usize) ?_ ?_
    · rintro ⟨a, carry, j⟩ ⟨hj_le, hc_lt, hinv⟩
      unfold hom_poly.kernel.mul_mag4_row_loop.body
      dsimp only
      have hlena : a.val.length = 8 := by have := a.property; scalar_tac
      by_cases hjlt : j < 4#usize
      · rw [if_pos hjlt]
        have hj_lt : j.val < 4 := (UScalar.lt_equiv _ _).mp hjlt
        have hidx := Usize.add_spec (x := i) (y := j) (by scalar_tac)
        obtain ⟨idx, hidx_call, hidx_val⟩ := spec_imp_exists hidx
        rw [hidx_call, bind_tc_ok]
        rw [array_index_usize_eq a idx (by omega), bind_tc_ok]
        set a_idx := a.val[idx.val]'(by omega)
        have ha_idx_eq : limbVal a idx.val = a_idx.val := limbVal_eq_getElem a (by omega)
        have ha_idx_lt : a_idx.val < 2 ^ 64 := by have := a_idx.hBounds; omega
        rw [lift_ok, bind_tc_ok, lift_ok, bind_tc_ok]
        rw [array_index_usize_eq b j (by omega), bind_tc_ok]
        set bj := b.val[j.val]'(by omega)
        have hbj_eq : limbVal b j.val = bj.val := limbVal_eq_getElem b (by omega)
        have hbj_lt : bj.val < 2 ^ 64 := by have := bj.hBounds; omega
        rw [lift_ok, bind_tc_ok]
        have hc_aidx : (UScalar.cast .U128 a_idx).val = a_idx.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 a_idx (by decide)]
        have hc_ai : (UScalar.cast .U128 a_i).val = a_i.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 a_i (by decide)]
        have hc_bj : (UScalar.cast .U128 bj).val = bj.val := by
          simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 bj (by decide)]
        have hmac : a_i.val * bj.val + a_idx.val + carry.val < (2 ^ 64) ^ 2 :=
          mac_fits (2 ^ 64) a_i.val bj.val a_idx.val carry.val (by positivity)
            hai_lt hbj_lt ha_idx_lt hc_lt
        have hmac128 : a_i.val * bj.val + a_idx.val + carry.val ≤ U128.max := by
          have : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by norm_num
          scalar_tac
        have hmul := U128.mul_spec (x := UScalar.cast .U128 a_i) (y := UScalar.cast .U128 bj)
          (by rw [hc_ai, hc_bj]; omega)
        obtain ⟨prod, hprod_call, hprod_val⟩ := spec_imp_exists hmul
        rw [hprod_call, bind_tc_ok]
        have hadd1 := U128.add_spec (x := UScalar.cast .U128 a_idx) (y := prod)
          (by rw [hc_aidx, hprod_val, hc_ai, hc_bj]; omega)
        obtain ⟨s1, hs1_call, hs1_val⟩ := spec_imp_exists hadd1
        rw [hs1_call, bind_tc_ok]
        have hadd2 := U128.add_spec (x := s1) (y := carry)
          (by rw [hs1_val, hc_aidx, hprod_val, hc_ai, hc_bj]; omega)
        obtain ⟨cur, hcur_call, hcur_val⟩ := spec_imp_exists hadd2
        rw [hcur_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨a1, hupd_call, hupd_set⟩ := array_update_eq a idx (UScalar.cast .U64 cur) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨carry1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div cur)
        rw [hshr_call, bind_tc_ok]
        have hnext := usize_add_one_spec j (by scalar_tac)
        obtain ⟨j1, hj1_call, hj1_val⟩ := spec_imp_exists hnext
        rw [hj1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hsplit : (UScalar.cast .U64 cur).val + carry1.val * 2 ^ 64 = cur.val := by
          have h := u128_split_64 cur
          rw [Nat.shiftRight_eq_div_pow] at h
          rw [hshr_div]; exact h
        have hcur_eq : cur.val = limbVal a idx.val + a_i.val * limbVal b j.val + carry.val := by
          rw [hcur_val, hs1_val, hc_aidx, hprod_val, hc_ai, hc_bj, ha_idx_eq, hbj_eq]
        have hupd_val := prefixVal_set_lt (m := 8) (by omega) (by omega) hupd_set
        refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
        unfold u512Val at hinv ⊢
        rw [hj1_val, prefixVal_succ b j.val]
        have hexp1 : 2 ^ (64 * (i.val + (j.val + 1))) = 2 ^ 64 * 2 ^ (64 * idx.val) := by
          rw [hidx_val]
          have : 64 * (i.val + (j.val + 1)) = 64 + 64 * (i.val + j.val) := by ring
          rw [this, pow_add]
        have hexp2 : 2 ^ (64 * idx.val) = 2 ^ (64 * j.val) * 2 ^ (64 * i.val) := by
          rw [hidx_val, mul_add, pow_add, mul_comm]
        rw [hexp1]
        have hpres := mac_preserves_value (2 ^ 64) (2 ^ (64 * idx.val)) 0
          a_i.val (limbVal b j.val) (limbVal a idx.val) carry.val
          (UScalar.cast .U64 cur).val carry1.val (by omega)
        have hstep :
            (UScalar.cast .U64 cur).val * 2 ^ (64 * idx.val) +
              carry1.val * (2 ^ 64 * 2 ^ (64 * idx.val)) =
            (limbVal a idx.val + a_i.val * limbVal b j.val + carry.val) * 2 ^ (64 * idx.val) := by
          linarith [hpres]
        have hdist :
            a_i.val * (prefixVal b j.val + limbVal b j.val * 2 ^ (64 * j.val)) * 2 ^ (64 * i.val) =
            a_i.val * prefixVal b j.val * 2 ^ (64 * i.val) +
              a_i.val * limbVal b j.val * 2 ^ (64 * idx.val) := by
          rw [hexp2]; ring
        rw [hdist]
        rw [← hidx_val] at hinv
        linarith [hupd_val, hstep, hinv]
      · rw [if_neg hjlt, WP.spec_ok]
        dsimp only
        have hj4 : j.val = 4 := by
          have : ¬ j.val < 4 := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        rw [mag4Val_eq_prefixVal]
        exact ⟨hc_lt, by simpa [hj4] using hinv⟩
    · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
  obtain ⟨⟨acc1, carry⟩, hloop_call, hc_lt, hloop_eq⟩ := spec_imp_exists hloop
  rw [hloop_call, bind_tc_ok]
  change (do let start ← i + 4#usize; hom_poly.kernel.mul_mag4_propagate_carry acc1 start carry) ⦃ _ ⦄
  have hstart := usize_add_four_spec i (by scalar_tac)
  obtain ⟨start, hstart_call, hstart_val⟩ := spec_imp_exists hstart
  rw [hstart_call, bind_tc_ok]
  have hprop := mul_mag4_propagate_carry_spec acc1 start carry (by omega) hc_lt
    (by rw [hstart_val, hloop_eq]; exact hfit)
  obtain ⟨res, hres_call, hres_eq⟩ := spec_imp_exists hprop
  rw [hres_call, WP.spec_ok, hres_eq, hstart_val, hloop_eq]

/-- **Exact total refinement of 256-bit x 256-bit -> 512-bit multiplication**
(`hom_poly.kernel.mul_mag4_full`). -/
@[step]
theorem mul_mag4_full_spec (a b : Array U64 4#usize) :
    hom_poly.kernel.mul_mag4_full a b ⦃ res => u512Val res = mag4Val a * mag4Val b ⦄ := by
  unfold hom_poly.kernel.mul_mag4_full hom_poly.kernel.mul_mag4_full_loop
  dsimp only
  have hlena : a.val.length = 4 := by have := a.property; scalar_tac
  have hb_lt : mag4Val b < 2 ^ 256 := mag4Val_lt b
  refine loop.spec_decr_nat
    (measure := fun ((_, i) : Array U64 8#usize × Usize) => 4 - i.val)
    (inv := fun ((acc, i) : Array U64 8#usize × Usize) =>
      i.val ≤ 4 ∧ u512Val acc = prefixVal a i.val * mag4Val b)
    (post := fun (res : Array U64 8#usize) => u512Val res = mag4Val a * mag4Val b)
    _ (Array.repeat 8#usize 0#u64, 0#usize) ?_ ?_
  · rintro ⟨acc, i⟩ ⟨hi_le, hinv⟩
    unfold hom_poly.kernel.mul_mag4_full_loop.body
    dsimp only
    by_cases hilt : i < 4#usize
    · rw [if_pos hilt]
      have hi_lt : i.val < 4 := (UScalar.lt_equiv _ _).mp hilt
      rw [array_index_usize_eq a i (by omega), bind_tc_ok]
      set ai := a.val[i.val]'(by omega)
      have hai_eq : limbVal a i.val = ai.val := limbVal_eq_getElem a (by omega)
      have hfit : u512Val acc + ai.val * mag4Val b * 2 ^ (64 * i.val) < 2 ^ 512 := by
        rw [hinv]
        have hstep :
            prefixVal a i.val * mag4Val b + ai.val * mag4Val b * 2 ^ (64 * i.val) =
            prefixVal a (i.val + 1) * mag4Val b := by
          rw [prefixVal_succ, hai_eq]; ring
        rw [hstep]
        have hpa : prefixVal a (i.val + 1) < 2 ^ (64 * (i.val + 1)) := prefixVal_lt a (i.val + 1)
        have hpow_le : 2 ^ (64 * (i.val + 1)) ≤ 2 ^ 256 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpa256 : prefixVal a (i.val + 1) < 2 ^ 256 := lt_of_lt_of_le hpa hpow_le
        calc
          prefixVal a (i.val + 1) * mag4Val b
              < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' hpa256 hb_lt
          _ = 2 ^ 512 := by norm_num
      have hrow := mul_mag4_row_spec acc ai b i hi_lt hfit
      obtain ⟨acc1, hrow_call, hrow_eq⟩ := spec_imp_exists hrow
      rw [hrow_call, bind_tc_ok]
      have hnext := usize_add_one_spec i (by scalar_tac)
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
      rw [hi1_call, bind_tc_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hrow_eq, hinv, hi1_val, prefixVal_succ, hai_eq]
      ring
    · rw [if_neg hilt, WP.spec_ok]
      dsimp only
      have hi4 : i.val = 4 := by
        have : ¬ i.val < 4 := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [mag4Val_eq_prefixVal]
      rw [hi4] at hinv
      exact hinv
  · refine ⟨by scalar_tac, ?_⟩
    rw [u512Val, prefixVal_repeat_zero]
    simp [prefixVal]

/-! ## 5. End-to-End Rust-to-`ℚ` Soundness of `check_relative_gap_le` -/

/-- Shared inner-branch helper for `check_relative_gap_le` once `eps_den` is known nonzero. -/
private theorem relative_gap_inner_sound
    (l_lo u_hi : hom_poly.kernel.I256)
    (eps_num eps_den : Array U64 4#usize)
    (hden_pos : 0 < mag4Val eps_den)
    (h_ok :
      (if l_lo.negative then ok hom_poly.kernel.HomStatus.SignFailed
       else do
         let b2 ← hom_poly.kernel.i256_mag_is_zero l_lo
         if b2 then ok hom_poly.kernel.HomStatus.SignFailed
         else if u_hi.negative then ok hom_poly.kernel.HomStatus.BracketFailed
         else do
           let ord ← hom_poly.kernel.cmp_mag4 u_hi.limbs l_lo.limbs
           if ord < 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
           else do
             let gap ← hom_poly.kernel.sub_mag4_ge u_hi.limbs l_lo.limbs
             let a ← hom_poly.kernel.mul_mag4_full gap eps_den
             let a1 ← hom_poly.kernel.mul_mag4_full eps_num l_lo.limbs
             let c ← hom_poly.kernel.u512_cmp { limbs := a } { limbs := a1 }
             if c <= 0#i8 then ok hom_poly.kernel.HomStatus.Ok
             else ok hom_poly.kernel.HomStatus.BracketFailed)
      = ok hom_poly.kernel.HomStatus.Ok) :
    0 < i256Val l_lo
    ∧ i256Val l_lo ≤ i256Val u_hi
    ∧ ((i256Val u_hi : ℚ) - (i256Val l_lo : ℚ)) / (i256Val l_lo : ℚ) ≤
        (mag4Val eps_num : ℚ) / (mag4Val eps_den : ℚ) := by
  cases hl_neg : l_lo.negative with
  | true => simp [hl_neg] at h_ok
  | false =>
    simp only [hl_neg, Bool.false_eq_true, ↓reduceIte] at h_ok
    obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec l_lo)
    rw [hbz_call, bind_tc_ok] at h_ok
    cases bz with
    | true => simp at h_ok
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h_ok
      have hl_pos_nat : 0 < mag4Val l_lo.limbs := by
        have hnz : mag4Val l_lo.limbs ≠ 0 := fun h => by have := hbz_iff.mpr h; cases this
        omega
      cases hu_neg : u_hi.negative with
      | true => simp [hu_neg] at h_ok
      | false =>
        simp only [hu_neg, Bool.false_eq_true, ↓reduceIte] at h_ok
        obtain ⟨ord, hord_call, hord_lt, hord_eq, hord_gt⟩ :=
          spec_imp_exists (cmp_mag4_spec u_hi.limbs l_lo.limbs)
        rw [hord_call, bind_tc_ok] at h_ok
        by_cases hlt : ord < 0#i8
        · simp [hlt] at h_ok
        · rw [if_neg hlt] at h_ok
          have hge_nat : mag4Val l_lo.limbs ≤ mag4Val u_hi.limbs := by
            by_contra h
            have hlt_nat : mag4Val u_hi.limbs < mag4Val l_lo.limbs := by omega
            have hm1 : ord.val = -1 := hord_lt.mpr hlt_nat
            exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
          obtain ⟨gap, hgap_call, hgap_eq⟩ :=
            spec_imp_exists (sub_mag4_ge_spec u_hi.limbs l_lo.limbs hge_nat)
          rw [hgap_call, bind_tc_ok] at h_ok
          obtain ⟨a, ha_call, ha_eq⟩ := spec_imp_exists (mul_mag4_full_spec gap eps_den)
          rw [ha_call, bind_tc_ok] at h_ok
          obtain ⟨a1, ha1_call, ha1_eq⟩ := spec_imp_exists (mul_mag4_full_spec eps_num l_lo.limbs)
          rw [ha1_call, bind_tc_ok] at h_ok
          obtain ⟨c, hc_call, hc_lt, hc_eq, hc_gt⟩ :=
            spec_imp_exists (u512_cmp_spec { limbs := a } { limbs := a1 })
          rw [hc_call, bind_tc_ok] at h_ok
          by_cases hle : c ≤ 0#i8
          · have hcross_u512 : u512Val a ≤ u512Val a1 := by
              by_contra h
              have hgt_nat : u512Val a1 < u512Val a := by omega
              have h1 : c.val = 1 := hc_gt.mpr hgt_nat
              have hle_val : c.val ≤ 0 := (IScalar.le_equiv _ _).mp hle
              omega
            have hgap_sub : mag4Val gap = mag4Val u_hi.limbs - mag4Val l_lo.limbs := by omega
            have hcross :
                (mag4Val u_hi.limbs - mag4Val l_lo.limbs) * mag4Val eps_den ≤
                  mag4Val eps_num * mag4Val l_lo.limbs := by
              rw [← hgap_sub, ← ha_eq, ← ha1_eq]
              exact hcross_u512
            have hrat := relative_gap_le_sound hl_pos_nat hden_pos hge_nat hcross
            have hl_val : i256Val l_lo = (mag4Val l_lo.limbs : ℤ) := by
              simp [i256Val, hl_neg]
            have hu_val : i256Val u_hi = (mag4Val u_hi.limbs : ℤ) := by
              simp [i256Val, hu_neg]
            refine ⟨by omega, by omega, ?_⟩
            rw [hl_val, hu_val]
            simpa using hrat
          · simp [hle] at h_ok

/-- **End-to-end Rust-to-`ℚ` relative-gap theorem:** whenever the Aeneas-extracted
`hom_poly.kernel.check_relative_gap_le l_lo u_hi eps_num eps_den` returns
`ok HomStatus.Ok`, `l_lo` is strictly positive, `l_lo ≤ u_hi`, `eps_den > 0`, and
`(u_hi - l_lo) / l_lo ≤ eps_num / eps_den` over `ℚ`. -/
theorem check_relative_gap_le_sound_end_to_end
    (l_lo u_hi : hom_poly.kernel.I256)
    (eps_num eps_den : Array U64 4#usize)
    (h_ok : hom_poly.kernel.check_relative_gap_le l_lo u_hi eps_num eps_den =
      ok hom_poly.kernel.HomStatus.Ok) :
    0 < i256Val l_lo
    ∧ i256Val l_lo ≤ i256Val u_hi
    ∧ 0 < mag4Val eps_den
    ∧ ((i256Val u_hi : ℚ) - (i256Val l_lo : ℚ)) / (i256Val l_lo : ℚ) ≤
        (mag4Val eps_num : ℚ) / (mag4Val eps_den : ℚ) := by
  unfold hom_poly.kernel.check_relative_gap_le at h_ok
  obtain ⟨bl, hbl_call, _⟩ := spec_imp_exists (i256_is_canonical_spec l_lo)
  rw [hbl_call, bind_tc_ok] at h_ok
  cases bl with
  | false => simp at h_ok
  | true =>
    simp only [↓reduceIte] at h_ok
    obtain ⟨bu, hbu_call, _⟩ := spec_imp_exists (i256_is_canonical_spec u_hi)
    rw [hbu_call, bind_tc_ok] at h_ok
    cases bu with
    | false => simp at h_ok
    | true =>
      simp only [↓reduceIte] at h_ok
      have hlen : eps_den.val.length = 4 := by have := eps_den.property; scalar_tac
      have hm4 := mag4Val_eq_getElem eps_den
      rw [array_index_usize_eq_nat eps_den 0#usize 0 (by scalar_tac) (by omega),
        bind_tc_ok] at h_ok
      by_cases h0 : eps_den.val[0]'(by omega) = 0#u64
      · rw [if_pos h0] at h_ok
        rw [array_index_usize_eq_nat eps_den 1#usize 1 (by scalar_tac) (by omega),
          bind_tc_ok] at h_ok
        by_cases h1 : eps_den.val[1]'(by omega) = 0#u64
        · rw [if_pos h1] at h_ok
          rw [array_index_usize_eq_nat eps_den 2#usize 2 (by scalar_tac) (by omega),
            bind_tc_ok] at h_ok
          by_cases h2 : eps_den.val[2]'(by omega) = 0#u64
          · rw [if_pos h2] at h_ok
            rw [array_index_usize_eq_nat eps_den 3#usize 3 (by scalar_tac) (by omega),
              bind_tc_ok] at h_ok
            by_cases h3 : eps_den.val[3]'(by omega) = 0#u64
            · simp [h3] at h_ok
            · rw [if_neg h3] at h_ok
              have hpos : 0 < mag4Val eps_den := by
                have hnz : (eps_den.val[3]'(by omega)).val ≠ 0 := fun hz =>
                  h3 (UScalar.eq_of_val_eq (by simpa using hz))
                rw [hm4]; omega
              obtain ⟨h1', h2', h3'⟩ :=
                relative_gap_inner_sound l_lo u_hi eps_num eps_den hpos h_ok
              exact ⟨h1', h2', hpos, h3'⟩
          · rw [if_neg h2] at h_ok
            have hpos : 0 < mag4Val eps_den := by
              have hnz : (eps_den.val[2]'(by omega)).val ≠ 0 := fun hz =>
                h2 (UScalar.eq_of_val_eq (by simpa using hz))
              rw [hm4]; omega
            obtain ⟨h1', h2', h3'⟩ :=
              relative_gap_inner_sound l_lo u_hi eps_num eps_den hpos h_ok
            exact ⟨h1', h2', hpos, h3'⟩
        · rw [if_neg h1] at h_ok
          have hpos : 0 < mag4Val eps_den := by
            have hnz : (eps_den.val[1]'(by omega)).val ≠ 0 := fun hz =>
              h1 (UScalar.eq_of_val_eq (by simpa using hz))
            rw [hm4]; omega
          obtain ⟨h1', h2', h3'⟩ :=
            relative_gap_inner_sound l_lo u_hi eps_num eps_den hpos h_ok
          exact ⟨h1', h2', hpos, h3'⟩
      · rw [if_neg h0] at h_ok
        have hpos : 0 < mag4Val eps_den := by
          have hnz : (eps_den.val[0]'(by omega)).val ≠ 0 := fun hz =>
            h0 (UScalar.eq_of_val_eq (by simpa using hz))
          rw [hm4]; omega
        obtain ⟨h1', h2', h3'⟩ :=
          relative_gap_inner_sound l_lo u_hi eps_num eps_den hpos h_ok
        exact ⟨h1', h2', hpos, h3'⟩

/-! ## 6. Signed 256-Bit & 512-Bit Refinement (`i256_add`, `i256_sub`, `i256_cmp`, `i512_cmp`) -/

/-- Exact signed integer value of a `(neg, U512)` sign-magnitude pair. -/
def i512Val (neg : Bool) (mag : hom_poly.kernel.U512) : ℤ :=
  if neg then -(u512Val mag.limbs : ℤ) else (u512Val mag.limbs : ℤ)

private theorem i8_neg_trichotomy (x : I8) (hx : x.val = -1 ∨ x.val = 0 ∨ x.val = 1) :
    (-. x) ⦃ y => y.val = -x.val ⦄ := by
  exact IScalar.neg_step x (by scalar_tac)

/-- Exact total refinement of `hom_poly.kernel.i256_add`. -/
@[step]
theorem i256_add_spec (a b : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_add a b ⦃ o =>
      match o with
      | none => ¬ i256Canonical a ∨ ¬ i256Canonical b ∨ 2 ^ 256 ≤ (i256Val a + i256Val b).natAbs
      | some r => i256Canonical a ∧ i256Canonical b ∧ i256Canonical r ∧
          i256Val r = i256Val a + i256Val b ⦄ := by
  unfold hom_poly.kernel.i256_add
  obtain ⟨ba, hba_call, hba_iff⟩ := spec_imp_exists (i256_is_canonical_spec a)
  rw [hba_call, bind_tc_ok]
  cases ba with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Or.inl fun h => by have := hba_iff.mpr h; cases this
  | true =>
    simp only [↓reduceIte]
    have ha_can : i256Canonical a := hba_iff.mp rfl
    obtain ⟨bb, hbb_call, hbb_iff⟩ := spec_imp_exists (i256_is_canonical_spec b)
    rw [hbb_call, bind_tc_ok]
    cases bb with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact Or.inr (Or.inl fun h => by have := hbb_iff.mpr h; cases this)
    | true =>
      simp only [↓reduceIte]
      have hb_can : i256Canonical b := hbb_iff.mp rfl
      by_cases hsame : a.negative = b.negative
      · rw [if_pos hsame]
        obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (add_mag4_spec a.limbs b.limbs)
        rw [ho_call, bind_tc_ok]
        cases o with
        | none =>
          simp only [WP.spec_ok]
          refine Or.inr (Or.inr ?_)
          have hab_abs : (i256Val a + i256Val b).natAbs = mag4Val a.limbs + mag4Val b.limbs := by
            cases han : a.negative with
            | false =>
              have hbn : b.negative = false := by rw [← hsame, han]
              simp only [i256Val, han, hbn, Bool.false_eq_true, ↓reduceIte]
              rw [← Int.natCast_add, Int.natAbs_natCast]
            | true =>
              have hbn : b.negative = true := by rw [← hsame, han]
              simp only [i256Val, han, hbn, ↓reduceIte]
              have hneg : -(mag4Val a.limbs : ℤ) + -(mag4Val b.limbs : ℤ) =
                  -((mag4Val a.limbs + mag4Val b.limbs : ℕ) : ℤ) := by push_cast; ring
              rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
          rw [hab_abs]
          exact ho_post
        | some limbs =>
          dsimp only
          have hsum : mag4Val limbs = mag4Val a.limbs + mag4Val b.limbs := ho_post
          obtain ⟨bz, hbz_call, hbz_iff⟩ :=
            spec_imp_exists (i256_mag_is_zero_spec { a with limbs := limbs })
          rw [hbz_call, bind_tc_ok]
          cases bz with
          | true =>
            simp only [↓reduceIte, WP.spec_ok]
            have hz : mag4Val limbs = 0 := hbz_iff.mp rfl
            have ha0 : mag4Val a.limbs = 0 := by omega
            have hb0 : mag4Val b.limbs = 0 := by omega
            refine ⟨ha_can, hb_can, i256_zero_canonical, ?_⟩
            rw [i256_zero_val]
            simp [i256Val, ha0, hb0]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            have hnz : mag4Val limbs ≠ 0 := fun h => by have := hbz_iff.mpr h; cases this
            refine ⟨ha_can, hb_can, Or.inr hnz, ?_⟩
            cases han : a.negative with
            | false =>
              have hbn : b.negative = false := by rw [← hsame, han]
              simp only [i256Val, han, hbn, Bool.false_eq_true, ↓reduceIte, hsum]
              push_cast; ring
            | true =>
              have hbn : b.negative = true := by rw [← hsame, han]
              simp only [i256Val, han, hbn, ↓reduceIte, hsum]
              push_cast; ring
      · rw [if_neg hsame]
        obtain ⟨ord, hord_call, hord_lt, hord_eq, hord_gt⟩ :=
          spec_imp_exists (cmp_mag4_spec a.limbs b.limbs)
        rw [hord_call, bind_tc_ok]
        by_cases h0 : ord = 0#i8
        · rw [if_pos h0, WP.spec_ok]
          dsimp only
          have h0v : ord.val = 0 := by rw [h0]; rfl
          have heq : mag4Val a.limbs = mag4Val b.limbs := hord_eq.mp h0v
          refine ⟨ha_can, hb_can, i256_zero_canonical, ?_⟩
          rw [i256_zero_val]
          cases han : a.negative <;> cases hbn : b.negative <;> simp_all [i256Val]
        · rw [if_neg h0]
          have hne0 : ord.val ≠ 0 := fun h => h0 (IScalar.eq_of_val_eq (by simpa using h))
          by_cases hgt : ord > 0#i8
          · rw [if_pos hgt]
            have hgt_nat : mag4Val b.limbs < mag4Val a.limbs := by
              by_contra h
              have hle : mag4Val a.limbs ≤ mag4Val b.limbs := by omega
              rcases Nat.lt_or_eq_of_le hle with hlt | heq
              · have hm1 : ord.val = -1 := hord_lt.mpr hlt
                have hpos : 0 < ord.val := (IScalar.lt_equiv _ _).mp hgt
                omega
              · exact hne0 (hord_eq.mpr heq)
            obtain ⟨sub, hsub_call, hsub_eq⟩ :=
              spec_imp_exists (sub_mag4_ge_spec a.limbs b.limbs (le_of_lt hgt_nat))
            rw [hsub_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hsub_pos : mag4Val sub ≠ 0 := by omega
            refine ⟨ha_can, hb_can, Or.inr hsub_pos, ?_⟩
            have hsub_z : (mag4Val sub : ℤ) = (mag4Val a.limbs : ℤ) - (mag4Val b.limbs : ℤ) := by
              omega
            cases han : a.negative <;> cases hbn : b.negative <;>
              simp_all [i256Val] <;> omega
          · rw [if_neg hgt]
            have hlt_nat : mag4Val a.limbs < mag4Val b.limbs := by
              by_contra h
              have hge : mag4Val b.limbs ≤ mag4Val a.limbs := by omega
              rcases Nat.lt_or_eq_of_le hge with hgt' | heq
              · have h1 : ord.val = 1 := hord_gt.mpr hgt'
                exact hgt ((IScalar.lt_equiv _ _).mpr (by rw [h1]; decide))
              · exact hne0 (hord_eq.mpr heq.symm)
            obtain ⟨sub, hsub_call, hsub_eq⟩ :=
              spec_imp_exists (sub_mag4_ge_spec b.limbs a.limbs (le_of_lt hlt_nat))
            rw [hsub_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hsub_pos : mag4Val sub ≠ 0 := by omega
            refine ⟨ha_can, hb_can, Or.inr hsub_pos, ?_⟩
            have hsub_z : (mag4Val sub : ℤ) = (mag4Val b.limbs : ℤ) - (mag4Val a.limbs : ℤ) := by
              omega
            cases han : a.negative <;> cases hbn : b.negative <;>
              simp_all [i256Val] <;> omega

/-- Exact total refinement of `hom_poly.kernel.i256_sub`. -/
@[step]
theorem i256_sub_spec (a b : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_sub a b ⦃ o =>
      match o with
      | none => ¬ i256Canonical a ∨ ¬ i256Canonical b ∨ 2 ^ 256 ≤ (i256Val a - i256Val b).natAbs
      | some r => i256Canonical a ∧ i256Canonical b ∧ i256Canonical r ∧
          i256Val r = i256Val a - i256Val b ⦄ := by
  unfold hom_poly.kernel.i256_sub
  obtain ⟨bb, hbb_call, hbb_iff⟩ := spec_imp_exists (i256_is_canonical_spec b)
  rw [hbb_call, bind_tc_ok]
  cases bb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact Or.inr (Or.inl fun h => by have := hbb_iff.mpr h; cases this)
  | true =>
    simp only [↓reduceIte]
    have hb_can : i256Canonical b := hbb_iff.mp rfl
    obtain ⟨nb, hnb_call, hnb_can, hnb_val⟩ := spec_imp_exists (i256_neg_spec b)
    rw [hnb_call, bind_tc_ok]
    have hadd := i256_add_spec a nb
    refine spec_mono hadd fun o ho => ?_
    cases o with
    | none =>
      rcases ho with ha_not | hnb_not | hov
      · exact Or.inl ha_not
      · exact absurd hnb_can hnb_not
      · refine Or.inr (Or.inr ?_)
        have hsub : i256Val a + i256Val nb = i256Val a - i256Val b := by rw [hnb_val]; ring
        rwa [← hsub]
    | some r =>
      obtain ⟨ha_can, _, hr_can, hval⟩ := ho
      refine ⟨ha_can, hb_can, hr_can, ?_⟩
      rw [hval, hnb_val]; ring

/-- Exact total refinement of `hom_poly.kernel.i256_cmp`. -/
@[step]
theorem i256_cmp_spec (a b : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_cmp a b ⦃ ord =>
      (ord.val = -1 ↔ i256Val a < i256Val b)
      ∧ (ord.val = 0 ↔ i256Val a = i256Val b)
      ∧ (ord.val = 1 ↔ i256Val b < i256Val a) ⦄ := by
  unfold hom_poly.kernel.i256_cmp
  obtain ⟨za, hza_call, hza_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
  rw [hza_call, bind_tc_ok]
  set an : Bool := if za then false else a.negative
  have hstep1 :
      (if za = true then ok (a, false) else ok (a, a.negative)) = ok (a, an) := by
    cases za <;> rfl
  rw [hstep1, bind_tc_ok]
  change (do
    let b2 ← hom_poly.kernel.i256_mag_is_zero b
    let (b3, bn) ← if b2 = true then ok (b, false) else ok (b, b.negative)
    if (an != bn) = true then if an = true then ok (-1)#i8 else ok 1#i8
    else if an = true then do
      let i ← hom_poly.kernel.cmp_mag4 a.limbs b3.limbs
      -. i
    else hom_poly.kernel.cmp_mag4 a.limbs b3.limbs) ⦃ _ ⦄
  obtain ⟨zb, hzb_call, hzb_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec b)
  rw [hzb_call, bind_tc_ok]
  set bn : Bool := if zb then false else b.negative
  have hstep2 :
      (if zb = true then ok (b, false) else ok (b, b.negative)) = ok (b, bn) := by
    cases zb <;> rfl
  rw [hstep2, bind_tc_ok]
  change (if (an != bn) = true then if an = true then ok (-1)#i8 else ok 1#i8
    else if an = true then do
      let i ← hom_poly.kernel.cmp_mag4 a.limbs b.limbs
      -. i
    else hom_poly.kernel.cmp_mag4 a.limbs b.limbs) ⦃ _ ⦄
  have ha_sign : (an = true → i256Val a < 0 ∧ i256Val a = -(mag4Val a.limbs : ℤ))
      ∧ (an = false → 0 ≤ i256Val a ∧ i256Val a = (mag4Val a.limbs : ℤ)) := by
    constructor
    · intro han
      cases hza : za with
      | true => simp [an, hza] at han
      | false =>
        have hnz : mag4Val a.limbs ≠ 0 := fun h => by have := hza_iff.mpr h; rw [hza] at this; cases this
        have hneg : a.negative = true := by simpa [an, hza] using han
        simp only [i256Val, hneg, ↓reduceIte]
        exact ⟨by omega, trivial⟩
    · intro han
      cases hza : za with
      | true =>
        have hz : mag4Val a.limbs = 0 := hza_iff.mp hza
        simp [i256Val, hz]
      | false =>
        have hneg : a.negative = false := by simpa [an, hza] using han
        simp [i256Val, hneg]
  have hb_sign : (bn = true → i256Val b < 0 ∧ i256Val b = -(mag4Val b.limbs : ℤ))
      ∧ (bn = false → 0 ≤ i256Val b ∧ i256Val b = (mag4Val b.limbs : ℤ)) := by
    constructor
    · intro hbn
      cases hzb : zb with
      | true => simp [bn, hzb] at hbn
      | false =>
        have hnz : mag4Val b.limbs ≠ 0 := fun h => by have := hzb_iff.mpr h; rw [hzb] at this; cases this
        have hneg : b.negative = true := by simpa [bn, hzb] using hbn
        simp only [i256Val, hneg, ↓reduceIte]
        exact ⟨by omega, trivial⟩
    · intro hbn
      cases hzb : zb with
      | true =>
        have hz : mag4Val b.limbs = 0 := hzb_iff.mp hzb
        simp [i256Val, hz]
      | false =>
        have hneg : b.negative = false := by simpa [bn, hzb] using hbn
        simp [i256Val, hneg]
  cases han : an <;> cases hbn : bn
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have ha_eq := (ha_sign.2 han).2
    have hb_eq := (hb_sign.2 hbn).2
    exact spec_mono (cmp_mag4_spec a.limbs b.limbs) fun ord ⟨h1, h2, h3⟩ => by
      rw [ha_eq, hb_eq]
      exact ⟨by rw [h1]; omega, by rw [h2]; omega, by rw [h3]; omega⟩
  · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    have ha0 := (ha_sign.2 han).1
    have hb0 := (hb_sign.1 hbn).1
    have h1v : (1#i8).val = 1 := rfl
    rw [h1v]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    have ha0 := (ha_sign.1 han).1
    have hb0 := (hb_sign.2 hbn).1
    have hm1v : ((-1)#i8).val = -1 := by decide
    rw [hm1v]
    refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have ha_eq := (ha_sign.1 han).2
    have hb_eq := (hb_sign.1 hbn).2
    obtain ⟨ord, hord_call, h1, h2, h3⟩ := spec_imp_exists (cmp_mag4_spec a.limbs b.limbs)
    rw [hord_call, bind_tc_ok]
    have hvals : ord.val = -1 ∨ ord.val = 0 ∨ ord.val = 1 := by
      rcases lt_trichotomy (mag4Val a.limbs) (mag4Val b.limbs) with hlt | heq | hgt
      · exact Or.inl (h1.mpr hlt)
      · exact Or.inr (Or.inl (h2.mpr heq))
      · exact Or.inr (Or.inr (h3.mpr hgt))
    exact spec_mono (i8_neg_trichotomy ord hvals) fun y hy => by
      rw [ha_eq, hb_eq, hy]
      refine ⟨?_, ?_, ?_⟩
      · constructor <;> intro h
        · have : ord.val = 1 := by omega
          have := h3.mp this; omega
        · have : mag4Val b.limbs < mag4Val a.limbs := by omega
          have := h3.mpr this; omega
      · constructor <;> intro h
        · have : ord.val = 0 := by omega
          have := h2.mp this; omega
        · have : mag4Val a.limbs = mag4Val b.limbs := by omega
          have := h2.mpr this; omega
      · constructor <;> intro h
        · have : ord.val = -1 := by omega
          have := h1.mp this; omega
        · have : mag4Val a.limbs < mag4Val b.limbs := by omega
          have := h1.mpr this; omega

/-- Exact total refinement of `hom_poly.kernel.i512_cmp`. -/
@[step]
theorem i512_cmp_spec (a_neg : Bool) (a_mag : hom_poly.kernel.U512)
    (b_neg : Bool) (b_mag : hom_poly.kernel.U512) :
    hom_poly.kernel.i512_cmp a_neg a_mag b_neg b_mag ⦃ ord =>
      (ord.val = -1 ↔ i512Val a_neg a_mag < i512Val b_neg b_mag)
      ∧ (ord.val = 0 ↔ i512Val a_neg a_mag = i512Val b_neg b_mag)
      ∧ (ord.val = 1 ↔ i512Val b_neg b_mag < i512Val a_neg a_mag) ⦄ := by
  unfold hom_poly.kernel.i512_cmp
  obtain ⟨za, hza_call, hza_iff⟩ := spec_imp_exists (u512_is_zero_spec a_mag)
  rw [hza_call, bind_tc_ok]
  obtain ⟨zb, hzb_call, hzb_iff⟩ := spec_imp_exists (u512_is_zero_spec b_mag)
  rw [hzb_call, bind_tc_ok]
  set an : Bool := if za then false else a_neg
  set bn : Bool := if zb then false else b_neg
  have h1 : (if za = true then ok false else ok a_neg) = ok an := by cases za <;> rfl
  have h2 : (if zb = true then ok false else ok b_neg) = ok bn := by cases zb <;> rfl
  rw [h1, bind_tc_ok, h2, bind_tc_ok]
  have ha_sign : (an = true → i512Val a_neg a_mag < 0 ∧ i512Val a_neg a_mag = -(u512Val a_mag.limbs : ℤ))
      ∧ (an = false → 0 ≤ i512Val a_neg a_mag ∧ i512Val a_neg a_mag = (u512Val a_mag.limbs : ℤ)) := by
    constructor
    · intro han
      cases hza : za with
      | true => simp [an, hza] at han
      | false =>
        have hnz : u512Val a_mag.limbs ≠ 0 := fun h => by
          have := hza_iff.mpr h; rw [hza] at this; cases this
        have hneg : a_neg = true := by simpa [an, hza] using han
        simp only [i512Val, hneg, ↓reduceIte]
        exact ⟨by omega, trivial⟩
    · intro han
      cases hza : za with
      | true =>
        have hz : u512Val a_mag.limbs = 0 := hza_iff.mp hza
        simp [i512Val, hz]
      | false =>
        have hneg : a_neg = false := by simpa [an, hza] using han
        simp [i512Val, hneg]
  have hb_sign : (bn = true → i512Val b_neg b_mag < 0 ∧ i512Val b_neg b_mag = -(u512Val b_mag.limbs : ℤ))
      ∧ (bn = false → 0 ≤ i512Val b_neg b_mag ∧ i512Val b_neg b_mag = (u512Val b_mag.limbs : ℤ)) := by
    constructor
    · intro hbn
      cases hzb : zb with
      | true => simp [bn, hzb] at hbn
      | false =>
        have hnz : u512Val b_mag.limbs ≠ 0 := fun h => by
          have := hzb_iff.mpr h; rw [hzb] at this; cases this
        have hneg : b_neg = true := by simpa [bn, hzb] using hbn
        simp only [i512Val, hneg, ↓reduceIte]
        exact ⟨by omega, trivial⟩
    · intro hbn
      cases hzb : zb with
      | true =>
        have hz : u512Val b_mag.limbs = 0 := hzb_iff.mp hzb
        simp [i512Val, hz]
      | false =>
        have hneg : b_neg = false := by simpa [bn, hzb] using hbn
        simp [i512Val, hneg]
  cases han : an <;> cases hbn : bn
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have ha_eq := (ha_sign.2 han).2
    have hb_eq := (hb_sign.2 hbn).2
    exact spec_mono (u512_cmp_spec a_mag b_mag) fun ord ⟨hl, he, hg⟩ => by
      rw [ha_eq, hb_eq]
      exact ⟨by rw [hl]; omega, by rw [he]; omega, by rw [hg]; omega⟩
  · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    have ha0 := (ha_sign.2 han).1
    have hb0 := (hb_sign.1 hbn).1
    have h1v : (1#i8).val = 1 := rfl
    rw [h1v]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
  · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, WP.spec_ok]
    have ha0 := (ha_sign.1 han).1
    have hb0 := (hb_sign.2 hbn).1
    have hm1v : ((-1)#i8).val = -1 := by decide
    rw [hm1v]
    refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have ha_eq := (ha_sign.1 han).2
    have hb_eq := (hb_sign.1 hbn).2
    obtain ⟨ord, hord_call, hl, he, hg⟩ := spec_imp_exists (u512_cmp_spec a_mag b_mag)
    rw [hord_call, bind_tc_ok]
    have hvals : ord.val = -1 ∨ ord.val = 0 ∨ ord.val = 1 := by
      rcases lt_trichotomy (u512Val a_mag.limbs) (u512Val b_mag.limbs) with hlt | heq | hgt
      · exact Or.inl (hl.mpr hlt)
      · exact Or.inr (Or.inl (he.mpr heq))
      · exact Or.inr (Or.inr (hg.mpr hgt))
    exact spec_mono (i8_neg_trichotomy ord hvals) fun y hy => by
      rw [ha_eq, hb_eq, hy]
      refine ⟨?_, ?_, ?_⟩
      · constructor <;> intro h
        · have : ord.val = 1 := by omega
          have := hg.mp this; omega
        · have : u512Val b_mag.limbs < u512Val a_mag.limbs := by omega
          have := hg.mpr this; omega
      · constructor <;> intro h
        · have : ord.val = 0 := by omega
          have := he.mp this; omega
        · have : u512Val a_mag.limbs = u512Val b_mag.limbs := by omega
          have := he.mpr this; omega
      · constructor <;> intro h
        · have : ord.val = -1 := by omega
          have := hl.mp this; omega
        · have : u512Val a_mag.limbs < u512Val b_mag.limbs := by omega
          have := hl.mpr this; omega

/-! ## 7. End-to-End Rust-to-`ℤ` Soundness of `check_dwr_signed_margin` -/

/-- **End-to-end Rust-to-`ℤ` Dual-Weighted Residual signed margin theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_dwr_signed_margin input` returns `ok HomStatus.Ok`
and the exact functional `jExact` satisfies the DWR error enclosure
`|jExact - (jRef + defectCorrection)| ≤ eAdj + eNl + eTerm + eP`, then `jExact ≤ target`
when `input.require_upper = true`, and `target ≤ jExact` when `input.require_upper = false`. -/
theorem check_dwr_signed_margin_sound_end_to_end
    (input : hom_poly.kernel.DwrSignedMarginInput)
    (jExact : ℤ)
    (h_ok : hom_poly.kernel.check_dwr_signed_margin input = ok hom_poly.kernel.HomStatus.Ok)
    (hencl :
      |jExact - (i256Val input.j_ref + i256Val input.defect_correction)| ≤
        ((mag4Val input.e_adj + mag4Val input.e_nl + mag4Val input.e_term + mag4Val input.e_p : ℕ) : ℤ)) :
    (input.require_upper = true → jExact ≤ i256Val input.target_margin)
    ∧ (input.require_upper = false → i256Val input.target_margin ≤ jExact) := by
  unfold hom_poly.kernel.check_dwr_signed_margin at h_ok
  obtain ⟨b, hb_call, _⟩ := spec_imp_exists (i256_is_canonical_spec input.j_ref)
  rw [hb_call, bind_tc_ok] at h_ok
  cases b with
  | false => simp at h_ok
  | true =>
    simp only [↓reduceIte] at h_ok
    obtain ⟨b1, hb1_call, _⟩ := spec_imp_exists (i256_is_canonical_spec input.defect_correction)
    rw [hb1_call, bind_tc_ok] at h_ok
    cases b1 with
    | false => simp at h_ok
    | true =>
      simp only [↓reduceIte] at h_ok
      obtain ⟨b2, hb2_call, _⟩ := spec_imp_exists (i256_is_canonical_spec input.target_margin)
      rw [hb2_call, bind_tc_ok] at h_ok
      cases b2 with
      | false => simp at h_ok
      | true =>
        simp only [↓reduceIte] at h_ok
        obtain ⟨o, ho_call, ho_post⟩ :=
          spec_imp_exists (i256_add_spec input.j_ref input.defect_correction)
        rw [ho_call, bind_tc_ok] at h_ok
        cases o with
        | none => simp at h_ok
        | some v =>
          dsimp only at h_ok
          have hv_val : i256Val v = i256Val input.j_ref + i256Val input.defect_correction :=
            ho_post.2.2.2
          obtain ⟨o1, ho1_call, ho1_post⟩ :=
            spec_imp_exists (add_mag4_spec input.e_adj input.e_nl)
          rw [ho1_call, bind_tc_ok] at h_ok
          cases o1 with
          | none => simp at h_ok
          | some v1 =>
            dsimp only at h_ok
            obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (add_mag4_spec v1 input.e_term)
            rw [ho2_call, bind_tc_ok] at h_ok
            cases o2 with
            | none => simp at h_ok
            | some v2 =>
              dsimp only at h_ok
              obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (add_mag4_spec v2 input.e_p)
              rw [ho3_call, bind_tc_ok] at h_ok
              cases o3 with
              | none => simp at h_ok
              | some v3 =>
                dsimp only at h_ok
                have hv3_eq :
                    mag4Val v3 =
                      mag4Val input.e_adj + mag4Val input.e_nl +
                        mag4Val input.e_term + mag4Val input.e_p := by
                  have h1 : mag4Val v1 = mag4Val input.e_adj + mag4Val input.e_nl := ho1_post
                  have h2 : mag4Val v2 = mag4Val v1 + mag4Val input.e_term := ho2_post
                  have h3 : mag4Val v3 = mag4Val v2 + mag4Val input.e_p := ho3_post
                  omega
                have hv3_i256 : i256Val { negative := false, limbs := v3 } = (mag4Val v3 : ℤ) := by
                  simp [i256Val]
                have hdwr := dwr_signed_margin_sound (jExact := jExact)
                  (jRef := i256Val input.j_ref) (defectCorrection := i256Val input.defect_correction)
                  (target := i256Val input.target_margin)
                  (eAdj := mag4Val input.e_adj) (eNl := mag4Val input.e_nl)
                  (eTerm := mag4Val input.e_term) (eP := mag4Val input.e_p)
                  (by push_cast at hencl ⊢; exact hencl)
                cases hreq : input.require_upper with
                | true =>
                  simp only [hreq, ↓reduceIte] at h_ok
                  obtain ⟨o4, ho4_call, ho4_post⟩ :=
                    spec_imp_exists (i256_add_spec v { negative := false, limbs := v3 })
                  rw [ho4_call, bind_tc_ok] at h_ok
                  cases o4 with
                  | none => simp at h_ok
                  | some v4 =>
                    dsimp only at h_ok
                    have hv4_val : i256Val v4 = i256Val v + (mag4Val v3 : ℤ) := by
                      rw [ho4_post.2.2.2, hv3_i256]
                    obtain ⟨c, hc_call, _, _, hc_gt⟩ :=
                      spec_imp_exists (i256_cmp_spec v4 input.target_margin)
                    rw [hc_call, bind_tc_ok] at h_ok
                    by_cases hgt : c > 0#i8
                    · simp [hgt] at h_ok
                    · have hle_z : i256Val v4 ≤ i256Val input.target_margin := by
                        by_contra h
                        have hlt_z : i256Val input.target_margin < i256Val v4 := by omega
                        have h1 : c.val = 1 := hc_gt.mpr hlt_z
                        exact hgt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
                      refine ⟨fun _ => hdwr.1 ?_, fun h => by cases h⟩
                      rw [hv4_val, hv_val, hv3_eq] at hle_z
                      push_cast at hle_z ⊢
                      linarith
                | false =>
                  simp only [hreq, Bool.false_eq_true, ↓reduceIte] at h_ok
                  obtain ⟨o4, ho4_call, ho4_post⟩ :=
                    spec_imp_exists (i256_sub_spec v { negative := false, limbs := v3 })
                  rw [ho4_call, bind_tc_ok] at h_ok
                  cases o4 with
                  | none => simp at h_ok
                  | some v4 =>
                    dsimp only at h_ok
                    have hv4_val : i256Val v4 = i256Val v - (mag4Val v3 : ℤ) := by
                      rw [ho4_post.2.2.2, hv3_i256]
                    obtain ⟨c, hc_call, hc_lt, _, _⟩ :=
                      spec_imp_exists (i256_cmp_spec v4 input.target_margin)
                    rw [hc_call, bind_tc_ok] at h_ok
                    by_cases hlt : c < 0#i8
                    · simp [hlt] at h_ok
                    · have hge_z : i256Val input.target_margin ≤ i256Val v4 := by
                        by_contra h
                        have hlt_z : i256Val v4 < i256Val input.target_margin := by omega
                        have hm1 : c.val = -1 := hc_lt.mpr hlt_z
                        exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
                      refine ⟨fun h => (by cases h), fun _ => hdwr.2 ?_⟩
                      rw [hv4_val, hv_val, hv3_eq] at hge_z
                      push_cast at hge_z ⊢
                      linarith

/-! ## 8. End-to-End Rust-to-`ℚ` Soundness of `check_hom_endpoint_match` and `check_fraction_reduction` -/

/-- **End-to-end Rust-to-`ℚ` rational endpoint-match theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_hom_endpoint_match` returns `ok HomStatus.Ok`,
both denominators are strictly positive and the two rational numbers are equal in `ℚ`. -/
theorem check_hom_endpoint_match_sound_end_to_end
    (left_num : hom_poly.kernel.I256) (left_den : Array U64 4#usize)
    (right_num : hom_poly.kernel.I256) (right_den : Array U64 4#usize)
    (h_ok : hom_poly.kernel.check_hom_endpoint_match left_num left_den right_num right_den =
      ok hom_poly.kernel.HomStatus.Ok) :
    0 < mag4Val left_den
    ∧ 0 < mag4Val right_den
    ∧ (i256Val left_num : ℚ) / (mag4Val left_den : ℚ) =
        (i256Val right_num : ℚ) / (mag4Val right_den : ℚ) := by
  unfold hom_poly.kernel.check_hom_endpoint_match at h_ok
  obtain ⟨bl, hbl_call, _⟩ := spec_imp_exists (i256_is_canonical_spec left_num)
  rw [hbl_call, bind_tc_ok] at h_ok
  cases bl with
  | false => simp at h_ok
  | true =>
    simp only [↓reduceIte] at h_ok
    obtain ⟨br, hbr_call, _⟩ := spec_imp_exists (i256_is_canonical_spec right_num)
    rw [hbr_call, bind_tc_ok] at h_ok
    cases br with
    | false => simp at h_ok
    | true =>
      simp only [↓reduceIte] at h_ok
      have hzero4 : mag4Val (Array.repeat 4#usize 0#u64) = 0 := by
        rw [mag4Val_eq_prefixVal, prefixVal_repeat_zero]
      obtain ⟨cl, hcl_call, _, hcl_eq, _⟩ :=
        spec_imp_exists (cmp_mag4_spec left_den (Array.repeat 4#usize 0#u64))
      rw [hcl_call, bind_tc_ok] at h_ok
      by_cases hl0 : cl = 0#i8
      · simp [hl0] at h_ok
      · rw [if_neg hl0] at h_ok
        have hl_pos : 0 < mag4Val left_den := by
          have hne0 : cl.val ≠ 0 := fun h => hl0 (IScalar.eq_of_val_eq (by simpa using h))
          have hnz : mag4Val left_den ≠ 0 := fun h => hne0 (hcl_eq.mpr (by rw [h, hzero4]))
          omega
        obtain ⟨cr, hcr_call, _, hcr_eq, _⟩ :=
          spec_imp_exists (cmp_mag4_spec right_den (Array.repeat 4#usize 0#u64))
        rw [hcr_call, bind_tc_ok] at h_ok
        by_cases hr0 : cr = 0#i8
        · simp [hr0] at h_ok
        · rw [if_neg hr0] at h_ok
          have hr_pos : 0 < mag4Val right_den := by
            have hne0 : cr.val ≠ 0 := fun h => hr0 (IScalar.eq_of_val_eq (by simpa using h))
            have hnz : mag4Val right_den ≠ 0 := fun h => hne0 (hcr_eq.mpr (by rw [h, hzero4]))
            omega
          obtain ⟨a, ha_call, ha_eq⟩ :=
            spec_imp_exists (mul_mag4_full_spec left_num.limbs right_den)
          rw [ha_call, bind_tc_ok] at h_ok
          obtain ⟨a1, ha1_call, ha1_eq⟩ :=
            spec_imp_exists (mul_mag4_full_spec right_num.limbs left_den)
          rw [ha1_call, bind_tc_ok] at h_ok
          obtain ⟨c, hc_call, _, hc_eq, _⟩ :=
            spec_imp_exists (i512_cmp_spec left_num.negative { limbs := a }
              right_num.negative { limbs := a1 })
          rw [hc_call, bind_tc_ok] at h_ok
          by_cases hc0 : c = 0#i8
          · have hc0v : c.val = 0 := by rw [hc0]; rfl
            have hi512_eq :
                i512Val left_num.negative { limbs := a } =
                  i512Val right_num.negative { limbs := a1 } := hc_eq.mp hc0v
            have hcross :
                i256Val left_num * (mag4Val right_den : ℤ) =
                  i256Val right_num * (mag4Val left_den : ℤ) := by
              have hl_prod :
                  i512Val left_num.negative { limbs := a } =
                    i256Val left_num * (mag4Val right_den : ℤ) := by
                cases hln : left_num.negative <;> simp [i512Val, i256Val, hln, ha_eq]
              have hr_prod :
                  i512Val right_num.negative { limbs := a1 } =
                    i256Val right_num * (mag4Val left_den : ℤ) := by
                cases hrn : right_num.negative <;> simp [i512Val, i256Val, hrn, ha1_eq]
              rw [← hl_prod, ← hr_prod, hi512_eq]
            exact ⟨hl_pos, hr_pos, hom_endpoint_match_sound hl_pos hr_pos hcross⟩
          · simp [hc0] at h_ok

/-- Helper: when the upper 4 limbs of a 512-bit array are zero, its value equals the
`mag4Val` of its low 4 limbs. -/
private theorem u512Val_eq_low4_of_high_zero
    (p : Array U64 8#usize) (hlen : p.val.length = 8)
    (h4 : p.val[4]'(by omega) = 0#u64)
    (h5 : p.val[5]'(by omega) = 0#u64)
    (h6 : p.val[6]'(by omega) = 0#u64)
    (h7 : p.val[7]'(by omega) = 0#u64) :
    u512Val p =
      mag4Val (Array.make 4#usize [
        p.val[0]'(by omega), p.val[1]'(by omega),
        p.val[2]'(by omega), p.val[3]'(by omega)
      ]) := by
  have hlow := mag4Val_eq_getElem (Array.make 4#usize [
    p.val[0]'(by omega), p.val[1]'(by omega),
    p.val[2]'(by omega), p.val[3]'(by omega)
  ])
  have hl : ∀ k (hk : k < 8), limbVal p k = (p.val[k]'(by omega)).val :=
    fun k hk => limbVal_eq_getElem p (by omega)
  have hu : u512Val p =
      limbVal p 0 + limbVal p 1 * 2 ^ 64 + limbVal p 2 * 2 ^ 128 + limbVal p 3 * 2 ^ 192 +
      limbVal p 4 * 2 ^ 256 + limbVal p 5 * 2 ^ 320 + limbVal p 6 * 2 ^ 384 +
      limbVal p 7 * 2 ^ 448 := by
    unfold u512Val prefixVal
    simp [Finset.sum_range_succ]
  rw [hu, hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega),
    hl 4 (by omega), hl 5 (by omega), hl 6 (by omega), hl 7 (by omega),
    h4, h5, h6, h7, hlow]
  have h0v : (0#u64).val = 0 := rfl
  simp [h0v, Array.make]

/-- **End-to-end Rust-to-`ℚ` zero-GCD fraction-reduction theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_fraction_reduction` returns `ok HomStatus.Ok`,
all denominators and the reduction factor are strictly positive and
`raw_num / raw_den = red_num / red_den` in `ℚ`. -/
theorem check_fraction_reduction_sound_end_to_end
    (raw_num : hom_poly.kernel.I256) (raw_den : Array U64 4#usize)
    (red_num : hom_poly.kernel.I256) (red_den : Array U64 4#usize)
    (factor_g : Array U64 4#usize)
    (h_ok : hom_poly.kernel.check_fraction_reduction raw_num raw_den red_num red_den factor_g =
      ok hom_poly.kernel.HomStatus.Ok) :
    0 < mag4Val raw_den
    ∧ 0 < mag4Val red_den
    ∧ 0 < mag4Val factor_g
    ∧ (i256Val raw_num : ℚ) / (mag4Val raw_den : ℚ) =
        (i256Val red_num : ℚ) / (mag4Val red_den : ℚ) := by
  unfold hom_poly.kernel.check_fraction_reduction at h_ok
  obtain ⟨b0, hb0_call, _⟩ := spec_imp_exists (i256_is_canonical_spec raw_num)
  rw [hb0_call, bind_tc_ok] at h_ok
  cases b0 with
  | false => simp at h_ok
  | true =>
    simp only [↓reduceIte] at h_ok
    obtain ⟨b1, hb1_call, _⟩ := spec_imp_exists (i256_is_canonical_spec red_num)
    rw [hb1_call, bind_tc_ok] at h_ok
    cases b1 with
    | false => simp at h_ok
    | true =>
      simp only [↓reduceIte] at h_ok
      have hzero4 : mag4Val (Array.repeat 4#usize 0#u64) = 0 := by
        rw [mag4Val_eq_prefixVal, prefixVal_repeat_zero]
      obtain ⟨c_raw, hc_raw_call, _, hc_raw_eq, _⟩ :=
        spec_imp_exists (cmp_mag4_spec raw_den (Array.repeat 4#usize 0#u64))
      rw [hc_raw_call, bind_tc_ok] at h_ok
      by_cases hraw0 : c_raw = 0#i8
      · simp [hraw0] at h_ok
      · rw [if_neg hraw0] at h_ok
        have hraw_pos : 0 < mag4Val raw_den := by
          have hne0 : c_raw.val ≠ 0 := fun h => hraw0 (IScalar.eq_of_val_eq (by simpa using h))
          have hnz : mag4Val raw_den ≠ 0 := fun h => hne0 (hc_raw_eq.mpr (by rw [h, hzero4]))
          omega
        obtain ⟨c_red, hc_red_call, _, hc_red_eq, _⟩ :=
          spec_imp_exists (cmp_mag4_spec red_den (Array.repeat 4#usize 0#u64))
        rw [hc_red_call, bind_tc_ok] at h_ok
        by_cases hred0 : c_red = 0#i8
        · simp [hred0] at h_ok
        · rw [if_neg hred0] at h_ok
          have hred_pos : 0 < mag4Val red_den := by
            have hne0 : c_red.val ≠ 0 := fun h => hred0 (IScalar.eq_of_val_eq (by simpa using h))
            have hnz : mag4Val red_den ≠ 0 := fun h => hne0 (hc_red_eq.mpr (by rw [h, hzero4]))
            omega
          obtain ⟨c_g, hc_g_call, _, hc_g_eq, _⟩ :=
            spec_imp_exists (cmp_mag4_spec factor_g (Array.repeat 4#usize 0#u64))
          rw [hc_g_call, bind_tc_ok] at h_ok
          by_cases hg0 : c_g = 0#i8
          · simp [hg0] at h_ok
          · rw [if_neg hg0] at h_ok
            have hg_pos : 0 < mag4Val factor_g := by
              have hne0 : c_g.val ≠ 0 := fun h => hg0 (IScalar.eq_of_val_eq (by simpa using h))
              have hnz : mag4Val factor_g ≠ 0 := fun h => hne0 (hc_g_eq.mpr (by rw [h, hzero4]))
              omega
            obtain ⟨dp, hdp_call, hdp_eq⟩ :=
              spec_imp_exists (mul_mag4_full_spec red_den factor_g)
            rw [hdp_call, bind_tc_ok] at h_ok
            have hdp_len : dp.val.length = 8 := by have := dp.property; scalar_tac
            rw [array_index_usize_eq_nat dp 4#usize 4 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
            by_cases hdp4 : dp.val[4]'(by omega) ≠ 0#u64
            · have hb : (dp.val[4]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hdp4
              simp [hb] at h_ok
            · push Not at hdp4
              rw [if_neg (by simp [hdp4])] at h_ok
              rw [array_index_usize_eq_nat dp 5#usize 5 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
              by_cases hdp5 : dp.val[5]'(by omega) ≠ 0#u64
              · have hb : (dp.val[5]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hdp5
                simp [hb] at h_ok
              · push Not at hdp5
                rw [if_neg (by simp [hdp5])] at h_ok
                rw [array_index_usize_eq_nat dp 6#usize 6 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                by_cases hdp6 : dp.val[6]'(by omega) ≠ 0#u64
                · have hb : (dp.val[6]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hdp6
                  simp [hb] at h_ok
                · push Not at hdp6
                  rw [if_neg (by simp [hdp6])] at h_ok
                  rw [array_index_usize_eq_nat dp 7#usize 7 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                  by_cases hdp7 : dp.val[7]'(by omega) ≠ 0#u64
                  · have hb : (dp.val[7]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hdp7
                    simp [hb] at h_ok
                  · push Not at hdp7
                    rw [if_neg (by simp [hdp7])] at h_ok
                    rw [array_index_usize_eq_nat dp 0#usize 0 (by scalar_tac) (by omega), bind_tc_ok,
                      array_index_usize_eq_nat dp 1#usize 1 (by scalar_tac) (by omega), bind_tc_ok,
                      array_index_usize_eq_nat dp 2#usize 2 (by scalar_tac) (by omega), bind_tc_ok,
                      array_index_usize_eq_nat dp 3#usize 3 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                    set dp_lo := Array.make 4#usize [
                      dp.val[0]'(by omega), dp.val[1]'(by omega),
                      dp.val[2]'(by omega), dp.val[3]'(by omega)
                    ]
                    obtain ⟨c_dp, hcdp_call, _, hcdp_eq, _⟩ :=
                      spec_imp_exists (cmp_mag4_spec dp_lo raw_den)
                    rw [hcdp_call, bind_tc_ok] at h_ok
                    by_cases hcdp_nz : c_dp ≠ 0#i8
                    · have hb : (c_dp != 0#i8) = true := bne_iff_ne.mpr hcdp_nz
                      simp [hb] at h_ok
                    · push Not at hcdp_nz
                      rw [if_neg (by simp [hcdp_nz])] at h_ok
                      have hden_eq : mag4Val raw_den = mag4Val red_den * mag4Val factor_g := by
                        have hc0v : c_dp.val = 0 := by rw [hcdp_nz]; rfl
                        have hlo_eq : mag4Val dp_lo = mag4Val raw_den := hcdp_eq.mp hc0v
                        rw [← hlo_eq, ← u512Val_eq_low4_of_high_zero dp hdp_len hdp4 hdp5 hdp6 hdp7, hdp_eq]
                      obtain ⟨z_raw, hz_raw_call, hz_raw_iff⟩ :=
                        spec_imp_exists (i256_mag_is_zero_spec raw_num)
                      rw [hz_raw_call, bind_tc_ok] at h_ok
                      obtain ⟨z_red, hz_red_call, hz_red_iff⟩ :=
                        spec_imp_exists (i256_mag_is_zero_spec red_num)
                      rw [hz_red_call, bind_tc_ok] at h_ok
                      cases z_raw <;> cases z_red
                      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h_ok
                        by_cases hsgn : raw_num.negative ≠ red_num.negative
                        · have hb : (raw_num.negative != red_num.negative) = true := bne_iff_ne.mpr hsgn
                          simp [hb] at h_ok
                        · push Not at hsgn
                          rw [if_neg (by simp [hsgn])] at h_ok
                          obtain ⟨np, hnp_call, hnp_eq⟩ :=
                            spec_imp_exists (mul_mag4_full_spec red_num.limbs factor_g)
                          rw [hnp_call, bind_tc_ok] at h_ok
                          have hnp_len : np.val.length = 8 := by have := np.property; scalar_tac
                          rw [array_index_usize_eq_nat np 4#usize 4 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                          by_cases hnp4 : np.val[4]'(by omega) ≠ 0#u64
                          · have hb : (np.val[4]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hnp4
                            simp [hb] at h_ok
                          · push Not at hnp4
                            rw [if_neg (by simp [hnp4])] at h_ok
                            rw [array_index_usize_eq_nat np 5#usize 5 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                            by_cases hnp5 : np.val[5]'(by omega) ≠ 0#u64
                            · have hb : (np.val[5]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hnp5
                              simp [hb] at h_ok
                            · push Not at hnp5
                              rw [if_neg (by simp [hnp5])] at h_ok
                              rw [array_index_usize_eq_nat np 6#usize 6 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                              by_cases hnp6 : np.val[6]'(by omega) ≠ 0#u64
                              · have hb : (np.val[6]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hnp6
                                simp [hb] at h_ok
                              · push Not at hnp6
                                rw [if_neg (by simp [hnp6])] at h_ok
                                rw [array_index_usize_eq_nat np 7#usize 7 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                                by_cases hnp7 : np.val[7]'(by omega) ≠ 0#u64
                                · have hb : (np.val[7]'(by omega) != 0#u64) = true := bne_iff_ne.mpr hnp7
                                  simp [hb] at h_ok
                                · push Not at hnp7
                                  rw [if_neg (by simp [hnp7])] at h_ok
                                  rw [array_index_usize_eq_nat np 0#usize 0 (by scalar_tac) (by omega), bind_tc_ok,
                                    array_index_usize_eq_nat np 1#usize 1 (by scalar_tac) (by omega), bind_tc_ok,
                                    array_index_usize_eq_nat np 2#usize 2 (by scalar_tac) (by omega), bind_tc_ok,
                                    array_index_usize_eq_nat np 3#usize 3 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
                                  set np_lo := Array.make 4#usize [
                                    np.val[0]'(by omega), np.val[1]'(by omega),
                                    np.val[2]'(by omega), np.val[3]'(by omega)
                                  ]
                                  obtain ⟨c_np, hcnp_call, _, hcnp_eq, _⟩ :=
                                    spec_imp_exists (cmp_mag4_spec np_lo raw_num.limbs)
                                  rw [hcnp_call, bind_tc_ok] at h_ok
                                  by_cases hcnp_nz : c_np ≠ 0#i8
                                  · have hb : (c_np != 0#i8) = true := bne_iff_ne.mpr hcnp_nz
                                    simp [hb] at h_ok
                                  · push Not at hcnp_nz
                                    have hnum_mag :
                                        mag4Val raw_num.limbs = mag4Val red_num.limbs * mag4Val factor_g := by
                                      have hc0v : c_np.val = 0 := by rw [hcnp_nz]; rfl
                                      have hlo_eq : mag4Val np_lo = mag4Val raw_num.limbs := hcnp_eq.mp hc0v
                                      rw [← hlo_eq, ← u512Val_eq_low4_of_high_zero np hnp_len hnp4 hnp5 hnp6 hnp7, hnp_eq]
                                    have hnum_eq : i256Val raw_num = i256Val red_num * (mag4Val factor_g : ℤ) := by
                                      cases hneg : red_num.negative with
                                      | false =>
                                        have hrn : raw_num.negative = false := by rw [hsgn, hneg]
                                        simp only [i256Val, hrn, hneg, Bool.false_eq_true, ↓reduceIte, hnum_mag]
                                        push_cast; ring
                                      | true =>
                                        have hrn : raw_num.negative = true := by rw [hsgn, hneg]
                                        simp only [i256Val, hrn, hneg, ↓reduceIte, hnum_mag]
                                        push_cast; ring
                                    exact ⟨hraw_pos, hred_pos, hg_pos,
                                      fraction_reduction_sound hred_pos hg_pos hden_eq hnum_eq⟩
                      · simp at h_ok
                      · simp at h_ok
                      · have h1 : mag4Val raw_num.limbs = 0 := hz_raw_iff.mp rfl
                        have h2 : mag4Val red_num.limbs = 0 := hz_red_iff.mp rfl
                        have hnum_eq : i256Val raw_num = i256Val red_num * (mag4Val factor_g : ℤ) := by
                          simp [i256Val, h1, h2]
                        exact ⟨hraw_pos, hred_pos, hg_pos,
                          fraction_reduction_sound hred_pos hg_pos hden_eq hnum_eq⟩

/-! ## 9. End-to-End Rust Soundness of `check_continuous_cap_balance` -/

/-- **End-to-end Rust-to-`ℕ` continuous barrier cap balance theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_continuous_cap_balance` returns `ok HomStatus.Ok`,
either damping absorbs growth (`growth ≤ damp_cap`) or the cap dominates the incremented
previous state (`prev_step + growth ≤ cap_step`). -/
theorem check_continuous_cap_balance_sound_end_to_end
    (cap_step prev_step damp_cap growth : hom_poly.kernel.U512)
    (h_ok : hom_poly.kernel.check_continuous_cap_balance cap_step prev_step damp_cap growth =
      ok hom_poly.kernel.HomStatus.Ok) :
    u512Val growth.limbs ≤ u512Val damp_cap.limbs
    ∨ u512Val prev_step.limbs + u512Val growth.limbs ≤ u512Val cap_step.limbs := by
  unfold hom_poly.kernel.check_continuous_cap_balance at h_ok
  obtain ⟨c1, hc1_call, hc1_lt, _, _⟩ := spec_imp_exists (u512_cmp_spec damp_cap growth)
  rw [hc1_call, bind_tc_ok] at h_ok
  by_cases hge : c1 ≥ 0#i8
  · left
    by_contra h
    have hlt : u512Val damp_cap.limbs < u512Val growth.limbs := by omega
    have hm1 : c1.val = -1 := hc1_lt.mpr hlt
    have hge_v : 0 ≤ c1.val := (IScalar.le_equiv _ _).mp hge
    omega
  · rw [if_neg hge] at h_ok
    obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_add_spec prev_step growth)
    rw [ho_call, bind_tc_ok] at h_ok
    cases o with
    | none => simp at h_ok
    | some v =>
      dsimp only at h_ok
      have hv_eq : u512Val v.limbs = u512Val prev_step.limbs + u512Val growth.limbs := ho_post
      obtain ⟨c2, hc2_call, hc2_lt, _, _⟩ := spec_imp_exists (u512_cmp_spec cap_step v)
      rw [hc2_call, bind_tc_ok] at h_ok
      by_cases hlt : c2 < 0#i8
      · simp [hlt] at h_ok
      · right
        rw [← hv_eq]
        by_contra h
        have hlt_nat : u512Val cap_step.limbs < u512Val v.limbs := by omega
        have hm1 : c2.val = -1 := hc2_lt.mpr hlt_nat
        exact hlt ((IScalar.lt_equiv _ _).mpr (by scalar_tac))

/-! ## 10. 512-Bit Scalar, Shift, and Banach Radii-Polynomial Refinement -/

private theorem array_index_mut_usize_eq {α : Type} {n : Usize} (v : Array α n) (i : Usize)
    (h : i.val < v.val.length) :
    v.index_mut_usize i = ok (v.val[i.val]'h, v.set i) := by
  have hspec := Array.index_mut_usize_spec v i (by simpa using h)
  obtain ⟨⟨x, back⟩, hcall, hx, hb⟩ := spec_imp_exists hspec
  subst hx; subst hb; exact hcall

private theorem nat_lor_mul_two_pow (x y b : ℕ) (hx : x < 2 ^ b) :
    x ||| (y * 2 ^ b) = x + y * 2 ^ b := by
  induction b generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0; simp
  | succ b ih =>
    have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
    have hdiv_lt : x / 2 < 2 ^ b := by
      rw [hpow] at hx; omega
    have heven : y * 2 ^ (b + 1) = 2 * (y * 2 ^ b) := by rw [hpow]; ring
    have hbit0 : (x ||| (2 * (y * 2 ^ b))) % 2 = x % 2 := by
      have htest : (x ||| (2 * (y * 2 ^ b))).testBit 0 = x.testBit 0 := by
        rw [Nat.testBit_lor]
        have h0 : (2 * (y * 2 ^ b)).testBit 0 = false := by
          simp [Nat.testBit_zero]
        rw [h0, Bool.or_false]
      have hiff : ((x ||| (2 * (y * 2 ^ b))) % 2 = 1) ↔ (x % 2 = 1) := by
        simp [Nat.testBit_zero] at htest ⊢
      have hmod1 : (x ||| (2 * (y * 2 ^ b))) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hmod2 : x % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases hx1 : x % 2 = 1
      · have := hiff.mpr hx1; omega
      · have hne : (x ||| (2 * (y * 2 ^ b))) % 2 ≠ 1 := fun h => hx1 (hiff.mp h)
        omega
    have hdiv : (x ||| (2 * (y * 2 ^ b))) / 2 = (x / 2) ||| (y * 2 ^ b) := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [← Nat.shiftRight_one, Nat.testBit_shiftRight, Nat.testBit_lor, Nat.testBit_lor]
      congr 1
      · rw [← Nat.shiftRight_one, Nat.testBit_shiftRight]
      · simp only [Nat.testBit_eq_decide_div_mod_eq]
        rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by omega)]
    rw [heven]
    have hsplit := Nat.div_add_mod (x ||| (2 * (y * 2 ^ b))) 2
    rw [hdiv, hbit0, ih (x / 2) hdiv_lt] at hsplit
    have hxsplit := Nat.div_add_mod x 2
    omega

private theorem u64_or_shl_eq_add (x limb : U64) (b : U32) (hb : b.val < 64)
    (hx : x.val < 2 ^ b.val) (lo : U64) (hlo : lo.val = limb.val <<< b.val % U64.size) :
    (x ||| lo).val = x.val + lo.val := by
  rw [UScalar.val_or, hlo, Nat.shiftLeft_eq]
  have hu64 : U64.size = 2 ^ 64 := by
    norm_num [U64.size, U64.numBits, UScalarTy.numBits]
  rw [hu64]
  have hexp : 2 ^ 64 = 2 ^ (64 - b.val) * 2 ^ b.val := by
    rw [← pow_add]; congr 1; omega
  rw [hexp, Nat.mul_mod_mul_right]
  exact nat_lor_mul_two_pow x.val (limb.val % 2 ^ (64 - b.val)) b.val hx

private theorem u64_shl_shr_recombine (limb : U64) (b : ℕ) (hb0 : 0 < b) (hb64 : b < 64) :
    (limb.val <<< b % 2 ^ 64) + (limb.val >>> (64 - b)) * 2 ^ 64 = limb.val * 2 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hexp : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by
    rw [← pow_add]; congr 1; omega
  have hdiv : limb.val / 2 ^ (64 - b) = (limb.val * 2 ^ b) / 2 ^ 64 := by
    rw [hexp, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [hdiv, mul_comm ((limb.val * 2 ^ b) / 2 ^ 64)]
  exact Nat.mod_add_div (limb.val * 2 ^ b) (2 ^ 64)

/-- Exact total refinement of `hom_poly.kernel.u512_from_u128`. -/
@[step]
theorem u512_from_u128_spec (v : U128) :
    hom_poly.kernel.u512_from_u128 v ⦃ u => u512Val u.limbs = v.val ⦄ := by
  unfold hom_poly.kernel.u512_from_u128
  rw [lift_ok, bind_tc_ok]
  obtain ⟨hi128, hshr_call, hshr_div, hhi_lt⟩ := spec_imp_exists (u128_shr64_eq_div v)
  rw [hshr_call, bind_tc_ok, lift_ok, bind_tc_ok, WP.spec_ok]
  have hcast_hi : (UScalar.cast .U64 hi128).val = hi128.val := by
    simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 hi128 hhi_lt
  have hsplit : (UScalar.cast .U64 v).val + hi128.val * 2 ^ 64 = v.val := by
    have h := u128_split_64 v
    rw [Nat.shiftRight_eq_div_pow] at h
    rw [hshr_div]; exact h
  have h0v : (0#u64).val = 0 := rfl
  unfold u512Val prefixVal
  simp [Finset.sum_range_succ, limbVal, Array.make, h0v, hcast_hi]
  omega

/-- Exact total refinement of `hom_poly.kernel.u512_mul_u64`. -/
@[step]
theorem u512_mul_u64_spec (a : hom_poly.kernel.U512) (k : U64) :
    hom_poly.kernel.u512_mul_u64 a k ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ u512Val a.limbs * k.val
      | some r => u512Val r.limbs = u512Val a.limbs * k.val ⦄ := by
  unfold hom_poly.kernel.u512_mul_u64
  by_cases hk0 : k = 0#u64
  · rw [if_pos hk0, WP.spec_ok]
    dsimp only
    have hk0v : k.val = 0 := by rw [hk0]; rfl
    have hz : u512Val hom_poly.kernel.U512_ZERO.limbs = 0 := by
      unfold hom_poly.kernel.U512_ZERO u512Val
      exact prefixVal_repeat_zero 8
    rw [hz, hk0v, mul_zero]
  · rw [if_neg hk0]
    obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (u512_is_zero_spec a)
    rw [hbz_call, bind_tc_ok]
    cases bz with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      have ha0 : u512Val a.limbs = 0 := hbz_iff.mp rfl
      have hz : u512Val hom_poly.kernel.U512_ZERO.limbs = 0 := by
        unfold hom_poly.kernel.U512_ZERO u512Val
        exact prefixVal_repeat_zero 8
      rw [hz, ha0, zero_mul]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
      have hk_lt : k.val < 2 ^ 64 := by have := k.hBounds; omega
      have hck : (UScalar.cast .U128 k).val = k.val := by
        simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 k (by decide)]
      have hloop :
          hom_poly.kernel.u512_mul_u64_loop a k (Array.repeat 8#usize 0#u64) 0#u128 0#usize ⦃ p =>
            u512Val p.1 + p.2.val * 2 ^ 512 = u512Val a.limbs * k.val ⦄ := by
        unfold hom_poly.kernel.u512_mul_u64_loop
        refine loop.spec_decr_nat
          (measure := fun ((_, _, i) : Array U64 8#usize × U128 × Usize) => 8 - i.val)
          (inv := fun ((out, carry, i) : Array U64 8#usize × U128 × Usize) =>
            i.val ≤ 8 ∧ carry.val < 2 ^ 64
            ∧ prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
                prefixVal a.limbs i.val * k.val)
          (post := fun (p : Array U64 8#usize × U128) =>
            u512Val p.1 + p.2.val * 2 ^ 512 = u512Val a.limbs * k.val)
          _ (Array.repeat 8#usize 0#u64, 0#u128, 0#usize) ?_ ?_
        · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_lt, hinv⟩
          unfold hom_poly.kernel.u512_mul_u64_loop.body
          dsimp only
          have hleno : out.val.length = 8 := by have := out.property; scalar_tac
          by_cases hlt : i < 8#usize
          · rw [if_pos hlt]
            have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hlt
            rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
            set ai := a.limbs.val[i.val]'(by omega)
            have hai_eq : limbVal a.limbs i.val = ai.val := limbVal_eq_getElem a.limbs (by omega)
            have hai_lt : ai.val < 2 ^ 64 := by have := ai.hBounds; omega
            have hca : (UScalar.cast .U128 ai).val = ai.val := by
              simp [UScalar.cast_val_mod_pow_greater_numBits_eq .U128 ai (by decide)]
            rw [lift_ok, bind_tc_ok, lift_ok, bind_tc_ok]
            have hmac : ai.val * k.val + 0 + carry.val < (2 ^ 64) ^ 2 :=
              mac_fits (2 ^ 64) ai.val k.val 0 carry.val (by positivity) hai_lt hk_lt (by positivity) hc_lt
            have hmul := U128.mul_spec (x := UScalar.cast .U128 ai) (y := UScalar.cast .U128 k)
              (by
                rw [hca, hck]
                have hpow : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by norm_num
                scalar_tac)
            obtain ⟨prod, hprod_call, hprod_val⟩ := spec_imp_exists hmul
            rw [hprod_call, bind_tc_ok]
            have hadd := U128.add_spec (x := prod) (y := carry)
              (by
                rw [hprod_val, hca, hck]
                have hpow : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by norm_num
                scalar_tac)
            obtain ⟨cur, hcur_call, hcur_val⟩ := spec_imp_exists hadd
            rw [hcur_call, bind_tc_ok, lift_ok, bind_tc_ok]
            obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 cur) (by omega)
            rw [hupd_call, bind_tc_ok]
            obtain ⟨carry1, hshr_call, hshr_div, hc1_lt⟩ := spec_imp_exists (u128_shr64_eq_div cur)
            rw [hshr_call, bind_tc_ok]
            have hnext := usize_add_one_spec i (by scalar_tac)
            obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
            rw [hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            have hcur_eq : cur.val = limbVal a.limbs i.val * k.val + carry.val := by
              rw [hcur_val, hprod_val, hca, hck, hai_eq]
            have hsplit : (UScalar.cast .U64 cur).val + carry1.val * 2 ^ 64 = cur.val := by
              have h := u128_split_64 cur
              rw [Nat.shiftRight_eq_div_pow] at h
              rw [hshr_div]; exact h
            refine ⟨⟨by omega, hc1_lt, ?_⟩, by omega⟩
            rw [hi1_val, prefixVal_succ out1, prefixVal_succ a.limbs]
            rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set]
            have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
              rw [mul_add, mul_one, pow_add, mul_comm]
            rw [hexp]
            have hmul_step :
                (UScalar.cast .U64 cur).val * 2 ^ (64 * i.val) +
                  carry1.val * (2 ^ 64 * 2 ^ (64 * i.val)) =
                (limbVal a.limbs i.val * k.val + carry.val) * 2 ^ (64 * i.val) := by
              rw [← hcur_eq, ← hsplit]; ring
            have hdist :
                (prefixVal a.limbs i.val + limbVal a.limbs i.val * 2 ^ (64 * i.val)) * k.val =
                prefixVal a.limbs i.val * k.val + limbVal a.limbs i.val * k.val * 2 ^ (64 * i.val) := by
              ring
            rw [hdist]
            linarith [hmul_step, hinv]
          · rw [if_neg hlt, WP.spec_ok]
            dsimp only
            have hi8 : i.val = 8 := by
              have : ¬ i.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              omega
            unfold u512Val
            simpa [hi8] using hinv
        · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩
      obtain ⟨⟨out1, carry⟩, hcall, hpost⟩ := spec_imp_exists hloop
      dsimp only at hpost
      rw [hcall, bind_tc_ok]
      change (if (carry != 0#u128) = true then ok none else ok (some ({ limbs := out1 } : hom_poly.kernel.U512))) ⦃ _ ⦄
      by_cases hnz : carry ≠ 0#u128
      · have hb : (carry != 0#u128) = true := bne_iff_ne.mpr hnz
        rw [if_pos hb, WP.spec_ok]
        have hc_pos : 1 ≤ carry.val := by
          have : carry.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
          omega
        have hmul : 2 ^ 512 ≤ carry.val * 2 ^ 512 := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · push Not at hnz
        have hb : (carry != 0#u128) = false := by simp [hnz]
        rw [if_neg (by simp [hb]), WP.spec_ok]
        have hc0 : carry.val = 0 := by rw [hnz]; rfl
        simpa [hc0] using hpost

/-- Exact total refinement of `hom_poly.kernel.u512_shl` (for both word-aligned and
unaligned bit shifts, with zero bit overlap across adjacent limbs). -/
@[step]
theorem u512_shl_spec (a : hom_poly.kernel.U512) (shift : U32) :
    hom_poly.kernel.u512_shl a shift ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ u512Val a.limbs * 2 ^ shift.val
      | some r => u512Val r.limbs = u512Val a.limbs * 2 ^ shift.val ⦄ := by
  unfold hom_poly.kernel.u512_shl
  obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (u512_is_zero_spec a)
  rw [hbz_call, bind_tc_ok]
  cases bz with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    have ha0 : u512Val a.limbs = 0 := hbz_iff.mp rfl
    have hz : u512Val hom_poly.kernel.U512_ZERO.limbs = 0 := by
      unfold hom_poly.kernel.U512_ZERO u512Val
      exact prefixVal_repeat_zero 8
    rw [hz, ha0, zero_mul]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha_pos : 1 ≤ u512Val a.limbs := by
      have hnz : u512Val a.limbs ≠ 0 := fun h => by have := hbz_iff.mpr h; cases this
      omega
    by_cases hge : shift ≥ 512#u32
    · rw [if_pos hge, WP.spec_ok]
      have hsh_ge : 512 ≤ shift.val := (UScalar.le_equiv _ _).mp hge
      have hpow : 2 ^ 512 ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by norm_num) hsh_ge
      calc 2 ^ 512 ≤ 1 * 2 ^ shift.val := by simpa using hpow
        _ ≤ u512Val a.limbs * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
    · rw [if_neg hge]
      have hsh_lt : shift.val < 512 := by
        have : ¬ 512 ≤ shift.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
        omega
      have hdiv := U32.div_spec shift (y := 64#u32) (by scalar_tac)
      obtain ⟨ws32, hws32_call, hws32_val⟩ := spec_imp_exists hdiv
      rw [hws32_call, bind_tc_ok, lift_ok, bind_tc_ok]
      have hrem := U32.rem_spec shift (y := 64#u32) (by scalar_tac)
      obtain ⟨bs, hbs_call, hbs_val⟩ := spec_imp_exists hrem
      rw [hbs_call, bind_tc_ok]
      set ws : Usize := UScalar.cast .Usize ws32
      have h64v : (64#u32).val = 64 := rfl
      have hws32_eq : ws32.val = shift.val / 64 := by rw [hws32_val, h64v]
      have hws_lt8 : ws32.val < 8 := by omega
      have husize_ge : 16 ≤ Usize.max := by scalar_tac
      have hws_eq : ws.val = shift.val / 64 := by
        have hlt_pow : ws32.val < 2 ^ UScalarTy.Usize.numBits := by
          have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := by
            have := System.Platform.numBits_eq
            rcases this with h | h <;> simp [UScalarTy.numBits, h]
          omega
        have h1 := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize ws32 hlt_pow
        rw [hws32_eq] at h1
        exact h1
      have hbs_eq : bs.val = shift.val % 64 := by rw [hbs_val, h64v]
      have hbs_lt64 : bs.val < 64 := by omega
      have hshift_eq : shift.val = 64 * ws.val + bs.val := by
        rw [hws_eq, hbs_eq]; exact (Nat.div_add_mod shift.val 64).symm
      have hlena : a.limbs.val.length = 8 := by have := a.limbs.property; scalar_tac
      have hloop :
          hom_poly.kernel.u512_shl_loop a ws bs (Array.repeat 8#usize 0#u64) true 0#usize ⦃ p =>
            (p.2 = true → u512Val p.1 = u512Val a.limbs * 2 ^ shift.val)
            ∧ (p.2 = false → 2 ^ 512 ≤ u512Val a.limbs * 2 ^ shift.val) ⦄ := by
        unfold hom_poly.kernel.u512_shl_loop
        refine loop.spec_decr_nat
          (measure := fun ((_, _, i) : Array U64 8#usize × Bool × Usize) => 8 - i.val)
          (inv := fun ((out, ok1, i) : Array U64 8#usize × Bool × Usize) =>
            i.val ≤ 8
            ∧ (ok1 = true →
                u512Val out = prefixVal a.limbs i.val * 2 ^ shift.val
                ∧ (∀ t, i.val + ws.val < t → limbVal out t = 0)
                ∧ limbVal out (i.val + ws.val) < 2 ^ bs.val)
            ∧ (ok1 = false → 2 ^ 512 ≤ u512Val a.limbs * 2 ^ shift.val))
          (post := fun (p : Array U64 8#usize × Bool) =>
            (p.2 = true → u512Val p.1 = u512Val a.limbs * 2 ^ shift.val)
            ∧ (p.2 = false → 2 ^ 512 ≤ u512Val a.limbs * 2 ^ shift.val))
          _ (Array.repeat 8#usize 0#u64, true, 0#usize) ?_ ?_
        · rintro ⟨out, ok1, i⟩ ⟨hi_le, hinv, hov⟩
          unfold hom_poly.kernel.u512_shl_loop.body
          dsimp only
          have hleno : out.val.length = 8 := by have := out.property; scalar_tac
          by_cases hlt : i < 8#usize
          · rw [if_pos hlt]
            have hi_lt : i.val < 8 := (UScalar.lt_equiv _ _).mp hlt
            rw [array_index_usize_eq a.limbs i (by omega), bind_tc_ok]
            set limb := a.limbs.val[i.val]'(by omega)
            have hlimb_eq : limbVal a.limbs i.val = limb.val := limbVal_eq_getElem a.limbs (by omega)
            have hnext := usize_add_one_spec i (by omega)
            obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
            cases ok1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
              change (do let i2 ← i + 1#usize; ok (cont (out, false, i2))) ⦃ _ ⦄
              rw [hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              exact ⟨⟨by omega, (fun h => by cases h), fun _ => hov rfl⟩, by omega⟩
            | true =>
              simp only [↓reduceIte]
              obtain ⟨hval_eq, hhigh_zero, hcur_lt⟩ := hinv rfl
              by_cases hnz : limb ≠ 0#u64
              · have hne : (limb != 0#u64) = true := bne_iff_ne.mpr hnz
                rw [if_pos hne]
                have hlimb_pos : 1 ≤ limb.val := by
                  have : limb.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
                  omega
                have hterm_le : limb.val * 2 ^ (64 * i.val) ≤ u512Val a.limbs := by
                  rw [← hlimb_eq]
                  exact limbVal_mul_pow_le_prefixVal a.limbs hi_lt
                have hdst := Usize.add_spec (x := i) (y := ws) (by omega)
                obtain ⟨dst, hdst_call, hdst_val⟩ := spec_imp_exists hdst
                rw [hdst_call, bind_tc_ok]
                by_cases hdst_ge : dst ≥ 8#usize
                · rw [if_pos hdst_ge, bind_tc_ok]
                  change (do let i2 ← i + 1#usize; ok (cont (out, false, i2))) ⦃ _ ⦄
                  rw [hi1_call, bind_tc_ok, WP.spec_ok]
                  dsimp only
                  refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                  have hdst_ge8 : 8 ≤ dst.val := (UScalar.le_equiv _ _).mp hdst_ge
                  have hexp_ge : 512 ≤ 64 * i.val + shift.val := by omega
                  calc 2 ^ 512 ≤ 2 ^ (64 * i.val + shift.val) :=
                        Nat.pow_le_pow_right (by norm_num) hexp_ge
                    _ = 1 * 2 ^ (64 * i.val) * 2 ^ shift.val := by rw [pow_add, one_mul]
                    _ ≤ limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlimb_pos)
                    _ ≤ u512Val a.limbs * 2 ^ shift.val := Nat.mul_le_mul_right _ hterm_le
                · rw [if_neg hdst_ge]
                  have hdst_lt : dst.val < 8 := by
                    have : ¬ 8 ≤ dst.val := fun h => hdst_ge ((UScalar.le_equiv _ _).mpr h)
                    omega
                  by_cases hbs0 : bs = 0#u32
                  · rw [if_pos hbs0]
                    have hbs0v : bs.val = 0 := by rw [hbs0]; rfl
                    rw [array_index_usize_eq out dst (by omega), bind_tc_ok]
                    set cur_out := out.val[dst.val]'(by omega)
                    have hcur_eq : limbVal out dst.val = cur_out.val := limbVal_eq_getElem out (by omega)
                    have hcur0 : cur_out.val = 0 := by
                      have : limbVal out (i.val + ws.val) < 1 := by simpa [hbs0v] using hcur_lt
                      rw [hdst_val] at hcur_eq; omega
                    rw [lift_ok, bind_tc_ok]
                    obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out dst (cur_out ||| limb) (by omega)
                    rw [hupd_call, bind_tc_ok, bind_tc_ok]
                    change (do let i2 ← i + 1#usize; ok (cont (out1, true, i2))) ⦃ _ ⦄
                    rw [hi1_call, bind_tc_ok, WP.spec_ok]
                    dsimp only
                    refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                    have hor_val : (cur_out ||| limb).val = limb.val := by
                      rw [UScalar.val_or, hcur0]; simp
                    have hupd_val := prefixVal_set_lt (m := 8) hdst_lt (by omega) hupd_set
                    have hpow_eq : 2 ^ (64 * dst.val) = 2 ^ (64 * i.val) * 2 ^ shift.val := by
                      rw [hdst_val, hshift_eq, hbs0v, add_zero, mul_add, pow_add]
                    refine ⟨?_, ?_, ?_⟩
                    · unfold u512Val at hval_eq ⊢
                      rw [hi1_val, prefixVal_succ a.limbs, add_mul, mul_assoc, ← hpow_eq, hlimb_eq]
                      rw [hcur_eq, hcur0, zero_mul, add_zero] at hupd_val
                      rw [hor_val] at hupd_val
                      linarith [hupd_val, hval_eq]
                    · intro t ht
                      rw [limbVal_set_ne (by omega) hupd_set]
                      exact hhigh_zero t (by omega)
                    · rw [limbVal_set_ne (by omega) hupd_set]
                      have : limbVal out (i1.val + ws.val) = 0 := hhigh_zero _ (by omega)
                      rw [this, hbs0v]; norm_num
                  · rw [if_neg hbs0]
                    have hbs_pos : 0 < bs.val := by
                      have : bs.val ≠ 0 := fun h => hbs0 (UScalar.eq_of_val_eq (by simpa using h))
                      omega
                    have hshl := U64.ShiftLeft_spec limb bs hbs_lt64
                    obtain ⟨lo, hlo_call, hlo_val, _⟩ := spec_imp_exists hshl
                    rw [hlo_call, bind_tc_ok]
                    rw [array_index_usize_eq out dst (by omega), bind_tc_ok]
                    set cur_out := out.val[dst.val]'(by omega)
                    have hcur_eq : limbVal out dst.val = cur_out.val := limbVal_eq_getElem out (by omega)
                    have hcur_lt_bs : cur_out.val < 2 ^ bs.val := by
                      rw [← hcur_eq, hdst_val]; exact hcur_lt
                    have hor_lo : (cur_out ||| lo).val = cur_out.val + lo.val :=
                      u64_or_shl_eq_add cur_out limb bs hbs_lt64 hcur_lt_bs lo hlo_val
                    rw [lift_ok, bind_tc_ok]
                    rw [array_index_mut_usize_eq out dst (by omega), bind_tc_ok]
                    change (do
                      let i4 ← 64#u32 - bs
                      let hi ← limb >>> i4
                      if (hi != 0#u64) = true then do
                        let i5 ← dst + 1#usize
                        if i5 ≥ 8#usize then ok (out.set dst (cur_out ||| lo), false)
                        else do
                          let i6 ← (out.set dst (cur_out ||| lo)).index_usize i5
                          let i7 ← lift (i6 ||| hi)
                          let a1 ← (out.set dst (cur_out ||| lo)).update i5 i7
                          ok (a1, true)
                      else ok (out.set dst (cur_out ||| lo), true)) >>= (fun (out1, ok2) => do
                        let i1 ← i + 1#usize
                        ok (cont (out1, ok2, i1))) ⦃ _ ⦄
                    have hsub := U32.sub_spec (x := 64#u32) (y := bs) (by rw [h64v]; omega)
                    obtain ⟨rsh, hrsh_call, hrsh_val⟩ := spec_imp_exists hsub
                    have hrsh_eq : rsh.val = 64 - bs.val := by rw [hrsh_val.1, h64v]
                    rw [hrsh_call, bind_tc_ok]
                    have hshr := U64.ShiftRight_spec limb rsh (by omega)
                    obtain ⟨hi, hhi_call, hhi_val, _⟩ := spec_imp_exists hshr
                    rw [hhi_call, bind_tc_ok]
                    have hrecomb : lo.val + hi.val * 2 ^ 64 = limb.val * 2 ^ bs.val := by
                      have hu64 : U64.size = 2 ^ 64 := by
                        norm_num [U64.size, U64.numBits, UScalarTy.numBits]
                      rw [hlo_val, hu64, hhi_val, hrsh_eq]
                      exact u64_shl_shr_recombine limb bs.val hbs_pos hbs_lt64
                    have hhi_lt_bs : hi.val < 2 ^ bs.val := by
                      have hlimb_lt : limb.val < 2 ^ 64 := by have := limb.hBounds; omega
                      have hexp : 2 ^ 64 = 2 ^ bs.val * 2 ^ (64 - bs.val) := by
                        rw [← pow_add]; congr 1; omega
                      rw [hhi_val, hrsh_eq, Nat.shiftRight_eq_div_pow]
                      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hexp]; exact hlimb_lt)
                    set out2 := out.set dst (cur_out ||| lo)
                    have hout2_set : out2.val = out.val.set dst.val (cur_out ||| lo) := Array.set_val_eq _ _ _
                    have hout2_len : out2.val.length = 8 := by have := out2.property; scalar_tac
                    have hout2_val := prefixVal_set_lt (m := 8) hdst_lt (by omega) hout2_set
                    have hpow_dst : 2 ^ (64 * dst.val) * 2 ^ bs.val = 2 ^ (64 * i.val) * 2 ^ shift.val := by
                      rw [hdst_val, hshift_eq, mul_add, pow_add, pow_add]; ring
                    by_cases hhinz : hi ≠ 0#u64
                    · have hhib : (hi != 0#u64) = true := bne_iff_ne.mpr hhinz
                      rw [if_pos hhib]
                      have hdst1 := usize_add_one_spec dst (by omega)
                      obtain ⟨dst1, hdst1_call, hdst1_val⟩ := spec_imp_exists hdst1
                      rw [hdst1_call, bind_tc_ok]
                      by_cases hdst1_ge : dst1 ≥ 8#usize
                      · rw [if_pos hdst1_ge, bind_tc_ok]
                        change (do let i2 ← i + 1#usize; ok (cont (out2, false, i2))) ⦃ _ ⦄
                        rw [hi1_call, bind_tc_ok, WP.spec_ok]
                        dsimp only
                        refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                        have hhi_pos : 1 ≤ hi.val := by
                          have : hi.val ≠ 0 := fun h => hhinz (UScalar.eq_of_val_eq (by simpa using h))
                          omega
                        have hdst7 : dst.val = 7 := by
                          have : 8 ≤ dst1.val := (UScalar.le_equiv _ _).mp hdst1_ge
                          omega
                        have hmul_bs : 2 ^ 64 ≤ limb.val * 2 ^ bs.val := by
                          have h1 : 2 ^ 64 ≤ hi.val * 2 ^ 64 := Nat.le_mul_of_pos_left _ hhi_pos
                          omega
                        calc 2 ^ 512 = 2 ^ 64 * 2 ^ (64 * dst.val) := by rw [hdst7]; norm_num
                          _ ≤ (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) :=
                              Nat.mul_le_mul_right _ hmul_bs
                          _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                          _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                          _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                          _ ≤ u512Val a.limbs * 2 ^ shift.val := Nat.mul_le_mul_right _ hterm_le
                      · rw [if_neg hdst1_ge]
                        have hdst1_lt : dst1.val < 8 := by
                          have : ¬ 8 ≤ dst1.val := fun h => hdst1_ge ((UScalar.le_equiv _ _).mpr h)
                          omega
                        rw [array_index_usize_eq out2 dst1 (by omega), bind_tc_ok]
                        set cur2 := out2.val[dst1.val]'(by omega)
                        have hcur2_eq : limbVal out2 dst1.val = cur2.val := limbVal_eq_getElem out2 (by omega)
                        have hcur2_zero : cur2.val = 0 := by
                          rw [← hcur2_eq, limbVal_set_ne (by omega) hout2_set]
                          exact hhigh_zero dst1.val (by omega)
                        have hor_hi : (cur2 ||| hi).val = hi.val := by
                          rw [UScalar.val_or, hcur2_zero]; simp
                        rw [lift_ok, bind_tc_ok]
                        obtain ⟨out3, hupd3_call, hupd3_set⟩ := array_update_eq out2 dst1 (cur2 ||| hi) (by omega)
                        rw [hupd3_call, bind_tc_ok, bind_tc_ok]
                        change (do let i2 ← i + 1#usize; ok (cont (out3, true, i2))) ⦃ _ ⦄
                        rw [hi1_call, bind_tc_ok, WP.spec_ok]
                        dsimp only
                        refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                        have hout3_val := prefixVal_set_lt (m := 8) hdst1_lt (by omega) hupd3_set
                        have hexp1 : 2 ^ (64 * dst1.val) = 2 ^ 64 * 2 ^ (64 * dst.val) := by
                          rw [hdst1_val, mul_add, mul_one, pow_add, mul_comm]
                        refine ⟨?_, ?_, ?_⟩
                        · unfold u512Val at hval_eq ⊢
                          rw [hi1_val, prefixVal_succ a.limbs, add_mul, hlimb_eq]
                          rw [hcur2_eq, hcur2_zero, zero_mul, add_zero, hor_hi, hexp1] at hout3_val
                          rw [hor_lo, hcur_eq, add_mul] at hout2_val
                          have hcomb_w :
                              lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val)) =
                              limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by
                            calc
                              lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val))
                                  = (lo.val + hi.val * 2 ^ 64) * 2 ^ (64 * dst.val) := by ring
                              _ = (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) := by rw [hrecomb]
                              _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                              _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                              _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                          linarith [hout3_val, hout2_val, hcomb_w, hval_eq]
                        · intro t ht
                          rw [limbVal_set_ne (by omega) hupd3_set, limbVal_set_ne (by omega) hout2_set]
                          exact hhigh_zero t (by omega)
                        · have hidx_eq : i1.val + ws.val = dst1.val := by omega
                          rw [hidx_eq, limbVal_set_same (by omega) hupd3_set, hor_hi]
                          exact hhi_lt_bs
                    · push Not at hhinz
                      have hhib : (hi != 0#u64) = false := by simp [hhinz]
                      rw [if_neg (by simp [hhib]), bind_tc_ok]
                      change (do let i2 ← i + 1#usize; ok (cont (out2, true, i2))) ⦃ _ ⦄
                      rw [hi1_call, bind_tc_ok, WP.spec_ok]
                      dsimp only
                      refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                      have hhi0 : hi.val = 0 := by rw [hhinz]; rfl
                      have hlo_exact : lo.val = limb.val * 2 ^ bs.val := by
                        rw [hhi0, zero_mul, add_zero] at hrecomb; exact hrecomb
                      refine ⟨?_, ?_, ?_⟩
                      · unfold u512Val at hval_eq ⊢
                        rw [hi1_val, prefixVal_succ a.limbs, add_mul, hlimb_eq]
                        rw [hor_lo, hcur_eq, add_mul] at hout2_val
                        have hcomb_w : lo.val * 2 ^ (64 * dst.val) = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by
                          calc
                            lo.val * 2 ^ (64 * dst.val)
                                = (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) := by rw [hlo_exact]
                            _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                            _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                            _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                        linarith [hout2_val, hcomb_w, hval_eq]
                      · intro t ht
                        rw [limbVal_set_ne (by omega) hout2_set]
                        exact hhigh_zero t (by omega)
                      · rw [limbVal_set_ne (by omega) hout2_set]
                        have : limbVal out (i1.val + ws.val) = 0 := hhigh_zero _ (by omega)
                        rw [this]; positivity
              · push Not at hnz
                have hne : (limb != 0#u64) = false := by simp [hnz]
                rw [if_neg (by simp [hne]), bind_tc_ok]
                change (do let i2 ← i + 1#usize; ok (cont (out, true, i2))) ⦃ _ ⦄
                rw [hi1_call, bind_tc_ok, WP.spec_ok]
                dsimp only
                have hl0 : limbVal a.limbs i.val = 0 := by rw [hlimb_eq, hnz]; rfl
                refine ⟨⟨by omega, fun _ => ⟨?_, ?_, ?_⟩, fun h => by cases h⟩, by omega⟩
                · rw [hi1_val, prefixVal_succ a.limbs, hl0, zero_mul, add_zero]; exact hval_eq
                · intro t ht; exact hhigh_zero t (by omega)
                · rw [hhigh_zero _ (by omega)]; positivity
          · rw [if_neg hlt, WP.spec_ok]
            dsimp only
            have hi8 : i.val = 8 := by
              have : ¬ i.val < 8 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
              omega
            refine ⟨fun hok => ?_, hov⟩
            unfold u512Val
            have h1 := (hinv hok).1
            unfold u512Val at h1
            simpa [hi8] using h1
        · refine ⟨by scalar_tac, fun _ => ⟨?_, ?_, ?_⟩, fun h => by cases h⟩
          · rw [u512Val, prefixVal_repeat_zero]; simp [prefixVal]
          · intro t _; exact limbVal_repeat_zero t
          · rw [limbVal_repeat_zero]; positivity
      obtain ⟨⟨out1, ok1⟩, hcall, hpost_ok, hpost_ov⟩ := spec_imp_exists hloop
      dsimp only at hpost_ok hpost_ov
      rw [hcall, bind_tc_ok]
      change (if ok1 = true then ok (some ({ limbs := out1 } : hom_poly.kernel.U512)) else ok none) ⦃ _ ⦄
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        exact hpost_ov rfl
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        exact hpost_ok rfl

/-- Exact total refinement of `hom_poly.kernel.u512_mul_u128`. -/
@[step]
theorem u512_mul_u128_spec (a : hom_poly.kernel.U512) (b : U128) :
    hom_poly.kernel.u512_mul_u128 a b ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ u512Val a.limbs * b.val
      | some r => u512Val r.limbs = u512Val a.limbs * b.val ⦄ := by
  unfold hom_poly.kernel.u512_mul_u128
  rw [lift_ok, bind_tc_ok]
  obtain ⟨hi128, hshr_call, hshr_div, hhi_lt⟩ := spec_imp_exists (u128_shr64_eq_div b)
  rw [hshr_call, bind_tc_ok, lift_ok, bind_tc_ok]
  set lo : U64 := UScalar.cast .U64 b
  set hi : U64 := UScalar.cast .U64 hi128
  have hcast_hi : hi.val = hi128.val := by
    simpa [hi, UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 hi128 hhi_lt
  have hsplit : lo.val + hi.val * 2 ^ 64 = b.val := by
    have h := u128_split_64 b
    rw [Nat.shiftRight_eq_div_pow] at h
    rw [hcast_hi, hshr_div]; exact h
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_mul_u64_spec a lo)
  rw [ho_call, bind_tc_ok]
  cases o with
  | none =>
    simp only [WP.spec_ok]
    have hle : lo.val ≤ b.val := by omega
    exact le_trans ho_post (Nat.mul_le_mul_left _ hle)
  | some v =>
    dsimp only
    have hv_eq : u512Val v.limbs = u512Val a.limbs * lo.val := ho_post
    by_cases hhi0 : hi = 0#u64
    · rw [if_pos hhi0, WP.spec_ok]
      dsimp only
      have hhi0v : hi.val = 0 := by rw [hhi0]; rfl
      rw [hv_eq, ← hsplit, hhi0v, zero_mul, add_zero]
    · rw [if_neg hhi0]
      obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_mul_u64_spec a hi)
      rw [ho1_call, bind_tc_ok]
      cases o1 with
      | none =>
        simp only [WP.spec_ok]
        have hle : hi.val ≤ b.val := by
          have : hi.val ≤ hi.val * 2 ^ 64 := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        exact le_trans ho1_post (Nat.mul_le_mul_left _ hle)
      | some v1 =>
        dsimp only
        have hv1_eq : u512Val v1.limbs = u512Val a.limbs * hi.val := ho1_post
        obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_shl_spec v1 64#u32)
        rw [ho2_call, bind_tc_ok]
        cases o2 with
        | none =>
          simp only [WP.spec_ok]
          have h64v : (64#u32).val = 64 := rfl
          rw [hv1_eq, h64v, mul_assoc] at ho2_post
          have hle : hi.val * 2 ^ 64 ≤ b.val := by omega
          exact le_trans ho2_post (Nat.mul_le_mul_left _ hle)
        | some v2 =>
          dsimp only
          have h64v : (64#u32).val = 64 := rfl
          have hv2_eq : u512Val v2.limbs = u512Val a.limbs * hi.val * 2 ^ 64 := by
            rw [ho2_post, hv1_eq, h64v]
          refine spec_mono (u512_add_spec v v2) fun o3 ho3 => ?_
          cases o3 with
          | none =>
            have hsum : u512Val v.limbs + u512Val v2.limbs = u512Val a.limbs * b.val := by
              rw [hv_eq, hv2_eq, ← hsplit]; ring
            rwa [← hsum]
          | some r =>
            dsimp only at ho3 ⊢
            rw [ho3, hv_eq, hv2_eq, ← hsplit]
            ring

/-- **End-to-end Rust-to-`ℚ` radii-polynomial inequality theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift`
returns `ok HomStatus.Ok`, the dyadic radius `R = r / 2^G` is strictly positive and the
dyadic parameters satisfy `Y + Z1 * R + Z2 * R^2 ≤ R` and `Z1 + 2 * Z2 * R < 1` over `ℚ`.
Ball invariance and strict contraction of a concrete map follow once independent bounds
relating that map to `(Y, Z1, Z2)` are supplied. -/
theorem check_radii_polynomial_contraction_sound_end_to_end
    (y z1 z2 r : U128) (grid_shift : U32)
    (h_ok : hom_poly.kernel.check_radii_polynomial_contraction y z1 z2 r grid_shift =
      ok hom_poly.kernel.HomStatus.Ok) :
    let scale : ℚ := (2 ^ grid_shift.val : ℚ)
    let Y : ℚ := (y.val : ℚ) / scale
    let Z1 : ℚ := (z1.val : ℚ) / scale
    let Z2 : ℚ := (z2.val : ℚ) / scale
    let R : ℚ := (r.val : ℚ) / scale
    0 < R ∧ (Y + Z1 * R + Z2 * R ^ 2 ≤ R) ∧ (Z1 + 2 * Z2 * R < 1) := by
  intro scale Y Z1 Z2 R
  unfold hom_poly.kernel.check_radii_polynomial_contraction at h_ok
  by_cases hr0 : r = 0#u128
  · simp [hr0] at h_ok
  · rw [if_neg hr0] at h_ok
    have hr_pos : 0 < r.val := by
      have : r.val ≠ 0 := fun h => hr0 (UScalar.eq_of_val_eq (by simpa using h))
      omega
    by_cases hgt128 : grid_shift > 128#u32
    · simp [hgt128] at h_ok
    · rw [if_neg hgt128] at h_ok
      have hg_le : grid_shift.val ≤ 128 := by
        have : ¬ 128 < grid_shift.val := fun h => hgt128 ((UScalar.lt_equiv _ _).mpr h)
        omega
      have hg2_spec := U32.mul_spec (x := grid_shift) (y := 2#u32) (by scalar_tac)
      obtain ⟨g2, hg2_call, hg2_val⟩ := spec_imp_exists hg2_spec
      have hg2_eq : g2.val = 2 * grid_shift.val := by
        have h2v : (2#u32).val = 2 := rfl
        rw [hg2_val, h2v]; ring
      rw [hg2_call, bind_tc_ok] at h_ok
      obtain ⟨u, hu_call, hu_val⟩ := spec_imp_exists (u512_from_u128_spec 1#u128)
      rw [hu_call, bind_tc_ok] at h_ok
      obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u512_shl_spec u g2)
      rw [ho_call, bind_tc_ok] at h_ok
      cases o with
      | none => simp at h_ok
      | some v =>
        dsimp only at h_ok
        have hv_eq : u512Val v.limbs = 2 ^ (2 * grid_shift.val) := by
          have h1v : (1#u128).val = 1 := rfl
          rw [ho_post, hu_val, h1v, one_mul, hg2_eq]
        obtain ⟨u1, hu1_call, hu1_val⟩ := spec_imp_exists (u512_from_u128_spec y)
        rw [hu1_call, bind_tc_ok] at h_ok
        obtain ⟨o1, ho1_call, ho1_post⟩ := spec_imp_exists (u512_shl_spec u1 g2)
        rw [ho1_call, bind_tc_ok] at h_ok
        cases o1 with
        | none => simp at h_ok
        | some v1 =>
          dsimp only at h_ok
          have hv1_eq : u512Val v1.limbs = 2 ^ (2 * grid_shift.val) * y.val := by
            rw [ho1_post, hu1_val, hg2_eq, mul_comm]
          obtain ⟨u2, hu2_call, hu2_val⟩ := spec_imp_exists (u512_from_u128_spec z1)
          rw [hu2_call, bind_tc_ok] at h_ok
          obtain ⟨o2, ho2_call, ho2_post⟩ := spec_imp_exists (u512_mul_u128_spec u2 r)
          rw [ho2_call, bind_tc_ok] at h_ok
          cases o2 with
          | none => simp at h_ok
          | some v2 =>
            dsimp only at h_ok
            obtain ⟨o3, ho3_call, ho3_post⟩ := spec_imp_exists (u512_shl_spec v2 grid_shift)
            rw [ho3_call, bind_tc_ok] at h_ok
            cases o3 with
            | none => simp at h_ok
            | some v3 =>
              dsimp only at h_ok
              have hv3_eq : u512Val v3.limbs = 2 ^ grid_shift.val * z1.val * r.val := by
                rw [ho3_post, ho2_post, hu2_val]; ring
              obtain ⟨u3, hu3_call, hu3_val⟩ := spec_imp_exists (u512_from_u128_spec r)
              rw [hu3_call, bind_tc_ok] at h_ok
              obtain ⟨o4, ho4_call, ho4_post⟩ := spec_imp_exists (u512_mul_u128_spec u3 r)
              rw [ho4_call, bind_tc_ok] at h_ok
              cases o4 with
              | none => simp at h_ok
              | some v4 =>
                dsimp only at h_ok
                obtain ⟨o5, ho5_call, ho5_post⟩ := spec_imp_exists (u512_mul_u128_spec v4 z2)
                rw [ho5_call, bind_tc_ok] at h_ok
                cases o5 with
                | none => simp at h_ok
                | some v5 =>
                  dsimp only at h_ok
                  have hv5_eq : u512Val v5.limbs = z2.val * r.val ^ 2 := by
                    rw [ho5_post, ho4_post, hu3_val]; ring
                  obtain ⟨o6, ho6_call, ho6_post⟩ := spec_imp_exists (u512_add_spec v1 v3)
                  rw [ho6_call, bind_tc_ok] at h_ok
                  cases o6 with
                  | none => simp at h_ok
                  | some v6 =>
                    dsimp only at h_ok
                    obtain ⟨o7, ho7_call, ho7_post⟩ := spec_imp_exists (u512_add_spec v6 v5)
                    rw [ho7_call, bind_tc_ok] at h_ok
                    cases o7 with
                    | none => simp at h_ok
                    | some v7 =>
                      dsimp only at h_ok
                      have hv7_eq : u512Val v7.limbs =
                          2 ^ (2 * grid_shift.val) * y.val +
                            2 ^ grid_shift.val * z1.val * r.val +
                            z2.val * r.val ^ 2 := by
                        rw [ho7_post, ho6_post, hv1_eq, hv3_eq, hv5_eq]
                      obtain ⟨o8, ho8_call, ho8_post⟩ := spec_imp_exists (u512_shl_spec u3 g2)
                      rw [ho8_call, bind_tc_ok] at h_ok
                      cases o8 with
                      | none => simp at h_ok
                      | some v8 =>
                        dsimp only at h_ok
                        have hv8_eq : u512Val v8.limbs = 2 ^ (2 * grid_shift.val) * r.val := by
                          rw [ho8_post, hu3_val, hg2_eq, mul_comm]
                        obtain ⟨c1, hc1_call, _, _, hc1_gt⟩ :=
                          spec_imp_exists (u512_cmp_spec v7 v8)
                        rw [hc1_call, bind_tc_ok] at h_ok
                        by_cases hgt1 : c1 > 0#i8
                        · simp [hgt1] at h_ok
                        · rw [if_neg hgt1] at h_ok
                          have hinv_nat :
                              2 ^ (2 * grid_shift.val) * y.val +
                                2 ^ grid_shift.val * z1.val * r.val +
                                z2.val * r.val ^ 2 ≤
                              2 ^ (2 * grid_shift.val) * r.val := by
                            rw [← hv7_eq, ← hv8_eq]
                            by_contra h
                            have hgt_nat : u512Val v8.limbs < u512Val v7.limbs := by omega
                            have h1 : c1.val = 1 := hc1_gt.mpr hgt_nat
                            exact hgt1 ((IScalar.lt_equiv _ _).mpr (by rw [h1]; decide))
                          obtain ⟨o9, ho9_call, ho9_post⟩ :=
                            spec_imp_exists (u512_shl_spec u2 grid_shift)
                          rw [ho9_call, bind_tc_ok] at h_ok
                          cases o9 with
                          | none => simp at h_ok
                          | some v9 =>
                            dsimp only at h_ok
                            have hv9_eq : u512Val v9.limbs = 2 ^ grid_shift.val * z1.val := by
                              rw [ho9_post, hu2_val, mul_comm]
                            obtain ⟨u4, hu4_call, hu4_val⟩ :=
                              spec_imp_exists (u512_from_u128_spec z2)
                            rw [hu4_call, bind_tc_ok] at h_ok
                            obtain ⟨o10, ho10_call, ho10_post⟩ :=
                              spec_imp_exists (u512_mul_u128_spec u4 r)
                            rw [ho10_call, bind_tc_ok] at h_ok
                            cases o10 with
                            | none => simp at h_ok
                            | some v10 =>
                              dsimp only at h_ok
                              obtain ⟨o11, ho11_call, ho11_post⟩ :=
                                spec_imp_exists (u512_shl_spec v10 1#u32)
                              rw [ho11_call, bind_tc_ok] at h_ok
                              cases o11 with
                              | none => simp at h_ok
                              | some v11 =>
                                dsimp only at h_ok
                                have hv11_eq : u512Val v11.limbs = 2 * z2.val * r.val := by
                                  have h1v : (1#u32).val = 1 := rfl
                                  rw [ho11_post, ho10_post, hu4_val, h1v]; ring
                                obtain ⟨o12, ho12_call, ho12_post⟩ :=
                                  spec_imp_exists (u512_add_spec v9 v11)
                                rw [ho12_call, bind_tc_ok] at h_ok
                                cases o12 with
                                | none => simp at h_ok
                                | some v12 =>
                                  dsimp only at h_ok
                                  have hv12_eq :
                                      u512Val v12.limbs =
                                        2 ^ grid_shift.val * z1.val + 2 * z2.val * r.val := by
                                    rw [ho12_post, hv9_eq, hv11_eq]
                                  obtain ⟨c2, hc2_call, hc2_lt, _, _⟩ :=
                                    spec_imp_exists (u512_cmp_spec v12 v)
                                  rw [hc2_call, bind_tc_ok] at h_ok
                                  by_cases hge2 : c2 ≥ 0#i8
                                  · simp [hge2] at h_ok
                                  · have hcon_nat :
                                        2 ^ grid_shift.val * z1.val + 2 * z2.val * r.val <
                                          2 ^ (2 * grid_shift.val) := by
                                      rw [← hv12_eq, ← hv_eq]
                                      have hm1 : c2.val < 0 := by
                                        have : ¬ 0 ≤ c2.val := fun h => hge2 ((IScalar.le_equiv _ _).mpr h)
                                        omega
                                      have hc2_m1 : c2.val = -1 := by
                                        have hvals := hc2_lt
                                        by_contra hne
                                        have hnotlt : ¬ u512Val v12.limbs < u512Val v.limbs :=
                                          fun h => hne (hvals.mpr h)
                                        -- If v12 ≥ v, either equal (c2 = 0) or greater (c2 = 1)
                                        have hspec2 := u512_cmp_spec v12 v
                                        obtain ⟨c2', hc2'_call, _, hc2'_eq, hc2'_gt⟩ :=
                                          spec_imp_exists hspec2
                                        rw [hc2_call] at hc2'_call
                                        injection hc2'_call with hceq
                                        subst hceq
                                        rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hnotlt) with heq | hgt
                                        · have := hc2'_eq.mpr heq.symm; omega
                                        · have := hc2'_gt.mpr hgt; omega
                                      exact hc2_lt.mp hc2_m1
                                    have hrad := radii_polynomial_contraction_sound hinv_nat hcon_nat
                                    have hR_pos : 0 < R := by
                                      dsimp only [R, scale]
                                      have hrq : (0 : ℚ) < (r.val : ℚ) := by exact_mod_cast hr_pos
                                      positivity
                                    exact ⟨hR_pos, hrad.1, hrad.2⟩

/-! ## 11. 256-to-512-Bit Shift and Outward Dyadic Bracket Refinement -/

/-- Exact total refinement of `hom_poly.kernel.u256_shl_to_u512`. -/
@[step]
theorem u256_shl_to_u512_spec (a : Array U64 4#usize) (shift : U32) :
    hom_poly.kernel.u256_shl_to_u512 a shift ⦃ o =>
      match o with
      | none => 2 ^ 512 ≤ mag4Val a * 2 ^ shift.val
      | some r => u512Val r.limbs = mag4Val a * 2 ^ shift.val ⦄ := by
  unfold hom_poly.kernel.u256_shl_to_u512
  have hlena : a.val.length = 4 := by have := a.property; scalar_tac
  by_cases hge : shift ≥ 512#u32
  · rw [if_pos hge]
    have hsh_ge : 512 ≤ shift.val := (UScalar.le_equiv _ _).mp hge
    have hpow : 2 ^ 512 ≤ 2 ^ shift.val := Nat.pow_le_pow_right (by norm_num) hsh_ge
    have hm4 := mag4Val_eq_getElem a
    rw [array_index_usize_eq_nat a 0#usize 0 (by scalar_tac) (by omega), bind_tc_ok]
    by_cases h0 : a.val[0]'(by omega) = 0#u64
    · rw [if_pos h0]
      rw [array_index_usize_eq_nat a 1#usize 1 (by scalar_tac) (by omega), bind_tc_ok]
      by_cases h1 : a.val[1]'(by omega) = 0#u64
      · rw [if_pos h1]
        rw [array_index_usize_eq_nat a 2#usize 2 (by scalar_tac) (by omega), bind_tc_ok]
        by_cases h2 : a.val[2]'(by omega) = 0#u64
        · rw [if_pos h2]
          rw [array_index_usize_eq_nat a 3#usize 3 (by scalar_tac) (by omega), bind_tc_ok]
          by_cases h3 : a.val[3]'(by omega) = 0#u64
          · rw [if_pos h3, WP.spec_ok]
            dsimp only
            have h0v : (0#u64).val = 0 := rfl
            have ha0 : mag4Val a = 0 := by rw [hm4, h0, h1, h2, h3]; simp [h0v]
            have hz : u512Val hom_poly.kernel.U512_ZERO.limbs = 0 := by
              unfold hom_poly.kernel.U512_ZERO u512Val
              exact prefixVal_repeat_zero 8
            rw [hz, ha0, zero_mul]
          · rw [if_neg h3, WP.spec_ok]
            dsimp only
            have h3p : 1 ≤ (a.val[3]'(by omega)).val := by
              have : (a.val[3]'(by omega)).val ≠ 0 := fun h => h3 (UScalar.eq_of_val_eq (by simpa using h))
              omega
            have ha_pos : 1 ≤ mag4Val a := by rw [hm4]; omega
            calc 2 ^ 512 ≤ 1 * 2 ^ shift.val := by simpa using hpow
              _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
        · rw [if_neg h2, WP.spec_ok]
          dsimp only
          have h2p : 1 ≤ (a.val[2]'(by omega)).val := by
            have : (a.val[2]'(by omega)).val ≠ 0 := fun h => h2 (UScalar.eq_of_val_eq (by simpa using h))
            omega
          have ha_pos : 1 ≤ mag4Val a := by rw [hm4]; omega
          calc 2 ^ 512 ≤ 1 * 2 ^ shift.val := by simpa using hpow
            _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
      · rw [if_neg h1, WP.spec_ok]
        dsimp only
        have h1p : 1 ≤ (a.val[1]'(by omega)).val := by
          have : (a.val[1]'(by omega)).val ≠ 0 := fun h => h1 (UScalar.eq_of_val_eq (by simpa using h))
          omega
        have ha_pos : 1 ≤ mag4Val a := by rw [hm4]; omega
        calc 2 ^ 512 ≤ 1 * 2 ^ shift.val := by simpa using hpow
          _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
    · rw [if_neg h0, WP.spec_ok]
      dsimp only
      have h0p : 1 ≤ (a.val[0]'(by omega)).val := by
        have : (a.val[0]'(by omega)).val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      have ha_pos : 1 ≤ mag4Val a := by rw [hm4]; omega
      calc 2 ^ 512 ≤ 1 * 2 ^ shift.val := by simpa using hpow
        _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ ha_pos
  · rw [if_neg hge]
    have hsh_lt : shift.val < 512 := by
      have : ¬ 512 ≤ shift.val := fun h => hge ((UScalar.le_equiv _ _).mpr h)
      omega
    have hdiv := U32.div_spec shift (y := 64#u32) (by scalar_tac)
    obtain ⟨ws32, hws32_call, hws32_val⟩ := spec_imp_exists hdiv
    rw [hws32_call, bind_tc_ok, lift_ok, bind_tc_ok]
    have hrem := U32.rem_spec shift (y := 64#u32) (by scalar_tac)
    obtain ⟨bs, hbs_call, hbs_val⟩ := spec_imp_exists hrem
    rw [hbs_call, bind_tc_ok]
    set ws : Usize := UScalar.cast .Usize ws32
    have h64v : (64#u32).val = 64 := rfl
    have hws32_eq : ws32.val = shift.val / 64 := by rw [hws32_val, h64v]
    have hws_lt8 : ws32.val < 8 := by omega
    have husize_ge : 16 ≤ Usize.max := by scalar_tac
    have hws_eq : ws.val = shift.val / 64 := by
      have hlt_pow : ws32.val < 2 ^ UScalarTy.Usize.numBits := by
        have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := by
          have := System.Platform.numBits_eq
          rcases this with h | h <;> simp [UScalarTy.numBits, h]
        omega
      have h1 := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize ws32 hlt_pow
      rw [hws32_eq] at h1
      exact h1
    have hbs_eq : bs.val = shift.val % 64 := by rw [hbs_val, h64v]
    have hbs_lt64 : bs.val < 64 := by omega
    have hshift_eq : shift.val = 64 * ws.val + bs.val := by
      rw [hws_eq, hbs_eq]; exact (Nat.div_add_mod shift.val 64).symm
    have hloop :
        hom_poly.kernel.u256_shl_to_u512_loop a ws bs (Array.repeat 8#usize 0#u64) true 0#usize ⦃ p =>
          (p.2 = true → u512Val p.1 = mag4Val a * 2 ^ shift.val)
          ∧ (p.2 = false → 2 ^ 512 ≤ mag4Val a * 2 ^ shift.val) ⦄ := by
      unfold hom_poly.kernel.u256_shl_to_u512_loop
      refine loop.spec_decr_nat
        (measure := fun ((_, _, i) : Array U64 8#usize × Bool × Usize) => 4 - i.val)
        (inv := fun ((out, ok1, i) : Array U64 8#usize × Bool × Usize) =>
          i.val ≤ 4
          ∧ (ok1 = true →
              u512Val out = prefixVal a i.val * 2 ^ shift.val
              ∧ (∀ t, i.val + ws.val < t → limbVal out t = 0)
              ∧ limbVal out (i.val + ws.val) < 2 ^ bs.val)
          ∧ (ok1 = false → 2 ^ 512 ≤ mag4Val a * 2 ^ shift.val))
        (post := fun (p : Array U64 8#usize × Bool) =>
          (p.2 = true → u512Val p.1 = mag4Val a * 2 ^ shift.val)
          ∧ (p.2 = false → 2 ^ 512 ≤ mag4Val a * 2 ^ shift.val))
        _ (Array.repeat 8#usize 0#u64, true, 0#usize) ?_ ?_
      · rintro ⟨out, ok1, i⟩ ⟨hi_le, hinv, hov⟩
        unfold hom_poly.kernel.u256_shl_to_u512_loop.body
        dsimp only
        have hleno : out.val.length = 8 := by have := out.property; scalar_tac
        by_cases hlt : i < 4#usize
        · rw [if_pos hlt]
          have hi_lt : i.val < 4 := (UScalar.lt_equiv _ _).mp hlt
          rw [array_index_usize_eq a i (by omega), bind_tc_ok]
          set limb := a.val[i.val]'(by omega)
          have hlimb_eq : limbVal a i.val = limb.val := limbVal_eq_getElem a (by omega)
          have hnext := usize_add_one_spec i (by omega)
          obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists hnext
          cases ok1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
            change (do let i2 ← i + 1#usize; ok (cont (out, false, i2))) ⦃ _ ⦄
            rw [hi1_call, bind_tc_ok, WP.spec_ok]
            dsimp only
            exact ⟨⟨by omega, (fun h => by cases h), fun _ => hov rfl⟩, by omega⟩
          | true =>
            simp only [↓reduceIte]
            obtain ⟨hval_eq, hhigh_zero, hcur_lt⟩ := hinv rfl
            by_cases hnz : limb ≠ 0#u64
            · have hne : (limb != 0#u64) = true := bne_iff_ne.mpr hnz
              rw [if_pos hne]
              have hlimb_pos : 1 ≤ limb.val := by
                have : limb.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq (by simpa using h))
                omega
              have hterm_le : limb.val * 2 ^ (64 * i.val) ≤ mag4Val a := by
                rw [← hlimb_eq, mag4Val_eq_prefixVal]
                exact limbVal_mul_pow_le_prefixVal a hi_lt
              have hdst := Usize.add_spec (x := i) (y := ws) (by omega)
              obtain ⟨dst, hdst_call, hdst_val⟩ := spec_imp_exists hdst
              rw [hdst_call, bind_tc_ok]
              by_cases hdst_ge : dst ≥ 8#usize
              · rw [if_pos hdst_ge, bind_tc_ok]
                change (do let i2 ← i + 1#usize; ok (cont (out, false, i2))) ⦃ _ ⦄
                rw [hi1_call, bind_tc_ok, WP.spec_ok]
                dsimp only
                refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                have hdst_ge8 : 8 ≤ dst.val := (UScalar.le_equiv _ _).mp hdst_ge
                have hexp_ge : 512 ≤ 64 * i.val + shift.val := by omega
                calc 2 ^ 512 ≤ 2 ^ (64 * i.val + shift.val) :=
                      Nat.pow_le_pow_right (by norm_num) hexp_ge
                  _ = 1 * 2 ^ (64 * i.val) * 2 ^ shift.val := by rw [pow_add, one_mul]
                  _ ≤ limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlimb_pos)
                  _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ hterm_le
              · rw [if_neg hdst_ge]
                have hdst_lt : dst.val < 8 := by
                  have : ¬ 8 ≤ dst.val := fun h => hdst_ge ((UScalar.le_equiv _ _).mpr h)
                  omega
                by_cases hbs0 : bs = 0#u32
                · rw [if_pos hbs0]
                  have hbs0v : bs.val = 0 := by rw [hbs0]; rfl
                  rw [array_index_usize_eq out dst (by omega), bind_tc_ok]
                  set cur_out := out.val[dst.val]'(by omega)
                  have hcur_eq : limbVal out dst.val = cur_out.val := limbVal_eq_getElem out (by omega)
                  have hcur0 : cur_out.val = 0 := by
                    have : limbVal out (i.val + ws.val) < 1 := by simpa [hbs0v] using hcur_lt
                    rw [hdst_val] at hcur_eq; omega
                  rw [lift_ok, bind_tc_ok]
                  obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out dst (cur_out ||| limb) (by omega)
                  rw [hupd_call, bind_tc_ok, bind_tc_ok]
                  change (do let i2 ← i + 1#usize; ok (cont (out1, true, i2))) ⦃ _ ⦄
                  rw [hi1_call, bind_tc_ok, WP.spec_ok]
                  dsimp only
                  refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                  have hor_val : (cur_out ||| limb).val = limb.val := by
                    rw [UScalar.val_or, hcur0]; simp
                  have hupd_val := prefixVal_set_lt (m := 8) hdst_lt (by omega) hupd_set
                  have hpow_eq : 2 ^ (64 * dst.val) = 2 ^ (64 * i.val) * 2 ^ shift.val := by
                    rw [hdst_val, hshift_eq, hbs0v, add_zero, mul_add, pow_add]
                  refine ⟨?_, ?_, ?_⟩
                  · unfold u512Val at hval_eq ⊢
                    rw [hi1_val, prefixVal_succ a, add_mul, mul_assoc, ← hpow_eq, hlimb_eq]
                    rw [hcur_eq, hcur0, zero_mul, add_zero] at hupd_val
                    rw [hor_val] at hupd_val
                    linarith [hupd_val, hval_eq]
                  · intro t ht
                    rw [limbVal_set_ne (by omega) hupd_set]
                    exact hhigh_zero t (by omega)
                  · rw [limbVal_set_ne (by omega) hupd_set]
                    have : limbVal out (i1.val + ws.val) = 0 := hhigh_zero _ (by omega)
                    rw [this, hbs0v]; norm_num
                · rw [if_neg hbs0]
                  have hbs_pos : 0 < bs.val := by
                    have : bs.val ≠ 0 := fun h => hbs0 (UScalar.eq_of_val_eq (by simpa using h))
                    omega
                  have hshl := U64.ShiftLeft_spec limb bs hbs_lt64
                  obtain ⟨lo, hlo_call, hlo_val, _⟩ := spec_imp_exists hshl
                  rw [hlo_call, bind_tc_ok]
                  rw [array_index_usize_eq out dst (by omega), bind_tc_ok]
                  set cur_out := out.val[dst.val]'(by omega)
                  have hcur_eq : limbVal out dst.val = cur_out.val := limbVal_eq_getElem out (by omega)
                  have hcur_lt_bs : cur_out.val < 2 ^ bs.val := by
                    rw [← hcur_eq, hdst_val]; exact hcur_lt
                  have hor_lo : (cur_out ||| lo).val = cur_out.val + lo.val :=
                    u64_or_shl_eq_add cur_out limb bs hbs_lt64 hcur_lt_bs lo hlo_val
                  rw [lift_ok, bind_tc_ok]
                  rw [array_index_mut_usize_eq out dst (by omega), bind_tc_ok]
                  change (do
                    let i4 ← 64#u32 - bs
                    let hi ← limb >>> i4
                    if (hi != 0#u64) = true then do
                      let i5 ← dst + 1#usize
                      if i5 ≥ 8#usize then ok (out.set dst (cur_out ||| lo), false)
                      else do
                        let i6 ← (out.set dst (cur_out ||| lo)).index_usize i5
                        let i7 ← lift (i6 ||| hi)
                        let a1 ← (out.set dst (cur_out ||| lo)).update i5 i7
                        ok (a1, true)
                    else ok (out.set dst (cur_out ||| lo), true)) >>= (fun (out1, ok2) => do
                      let i1 ← i + 1#usize
                      ok (cont (out1, ok2, i1))) ⦃ _ ⦄
                  have hsub := U32.sub_spec (x := 64#u32) (y := bs) (by rw [h64v]; omega)
                  obtain ⟨rsh, hrsh_call, hrsh_val⟩ := spec_imp_exists hsub
                  have hrsh_eq : rsh.val = 64 - bs.val := by rw [hrsh_val.1, h64v]
                  rw [hrsh_call, bind_tc_ok]
                  have hshr := U64.ShiftRight_spec limb rsh (by omega)
                  obtain ⟨hi, hhi_call, hhi_val, _⟩ := spec_imp_exists hshr
                  rw [hhi_call, bind_tc_ok]
                  have hrecomb : lo.val + hi.val * 2 ^ 64 = limb.val * 2 ^ bs.val := by
                    have hu64 : U64.size = 2 ^ 64 := by
                      norm_num [U64.size, U64.numBits, UScalarTy.numBits]
                    rw [hlo_val, hu64, hhi_val, hrsh_eq]
                    exact u64_shl_shr_recombine limb bs.val hbs_pos hbs_lt64
                  have hhi_lt_bs : hi.val < 2 ^ bs.val := by
                    have hlimb_lt : limb.val < 2 ^ 64 := by have := limb.hBounds; omega
                    have hexp : 2 ^ 64 = 2 ^ bs.val * 2 ^ (64 - bs.val) := by
                      rw [← pow_add]; congr 1; omega
                    rw [hhi_val, hrsh_eq, Nat.shiftRight_eq_div_pow]
                    exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hexp]; exact hlimb_lt)
                  set out2 := out.set dst (cur_out ||| lo)
                  have hout2_set : out2.val = out.val.set dst.val (cur_out ||| lo) := Array.set_val_eq _ _ _
                  have hout2_len : out2.val.length = 8 := by have := out2.property; scalar_tac
                  have hout2_val := prefixVal_set_lt (m := 8) hdst_lt (by omega) hout2_set
                  have hpow_dst : 2 ^ (64 * dst.val) * 2 ^ bs.val = 2 ^ (64 * i.val) * 2 ^ shift.val := by
                    rw [hdst_val, hshift_eq, mul_add, pow_add, pow_add]; ring
                  by_cases hhinz : hi ≠ 0#u64
                  · have hhib : (hi != 0#u64) = true := bne_iff_ne.mpr hhinz
                    rw [if_pos hhib]
                    have hdst1 := usize_add_one_spec dst (by omega)
                    obtain ⟨dst1, hdst1_call, hdst1_val⟩ := spec_imp_exists hdst1
                    rw [hdst1_call, bind_tc_ok]
                    by_cases hdst1_ge : dst1 ≥ 8#usize
                    · rw [if_pos hdst1_ge, bind_tc_ok]
                      change (do let i2 ← i + 1#usize; ok (cont (out2, false, i2))) ⦃ _ ⦄
                      rw [hi1_call, bind_tc_ok, WP.spec_ok]
                      dsimp only
                      refine ⟨⟨by omega, (fun h => by cases h), fun _ => ?_⟩, by omega⟩
                      have hhi_pos : 1 ≤ hi.val := by
                        have : hi.val ≠ 0 := fun h => hhinz (UScalar.eq_of_val_eq (by simpa using h))
                        omega
                      have hdst7 : dst.val = 7 := by
                        have : 8 ≤ dst1.val := (UScalar.le_equiv _ _).mp hdst1_ge
                        omega
                      have hmul_bs : 2 ^ 64 ≤ limb.val * 2 ^ bs.val := by
                        have h1 : 2 ^ 64 ≤ hi.val * 2 ^ 64 := Nat.le_mul_of_pos_left _ hhi_pos
                        omega
                      calc 2 ^ 512 = 2 ^ 64 * 2 ^ (64 * dst.val) := by rw [hdst7]; norm_num
                        _ ≤ (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) :=
                            Nat.mul_le_mul_right _ hmul_bs
                        _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                        _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                        _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                        _ ≤ mag4Val a * 2 ^ shift.val := Nat.mul_le_mul_right _ hterm_le
                    · rw [if_neg hdst1_ge]
                      have hdst1_lt : dst1.val < 8 := by
                        have : ¬ 8 ≤ dst1.val := fun h => hdst1_ge ((UScalar.le_equiv _ _).mpr h)
                        omega
                      rw [array_index_usize_eq out2 dst1 (by omega), bind_tc_ok]
                      set cur2 := out2.val[dst1.val]'(by omega)
                      have hcur2_eq : limbVal out2 dst1.val = cur2.val := limbVal_eq_getElem out2 (by omega)
                      have hcur2_zero : cur2.val = 0 := by
                        rw [← hcur2_eq, limbVal_set_ne (by omega) hout2_set]
                        exact hhigh_zero dst1.val (by omega)
                      have hor_hi : (cur2 ||| hi).val = hi.val := by
                        rw [UScalar.val_or, hcur2_zero]; simp
                      rw [lift_ok, bind_tc_ok]
                      obtain ⟨out3, hupd3_call, hupd3_set⟩ := array_update_eq out2 dst1 (cur2 ||| hi) (by omega)
                      rw [hupd3_call, bind_tc_ok, bind_tc_ok]
                      change (do let i2 ← i + 1#usize; ok (cont (out3, true, i2))) ⦃ _ ⦄
                      rw [hi1_call, bind_tc_ok, WP.spec_ok]
                      dsimp only
                      refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                      have hout3_val := prefixVal_set_lt (m := 8) hdst1_lt (by omega) hupd3_set
                      have hexp1 : 2 ^ (64 * dst1.val) = 2 ^ 64 * 2 ^ (64 * dst.val) := by
                        rw [hdst1_val, mul_add, mul_one, pow_add, mul_comm]
                      refine ⟨?_, ?_, ?_⟩
                      · unfold u512Val at hval_eq ⊢
                        rw [hi1_val, prefixVal_succ a, add_mul, hlimb_eq]
                        rw [hcur2_eq, hcur2_zero, zero_mul, add_zero, hor_hi, hexp1] at hout3_val
                        rw [hor_lo, hcur_eq, add_mul] at hout2_val
                        have hcomb_w :
                            lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val)) =
                            limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by
                          calc
                            lo.val * 2 ^ (64 * dst.val) + hi.val * (2 ^ 64 * 2 ^ (64 * dst.val))
                                = (lo.val + hi.val * 2 ^ 64) * 2 ^ (64 * dst.val) := by ring
                            _ = (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) := by rw [hrecomb]
                            _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                            _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                            _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                        linarith [hout3_val, hout2_val, hcomb_w, hval_eq]
                      · intro t ht
                        rw [limbVal_set_ne (by omega) hupd3_set, limbVal_set_ne (by omega) hout2_set]
                        exact hhigh_zero t (by omega)
                      · have hidx_eq : i1.val + ws.val = dst1.val := by omega
                        rw [hidx_eq, limbVal_set_same (by omega) hupd3_set, hor_hi]
                        exact hhi_lt_bs
                  · push Not at hhinz
                    have hhib : (hi != 0#u64) = false := by simp [hhinz]
                    rw [if_neg (by simp [hhib]), bind_tc_ok]
                    change (do let i2 ← i + 1#usize; ok (cont (out2, true, i2))) ⦃ _ ⦄
                    rw [hi1_call, bind_tc_ok, WP.spec_ok]
                    dsimp only
                    refine ⟨⟨by omega, fun _ => ?_, fun h => by cases h⟩, by omega⟩
                    have hhi0 : hi.val = 0 := by rw [hhinz]; rfl
                    have hlo_exact : lo.val = limb.val * 2 ^ bs.val := by
                      rw [hhi0, zero_mul, add_zero] at hrecomb; exact hrecomb
                    refine ⟨?_, ?_, ?_⟩
                    · unfold u512Val at hval_eq ⊢
                      rw [hi1_val, prefixVal_succ a, add_mul, hlimb_eq]
                      rw [hor_lo, hcur_eq, add_mul] at hout2_val
                      have hcomb_w : lo.val * 2 ^ (64 * dst.val) = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by
                        calc
                          lo.val * 2 ^ (64 * dst.val)
                              = (limb.val * 2 ^ bs.val) * 2 ^ (64 * dst.val) := by rw [hlo_exact]
                          _ = limb.val * (2 ^ (64 * dst.val) * 2 ^ bs.val) := by ring
                          _ = limb.val * (2 ^ (64 * i.val) * 2 ^ shift.val) := by rw [hpow_dst]
                          _ = limb.val * 2 ^ (64 * i.val) * 2 ^ shift.val := by ring
                      linarith [hout2_val, hcomb_w, hval_eq]
                    · intro t ht
                      rw [limbVal_set_ne (by omega) hout2_set]
                      exact hhigh_zero t (by omega)
                    · rw [limbVal_set_ne (by omega) hout2_set]
                      have : limbVal out (i1.val + ws.val) = 0 := hhigh_zero _ (by omega)
                      rw [this]; positivity
            · push Not at hnz
              have hne : (limb != 0#u64) = false := by simp [hnz]
              rw [if_neg (by simp [hne]), bind_tc_ok]
              change (do let i2 ← i + 1#usize; ok (cont (out, true, i2))) ⦃ _ ⦄
              rw [hi1_call, bind_tc_ok, WP.spec_ok]
              dsimp only
              have hl0 : limbVal a i.val = 0 := by rw [hlimb_eq, hnz]; rfl
              refine ⟨⟨by omega, fun _ => ⟨?_, ?_, ?_⟩, fun h => by cases h⟩, by omega⟩
              · rw [hi1_val, prefixVal_succ a, hl0, zero_mul, add_zero]; exact hval_eq
              · intro t ht; exact hhigh_zero t (by omega)
              · rw [hhigh_zero _ (by omega)]; positivity
        · rw [if_neg hlt, WP.spec_ok]
          dsimp only
          have hi4 : i.val = 4 := by
            have : ¬ i.val < 4 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
            omega
          refine ⟨fun hok => ?_, hov⟩
          rw [mag4Val_eq_prefixVal]
          have h1 := (hinv hok).1
          simpa [hi4] using h1
      · refine ⟨by scalar_tac, fun _ => ⟨?_, ?_, ?_⟩, fun h => by cases h⟩
        · rw [u512Val, prefixVal_repeat_zero]; simp [prefixVal]
        · intro t _; exact limbVal_repeat_zero t
        · rw [limbVal_repeat_zero]; positivity
    obtain ⟨⟨out1, ok1⟩, hcall, hpost_ok, hpost_ov⟩ := spec_imp_exists hloop
    dsimp only at hpost_ok hpost_ov
    simp only []
    rw [hcall, bind_tc_ok]
    change (if ok1 = true then ok (some ({ limbs := out1 } : hom_poly.kernel.U512)) else ok none) ⦃ _ ⦄
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact hpost_ov rfl
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      exact hpost_ok rfl

/-- Shared inner-branch helper for `check_outward_dyadic_bracket` once `den` is nonzero. -/
private theorem outward_dyadic_bracket_inner_sound
    (num den : Array U64 4#usize) (shift_f : U32) (floor_a ceil_b : Array U64 4#usize)
    (hden_pos : 0 < mag4Val den)
    (h_ok :
      (do
        let o ← hom_poly.kernel.u256_shl_to_u512 num shift_f
        match o with
        | none => ok hom_poly.kernel.HomStatus.WidthLimit
        | some v =>
          let a ← hom_poly.kernel.mul_mag4_full floor_a den
          let a1 ← hom_poly.kernel.mul_mag4_full ceil_b den
          let i4 ← hom_poly.kernel.u512_cmp { limbs := a } v
          if i4 > 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
          else
            let i5 ← hom_poly.kernel.u512_cmp v { limbs := a1 }
            if i5 > 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
            else
              let i6 ← hom_poly.kernel.cmp_mag4 floor_a ceil_b
              if i6 > 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
              else
                let o1 ← hom_poly.kernel.add_mag4 floor_a
                  (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
                match o1 with
                | none => ok hom_poly.kernel.HomStatus.Ok
                | some floor_plus_one =>
                  let i7 ← hom_poly.kernel.cmp_mag4 ceil_b floor_plus_one
                  if i7 > 0#i8 then ok hom_poly.kernel.HomStatus.BracketFailed
                  else ok hom_poly.kernel.HomStatus.Ok) =
      ok hom_poly.kernel.HomStatus.Ok) :
    ((mag4Val floor_a : ℚ) / (2 ^ shift_f.val : ℚ) ≤ (mag4Val num : ℚ) / (mag4Val den : ℚ))
    ∧ ((mag4Val num : ℚ) / (mag4Val den : ℚ) ≤ (mag4Val ceil_b : ℚ) / (2 ^ shift_f.val : ℚ))
    ∧ (((mag4Val ceil_b : ℚ) - (mag4Val floor_a : ℚ)) / (2 ^ shift_f.val : ℚ) ≤
        1 / (2 ^ shift_f.val : ℚ)) := by
  obtain ⟨o, ho_call, ho_post⟩ := spec_imp_exists (u256_shl_to_u512_spec num shift_f)
  rw [ho_call, bind_tc_ok] at h_ok
  cases o with
  | none => simp at h_ok
  | some v =>
    dsimp only at h_ok
    have hv_eq : u512Val v.limbs = mag4Val num * 2 ^ shift_f.val := ho_post
    obtain ⟨a, ha_call, ha_eq⟩ := spec_imp_exists (mul_mag4_full_spec floor_a den)
    rw [ha_call, bind_tc_ok] at h_ok
    obtain ⟨a1, ha1_call, ha1_eq⟩ := spec_imp_exists (mul_mag4_full_spec ceil_b den)
    rw [ha1_call, bind_tc_ok] at h_ok
    obtain ⟨c1, hc1_call, _, _, hc1_gt⟩ := spec_imp_exists (u512_cmp_spec { limbs := a } v)
    rw [hc1_call, bind_tc_ok] at h_ok
    by_cases hgt1 : c1 > 0#i8
    · simp [hgt1] at h_ok
    · rw [if_neg hgt1] at h_ok
      have hlo : mag4Val floor_a * mag4Val den ≤ 2 ^ shift_f.val * mag4Val num := by
        rw [mul_comm (2 ^ shift_f.val), ← hv_eq, ← ha_eq]
        by_contra h
        have hgt_nat : u512Val v.limbs < u512Val a := by omega
        have h1 : c1.val = 1 := hc1_gt.mpr hgt_nat
        exact hgt1 ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
      obtain ⟨c2, hc2_call, _, _, hc2_gt⟩ := spec_imp_exists (u512_cmp_spec v { limbs := a1 })
      rw [hc2_call, bind_tc_ok] at h_ok
      by_cases hgt2 : c2 > 0#i8
      · simp [hgt2] at h_ok
      · rw [if_neg hgt2] at h_ok
        have hhi : 2 ^ shift_f.val * mag4Val num ≤ mag4Val ceil_b * mag4Val den := by
          rw [mul_comm (2 ^ shift_f.val), ← hv_eq, ← ha1_eq]
          by_contra h
          have hgt_nat : u512Val a1 < u512Val v.limbs := by omega
          have h1 : c2.val = 1 := hc2_gt.mpr hgt_nat
          exact hgt2 ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
        obtain ⟨c3, hc3_call, _, _, _⟩ := spec_imp_exists (cmp_mag4_spec floor_a ceil_b)
        rw [hc3_call, bind_tc_ok] at h_ok
        by_cases hgt3 : c3 > 0#i8
        · simp [hgt3] at h_ok
        · rw [if_neg hgt3] at h_ok
          have hone_val : mag4Val (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ]) = 1 := by
            have hm := mag4Val_eq_getElem (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])
            have h1v : (1#u64).val = 1 := rfl
            have h0v : (0#u64).val = 0 := rfl
            rw [hm]; simp [Array.make, h1v, h0v]
          obtain ⟨o1, ho1_call, ho1_post⟩ :=
            spec_imp_exists (add_mag4_spec floor_a (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ]))
          rw [ho1_call, bind_tc_ok] at h_ok
          have htight : mag4Val ceil_b ≤ mag4Val floor_a + 1 := by
            cases o1 with
            | none =>
              have hge256 : 2 ^ 256 ≤ mag4Val floor_a + 1 := by rw [← hone_val]; exact ho1_post
              have hceil_lt : mag4Val ceil_b < 2 ^ 256 := mag4Val_lt ceil_b
              omega
            | some fpo =>
              dsimp only at h_ok
              have hfpo_eq : mag4Val fpo = mag4Val floor_a + 1 := by rw [← hone_val]; exact ho1_post
              obtain ⟨c4, hc4_call, _, _, hc4_gt⟩ := spec_imp_exists (cmp_mag4_spec ceil_b fpo)
              rw [hc4_call, bind_tc_ok] at h_ok
              by_cases hgt4 : c4 > 0#i8
              · simp [hgt4] at h_ok
              · rw [← hfpo_eq]
                by_contra h
                have hgt_nat : mag4Val fpo < mag4Val ceil_b := by omega
                have h1 : c4.val = 1 := hc4_gt.mpr hgt_nat
                exact hgt4 ((IScalar.lt_equiv _ _).mpr (by scalar_tac))
          exact outward_dyadic_bracket_sound hden_pos hlo hhi htight

/-- **End-to-end Rust-to-`ℚ` outward dyadic bracket theorem:** whenever the
Aeneas-extracted `hom_poly.kernel.check_outward_dyadic_bracket num den shift_f floor_a ceil_b`
returns `ok HomStatus.Ok`, `den > 0` and `[floor_a / 2^F, ceil_b / 2^F]` is an outward
rational bracket around `num / den` of width at most `1 / 2^F`. -/
theorem check_outward_dyadic_bracket_sound_end_to_end
    (num den : Array U64 4#usize) (shift_f : U32) (floor_a ceil_b : Array U64 4#usize)
    (h_ok : hom_poly.kernel.check_outward_dyadic_bracket num den shift_f floor_a ceil_b =
      ok hom_poly.kernel.HomStatus.Ok) :
    0 < mag4Val den
    ∧ ((mag4Val floor_a : ℚ) / (2 ^ shift_f.val : ℚ) ≤ (mag4Val num : ℚ) / (mag4Val den : ℚ))
    ∧ ((mag4Val num : ℚ) / (mag4Val den : ℚ) ≤ (mag4Val ceil_b : ℚ) / (2 ^ shift_f.val : ℚ))
    ∧ (((mag4Val ceil_b : ℚ) - (mag4Val floor_a : ℚ)) / (2 ^ shift_f.val : ℚ) ≤
        1 / (2 ^ shift_f.val : ℚ)) := by
  unfold hom_poly.kernel.check_outward_dyadic_bracket at h_ok
  have hlen : den.val.length = 4 := by have := den.property; scalar_tac
  have hm4 := mag4Val_eq_getElem den
  rw [array_index_usize_eq_nat den 0#usize 0 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
  by_cases h0 : den.val[0]'(by omega) = 0#u64
  · rw [if_pos h0] at h_ok
    rw [array_index_usize_eq_nat den 1#usize 1 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
    by_cases h1 : den.val[1]'(by omega) = 0#u64
    · rw [if_pos h1] at h_ok
      rw [array_index_usize_eq_nat den 2#usize 2 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
      by_cases h2 : den.val[2]'(by omega) = 0#u64
      · rw [if_pos h2] at h_ok
        rw [array_index_usize_eq_nat den 3#usize 3 (by scalar_tac) (by omega), bind_tc_ok] at h_ok
        by_cases h3 : den.val[3]'(by omega) = 0#u64
        · simp [h3] at h_ok
        · rw [if_neg h3] at h_ok
          have hpos : 0 < mag4Val den := by
            have hnz : (den.val[3]'(by omega)).val ≠ 0 := fun hz =>
              h3 (UScalar.eq_of_val_eq (by simpa using hz))
            rw [hm4]; omega
          obtain ⟨ha, hb, hc⟩ := outward_dyadic_bracket_inner_sound num den shift_f floor_a ceil_b hpos h_ok
          exact ⟨hpos, ha, hb, hc⟩
      · rw [if_neg h2] at h_ok
        have hpos : 0 < mag4Val den := by
          have hnz : (den.val[2]'(by omega)).val ≠ 0 := fun hz =>
            h2 (UScalar.eq_of_val_eq (by simpa using hz))
          rw [hm4]; omega
        obtain ⟨ha, hb, hc⟩ := outward_dyadic_bracket_inner_sound num den shift_f floor_a ceil_b hpos h_ok
        exact ⟨hpos, ha, hb, hc⟩
    · rw [if_neg h1] at h_ok
      have hpos : 0 < mag4Val den := by
        have hnz : (den.val[1]'(by omega)).val ≠ 0 := fun hz =>
          h1 (UScalar.eq_of_val_eq (by simpa using hz))
        rw [hm4]; omega
      obtain ⟨ha, hb, hc⟩ := outward_dyadic_bracket_inner_sound num den shift_f floor_a ceil_b hpos h_ok
      exact ⟨hpos, ha, hb, hc⟩
  · rw [if_neg h0] at h_ok
    have hpos : 0 < mag4Val den := by
      have hnz : (den.val[0]'(by omega)).val ≠ 0 := fun hz =>
        h0 (UScalar.eq_of_val_eq (by simpa using hz))
      rw [hm4]; omega
    obtain ⟨ha, hb, hc⟩ := outward_dyadic_bracket_inner_sound num den shift_f floor_a ceil_b hpos h_ok
    exact ⟨hpos, ha, hb, hc⟩

end Navier.HomPolyCapture.ArithRefinement
