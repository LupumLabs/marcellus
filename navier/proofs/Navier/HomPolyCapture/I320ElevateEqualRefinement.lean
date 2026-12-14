/-
  Navier.HomPolyCapture.I320ElevateEqualRefinement

  End-to-end refinement of the Charon/Aeneas-extracted 320-bit signed integer
  helpers (`cmp_mag5`, `add_mag5`, `sub_mag5_ge`, `i320_add`, `i320_from_i256`,
  `i320_to_i256`), the arbitrary-step Bernstein degree elevation kernel
  (`hom_elevate_wide`, `hom_elevate`), and the homogeneous polynomial equality
  verifier (`hom_equal`), proving exact polynomial evaluation preservation and
  equality over `ℝ` for every `u : ℝ`.

  All exported theorems depend strictly on Lean's standard three-axiom core
  `{propext, Classical.choice, Quot.sound}`.
-/
import Mathlib.Tactic.Ring
import Navier.HomPolyCapture.ArithRefinement
import Navier.HomPolyCapture.ElevateRefinement

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Error
open NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness
open Navier.HomPolyCapture.Refinement
open Navier.HomPolyCapture.ArithRefinement
open Navier.HomPolyCapture.ElevateRefinement

namespace Navier.HomPolyCapture.I320ElevateEqualRefinement

set_option autoImplicit false
set_option exponentiation.threshold 520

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

/-! ## 1. Five-Limb Unsigned and 320-Bit Signed Semantics -/

/-- Positional base-`2^64` value of a 5-limb 320-bit unsigned magnitude. -/
def mag5Val (a : Array U64 5#usize) : ℕ :=
  prefixVal a 5

/-- Signed integer value of a sign-magnitude 320-bit `I320`. -/
def i320Val (x : hom_poly.kernel.I320) : ℤ :=
  if x.negative then -(mag5Val x.limbs : ℤ) else (mag5Val x.limbs : ℤ)

/-- Canonicality predicate for `I320` (zero has `negative = false`). -/
def i320Canonical (x : hom_poly.kernel.I320) : Prop :=
  x.negative = true → mag5Val x.limbs ≠ 0

/-- Slot `k` of a 33-element `I320` array (or `I320_ZERO` out of range). -/
def i320At (a : Array hom_poly.kernel.I320 33#usize) (k : ℕ) : hom_poly.kernel.I320 :=
  (a.val[k]?).getD hom_poly.kernel.I320_ZERO

theorem i320At_eq_getElem (a : Array hom_poly.kernel.I320 33#usize) {k : ℕ}
    (hk : k < a.val.length) :
    i320At a k = a.val[k]'hk := by
  unfold i320At
  simp [List.getElem?_eq_getElem hk]

theorem i320At_set_same (a a' : Array hom_poly.kernel.I320 33#usize) {k : ℕ}
    {v : hom_poly.kernel.I320} (hk : k < a.val.length) (hset : a'.val = a.val.set k v) :
    i320At a' k = v := by
  have hk' : k < a'.val.length := by rw [hset, List.length_set]; exact hk
  rw [i320At_eq_getElem a' hk']
  simp [hset]

theorem i320At_set_ne (a a' : Array hom_poly.kernel.I320 33#usize) {k j : ℕ}
    {v : hom_poly.kernel.I320} (hne : j ≠ k) (hset : a'.val = a.val.set k v) :
    i320At a' j = i320At a j := by
  by_cases hj : j < a.val.length
  · have hj' : j < a'.val.length := by rw [hset, List.length_set]; exact hj
    rw [i320At_eq_getElem a' hj', i320At_eq_getElem a hj]
    simp [hset, hne.symm]
  · have hj' : ¬ j < a'.val.length := by rw [hset, List.length_set]; exact hj
    unfold i320At
    simp [List.getElem?_eq_none (Nat.not_lt.mp hj), List.getElem?_eq_none (Nat.not_lt.mp hj')]

private theorem prefixVal_lt_of_limb_lt {n : Usize} (a b : Array U64 n) (k : ℕ)
    (hk : limbVal a k < limbVal b k) :
    prefixVal a (k + 1) < prefixVal b (k + 1) := by
  rw [prefixVal_succ, prefixVal_succ]
  have ha := prefixVal_lt a k
  have hmul : (limbVal a k + 1) * 2 ^ (64 * k) ≤ limbVal b k * 2 ^ (64 * k) :=
    Nat.mul_le_mul_right _ hk
  rw [add_mul, one_mul] at hmul
  omega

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

private theorem mag5Val_eq_zero_iff (a : Array U64 5#usize) :
    mag5Val a = 0 ↔
      limbVal a 0 = 0 ∧ limbVal a 1 = 0 ∧ limbVal a 2 = 0 ∧ limbVal a 3 = 0 ∧ limbVal a 4 = 0 := by
  unfold mag5Val prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : 0 < 2 ^ (64 * 0) := by positivity
  have h1 : 0 < 2 ^ (64 * 1) := by positivity
  have h2 : 0 < 2 ^ (64 * 2) := by positivity
  have h3 : 0 < 2 ^ (64 * 3) := by positivity
  have h4 : 0 < 2 ^ (64 * 4) := by positivity
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨c0, c1, c2, c3, c4⟩
    simp [c0, c1, c2, c3, c4]

/-! ## 2. Exact Refinement of `cmp_mag5`, `add_mag5`, `sub_mag5_ge`, and `i320_add` -/

/-- Exact total refinement of `hom_poly.kernel.cmp_mag5`. -/
@[step]
theorem cmp_mag5_spec (a b : Array U64 5#usize) :
    hom_poly.kernel.cmp_mag5 a b ⦃ ord =>
      (ord.val = -1 ↔ mag5Val a < mag5Val b)
      ∧ (ord.val = 0 ↔ mag5Val a = mag5Val b)
      ∧ (ord.val = 1 ↔ mag5Val b < mag5Val a) ⦄ := by
  unfold hom_poly.kernel.cmp_mag5 hom_poly.kernel.cmp_mag5_loop
  have hlena : a.val.length = 5 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 5 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, idx) : I8 × Usize) => idx.val)
    (inv := fun ((ord, idx) : I8 × Usize) =>
      idx.val ≤ 5
      ∧ (ord.val = -1 ∨ ord.val = 0 ∨ ord.val = 1)
      ∧ (ord.val = -1 → prefixVal a 5 < prefixVal b 5)
      ∧ (ord.val = 1 → prefixVal b 5 < prefixVal a 5)
      ∧ (ord.val = 0 → ∀ k, idx.val ≤ k → k < 5 → limbVal a k = limbVal b k))
    (post := fun (ord : I8) =>
      (ord.val = -1 ↔ mag5Val a < mag5Val b)
      ∧ (ord.val = 0 ↔ mag5Val a = mag5Val b)
      ∧ (ord.val = 1 ↔ mag5Val b < mag5Val a))
    _ (0#i8, 5#usize) ?_ ?_
  · rintro ⟨ord, idx⟩ ⟨hidx_le, hord_vals, hlt_imp, hgt_imp, heq_imp⟩
    unfold hom_poly.kernel.cmp_mag5_loop.body
    dsimp only
    by_cases hpos : idx > 0#usize
    · rw [if_pos hpos]
      have hidx_pos : 0 < idx.val := (UScalar.lt_equiv _ _).mp hpos
      obtain ⟨idx1, hsub_call, hidx1_val⟩ := spec_imp_exists (usize_sub_one_spec idx hidx_pos)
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
        have hbridge := prefixVal_eq_of_tail_eq a b (idx1.val + 1) 5 (by omega)
          (fun k hk1 hk2 => htail_eq k (by omega) hk2)
        by_cases hlt : va < vb
        · rw [if_pos hlt, WP.spec_ok]
          dsimp only
          have hlt_nat : limbVal a idx1.val < limbVal b idx1.val := by
            rw [hva, hvb]; exact (UScalar.lt_equiv _ _).mp hlt
          have hp_lt : prefixVal a 5 < prefixVal b 5 :=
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
            have hp_gt : prefixVal b 5 < prefixVal a 5 :=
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
      unfold mag5Val
      have heq_all : ord.val = 0 → prefixVal a 5 = prefixVal b 5 := by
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

/-- Exact total refinement of `hom_poly.kernel.add_mag5`. -/
@[step]
theorem add_mag5_spec (a b : Array U64 5#usize) :
    hom_poly.kernel.add_mag5 a b ⦃ o =>
      match o with
      | none => 2 ^ 320 ≤ mag5Val a + mag5Val b
      | some r => mag5Val r = mag5Val a + mag5Val b ⦄ := by
  unfold hom_poly.kernel.add_mag5
  have hlena : a.val.length = 5 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 5 := by have := b.property; scalar_tac
  have hloop :
      hom_poly.kernel.add_mag5_loop a b (Array.repeat 5#usize 0#u64) 0#u128 0#usize ⦃ p =>
        mag5Val p.1 + p.2.val * 2 ^ 320 = mag5Val a + mag5Val b ⦄ := by
    unfold hom_poly.kernel.add_mag5_loop
    refine loop.spec_decr_nat
      (measure := fun ((_, _, i) : Array U64 5#usize × U128 × Usize) => 5 - i.val)
      (inv := fun ((out, carry, i) : Array U64 5#usize × U128 × Usize) =>
        i.val ≤ 5 ∧ carry.val ≤ 1
        ∧ prefixVal out i.val + carry.val * 2 ^ (64 * i.val) =
            prefixVal a i.val + prefixVal b i.val)
      (post := fun (p : Array U64 5#usize × U128) =>
        mag5Val p.1 + p.2.val * 2 ^ 320 = mag5Val a + mag5Val b)
      _ (Array.repeat 5#usize 0#u64, 0#u128, 0#usize) ?_ ?_
    · rintro ⟨out, carry, i⟩ ⟨hi_le, hc_le, hinv⟩
      unfold hom_poly.kernel.add_mag5_loop.body
      dsimp only
      have hleno : out.val.length = 5 := by have := out.property; scalar_tac
      by_cases hlt : i < 5#usize
      · rw [if_pos hlt]
        have hi_lt : i.val < 5 := (UScalar.lt_equiv _ _).mp hlt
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
        obtain ⟨s1, hs1_call, hs1_val⟩ := spec_imp_exists
          (U128.add_spec (x := UScalar.cast .U128 ai) (y := UScalar.cast .U128 bi)
            (by rw [hca, hcb]; scalar_tac))
        rw [hs1_call, bind_tc_ok]
        obtain ⟨sum, hsum_call, hsum_val⟩ := spec_imp_exists
          (U128.add_spec (x := s1) (y := carry) (by rw [hs1_val, hca, hcb]; scalar_tac))
        rw [hsum_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 sum) (by omega)
        rw [hupd_call, bind_tc_ok]
        obtain ⟨carry1, hshr_call, hshr_div, _⟩ := spec_imp_exists (u128_shr64_eq_div sum)
        rw [hshr_call, bind_tc_ok]
        obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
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
        have hi5 : i.val = 5 := by
          have : ¬ i.val < 5 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
          omega
        unfold mag5Val
        simpa [hi5] using hinv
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
    have hmul : 2 ^ 320 ≤ carry.val * 2 ^ 320 := Nat.le_mul_of_pos_left _ hc_pos
    omega
  · push Not at hnz
    have hb : (carry != 0#u128) = false := by simp [hnz]
    rw [if_neg (by simp [hb]), WP.spec_ok]
    have hc0 : carry.val = 0 := by rw [hnz]; rfl
    simpa [hc0] using hpost

/-- Exact total refinement of `hom_poly.kernel.sub_mag5_ge`. -/
@[step]
theorem sub_mag5_ge_spec (a b : Array U64 5#usize) (hge : mag5Val b ≤ mag5Val a) :
    hom_poly.kernel.sub_mag5_ge a b ⦃ r => mag5Val r + mag5Val b = mag5Val a ⦄ := by
  unfold hom_poly.kernel.sub_mag5_ge hom_poly.kernel.sub_mag5_ge_loop
  dsimp only
  have hlena : a.val.length = 5 := by have := a.property; scalar_tac
  have hlenb : b.val.length = 5 := by have := b.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, _, i) : Array U64 5#usize × U128 × Usize) => 5 - i.val)
    (inv := fun ((out, borrow, i) : Array U64 5#usize × U128 × Usize) =>
      i.val ≤ 5 ∧ borrow.val ≤ 1
      ∧ prefixVal out i.val + prefixVal b i.val =
          prefixVal a i.val + borrow.val * 2 ^ (64 * i.val))
    (post := fun (r : Array U64 5#usize) => mag5Val r + mag5Val b = mag5Val a)
    _ (Array.repeat 5#usize 0#u64, 0#u128, 0#usize) ?_ ?_
  · rintro ⟨out, borrow, i⟩ ⟨hi_le, hb_le, hinv⟩
    unfold hom_poly.kernel.sub_mag5_ge_loop.body
    dsimp only
    have hleno : out.val.length = 5 := by have := out.property; scalar_tac
    by_cases hlt : i < 5#usize
    · rw [if_pos hlt]
      have hi_lt : i.val < 5 := (UScalar.lt_equiv _ _).mp hlt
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
      obtain ⟨bi, hbi_call, hbi_val⟩ := spec_imp_exists
        (U128.add_spec (x := UScalar.cast .U128 bi_u) (y := borrow) (by rw [hcb]; scalar_tac))
      rw [hbi_call, bind_tc_ok]
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
      have hexp : 2 ^ (64 * (i.val + 1)) = 2 ^ 64 * 2 ^ (64 * i.val) := by
        rw [mul_add, mul_one, pow_add, mul_comm]
      by_cases hcmp : UScalar.cast .U128 ai_u ≥ bi
      · rw [if_pos hcmp]
        have hcmp_nat : bi.val ≤ (UScalar.cast .U128 ai_u).val := (UScalar.le_equiv _ _).mp hcmp
        obtain ⟨diff, hdiff_call, hdiff_val⟩ := spec_imp_exists
          (U128.sub_spec (x := UScalar.cast .U128 ai_u) (y := bi) hcmp_nat)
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
        obtain ⟨base128, hshl_call, hshl_val, _⟩ := spec_imp_exists
          (U128.ShiftLeft_IScalar_spec 1#u128 64#i32 (by scalar_tac) (by scalar_tac))
        have hbase_eq : base128.val = 2 ^ 64 := by
          have h1 : (1#u128).val = 1 := rfl
          have h64 : (64#i32).toNat = 64 := by decide
          have hsz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits, UScalarTy.numBits]
          rw [hshl_val, h1, h64, Nat.shiftLeft_eq, hsz]
          norm_num
        rw [hshl_call, bind_tc_ok]
        obtain ⟨plus_a, hpa_call, hpa_val⟩ := spec_imp_exists
          (U128.add_spec (x := base128) (y := UScalar.cast .U128 ai_u) (by rw [hbase_eq, hca]; scalar_tac))
        rw [hpa_call, bind_tc_ok]
        obtain ⟨diff, hdiff_call, hdiff_val, _⟩ := spec_imp_exists
          (U128.sub_spec (x := plus_a) (y := bi) (by rw [hpa_val, hbase_eq, hca, hbi_val, hcb]; omega))
        rw [hdiff_call, bind_tc_ok, lift_ok, bind_tc_ok]
        obtain ⟨out1, hupd_call, hupd_set⟩ := array_update_eq out i (UScalar.cast .U64 diff) (by omega)
        rw [hupd_call, bind_tc_ok, bind_tc_ok]
        change (do let i4 ← i + 1#usize; ok (cont (out1, 1#u128, i4))) ⦃ _ ⦄
        rw [hi1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hdiff_lt : diff.val < 2 ^ 64 := by
          rw [hdiff_val, hpa_val, hbase_eq]
          omega
        have hcast_d : (UScalar.cast .U64 diff).val = diff.val := by
          simpa [UScalarTy.numBits] using UScalar.cast_val_mod_pow_of_inBounds_eq .U64 diff hdiff_lt
        refine ⟨⟨by omega, by scalar_tac, ?_⟩, by omega⟩
        rw [hi1_val, prefixVal_succ, prefixVal_succ, prefixVal_succ]
        rw [prefixVal_set_eq_of_ge (le_refl _) hupd_set, limbVal_set_same (by omega) hupd_set,
          hcast_d, hai_eq, hbi_eq, hexp]
        have hd_eq : diff.val + bi_u.val + borrow.val = ai_u.val + 2 ^ 64 := by
          omega
        have h1val : (1#u128).val = 1 := rfl
        rw [h1val, one_mul]
        have hstep : (diff.val + bi_u.val + borrow.val) * 2 ^ (64 * i.val) =
            (ai_u.val + 2 ^ 64) * 2 ^ (64 * i.val) := by rw [hd_eq]
        linarith [hstep, hinv]
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hi5 : i.val = 5 := by
        have : ¬ i.val < 5 := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [hi5] at hinv
      unfold mag5Val at hge ⊢
      have hout_lt : prefixVal out 5 < 2 ^ 320 := by simpa using prefixVal_lt out 5
      have hb0 : borrow.val = 0 := by
        by_contra hne
        have h1 : 1 ≤ borrow.val := by omega
        have hmul : 2 ^ 320 ≤ borrow.val * 2 ^ 320 := Nat.le_mul_of_pos_left _ h1
        omega
      simpa [hb0] using hinv
  · exact ⟨by scalar_tac, by scalar_tac, by simp [prefixVal]⟩

/-- Exact total refinement of `hom_poly.kernel.i320_add`. -/
@[step]
theorem i320_add_spec (a b : hom_poly.kernel.I320) :
    hom_poly.kernel.i320_add a b ⦃ o =>
      match o with
      | none => True
      | some r => i320Canonical r ∧ i320Val r = i320Val a + i320Val b ⦄ := by
  unfold hom_poly.kernel.i320_add
  by_cases hsign : a.negative = b.negative
  · rw [if_pos hsign]
    obtain ⟨o, hadd_call, hadd_post⟩ := spec_imp_exists (add_mag5_spec a.limbs b.limbs)
    rw [hadd_call, bind_tc_ok]
    cases o with
    | none =>
      rw [WP.spec_ok]; trivial
    | some limbs =>
      dsimp only
      dsimp only at hadd_post
      have hlen : limbs.val.length = 5 := by have := limbs.property; scalar_tac
      have h0 := array_index_usize_eq limbs 0#usize (by scalar_tac)
      have h1 := array_index_usize_eq limbs 1#usize (by scalar_tac)
      have h2 := array_index_usize_eq limbs 2#usize (by scalar_tac)
      have h3 := array_index_usize_eq limbs 3#usize (by scalar_tac)
      have h4 := array_index_usize_eq limbs 4#usize (by scalar_tac)
      have hv0 : limbVal limbs 0 = (limbs.val[0]'(by omega)).val := limbVal_eq_getElem limbs (by omega)
      have hv1 : limbVal limbs 1 = (limbs.val[1]'(by omega)).val := limbVal_eq_getElem limbs (by omega)
      have hv2 : limbVal limbs 2 = (limbs.val[2]'(by omega)).val := limbVal_eq_getElem limbs (by omega)
      have hv3 : limbVal limbs 3 = (limbs.val[3]'(by omega)).val := limbVal_eq_getElem limbs (by omega)
      have hv4 : limbVal limbs 4 = (limbs.val[4]'(by omega)).val := limbVal_eq_getElem limbs (by omega)
      rw [h0, bind_tc_ok]
      have hfinish_nonzero :
          mag5Val limbs ≠ 0 →
          (ok (some { a with limbs }) : Result (Option hom_poly.kernel.I320))
            ⦃ o => match o with
              | none => True
              | some r => i320Canonical r ∧ i320Val r = i320Val a + i320Val b ⦄ := by
        intro hnz
        rw [WP.spec_ok]
        refine ⟨fun _ => hnz, ?_⟩
        unfold i320Val
        have hadd_z : (mag5Val limbs : ℤ) = (mag5Val a.limbs : ℤ) + (mag5Val b.limbs : ℤ) := by
          exact_mod_cast hadd_post
        cases ha : a.negative <;> cases hb : b.negative <;> simp_all
        omega
      have hfinish_zero :
          mag5Val limbs = 0 →
          (ok (some { negative := false, limbs }) : Result (Option hom_poly.kernel.I320))
            ⦃ o => match o with
              | none => True
              | some r => i320Canonical r ∧ i320Val r = i320Val a + i320Val b ⦄ := by
        intro hz
        rw [WP.spec_ok]
        refine ⟨?_, ?_⟩
        · intro h; cases h
        · unfold i320Val
          have ha0 : mag5Val a.limbs = 0 := by omega
          have hb0 : mag5Val b.limbs = 0 := by omega
          simp [hz, ha0, hb0]
      by_cases hc0 : limbs.val[0]'(by omega) = 0#u64
      · rw [if_pos (by simpa using hc0), h1, bind_tc_ok]
        by_cases hc1 : limbs.val[1]'(by omega) = 0#u64
        · rw [if_pos (by simpa using hc1), h2, bind_tc_ok]
          by_cases hc2 : limbs.val[2]'(by omega) = 0#u64
          · rw [if_pos (by simpa using hc2), h3, bind_tc_ok]
            by_cases hc3 : limbs.val[3]'(by omega) = 0#u64
            · rw [if_pos (by simpa using hc3), h4, bind_tc_ok, bind_tc_ok]
              by_cases hc4 : limbs.val[4]'(by omega) = 0#u64
              · have hb : (decide ((limbs.val[(4#usize).val]'(by scalar_tac)) = 0#u64)) = true := by
                  simpa using hc4
                rw [if_pos hb]
                apply hfinish_zero
                rw [mag5Val_eq_zero_iff, hv0, hv1, hv2, hv3, hv4, hc0, hc1, hc2, hc3, hc4]
                exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · rw [if_neg (by simpa using hc4)]
                apply hfinish_nonzero
                intro hz
                have h40 := ((mag5Val_eq_zero_iff limbs).mp hz).2.2.2.2
                rw [hv4] at h40
                exact hc4 (UScalar.eq_of_val_eq (by simpa using h40))
            · rw [if_neg (by simpa using hc3), bind_tc_ok, if_neg (by simp)]
              apply hfinish_nonzero
              intro hz
              have h30 := ((mag5Val_eq_zero_iff limbs).mp hz).2.2.2.1
              rw [hv3] at h30
              exact hc3 (UScalar.eq_of_val_eq (by simpa using h30))
          · rw [if_neg (by simpa using hc2), bind_tc_ok, if_neg (by simp)]
            apply hfinish_nonzero
            intro hz
            have h20 := ((mag5Val_eq_zero_iff limbs).mp hz).2.2.1
            rw [hv2] at h20
            exact hc2 (UScalar.eq_of_val_eq (by simpa using h20))
        · rw [if_neg (by simpa using hc1), bind_tc_ok, if_neg (by simp)]
          apply hfinish_nonzero
          intro hz
          have h10 := ((mag5Val_eq_zero_iff limbs).mp hz).2.1
          rw [hv1] at h10
          exact hc1 (UScalar.eq_of_val_eq (by simpa using h10))
      · rw [if_neg (by simpa using hc0), bind_tc_ok, if_neg (by simp)]
        apply hfinish_nonzero
        intro hz
        have h00 := ((mag5Val_eq_zero_iff limbs).mp hz).1
        rw [hv0] at h00
        exact hc0 (UScalar.eq_of_val_eq (by simpa using h00))
  · rw [if_neg hsign]
    obtain ⟨ord, hcmp_call, hcmp_lt, hcmp_eq, hcmp_gt⟩ :=
      spec_imp_exists (cmp_mag5_spec a.limbs b.limbs)
    rw [hcmp_call, bind_tc_ok]
    by_cases hord0 : ord = 0#i8
    · rw [if_pos hord0]
      change ok (some ({ negative := false, limbs := Array.repeat 5#usize 0#u64 } : hom_poly.kernel.I320)) ⦃ _ ⦄
      rw [WP.spec_ok]
      have heq_mag : mag5Val a.limbs = mag5Val b.limbs := hcmp_eq.mp (by rw [hord0]; rfl)
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · unfold i320Val
        have hz : mag5Val (Array.repeat 5#usize 0#u64) = 0 := prefixVal_repeat_zero 5
        cases ha : a.negative <;> cases hb : b.negative <;> simp_all
    · rw [if_neg hord0]
      have hord_ne0 : ord.val ≠ 0 := fun h => hord0 (IScalar.eq_of_val_eq (by simpa using h))
      by_cases hord_pos : ord > 0#i8
      · rw [if_pos hord_pos]
        have hord_gt0 : 0 < ord.val := (IScalar.lt_equiv _ _).mp hord_pos
        have hgt : mag5Val b.limbs < mag5Val a.limbs := by
          have hord1 : ord.val = 1 := by
            by_contra hne
            have hnotlt : ¬ mag5Val a.limbs < mag5Val b.limbs := by
              intro hlt; have := hcmp_lt.mpr hlt; omega
            have hnoteq : mag5Val a.limbs ≠ mag5Val b.limbs := by
              intro heq; have := hcmp_eq.mpr heq; omega
            have hgt' : mag5Val b.limbs < mag5Val a.limbs := by omega
            exact hne (hcmp_gt.mpr hgt')
          exact hcmp_gt.mp hord1
        obtain ⟨diff, hsub_call, hsub_eq⟩ :=
          spec_imp_exists (sub_mag5_ge_spec a.limbs b.limbs (Nat.le_of_lt hgt))
        rw [hsub_call, bind_tc_ok, WP.spec_ok]
        have hsub_z : (mag5Val diff : ℤ) + (mag5Val b.limbs : ℤ) = (mag5Val a.limbs : ℤ) := by
          exact_mod_cast hsub_eq
        refine ⟨fun _ => by dsimp only; omega, ?_⟩
        unfold i320Val
        cases ha : a.negative <;> cases hb : b.negative <;> simp_all <;> omega
      · rw [if_neg hord_pos]
        have hord_le0 : ord.val ≤ 0 := by
          have : ¬ 0 < ord.val := fun h => hord_pos ((IScalar.lt_equiv _ _).mpr h)
          omega
        have hlt : mag5Val a.limbs < mag5Val b.limbs := by
          by_contra hnotlt
          have hnoteq : mag5Val a.limbs ≠ mag5Val b.limbs := by
            intro heq; exact hord_ne0 (hcmp_eq.mpr heq)
          have hgt : mag5Val b.limbs < mag5Val a.limbs := by omega
          have := hcmp_gt.mpr hgt
          omega
        obtain ⟨diff, hsub_call, hsub_eq⟩ :=
          spec_imp_exists (sub_mag5_ge_spec b.limbs a.limbs (Nat.le_of_lt hlt))
        rw [hsub_call, bind_tc_ok, WP.spec_ok]
        have hsub_z : (mag5Val diff : ℤ) + (mag5Val a.limbs : ℤ) = (mag5Val b.limbs : ℤ) := by
          exact_mod_cast hsub_eq
        refine ⟨fun _ => by dsimp only; omega, ?_⟩
        unfold i320Val
        cases ha : a.negative <;> cases hb : b.negative <;> simp_all <;> omega

/-! ## 3. Exact Conversions Between `I256` and `I320` -/

private theorem mag5Val_make5 (l0 l1 l2 l3 l4 : U64) :
    mag5Val (Array.make 5#usize [l0, l1, l2, l3, l4]) =
      l0.val + l1.val * 2 ^ 64 + l2.val * 2 ^ 128 + l3.val * 2 ^ 192 + l4.val * 2 ^ 256 := by
  unfold mag5Val prefixVal limbVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  change ((([l0, l1, l2, l3, l4][0]?).map (·.val)).getD 0) * 2 ^ (64 * 0) +
    ((([l0, l1, l2, l3, l4][1]?).map (·.val)).getD 0) * 2 ^ (64 * 1) +
    ((([l0, l1, l2, l3, l4][2]?).map (·.val)).getD 0) * 2 ^ (64 * 2) +
    ((([l0, l1, l2, l3, l4][3]?).map (·.val)).getD 0) * 2 ^ (64 * 3) +
    ((([l0, l1, l2, l3, l4][4]?).map (·.val)).getD 0) * 2 ^ (64 * 4) = _
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
  ring

private theorem mag4Val_make4 (l0 l1 l2 l3 : U64) :
    mag4Val (Array.make 4#usize [l0, l1, l2, l3]) =
      l0.val + l1.val * 2 ^ 64 + l2.val * 2 ^ 128 + l3.val * 2 ^ 192 := by
  rw [mag4Val_eq_prefixVal]
  unfold prefixVal limbVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  change ((([l0, l1, l2, l3][0]?).map (·.val)).getD 0) * 2 ^ (64 * 0) +
    ((([l0, l1, l2, l3][1]?).map (·.val)).getD 0) * 2 ^ (64 * 1) +
    ((([l0, l1, l2, l3][2]?).map (·.val)).getD 0) * 2 ^ (64 * 2) +
    ((([l0, l1, l2, l3][3]?).map (·.val)).getD 0) * 2 ^ (64 * 3) = _
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
  ring

private theorem mag4Val_expand (a : Array U64 4#usize) :
    mag4Val a =
      (a.val[0]'(by have := a.property; scalar_tac)).val +
      (a.val[1]'(by have := a.property; scalar_tac)).val * 2 ^ 64 +
      (a.val[2]'(by have := a.property; scalar_tac)).val * 2 ^ 128 +
      (a.val[3]'(by have := a.property; scalar_tac)).val * 2 ^ 192 := by
  have hlen : a.val.length = 4 := by have := a.property; scalar_tac
  rw [mag4Val_eq_prefixVal]
  unfold prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [limbVal_eq_getElem a (by omega), limbVal_eq_getElem a (by omega),
    limbVal_eq_getElem a (by omega), limbVal_eq_getElem a (by omega)]
  ring

private theorem mag5Val_expand (a : Array U64 5#usize) :
    mag5Val a =
      (a.val[0]'(by have := a.property; scalar_tac)).val +
      (a.val[1]'(by have := a.property; scalar_tac)).val * 2 ^ 64 +
      (a.val[2]'(by have := a.property; scalar_tac)).val * 2 ^ 128 +
      (a.val[3]'(by have := a.property; scalar_tac)).val * 2 ^ 192 +
      (a.val[4]'(by have := a.property; scalar_tac)).val * 2 ^ 256 := by
  have hlen : a.val.length = 5 := by have := a.property; scalar_tac
  unfold mag5Val prefixVal
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [limbVal_eq_getElem a (by omega), limbVal_eq_getElem a (by omega),
    limbVal_eq_getElem a (by omega), limbVal_eq_getElem a (by omega),
    limbVal_eq_getElem a (by omega)]
  ring

/-- Exact total refinement of `hom_poly.kernel.i320_from_i256`. -/
@[step]
theorem i320_from_i256_spec (a : hom_poly.kernel.I256) :
    hom_poly.kernel.i320_from_i256 a ⦃ r =>
      i320Canonical r ∧ i320Val r = i256Val a ⦄ := by
  unfold hom_poly.kernel.i320_from_i256
  have hlen : a.limbs.val.length = 4 := by have := a.limbs.property; scalar_tac
  obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
  rw [hbz_call, bind_tc_ok]
  have h0 := array_index_usize_eq a.limbs 0#usize (by scalar_tac)
  have h1 := array_index_usize_eq a.limbs 1#usize (by scalar_tac)
  have h2 := array_index_usize_eq a.limbs 2#usize (by scalar_tac)
  have h3 := array_index_usize_eq a.limbs 3#usize (by scalar_tac)
  have hmag_eq :
      mag5Val (Array.make 5#usize
        [a.limbs.val[(0#usize).val]'(by scalar_tac), a.limbs.val[(1#usize).val]'(by scalar_tac),
         a.limbs.val[(2#usize).val]'(by scalar_tac), a.limbs.val[(3#usize).val]'(by scalar_tac), 0#u64]) =
        mag4Val a.limbs := by
    rw [mag5Val_make5, mag4Val_expand]
    have h0v : (0#u64).val = 0 := rfl
    have hi0 : (0#usize).val = 0 := by scalar_tac
    have hi1 : (1#usize).val = 1 := by scalar_tac
    have hi2 : (2#usize).val = 2 := by scalar_tac
    have hi3 : (3#usize).val = 3 := by scalar_tac
    simp only [h0v, zero_mul, add_zero, hi0, hi1, hi2, hi3]
  cases bz with
  | true =>
    simp only [↓reduceIte, bind_tc_ok]
    change (do
      let i ← Array.index_usize a.limbs 0#usize
      let i1 ← Array.index_usize a.limbs 1#usize
      let i2 ← Array.index_usize a.limbs 2#usize
      let i3 ← Array.index_usize a.limbs 3#usize
      ok ({ negative := false, limbs := Array.make 5#usize [i, i1, i2, i3, 0#u64] } : hom_poly.kernel.I320)) ⦃ _ ⦄
    rw [h0, bind_tc_ok, h1, bind_tc_ok, h2, bind_tc_ok, h3, bind_tc_ok, WP.spec_ok]
    have hzero : mag4Val a.limbs = 0 := hbz_iff.mp rfl
    refine ⟨?_, ?_⟩
    · intro h; cases h
    · unfold i320Val i256Val
      dsimp only
      rw [hmag_eq, hzero]
      simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    change (do
      let i ← Array.index_usize a.limbs 0#usize
      let i1 ← Array.index_usize a.limbs 1#usize
      let i2 ← Array.index_usize a.limbs 2#usize
      let i3 ← Array.index_usize a.limbs 3#usize
      ok ({ negative := a.negative, limbs := Array.make 5#usize [i, i1, i2, i3, 0#u64] } : hom_poly.kernel.I320)) ⦃ _ ⦄
    rw [h0, bind_tc_ok, h1, bind_tc_ok, h2, bind_tc_ok, h3, bind_tc_ok, WP.spec_ok]
    have hnz : mag4Val a.limbs ≠ 0 := by
      intro hz
      have := hbz_iff.mpr hz
      cases this
    refine ⟨?_, ?_⟩
    · intro _; dsimp only; rw [hmag_eq]; exact hnz
    · unfold i320Val i256Val
      dsimp only
      rw [hmag_eq]

/-- Exact total refinement of `hom_poly.kernel.i320_to_i256`. -/
@[step]
theorem i320_to_i256_spec (a : hom_poly.kernel.I320) :
    hom_poly.kernel.i320_to_i256 a ⦃ o =>
      match o with
      | none => True
      | some r => i256Canonical r ∧ i256Val r = i320Val a ⦄ := by
  unfold hom_poly.kernel.i320_to_i256
  have hlen : a.limbs.val.length = 5 := by have := a.limbs.property; scalar_tac
  have h4 := array_index_usize_eq a.limbs 4#usize (by scalar_tac)
  rw [h4, bind_tc_ok]
  set l4 := a.limbs.val[(4#usize).val]'(by scalar_tac)
  by_cases hnz4 : l4 ≠ 0#u64
  · have hb : (l4 != 0#u64) = true := bne_iff_ne.mpr hnz4
    rw [if_pos hb, WP.spec_ok]; trivial
  · push Not at hnz4
    rw [if_neg (by simp [hnz4])]
    have h0 := array_index_usize_eq a.limbs 0#usize (by scalar_tac)
    have h1 := array_index_usize_eq a.limbs 1#usize (by scalar_tac)
    have h2 := array_index_usize_eq a.limbs 2#usize (by scalar_tac)
    have h3 := array_index_usize_eq a.limbs 3#usize (by scalar_tac)
    rw [h0, bind_tc_ok, h1, bind_tc_ok, h2, bind_tc_ok, h3, bind_tc_ok]
    set cand : hom_poly.kernel.I256 :=
      { negative := a.negative,
        limbs := Array.make 4#usize
          [a.limbs.val[(0#usize).val]'(by scalar_tac), a.limbs.val[(1#usize).val]'(by scalar_tac),
           a.limbs.val[(2#usize).val]'(by scalar_tac), a.limbs.val[(3#usize).val]'(by scalar_tac)] }
    obtain ⟨bz, hbz_call, hbz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec cand)
    rw [hbz_call, bind_tc_ok]
    have hmag_eq : mag4Val cand.limbs = mag5Val a.limbs := by
      dsimp only [cand]
      rw [mag4Val_make4, mag5Val_expand]
      have hl4v : (a.limbs.val[4]'(by omega)).val = 0 := by
        have h4eq : (4#usize).val = 4 := by scalar_tac
        have hget : a.limbs.val[4]'(by omega) = l4 := by simp only [l4, h4eq]
        rw [hget, hnz4]; rfl
      rw [hl4v, zero_mul, add_zero]
      rfl
    cases bz with
    | true =>
      simp only [↓reduceIte, WP.spec_ok]
      have hzero4 : mag4Val cand.limbs = 0 := hbz_iff.mp rfl
      have hzero5 : mag5Val a.limbs = 0 := by omega
      refine ⟨i256_zero_canonical, ?_⟩
      unfold i256Val i320Val
      have hz0 : mag4Val hom_poly.kernel.I256_ZERO.limbs = 0 := by
        unfold hom_poly.kernel.I256_ZERO; decide
      have hneg0 : hom_poly.kernel.I256_ZERO.negative = false := by
        unfold hom_poly.kernel.I256_ZERO; rfl
      simp [hz0, hneg0, hzero5]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hnz4' : mag4Val cand.limbs ≠ 0 := by
        intro hz
        have := hbz_iff.mpr hz
        cases this
      refine ⟨Or.inr hnz4', ?_⟩
      unfold i256Val i320Val
      dsimp only [cand]
      rw [hmag_eq]

/-! ## 4. Exact Refinement of `hom_elevate_wide` and `hom_elevate` -/

theorem hom_elevate_wide_loop0_spec
    (p : hom_poly.kernel.HomPoly) (hdeg : p.degree.val ≤ 32)
    (init : Array hom_poly.kernel.I320 33#usize) :
    hom_poly.kernel.hom_elevate_wide_loop0 p init 0#usize ⦃ out =>
      out.1 = p.degree ∧
      ∀ k ≤ p.degree.val,
        i320Canonical (i320At out.2 k) ∧
        i320Val (i320At out.2 k) = i256Val (coeffAt p.coeffs k) ⦄ := by
  unfold hom_poly.kernel.hom_elevate_wide_loop0
  have hlenp : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, i) : Array hom_poly.kernel.I320 33#usize × Usize) => p.degree.val + 1 - i.val)
    (inv := fun ((cur, i) : Array hom_poly.kernel.I320 33#usize × Usize) =>
      i.val ≤ p.degree.val + 1 ∧
      ∀ k < i.val,
        i320Canonical (i320At cur k) ∧
        i320Val (i320At cur k) = i256Val (coeffAt p.coeffs k))
    (post := fun (out : Usize × Array hom_poly.kernel.I320 33#usize) =>
      out.1 = p.degree ∧
      ∀ k ≤ p.degree.val,
        i320Canonical (i320At out.2 k) ∧
        i320Val (i320At out.2 k) = i256Val (coeffAt p.coeffs k))
    _ (init, 0#usize) ?_ ?_
  · rintro ⟨cur, i⟩ ⟨hi_le, hinv⟩
    unfold hom_poly.kernel.hom_elevate_wide_loop0.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hle : i ≤ p.degree
    · rw [if_pos hle]
      have hi_le_deg : i.val ≤ p.degree.val := (UScalar.le_equiv _ _).mp hle
      rw [array_index_usize_eq p.coeffs i (by omega), bind_tc_ok]
      set ci := p.coeffs.val[i.val]'(by omega)
      have hci_eq : coeffAt p.coeffs i.val = ci := coeffAt_eq_getElem p.coeffs (by omega)
      obtain ⟨w, hw_call, hw_can, hw_val⟩ := spec_imp_exists (i320_from_i256_spec ci)
      rw [hw_call, bind_tc_ok]
      obtain ⟨cur1, hupd_call, hupd_set⟩ := array_update_eq cur i w (by omega)
      rw [hupd_call, bind_tc_ok]
      obtain ⟨i1, hi1_call, hi1_val⟩ := spec_imp_exists (usize_add_one_spec i (by scalar_tac))
      rw [hi1_call, bind_tc_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki
        rw [i320At_set_same cur cur1 (by omega) hupd_set, hci_eq]
        exact ⟨hw_can, hw_val⟩
      · rw [i320At_set_ne cur cur1 hki hupd_set]
        exact hinv k (by omega)
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hi_gt : p.degree.val < i.val := by
        have : ¬ i.val ≤ p.degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      exact ⟨rfl, fun k hk => hinv k (by omega)⟩
  · exact ⟨by scalar_tac, fun k hk => by scalar_tac⟩

theorem hom_elevate_wide_loop1_loop0_spec
    (cur next0 : Array hom_poly.kernel.I320 33#usize) (deg : Usize) (hdeg : deg.val < 32)
    (hnext0 : i320At next0 0 = i320At cur 0) :
    hom_poly.kernel.hom_elevate_wide_loop1_loop0 cur deg true next0 1#usize ⦃ out =>
      out.1 = true →
        i320At out.2 0 = i320At cur 0 ∧
        ∀ k, 1 ≤ k → k ≤ deg.val →
          i320Canonical (i320At out.2 k) ∧
          i320Val (i320At out.2 k) = i320Val (i320At cur k) + i320Val (i320At cur (k - 1)) ⦄ := by
  unfold hom_poly.kernel.hom_elevate_wide_loop1_loop0
  have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((ok1, _, k) : Bool × Array hom_poly.kernel.I320 33#usize × Usize) =>
      if ok1 then deg.val + 2 - k.val else 0)
    (inv := fun ((ok1, next, k) : Bool × Array hom_poly.kernel.I320 33#usize × Usize) =>
      1 ≤ k.val ∧ k.val ≤ deg.val + 1 ∧
      (ok1 = true →
        i320At next 0 = i320At cur 0 ∧
        ∀ j, 1 ≤ j → j < k.val →
          i320Canonical (i320At next j) ∧
          i320Val (i320At next j) = i320Val (i320At cur j) + i320Val (i320At cur (j - 1))))
    (post := fun (out : Bool × Array hom_poly.kernel.I320 33#usize) =>
      out.1 = true →
        i320At out.2 0 = i320At cur 0 ∧
        ∀ k, 1 ≤ k → k ≤ deg.val →
          i320Canonical (i320At out.2 k) ∧
          i320Val (i320At out.2 k) = i320Val (i320At cur k) + i320Val (i320At cur (k - 1)))
    _ (true, next0, 1#usize) ?_ ?_
  · rintro ⟨ok1, next, k⟩ ⟨hk1, hk_le, hinv⟩
    unfold hom_poly.kernel.hom_elevate_wide_loop1_loop0.body
    dsimp only
    have hlenn : next.val.length = 33 := by have := next.property; scalar_tac
    by_cases hle : k ≤ deg
    · rw [if_pos hle]
      have hk_le_deg : k.val ≤ deg.val := (UScalar.le_equiv _ _).mp hle
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hn0, hmid⟩ := hinv rfl
        rw [array_index_usize_eq cur k (by omega), bind_tc_ok]
        set ck := cur.val[k.val]'(by omega)
        have hck_eq : i320At cur k.val = ck := i320At_eq_getElem cur (by omega)
        obtain ⟨km1, hsub_call, hkm1_val⟩ := spec_imp_exists (usize_sub_one_spec k (by omega))
        rw [hsub_call, bind_tc_ok]
        rw [array_index_usize_eq cur km1 (by omega), bind_tc_ok]
        set ckm1 := cur.val[km1.val]'(by omega)
        have hckm1_eq : i320At cur (k.val - 1) = ckm1 := by
          have hkm1_eq : km1.val = k.val - 1 := by omega
          rw [← hkm1_eq]
          exact i320At_eq_getElem cur (by omega)
        obtain ⟨o, hadd_call, hadd_post⟩ := spec_imp_exists (i320_add_spec ck ckm1)
        rw [hadd_call, bind_tc_ok]
        obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
        cases o with
        | none =>
          dsimp only
          rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (false, next, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, by omega, fun h => by cases h⟩, by simp; omega⟩
        | some sum =>
          dsimp only
          dsimp only at hadd_post
          obtain ⟨hsum_can, hsum_val⟩ := hadd_post
          obtain ⟨next1, hupd_call, hupd_set⟩ := array_update_eq next k sum (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (true, next1, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, by omega, fun _ => ⟨?_, ?_⟩⟩, by simp; omega⟩
          · rw [i320At_set_ne next next1 (by omega) hupd_set, hn0]
          · intro j hj1 hjk1
            by_cases hjk : j = k.val
            · subst hjk
              rw [i320At_set_same next next1 (by omega) hupd_set, hck_eq, hckm1_eq]
              exact ⟨hsum_can, hsum_val⟩
            · rw [i320At_set_ne next next1 hjk hupd_set]
              exact hmid j hj1 (by omega)
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_gt : deg.val < k.val := by
        have : ¬ k.val ≤ deg.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hn0, hmid⟩ := hinv hok
      exact ⟨hn0, fun j hj1 hjle => hmid j hj1 (by omega)⟩
  · exact ⟨by scalar_tac, by scalar_tac, fun _ => ⟨hnext0, fun j hj1 hjlt => by scalar_tac⟩⟩

theorem hom_elevate_wide_loop1_spec
    (target_degree deg0 : Usize) (htarget : target_degree.val ≤ 32)
    (hdeg0_le : deg0.val ≤ target_degree.val)
    (cur0 : Array hom_poly.kernel.I320 33#usize)
    (f0 : ℕ → ℝ)
    (heval0 : ∀ u : ℝ,
      homEval deg0.val (fun k => (i320Val (i320At cur0 k) : ℝ)) u = homEval deg0.val f0 u) :
    hom_poly.kernel.hom_elevate_wide_loop1 target_degree cur0 deg0 true ⦃ out =>
      out.2 = true →
        ∀ u : ℝ,
          homEval target_degree.val (fun k => (i320Val (i320At out.1 k) : ℝ)) u =
            homEval deg0.val f0 u ⦄ := by
  unfold hom_poly.kernel.hom_elevate_wide_loop1
  refine loop.spec_decr_nat
    (measure := fun ((_, deg, ok1) : Array hom_poly.kernel.I320 33#usize × Usize × Bool) =>
      if ok1 then target_degree.val + 1 - deg.val else 0)
    (inv := fun ((cur, deg, ok1) : Array hom_poly.kernel.I320 33#usize × Usize × Bool) =>
      deg.val ≤ target_degree.val ∧
      (ok1 = true →
        ∀ u : ℝ,
          homEval deg.val (fun k => (i320Val (i320At cur k) : ℝ)) u = homEval deg0.val f0 u))
    (post := fun (out : Array hom_poly.kernel.I320 33#usize × Bool) =>
      out.2 = true →
        ∀ u : ℝ,
          homEval target_degree.val (fun k => (i320Val (i320At out.1 k) : ℝ)) u =
            homEval deg0.val f0 u)
    _ (cur0, deg0, true) ?_ ?_
  · rintro ⟨cur, deg, ok1⟩ ⟨hdeg_le, hinv⟩
    unfold hom_poly.kernel.hom_elevate_wide_loop1.body
    dsimp only
    have hlenc : cur.val.length = 33 := by have := cur.property; scalar_tac
    by_cases hlt : deg < target_degree
    · rw [if_pos hlt]
      have hdeg_lt : deg.val < target_degree.val := (UScalar.lt_equiv _ _).mp hlt
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        have heval_cur := hinv rfl
        rw [array_index_usize_eq cur 0#usize (by scalar_tac), bind_tc_ok]
        set c0 := cur.val[(0#usize).val]'(by scalar_tac)
        have hc0_eq : i320At cur 0 = c0 := by
          have h0v : (0#usize).val = 0 := by scalar_tac
          rw [← h0v]
          exact i320At_eq_getElem cur (by scalar_tac)
        let initNext := Array.repeat 33#usize hom_poly.kernel.I320_ZERO
        have hleni : initNext.val.length = 33 := by have := initNext.property; scalar_tac
        obtain ⟨a0, ha0_call, ha0_set⟩ := array_update_eq initNext 0#usize c0 (by scalar_tac)
        rw [ha0_call, bind_tc_ok]
        have ha0_0 : i320At a0 0 = i320At cur 0 := by
          have h0 : (0#usize).val = 0 := by scalar_tac
          have hset0 : a0.val = initNext.val.set 0 c0 := by simpa [h0] using ha0_set
          rw [i320At_set_same initNext a0 (by omega) hset0, hc0_eq]
        obtain ⟨⟨ok2, next1⟩, hinner_call, hinner_post⟩ :=
          spec_imp_exists (hom_elevate_wide_loop1_loop0_spec cur a0 deg (by omega) ha0_0)
        rw [hinner_call, bind_tc_ok]
        dsimp only at hinner_post
        change (do
          let i1 ← Array.index_usize cur deg
          let i2 ← deg + 1#usize
          let next2 ← Array.update next1 i2 i1
          ok (cont (next2, i2, ok2))) ⦃ _ ⦄
        rw [array_index_usize_eq cur deg (by omega), bind_tc_ok]
        set cdeg := cur.val[deg.val]'(by omega)
        have hcdeg_eq : i320At cur deg.val = cdeg := i320At_eq_getElem cur (by omega)
        obtain ⟨deg1, hdeg1_call, hdeg1_val⟩ :=
          spec_imp_exists (usize_add_one_spec deg (by scalar_tac))
        rw [hdeg1_call, bind_tc_ok]
        have hlenn1 : next1.val.length = 33 := by have := next1.property; scalar_tac
        obtain ⟨next2, hupd_call, hupd_set⟩ := array_update_eq next1 deg1 cdeg (by omega)
        rw [hupd_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hupd_set' : next2.val = next1.val.set (deg.val + 1) cdeg := by
          simpa [hdeg1_val] using hupd_set
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · intro hok2 u
          obtain ⟨hn1_0, hn1_mid⟩ := hinner_post hok2
          rw [hdeg1_val]
          have hcongr :
              homEval (deg.val + 1) (fun k => (i320Val (i320At next2 k) : ℝ)) u =
                homEval (deg.val + 1)
                  (elevateOne deg.val (fun j => (i320Val (i320At cur j) : ℝ))) u := by
            unfold homEval
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_le : k ≤ deg.val + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            dsimp only
            congr 2
            unfold elevateOne
            by_cases hk0 : k = 0
            · subst hk0
              rw [if_pos rfl, i320At_set_ne next1 next2 (by omega) hupd_set', hn1_0]
            · rw [if_neg hk0]
              by_cases hkm : k ≤ deg.val
              · rw [if_pos hkm, i320At_set_ne next1 next2 (by omega) hupd_set']
                rw [(hn1_mid k (by omega) hkm).2]
                push_cast
                rfl
              · rw [if_neg hkm]
                have hkm1 : k = deg.val + 1 := by omega
                rw [if_pos hkm1, hkm1, i320At_set_same next1 next2 (by omega) hupd_set', ← hcdeg_eq]
          rw [hcongr, homEval_elevate_one_eq, heval_cur u]
        · cases ok2 <;> simp <;> omega
    · rw [if_neg hlt, WP.spec_ok]
      dsimp only
      have hdeg_eq : deg.val = target_degree.val := by
        have : ¬ deg.val < target_degree.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      intro hok u
      rw [← hdeg_eq]
      exact hinv hok u
  · exact ⟨hdeg0_le, fun _ => heval0⟩

theorem hom_elevate_wide_spec
    (p : hom_poly.kernel.HomPoly) (target_degree : Usize)
    (hdeg_le : p.degree.val ≤ target_degree.val) (htarget : target_degree.val ≤ 32) :
    hom_poly.kernel.hom_elevate_wide p target_degree ⦃ o =>
      match o with
      | none => True
      | some w =>
        ∀ u : ℝ,
          homEval target_degree.val (fun k => (i320Val (i320At w k) : ℝ)) u =
            homEval p.degree.val (fun k => (i256Val (coeffAt p.coeffs k) : ℝ)) u ⦄ := by
  unfold hom_poly.kernel.hom_elevate_wide
  dsimp only
  obtain ⟨⟨deg0, cur1⟩, hloop0_call, hdeg0_eq, hcur1_spec⟩ :=
    spec_imp_exists (hom_elevate_wide_loop0_spec p (by omega)
      (Array.repeat 33#usize hom_poly.kernel.I320_ZERO))
  rw [hloop0_call, bind_tc_ok]
  dsimp only at hdeg0_eq hcur1_spec
  subst hdeg0_eq
  change (do
    let (cur2, ok1) ← hom_poly.kernel.hom_elevate_wide_loop1 target_degree cur1 p.degree true
    if ok1 then ok (some cur2) else ok none) ⦃ _ ⦄
  have heval0 : ∀ u : ℝ,
      homEval p.degree.val (fun k => (i320Val (i320At cur1 k) : ℝ)) u =
        homEval p.degree.val (fun k => (i256Val (coeffAt p.coeffs k) : ℝ)) u := by
    intro u
    unfold homEval
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ p.degree.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only
    rw [(hcur1_spec k hkle).2]
  obtain ⟨⟨cur2, ok1⟩, hloop1_call, hloop1_post⟩ :=
    spec_imp_exists (hom_elevate_wide_loop1_spec target_degree p.degree htarget hdeg_le cur1
      (fun k => (i256Val (coeffAt p.coeffs k) : ℝ)) heval0)
  rw [hloop1_call, bind_tc_ok]
  dsimp only at hloop1_post
  cases ok1 with
  | true =>
    change ok (some cur2) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact hloop1_post rfl
  | false =>
    change ok (none : Option (Array hom_poly.kernel.I320 33#usize)) ⦃ _ ⦄
    rw [WP.spec_ok]
    trivial

theorem hom_elevate_loop_spec
    (target_degree : Usize) (htarget : target_degree.val ≤ 32)
    (wide : Array hom_poly.kernel.I320 33#usize)
    (init : Array hom_poly.kernel.I256 33#usize)
    (hinit : ∀ j < 33, coeffAt init j = hom_poly.kernel.I256_ZERO) :
    hom_poly.kernel.hom_elevate_loop target_degree wide init true 0#usize ⦃ out =>
      out.2 = true →
        (∀ k ≤ target_degree.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) = i320Val (i320At wide k)) ∧
        (∀ k, target_degree.val < k → k < 33 →
          coeffAt out.1 k = hom_poly.kernel.I256_ZERO) ⦄ := by
  unfold hom_poly.kernel.hom_elevate_loop
  have hlenw : wide.val.length = 33 := by have := wide.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, ok1, k) : Array hom_poly.kernel.I256 33#usize × Bool × Usize) =>
      if ok1 then target_degree.val + 2 - k.val else 0)
    (inv := fun ((a, ok1, k) : Array hom_poly.kernel.I256 33#usize × Bool × Usize) =>
      k.val ≤ target_degree.val + 1 ∧
      (ok1 = true →
        (∀ j < k.val,
          i256Canonical (coeffAt a j) ∧
          i256Val (coeffAt a j) = i320Val (i320At wide j)) ∧
        (∀ j, k.val ≤ j → j < 33 → coeffAt a j = hom_poly.kernel.I256_ZERO)))
    (post := fun (out : Array hom_poly.kernel.I256 33#usize × Bool) =>
      out.2 = true →
        (∀ k ≤ target_degree.val,
          i256Canonical (coeffAt out.1 k) ∧
          i256Val (coeffAt out.1 k) = i320Val (i320At wide k)) ∧
        (∀ k, target_degree.val < k → k < 33 →
          coeffAt out.1 k = hom_poly.kernel.I256_ZERO))
    _ (init, true, 0#usize) ?_ ?_
  · rintro ⟨a, ok1, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_elevate_loop.body
    dsimp only
    have hlena : a.val.length = 33 := by have := a.property; scalar_tac
    by_cases hle : k ≤ target_degree
    · rw [if_pos hle]
      have hk_le_t : k.val ≤ target_degree.val := (UScalar.le_equiv _ _).mp hle
      cases ok1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      | true =>
        simp only [↓reduceIte]
        obtain ⟨hpref, htail⟩ := hinv rfl
        rw [array_index_usize_eq wide k (by omega), bind_tc_ok]
        set wk := wide.val[k.val]'(by omega)
        have hwk_eq : i320At wide k.val = wk := i320At_eq_getElem wide (by omega)
        obtain ⟨o, hto_call, hto_post⟩ := spec_imp_exists (i320_to_i256_spec wk)
        rw [hto_call, bind_tc_ok]
        obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
        cases o with
        | none =>
          dsimp only
          rw [bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (a, false, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, fun h => by cases h⟩, by simp; omega⟩
        | some narrow =>
          dsimp only
          dsimp only at hto_post
          obtain ⟨hn_can, hn_val⟩ := hto_post
          obtain ⟨a2, hupd_call, hupd_set⟩ := array_update_eq a k narrow (by omega)
          rw [hupd_call, bind_tc_ok, bind_tc_ok]
          change (do let k1 ← k + 1#usize; ok (cont (a2, true, k1))) ⦃ _ ⦄
          rw [hk1_call, bind_tc_ok, WP.spec_ok]
          dsimp only
          refine ⟨⟨by omega, fun _ => ⟨?_, ?_⟩⟩, by simp; omega⟩
          · intro j hj
            by_cases hjk : j = k.val
            · subst hjk
              rw [coeffAt_set_same a a2 (by omega) hupd_set, hwk_eq]
              exact ⟨hn_can, hn_val⟩
            · rw [coeffAt_set_ne a a2 hjk hupd_set]
              exact hpref j (by omega)
          · intro j hjk1 hj33
            rw [coeffAt_set_ne a a2 (by omega) hupd_set]
            exact htail j (by omega) hj33
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_gt : target_degree.val < k.val := by
        have : ¬ k.val ≤ target_degree.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      intro hok
      obtain ⟨hpref, htail⟩ := hinv hok
      exact ⟨fun k hk => hpref k (by omega), fun k hkt hk33 => htail k (by omega) hk33⟩
  · exact ⟨by scalar_tac, fun _ => ⟨fun j hj => by scalar_tac, fun j _ hj33 => hinit j hj33⟩⟩

/-- End-to-end Rust-to-`ℝ` polynomial preservation theorem for
    `hom_poly.kernel.hom_elevate`:
    whenever the extracted Rust kernel succeeds (`res.status = HomStatus.Ok`),
    `res.poly.degree = target_degree`, `p.degree ≤ target_degree ≤ 32`, every
    coefficient is canonical, and `res.poly` evaluates identically to `p` at
    EVERY real point `u : ℝ`. -/
theorem hom_elevate_sound_end_to_end
    (p : hom_poly.kernel.HomPoly) (target_degree : Usize)
    (res : hom_poly.kernel.HomPolyResult)
    (hcall : hom_poly.kernel.hom_elevate p target_degree = ok res)
    (hok : res.status = hom_poly.kernel.HomStatus.Ok) :
    p.degree.val ≤ target_degree.val ∧
    target_degree.val ≤ 32 ∧
    res.poly.degree = target_degree ∧
    (∀ k < 33, i256Canonical (polyCoeff res.poly k)) ∧
    (∀ u : ℝ,
      homEval res.poly.degree.val (fun k => (i256Val (polyCoeff res.poly k) : ℝ)) u =
        homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) u) := by
  unfold hom_poly.kernel.hom_elevate at hcall
  obtain ⟨vst, hv_call, hv_post⟩ := spec_imp_exists (validate_hom_poly_spec p)
  rw [hv_call, bind_tc_ok] at hcall
  rw [homStatus_ne_ok_spec vst, bind_tc_ok] at hcall
  cases hv_b : isHomOk vst with
  | false =>
    rw [hv_b] at hcall
    simp only [Bool.not_false, ↓reduceIte] at hcall
    cases hcall
    have hv_ne : vst ≠ hom_poly.kernel.HomStatus.Ok := by
      intro heq
      have ht := (isHomOk_eq_true_iff vst).mpr heq
      rw [hv_b] at ht; cases ht
    exact False.elim (hv_ne hok)
  | true =>
    rw [hv_b] at hcall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    by_cases hlt_deg : target_degree < p.degree
    · rw [if_pos hlt_deg] at hcall
      cases hcall
      cases hok
    · rw [if_neg hlt_deg] at hcall
      have hdeg_le : p.degree.val ≤ target_degree.val := by
        have : ¬ target_degree.val < p.degree.val := fun h => hlt_deg ((UScalar.lt_equiv _ _).mpr h)
        omega
      by_cases hgt_max : target_degree > hom_poly.kernel.HOM_MAX_DEGREE
      · rw [if_pos hgt_max] at hcall
        cases hcall
        cases hok
      · rw [if_neg hgt_max] at hcall
        have hmax_val : hom_poly.kernel.HOM_MAX_DEGREE.val = 32 := by
          unfold hom_poly.kernel.HOM_MAX_DEGREE; scalar_tac
        have htarget_le : target_degree.val ≤ 32 := by
          have : ¬ hom_poly.kernel.HOM_MAX_DEGREE.val < target_degree.val :=
            fun h => hgt_max ((UScalar.lt_equiv _ _).mpr h)
          omega
        obtain ⟨wo, hw_call, hw_post⟩ :=
          spec_imp_exists (hom_elevate_wide_spec p target_degree hdeg_le htarget_le)
        rw [hw_call, bind_tc_ok] at hcall
        cases wo with
        | none =>
          cases hcall; cases hok
        | some wide =>
          dsimp only at hcall hw_post
          have hzero_init : ∀ j < 33, coeffAt hom_poly.kernel.HOM_POLY_ZERO.coeffs j =
              hom_poly.kernel.I256_ZERO := by
            intro j hj33
            have hlen0 : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val.length = 33 := by
              have := hom_poly.kernel.HOM_POLY_ZERO.coeffs.property; scalar_tac
            rw [coeffAt_eq_getElem _ (by omega)]
            have hrep : hom_poly.kernel.HOM_POLY_ZERO.coeffs.val =
                List.replicate 33 hom_poly.kernel.I256_ZERO := by
              unfold hom_poly.kernel.HOM_POLY_ZERO; rfl
            simp only [hrep, List.getElem_replicate]
          obtain ⟨⟨a, ok1⟩, hloop_call, hloop_post⟩ :=
            spec_imp_exists (hom_elevate_loop_spec target_degree htarget_le wide
              hom_poly.kernel.HOM_POLY_ZERO.coeffs hzero_init)
          rw [hloop_call, bind_tc_ok] at hcall
          dsimp only at hcall hloop_post
          cases ok1 with
          | false =>
            change ok ({ status := hom_poly.kernel.HomStatus.WidthLimit, poly := hom_poly.kernel.HOM_POLY_ZERO } : hom_poly.kernel.HomPolyResult) = ok res at hcall
            cases hcall; cases hok
          | true =>
            change ok ({ status := hom_poly.kernel.HomStatus.Ok, poly := { degree := target_degree, coeffs := a } } : hom_poly.kernel.HomPolyResult) = ok res at hcall
            cases hcall
            obtain ⟨hpref, htail⟩ := hloop_post rfl
            refine ⟨hdeg_le, htarget_le, rfl, ?_, ?_⟩
            · intro k hk33
              change i256Canonical (coeffAt a k)
              by_cases hkt : k ≤ target_degree.val
              · exact (hpref k hkt).1
              · rw [htail k (by omega) hk33]
                exact i256_zero_canonical
            · intro u
              have hcongr :
                  homEval target_degree.val (fun k => (i256Val (polyCoeff { degree := target_degree, coeffs := a } k) : ℝ)) u =
                    homEval target_degree.val (fun k => (i320Val (i320At wide k) : ℝ)) u := by
                unfold homEval
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkt : k ≤ target_degree.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                dsimp only
                change (i256Val (coeffAt a k) : ℝ) * u ^ k * (1 - u) ^ (target_degree.val - k) = _
                rw [(hpref k hkt).2]
              rw [hcongr]
              exact hw_post u

/-! ## 5. Exact Refinement of `I256.eq` and `hom_equal` -/

private theorem u64_partialEq_allM_eq :
    ∀ (xs ys : List U64), xs.length = ys.length →
      List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU64.ne x y; ok (¬ b))
        (List.zip xs ys) = ok (decide (xs = ys))
  | [], [], _ => rfl
  | x :: xs, y :: ys, hlen => by
    have hne : core.cmp.PartialEqU64.ne x y = ok (decide (x ≠ y)) := by
      unfold core.cmp.PartialEqU64 liftFun2 core.cmp.impls.PartialEqU64.ne
      simp
    rw [List.zip_cons_cons, List.allM_cons]
    change (do
      let b ← core.cmp.PartialEqU64.ne x y
      if decide (¬ b = true) then
        List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU64.ne x y; ok (¬ b))
          (List.zip xs ys)
      else ok false) = ok (decide (x :: xs = y :: ys))
    rw [hne, bind_tc_ok]
    by_cases hxy : x = y
    · subst hxy
      have hcond : decide (¬ decide (x ≠ x) = true) = true := by simp
      rw [if_pos hcond]
      have htail := u64_partialEq_allM_eq xs ys (by simpa using hlen)
      rw [htail]
      simp [List.cons.injEq]
    · have hcond : decide (¬ decide (x ≠ y) = true) = false := by
        simp [hxy]
      rw [if_neg (by rw [hcond]; decide)]
      have h2 : decide (x :: xs = y :: ys) = false := decide_eq_false (by simp [hxy])
      rw [h2]

theorem partialEqArray_u64_eq_spec {n : Usize} (a b : Array U64 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.length = b.length := by
    simp [Array.length, a.property, b.property]
  rw [if_pos hlen, u64_partialEq_allM_eq a.val b.val (by simp [a.property, b.property])]

theorem i256_ne_false_imp_eq (x y : hom_poly.kernel.I256)
    (h : core.cmp.PartialEq.ne.trait_default
      hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256 x y = ok false) :
    x = y := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  dsimp only [hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256] at h
  unfold hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256.eq at h
  by_cases hneg : x.negative = y.negative
  · rw [if_pos hneg, partialEqArray_u64_eq_spec x.limbs y.limbs, bind_tc_ok] at h
    by_cases hlimbs : x.limbs.val = y.limbs.val
    · have hlimbs' : x.limbs = y.limbs := Subtype.ext hlimbs
      cases x; cases y
      dsimp only at hneg hlimbs'
      subst hneg; subst hlimbs'; rfl
    · have hf : decide (x.limbs.val = y.limbs.val) = false := decide_eq_false hlimbs
      rw [hf] at h
      cases h
  · rw [if_neg hneg, bind_tc_ok] at h
    cases h

theorem hom_equal_loop_spec
    (target : Usize) (htarget : target.val ≤ 32)
    (hp hp1 : hom_poly.kernel.HomPoly) :
    hom_poly.kernel.hom_equal_loop target hp hp1 hom_poly.kernel.HomStatus.Ok 0#usize ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ k ≤ target.val, coeffAt hp.coeffs k = coeffAt hp1.coeffs k ⦄ := by
  unfold hom_poly.kernel.hom_equal_loop
  have hlenp : hp.coeffs.val.length = 33 := by have := hp.coeffs.property; scalar_tac
  have hlenp1 : hp1.coeffs.val.length = 33 := by have := hp1.coeffs.property; scalar_tac
  refine loop.spec_decr_nat
    (measure := fun ((_, k) : hom_poly.kernel.HomStatus × Usize) => target.val + 1 - k.val)
    (inv := fun ((st, k) : hom_poly.kernel.HomStatus × Usize) =>
      k.val ≤ target.val + 1 ∧
      (st = hom_poly.kernel.HomStatus.Ok →
        ∀ j < k.val, coeffAt hp.coeffs j = coeffAt hp1.coeffs j))
    (post := fun (st : hom_poly.kernel.HomStatus) =>
      st = hom_poly.kernel.HomStatus.Ok →
        ∀ k ≤ target.val, coeffAt hp.coeffs k = coeffAt hp1.coeffs k)
    _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
  · rintro ⟨st, k⟩ ⟨hk_le, hinv⟩
    unfold hom_poly.kernel.hom_equal_loop.body
    dsimp only
    by_cases hle : k ≤ target
    · rw [if_pos hle]
      have hk_le_t : k.val ≤ target.val := (UScalar.le_equiv _ _).mp hle
      rw [array_index_usize_eq hp.coeffs k (by omega), bind_tc_ok,
        array_index_usize_eq hp1.coeffs k (by omega), bind_tc_ok]
      set ck := hp.coeffs.val[k.val]'(by omega)
      set ck1 := hp1.coeffs.val[k.val]'(by omega)
      have hck_eq : coeffAt hp.coeffs k.val = ck := coeffAt_eq_getElem hp.coeffs (by omega)
      have hck1_eq : coeffAt hp1.coeffs k.val = ck1 := coeffAt_eq_getElem hp1.coeffs (by omega)
      have hne_exists : ∃ b,
          core.cmp.PartialEq.ne.trait_default
            hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256 ck ck1 = ok b := by
        unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
        dsimp only [hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256]
        unfold hom_poly.kernel.I256.Insts.CoreCmpPartialEqI256.eq
        by_cases hneg : ck.negative = ck1.negative
        · rw [if_pos hneg, partialEqArray_u64_eq_spec ck.limbs ck1.limbs, bind_tc_ok]
          exact ⟨decide (¬ decide (ck.limbs.val = ck1.limbs.val) = true), rfl⟩
        · rw [if_neg hneg, bind_tc_ok]
          exact ⟨true, rfl⟩
      obtain ⟨b, hb_call⟩ := hne_exists
      rw [hb_call, bind_tc_ok]
      obtain ⟨k1, hk1_call, hk1_val⟩ := spec_imp_exists (usize_add_one_spec k (by scalar_tac))
      cases b with
      | true =>
        simp only [↓reduceIte, bind_tc_ok]
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        rw [hk1_call, bind_tc_ok, WP.spec_ok]
        dsimp only
        have hck_eq_ck1 : ck = ck1 := i256_ne_false_imp_eq ck ck1 hb_call
        refine ⟨⟨by omega, fun hok j hj => ?_⟩, by omega⟩
        by_cases hjk : j = k.val
        · subst hjk
          rw [hck_eq, hck1_eq, hck_eq_ck1]
        · exact hinv hok j (by omega)
    · rw [if_neg hle, WP.spec_ok]
      dsimp only
      have hk_gt : target.val < k.val := by
        have : ¬ k.val ≤ target.val := fun h => hle ((UScalar.le_equiv _ _).mpr h)
        omega
      exact fun hok j hj => hinv hok j (by omega)
  · exact ⟨by scalar_tac, fun _ j hj => by scalar_tac⟩

/-- End-to-end Rust-to-`ℝ` polynomial equality theorem for `hom_poly.kernel.hom_equal`:
    whenever the extracted Rust kernel returns `HomStatus.Ok`, the two homogeneous
    Bernstein polynomials `a` and `b` (possibly of different degrees) evaluate
    identically at EVERY real point `u : ℝ`. -/
theorem hom_equal_sound_end_to_end
    (a b : hom_poly.kernel.HomPoly)
    (hcall : hom_poly.kernel.hom_equal a b = ok hom_poly.kernel.HomStatus.Ok)
    (u : ℝ) :
    homEval a.degree.val (fun k => (i256Val (polyCoeff a k) : ℝ)) u =
      homEval b.degree.val (fun k => (i256Val (polyCoeff b k) : ℝ)) u := by
  unfold hom_poly.kernel.hom_equal at hcall
  obtain ⟨va, hva_call, _⟩ := spec_imp_exists (validate_hom_poly_spec a)
  rw [hva_call, bind_tc_ok, homStatus_ne_ok_spec va, bind_tc_ok] at hcall
  cases hva_b : isHomOk va with
  | false =>
    rw [hva_b] at hcall
    simp only [Bool.not_false, ↓reduceIte] at hcall
    cases hcall
    have ht := (isHomOk_eq_true_iff hom_poly.kernel.HomStatus.Ok).mpr rfl
    rw [hva_b] at ht; cases ht
  | true =>
    rw [hva_b] at hcall
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
    obtain ⟨vb, hvb_call, _⟩ := spec_imp_exists (validate_hom_poly_spec b)
    rw [hvb_call, bind_tc_ok, homStatus_ne_ok_spec vb, bind_tc_ok] at hcall
    cases hvb_b : isHomOk vb with
    | false =>
      rw [hvb_b] at hcall
      simp only [Bool.not_false, ↓reduceIte] at hcall
      cases hcall
      have ht := (isHomOk_eq_true_iff hom_poly.kernel.HomStatus.Ok).mpr rfl
      rw [hvb_b] at ht; cases ht
    | true =>
      rw [hvb_b] at hcall
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
      set target : Usize := if a.degree ≥ b.degree then a.degree else b.degree
      have htarget_eq : (if a.degree ≥ b.degree then ok a.degree else ok b.degree) = ok target := by
        by_cases h : a.degree ≥ b.degree <;> simp [target, h]
      rw [htarget_eq, bind_tc_ok] at hcall
      cases hea : hom_poly.kernel.hom_elevate a target with
      | fail e => rw [hea, bind_tc_fail] at hcall; cases hcall
      | div => rw [hea, bind_tc_div] at hcall; cases hcall
      | ok ra =>
        rw [hea, bind_tc_ok, homStatus_ne_ok_spec ra.status, bind_tc_ok] at hcall
        cases hra_b : isHomOk ra.status with
        | false =>
          rw [hra_b] at hcall
          simp only [Bool.not_false, ↓reduceIte, ok.injEq] at hcall
          have ht := (isHomOk_eq_true_iff ra.status).mpr hcall
          rw [hra_b] at ht; cases ht
        | true =>
          rw [hra_b] at hcall
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcall
          have hra_ok : ra.status = hom_poly.kernel.HomStatus.Ok :=
            (isHomOk_eq_true_iff ra.status).mp hra_b
          cases heb : hom_poly.kernel.hom_elevate b target with
          | fail e => rw [heb, bind_tc_fail] at hcall; cases hcall
          | div => rw [heb, bind_tc_div] at hcall; cases hcall
          | ok rb =>
            rw [heb, bind_tc_ok] at hcall
            cases hrb_st : rb.status with
            | Ok =>
              rw [hrb_st] at hcall
              obtain ⟨_, htarget_le, hra_deg, _, hra_eval⟩ :=
                hom_elevate_sound_end_to_end a target ra hea hra_ok
              obtain ⟨_, _, hrb_deg, _, hrb_eval⟩ :=
                hom_elevate_sound_end_to_end b target rb heb hrb_st
              obtain ⟨st_fin, hloop_call, hloop_post⟩ :=
                spec_imp_exists (hom_equal_loop_spec target htarget_le ra.poly rb.poly)
              rw [hloop_call] at hcall
              cases hcall
              have hcoeffs_eq := hloop_post rfl
              rw [← hra_eval u, ← hrb_eval u, hra_deg, hrb_deg]
              unfold homEval
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkt : k ≤ target.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              dsimp only
              change (i256Val (coeffAt ra.poly.coeffs k) : ℝ) * u ^ k * (1 - u) ^ (target.val - k) =
                (i256Val (coeffAt rb.poly.coeffs k) : ℝ) * u ^ k * (1 - u) ^ (target.val - k)
              rw [hcoeffs_eq k hkt]
            | InvalidDegree | InvalidWord | InvalidScale | WidthLimit | SignFailed |
              EqualityFailed | BracketFailed =>
              rw [hrb_st] at hcall; cases hcall

end Navier.HomPolyCapture.I320ElevateEqualRefinement
