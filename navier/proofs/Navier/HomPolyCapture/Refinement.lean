import Mathlib.Tactic
import Navier.HomPolyCapture.Types
import Navier.HomPolyCapture.Funs
import Navier.HomPolyCapture.Soundness

/-!
# Functional Refinement for `NavierHomPolyCapture` (Aeneas -> Continuum `ℝ`)

Bridges the Aeneas-extracted monadic fixed-width Rust kernels in
`Navier.HomPolyCapture.Funs` directly to the continuum soundness theorems in
`Navier.HomPolyCapture.Soundness`, using only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Compositional partial-spec and radix-$2^{64}$ algebra primitives:**
   `bind_normal`, `bind_partial`, `mac_fits`, `mac_preserves_value`.
2. **Direct `@[step]` WP refinement of extracted `I256` kernels:**
   - `i256_mag_is_zero_spec`
   - `i256_is_canonical_spec`
   - `i256_neg_spec`
3. **Direct `@[step]` WP refinement of extracted `HomPoly` checkers:**
   - `validate_hom_poly_spec` (33-slot canonicality + degree-tail zero check)
   - `hom_controls_nonneg_spec` (nonnegative Bernstein controls on `0..=degree`)
   - `hom_controls_positive_spec` (nonnegative controls + strictly positive endpoints)
4. **End-to-end Rust-to-`ℝ` continuum theorems:**
   - `hom_controls_nonneg_sound_end_to_end`
   - `hom_controls_positive_sound_end_to_end`
-/

namespace Navier.HomPolyCapture.Refinement

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness

/-! ## 1. Partial-Spec Combinators & Positional Radix Algebra -/

/-- A normally returning `Result` bind implies both steps returned `ok`. -/
theorem bind_normal {α β : Type} (m : Result α) (k : α → Result β)
    (z : β) (h : (m >>= k) = ok z) :
    ∃ y, m = ok y ∧ k y = ok z := by
  cases m with
  | fail e => cases h
  | div => cases h
  | ok y => exact ⟨y, rfl, h⟩

/-- Compositional acceptance-implication rule over `Result`. -/
theorem bind_partial {α β : Type} (m : Result α) (k : α → Result β)
    (P : α → Prop) (Q : β → Prop)
    (hm : ∀ x, m = ok x → P x)
    (hk : ∀ x, P x → ∀ z, k x = ok z → Q z)
    (z : β) (h : (m >>= k) = ok z) : Q z := by
  obtain ⟨x, hx, hz⟩ := bind_normal m k z h
  exact hk x (hm x hx) z hz

/-- Single-row schoolbook widening multiply-accumulate `a * b + old + carry < base^2`. -/
theorem mac_fits (base a b old carry : ℕ) (hb : 0 < base)
    (ha : a < base) (hm : b < base) (ho : old < base) (hc : carry < base) :
    a * b + old + carry < base ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hab : a * b ≤ d * d :=
    Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hm)
  have hsum : a * b + old + carry ≤ d * d + d + d := by omega
  calc
    a * b + old + carry ≤ d * d + d + d := hsum
    _ < (d + 1) ^ 2 := by nlinarith

/-- Positional value preservation for one multiply-accumulate limb step. -/
theorem mac_preserves_value (base weight pref a b old carry lo hi : ℕ)
    (h : lo + base * hi = a * b + old + carry) :
    pref + weight * lo + (weight * base) * hi =
      pref + weight * (a * b + old + carry) := by
  rw [← h]
  ring

/-! ## 2. Array-Index & Word-View Bridges -/

/-- Default-padded `k`-th coefficient of an extracted `HomPoly`. -/
def polyCoeff (p : hom_poly.kernel.HomPoly) (k : ℕ) : hom_poly.kernel.I256 :=
  p.coeffs.val[k]?.getD hom_poly.kernel.I256_ZERO

theorem array_index_usize_eq {α : Type} {n : Usize} (v : Array α n) (i : Usize)
    (hi : i.val < v.val.length) :
    Array.index_usize v i = ok (v.val[i.val]'hi) := by
  have hspec := Array.index_usize_spec v i (by simpa [Array.length] using hi)
  obtain ⟨x, hcall, hx⟩ := spec_imp_exists hspec
  rw [hcall, hx]

theorem array_index_usize_eq_nat {α : Type} {n : Usize} (v : Array α n) (i : Usize) (k : ℕ)
    (heq : i.val = k) (hk : k < v.val.length) :
    Array.index_usize v i = ok (v.val[k]'hk) := by
  have hi : i.val < v.val.length := heq ▸ hk
  rw [array_index_usize_eq v i hi]
  congr 1
  cases heq
  rfl

theorem polyCoeff_eq_getElem (p : hom_poly.kernel.HomPoly) {k : ℕ} (hk : k < p.coeffs.val.length) :
    polyCoeff p k = p.coeffs.val[k]'hk := by
  simp [polyCoeff, List.getElem?_eq_getElem hk]

theorem mag4Val_eq_getElem (limbs : Array U64 4#usize) :
    mag4Val limbs =
      (limbs.val[0]'(by have := limbs.property; scalar_tac)).val
        + (limbs.val[1]'(by have := limbs.property; scalar_tac)).val * 2 ^ 64
        + (limbs.val[2]'(by have := limbs.property; scalar_tac)).val * 2 ^ 128
        + (limbs.val[3]'(by have := limbs.property; scalar_tac)).val * 2 ^ 192 := by
  have hlen : limbs.val.length = 4 := by have := limbs.property; scalar_tac
  unfold mag4Val
  simp only [List.getElem?_eq_getElem (by omega : 0 < limbs.val.length),
    List.getElem?_eq_getElem (by omega : 1 < limbs.val.length),
    List.getElem?_eq_getElem (by omega : 2 < limbs.val.length),
    List.getElem?_eq_getElem (by omega : 3 < limbs.val.length),
    Option.map_some, Option.getD_some]

theorem i256_zero_mag4Val : mag4Val hom_poly.kernel.I256_ZERO.limbs = 0 := by
  simp [mag4Val, hom_poly.kernel.I256_ZERO, Array.repeat]

theorem i256_zero_canonical : i256Canonical hom_poly.kernel.I256_ZERO := by
  left
  simp [hom_poly.kernel.I256_ZERO]

theorem i256_zero_val : i256Val hom_poly.kernel.I256_ZERO = 0 := by
  simp [i256Val, hom_poly.kernel.I256_ZERO, mag4Val, Array.repeat]

/-- Boolean test matching `HomStatus.Ok`. -/
def isHomOk : hom_poly.kernel.HomStatus → Bool
  | .Ok => true
  | _ => false

theorem isHomOk_eq_true_iff (a : hom_poly.kernel.HomStatus) :
    isHomOk a = true ↔ a = hom_poly.kernel.HomStatus.Ok := by
  cases a <;> simp [isHomOk]

/-- `HomStatus` equality against `HomStatus.Ok`. -/
theorem homStatus_eq_ok_spec (a : hom_poly.kernel.HomStatus) :
    hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq a hom_poly.kernel.HomStatus.Ok =
      ok (isHomOk a) := by
  cases a <;>
    simp [hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus.eq,
      hom_poly.kernel.HomStatus.read_discriminant, isHomOk]

theorem homStatus_ne_ok_spec (a : hom_poly.kernel.HomStatus) :
    core.cmp.PartialEq.ne.trait_default
        hom_poly.kernel.HomStatus.Insts.CoreCmpPartialEqHomStatus a hom_poly.kernel.HomStatus.Ok =
      ok (!isHomOk a) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    homStatus_eq_ok_spec, bind_tc_ok]
  cases a <;> rfl

/-! ## 3. Direct Extracted `I256` Kernel Refinements -/

/-- Exact total refinement of `hom_poly.kernel.i256_mag_is_zero`. -/
@[step]
theorem i256_mag_is_zero_spec (a : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_mag_is_zero a ⦃ b => b = true ↔ mag4Val a.limbs = 0 ⦄ := by
  have hlen : a.limbs.val.length = 4 := by have := a.limbs.property; scalar_tac
  have h0 := array_index_usize_eq_nat a.limbs 0#usize 0 (by scalar_tac) (by omega)
  have h1 := array_index_usize_eq_nat a.limbs 1#usize 1 (by scalar_tac) (by omega)
  have h2 := array_index_usize_eq_nat a.limbs 2#usize 2 (by scalar_tac) (by omega)
  have h3 := array_index_usize_eq_nat a.limbs 3#usize 3 (by scalar_tac) (by omega)
  have hval := mag4Val_eq_getElem a.limbs
  unfold hom_poly.kernel.i256_mag_is_zero
  rw [h0, bind_tc_ok]
  by_cases c0 : a.limbs.val[0]'(by omega) = 0#u64
  · rw [if_pos c0, h1, bind_tc_ok]
    by_cases c1 : a.limbs.val[1]'(by omega) = 0#u64
    · rw [if_pos c1, h2, bind_tc_ok]
      by_cases c2 : a.limbs.val[2]'(by omega) = 0#u64
      · rw [if_pos c2, h3, bind_tc_ok]
        simp only [WP.spec_ok, decide_eq_true_eq]
        have v0 : (a.limbs.val[0]'(by omega)).val = 0 := by simp [c0]
        have v1 : (a.limbs.val[1]'(by omega)).val = 0 := by simp [c1]
        have v2 : (a.limbs.val[2]'(by omega)).val = 0 := by simp [c2]
        constructor
        · intro c3
          have v3 : (a.limbs.val[3]'(by omega)).val = 0 := by simp [c3]
          rw [hval, v0, v1, v2, v3]; norm_num
        · intro hzero
          rw [hval, v0, v1, v2] at hzero
          have v3 : (a.limbs.val[3]'(by omega)).val = 0 := by omega
          exact UScalar.eq_of_val_eq v3
      · rw [if_neg c2]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hzero
        rw [hval] at hzero
        have v2 : (a.limbs.val[2]'(by omega)).val = 0 := by omega
        exact c2 (UScalar.eq_of_val_eq v2)
    · rw [if_neg c1]
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro hzero
      rw [hval] at hzero
      have v1 : (a.limbs.val[1]'(by omega)).val = 0 := by omega
      exact c1 (UScalar.eq_of_val_eq v1)
  · rw [if_neg c0]
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hzero
    rw [hval] at hzero
    have v0 : (a.limbs.val[0]'(by omega)).val = 0 := by omega
    exact c0 (UScalar.eq_of_val_eq v0)

/-- Exact total refinement of `hom_poly.kernel.i256_is_canonical`. -/
@[step]
theorem i256_is_canonical_spec (a : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_is_canonical a ⦃ b => b = true ↔ i256Canonical a ⦄ := by
  unfold hom_poly.kernel.i256_is_canonical
  cases hneg : a.negative with
  | false =>
    simp [WP.spec_ok, i256Canonical, hneg]
  | true =>
    obtain ⟨bz, hcall, hbz⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
    simp only [↓reduceIte, hcall, bind_tc_ok, WP.spec_ok, decide_eq_true_eq, i256Canonical, hneg,
      Bool.true_eq_false, false_or]
    constructor
    · intro hne hzero
      exact hne (hbz.mpr hzero)
    · intro hnz hbt
      exact hnz (hbz.mp hbt)

/-- Exact total refinement of `hom_poly.kernel.i256_neg`: preserves canonicality and negates `i256Val`. -/
@[step]
theorem i256_neg_spec (a : hom_poly.kernel.I256) :
    hom_poly.kernel.i256_neg a ⦃ out => i256Canonical out ∧ i256Val out = -i256Val a ⦄ := by
  unfold hom_poly.kernel.i256_neg
  obtain ⟨bz, hcall, hbz⟩ := spec_imp_exists (i256_mag_is_zero_spec a)
  rw [hcall, bind_tc_ok]
  cases bz with
  | true =>
    have hzero : mag4Val a.limbs = 0 := hbz.mp rfl
    simp only [↓reduceIte, WP.spec_ok]
    refine ⟨i256_zero_canonical, ?_⟩
    rw [i256_zero_val]
    unfold i256Val
    cases a.negative <;> simp [hzero]
  | false =>
    have hnz : mag4Val a.limbs ≠ 0 := by
      intro hz
      have := hbz.mpr hz
      cases this
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨Or.inr hnz, ?_⟩
    unfold i256Val
    cases a.negative <;> simp

/-! ## 4. Direct Extracted `HomPoly` Loop Refinements (`loop.spec_decr_nat`) -/

/-- Exact total loop refinement of `hom_poly.kernel.validate_hom_poly`. -/
@[step]
theorem validate_hom_poly_spec (p : hom_poly.kernel.HomPoly) :
    hom_poly.kernel.validate_hom_poly p ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        p.degree.val ≤ 32
        ∧ (∀ k < 33, i256Canonical (polyCoeff p k))
        ∧ (∀ k, p.degree.val < k → k < 33 → mag4Val (polyCoeff p k).limbs = 0) ⦄ := by
  unfold hom_poly.kernel.validate_hom_poly
  by_cases hdeg : p.degree > hom_poly.kernel.HOM_MAX_DEGREE
  · rw [if_pos hdeg]
    simp [WP.spec_ok]
  · rw [if_neg hdeg]
    have hdeg_le : p.degree.val ≤ 32 := by
      have : ¬ (32 < p.degree.val) := by
        intro hlt
        apply hdeg
        exact (UScalar.lt_equiv _ _).mpr (by simpa [hom_poly.kernel.HOM_MAX_DEGREE] using hlt)
      omega
    have hlen : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
    unfold hom_poly.kernel.validate_hom_poly_loop
    refine loop.spec_decr_nat
      (measure := fun s => 33 - s.2.val)
      (inv := fun s =>
        s.2.val ≤ 33
        ∧ (s.1 = hom_poly.kernel.HomStatus.Ok →
            (∀ k < s.2.val, i256Canonical (polyCoeff p k))
            ∧ (∀ k, p.degree.val < k → k < s.2.val → mag4Val (polyCoeff p k).limbs = 0)))
      (post := fun st =>
        st = hom_poly.kernel.HomStatus.Ok →
          p.degree.val ≤ 32
          ∧ (∀ k < 33, i256Canonical (polyCoeff p k))
          ∧ (∀ k, p.degree.val < k → k < 33 → mag4Val (polyCoeff p k).limbs = 0))
      _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
    · rintro ⟨status, idx⟩ ⟨hidx_le, hinv⟩
      dsimp only at hidx_le hinv ⊢
      unfold hom_poly.kernel.validate_hom_poly_loop.body
      have hslots : hom_poly.kernel.HOM_COEFF_SLOTS = ok 33#usize := by
        unfold hom_poly.kernel.HOM_COEFF_SLOTS hom_poly.kernel.HOM_MAX_DEGREE
        have hadd : (32#usize + 1#usize : Result Usize) = ok 33#usize := by
          obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Usize.add_spec (x := 32#usize) (y := 1#usize) (by scalar_tac))
          have hreq : r = 33#usize := UScalar.eq_of_val_eq (by simpa using hrv)
          simpa [hreq] using hr
        exact hadd
      rw [hslots, bind_tc_ok]
      by_cases hlt : idx < 33#usize
      · rw [if_pos hlt]
        have hidx_lt : idx.val < 33 := (UScalar.lt_equiv _ _).mp hlt
        rw [homStatus_eq_ok_spec, bind_tc_ok]
        obtain ⟨next, hnext_call, hnext_val⟩ :=
          spec_imp_exists (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        have hnext_eq : next.val = idx.val + 1 := by simpa using hnext_val
        cases hst : isHomOk status with
        | true =>
          have hst_ok : status = hom_poly.kernel.HomStatus.Ok :=
            (isHomOk_eq_true_iff status).mp hst
          simp only [↓reduceIte]
          have hget := array_index_usize_eq p.coeffs idx (by omega)
          rw [hget, bind_tc_ok]
          set c := p.coeffs.val[idx.val]'(by omega)
          have hc_eq : polyCoeff p idx.val = c := polyCoeff_eq_getElem p (by omega)
          obtain ⟨bcan, hcan_call, hcan_iff⟩ := spec_imp_exists (i256_is_canonical_spec c)
          rw [hcan_call, bind_tc_ok]
          cases bcan with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
            refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
          | true =>
            have hc_can : i256Canonical c := hcan_iff.mp rfl
            simp only [↓reduceIte]
            by_cases hgt : idx > p.degree
            · rw [if_pos hgt]
              obtain ⟨bz, hz_call, hz_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c)
              rw [hz_call, bind_tc_ok]
              cases bz with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
                refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
              | true =>
                have hc_zero : mag4Val c.limbs = 0 := hz_iff.mp rfl
                simp only [↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
                refine ⟨⟨by omega, ?_⟩, by omega⟩
                intro _
                obtain ⟨hprev_can, hprev_zero⟩ := hinv hst_ok
                refine ⟨?_, ?_⟩
                · intro k hk
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < idx.val + 1)) with hkl | rfl
                  · exact hprev_can k hkl
                  · rw [hc_eq]; exact hc_can
                · intro k hkd hk
                  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < idx.val + 1)) with hkl | rfl
                  · exact hprev_zero k hkd hkl
                  · rw [hc_eq]; exact hc_zero
            · rw [if_neg hgt]
              have hle_deg : idx.val ≤ p.degree.val := by
                have : ¬ (p.degree.val < idx.val) := fun h => hgt ((UScalar.lt_equiv _ _).mpr h)
                omega
              simp only [bind_tc_ok, hnext_call, WP.spec_ok]
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              intro _
              obtain ⟨hprev_can, hprev_zero⟩ := hinv hst_ok
              refine ⟨?_, ?_⟩
              · intro k hk
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < idx.val + 1)) with hkl | rfl
                · exact hprev_can k hkl
                · rw [hc_eq]; exact hc_can
              · intro k hkd hk
                have hkl : k < idx.val := by omega
                exact hprev_zero k hkd hkl
        | false =>
          have hst_ne : status ≠ hom_poly.kernel.HomStatus.Ok := fun h => by
            rw [(isHomOk_eq_true_iff status).mpr h] at hst; cases hst
          simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
          refine ⟨⟨by omega, fun h => absurd h hst_ne⟩, by omega⟩
      · rw [if_neg hlt]
        have hidx_eq : idx.val = 33 := by
          have : ¬ (idx.val < 33) := fun h => hlt ((UScalar.lt_equiv _ _).mpr (by scalar_tac))
          omega
        simp only [WP.spec_ok]
        intro hok
        obtain ⟨hcan_all, hzero_all⟩ := hinv hok
        exact ⟨hdeg_le, by simpa [hidx_eq] using hcan_all, by simpa [hidx_eq] using hzero_all⟩
    · refine ⟨by scalar_tac, ?_⟩
      intro _
      exact ⟨fun k hk => by scalar_tac, fun k _ hk => by scalar_tac⟩

/-- Exact total loop refinement of `hom_poly.kernel.hom_controls_nonneg`. -/
@[step]
theorem hom_controls_nonneg_spec (p : hom_poly.kernel.HomPoly) :
    hom_poly.kernel.hom_controls_nonneg p ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        p.degree.val ≤ 32 ∧ (∀ k ≤ p.degree.val, 0 ≤ i256Val (polyCoeff p k)) ⦄ := by
  unfold hom_poly.kernel.hom_controls_nonneg
  obtain ⟨valid, hvalid_call, hvalid_post⟩ := spec_imp_exists (validate_hom_poly_spec p)
  rw [hvalid_call, bind_tc_ok, homStatus_ne_ok_spec, bind_tc_ok]
  cases hv : isHomOk valid with
  | true =>
    have hv_ok : valid = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff valid).mp hv
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hdeg_le, hcan_all, _⟩ := hvalid_post hv_ok
    have hlen : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
    unfold hom_poly.kernel.hom_controls_nonneg_loop
    refine loop.spec_decr_nat
      (measure := fun s => p.degree.val + 1 - s.2.val)
      (inv := fun s =>
        s.2.val ≤ p.degree.val + 1
        ∧ (s.1 = hom_poly.kernel.HomStatus.Ok →
            ∀ k < s.2.val, 0 ≤ i256Val (polyCoeff p k)))
      (post := fun st =>
        st = hom_poly.kernel.HomStatus.Ok →
          p.degree.val ≤ 32 ∧ (∀ k ≤ p.degree.val, 0 ≤ i256Val (polyCoeff p k)))
      _ (hom_poly.kernel.HomStatus.Ok, 0#usize) ?_ ?_
    · rintro ⟨status, idx⟩ ⟨hidx_le, hinv⟩
      dsimp only at hidx_le hinv ⊢
      unfold hom_poly.kernel.hom_controls_nonneg_loop.body
      by_cases hle : idx ≤ p.degree
      · rw [if_pos hle]
        have hidx_le_deg : idx.val ≤ p.degree.val := (UScalar.le_equiv _ _).mp hle
        have hget := array_index_usize_eq p.coeffs idx (by omega)
        rw [hget, bind_tc_ok]
        set c := p.coeffs.val[idx.val]'(by omega)
        have hc_eq : polyCoeff p idx.val = c := polyCoeff_eq_getElem p (by omega)
        obtain ⟨next, hnext_call, hnext_val⟩ :=
          spec_imp_exists (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        have hnext_eq : next.val = idx.val + 1 := by simpa using hnext_val
        cases hneg : c.negative with
        | true =>
          simp only [↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
          refine ⟨⟨by omega, fun h => by cases h⟩, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, hnext_call, WP.spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro hst k hk
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < idx.val + 1)) with hkl | rfl
          · exact hinv hst k hkl
          · rw [hc_eq]
            have hc_can : i256Canonical c := by
              rw [← hc_eq]; exact hcan_all idx.val (by omega)
            exact (i256Val_nonneg_iff hc_can).mp hneg
      · rw [if_neg hle]
        have hidx_eq : idx.val = p.degree.val + 1 := by
          have : ¬ (idx.val ≤ p.degree.val) := fun h => hle ((UScalar.le_equiv _ _).mpr h)
          omega
        simp only [WP.spec_ok]
        intro hok
        refine ⟨hdeg_le, ?_⟩
        intro k hk
        exact hinv hok k (by omega)
    · exact ⟨by scalar_tac, fun _ k hk => by scalar_tac⟩
  | false =>
    have hv_ne : valid ≠ hom_poly.kernel.HomStatus.Ok := fun h => by
      rw [(isHomOk_eq_true_iff valid).mpr h] at hv; cases hv
    simp only [Bool.not_false, ↓reduceIte, WP.spec_ok]
    intro h
    exact absurd h hv_ne

/-- Exact total refinement of `hom_poly.kernel.hom_controls_positive`. -/
@[step]
theorem hom_controls_positive_spec (p : hom_poly.kernel.HomPoly) :
    hom_poly.kernel.hom_controls_positive p ⦃ st =>
      st = hom_poly.kernel.HomStatus.Ok →
        p.degree.val ≤ 32
        ∧ (∀ k ≤ p.degree.val, 0 ≤ i256Val (polyCoeff p k))
        ∧ 0 < i256Val (polyCoeff p 0)
        ∧ 0 < i256Val (polyCoeff p p.degree.val) ⦄ := by
  unfold hom_poly.kernel.hom_controls_positive
  obtain ⟨nonneg, hnn_call, hnn_post⟩ := spec_imp_exists (hom_controls_nonneg_spec p)
  rw [hnn_call, bind_tc_ok, homStatus_ne_ok_spec, bind_tc_ok]
  cases hnn : isHomOk nonneg with
  | true =>
    have hnn_ok : nonneg = hom_poly.kernel.HomStatus.Ok := (isHomOk_eq_true_iff nonneg).mp hnn
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hdeg_le, hall_nn⟩ := hnn_post hnn_ok
    have hlen : p.coeffs.val.length = 33 := by have := p.coeffs.property; scalar_tac
    have hget0 := array_index_usize_eq_nat p.coeffs 0#usize 0 (by scalar_tac) (by omega)
    rw [hget0, bind_tc_ok]
    set c0 := p.coeffs.val[0]'(by omega)
    have hc0_eq : polyCoeff p 0 = c0 := polyCoeff_eq_getElem p (by omega)
    obtain ⟨bz0, hz0_call, hz0_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec c0)
    rw [hz0_call, bind_tc_ok]
    cases bz0 with
    | true =>
      simp [WP.spec_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hgetm := array_index_usize_eq p.coeffs p.degree (by omega)
      rw [hgetm, bind_tc_ok]
      set cm := p.coeffs.val[p.degree.val]'(by omega)
      have hcm_eq : polyCoeff p p.degree.val = cm := polyCoeff_eq_getElem p (by omega)
      obtain ⟨bzm, hzm_call, hzm_iff⟩ := spec_imp_exists (i256_mag_is_zero_spec cm)
      rw [hzm_call, bind_tc_ok]
      cases bzm with
      | true =>
        simp [WP.spec_ok]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        intro _
        have hnz0 : mag4Val c0.limbs ≠ 0 := fun hz => by
          have := hz0_iff.mpr hz; cases this
        have hnzm : mag4Val cm.limbs ≠ 0 := fun hz => by
          have := hzm_iff.mpr hz; cases this
        have hnn0 : 0 ≤ i256Val c0 := by rw [← hc0_eq]; exact hall_nn 0 (Nat.zero_le _)
        have hnnm : 0 ≤ i256Val cm := by rw [← hcm_eq]; exact hall_nn p.degree.val (le_refl _)
        have hpos0 : 0 < i256Val c0 := by
          unfold i256Val at hnn0 ⊢
          cases hc0n : c0.negative <;> simp [hc0n] at hnn0 ⊢ <;> omega
        have hposm : 0 < i256Val cm := by
          unfold i256Val at hnnm ⊢
          cases hcmn : cm.negative <;> simp [hcmn] at hnnm ⊢ <;> omega
        exact ⟨hdeg_le, hall_nn, by rw [hc0_eq]; exact hpos0, by rw [hcm_eq]; exact hposm⟩
  | false =>
    have hnn_ne : nonneg ≠ hom_poly.kernel.HomStatus.Ok := fun h => by
      rw [(isHomOk_eq_true_iff nonneg).mpr h] at hnn; cases hnn
    simp only [Bool.not_false, ↓reduceIte, WP.spec_ok]
    intro h
    exact absurd h hnn_ne

/-! ## 5. End-to-End Rust-to-`ℝ` Continuum Soundness Theorems -/

/-- **End-to-end Rust-to-`ℝ` nonnegativity theorem:** whenever the Aeneas-extracted
`hom_poly.kernel.hom_controls_nonneg p` returns `ok HomStatus.Ok`, the homogeneous
Bernstein polynomial represented by `p` is nonnegative everywhere on `[0, 1]`. -/
theorem hom_controls_nonneg_sound_end_to_end (p : hom_poly.kernel.HomPoly)
    (h_ok : hom_poly.kernel.hom_controls_nonneg p = ok hom_poly.kernel.HomStatus.Ok)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) u := by
  obtain ⟨st, hcall, hpost⟩ := spec_imp_exists (hom_controls_nonneg_spec p)
  have hst : st = hom_poly.kernel.HomStatus.Ok := by
    have : ok st = ok hom_poly.kernel.HomStatus.Ok := hcall.symm.trans h_ok
    exact Result.ok.inj this
  obtain ⟨_, hall_nn⟩ := hpost hst
  exact homEval_nonneg_of_controls_nonneg hu0 hu1 (fun k hk => by exact_mod_cast hall_nn k hk)

/-- **End-to-end Rust-to-`ℝ` strict positivity theorem:** whenever the Aeneas-extracted
`hom_poly.kernel.hom_controls_positive p` returns `ok HomStatus.Ok`, the homogeneous
Bernstein polynomial represented by `p` is strictly positive everywhere on `[0, 1]`. -/
theorem hom_controls_positive_sound_end_to_end (p : hom_poly.kernel.HomPoly)
    (h_ok : hom_poly.kernel.hom_controls_positive p = ok hom_poly.kernel.HomStatus.Ok)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < homEval p.degree.val (fun k => (i256Val (polyCoeff p k) : ℝ)) u := by
  obtain ⟨st, hcall, hpost⟩ := spec_imp_exists (hom_controls_positive_spec p)
  have hst : st = hom_poly.kernel.HomStatus.Ok := by
    have : ok st = ok hom_poly.kernel.HomStatus.Ok := hcall.symm.trans h_ok
    exact Result.ok.inj this
  obtain ⟨_, hall_nn, hpos0, hposm⟩ := hpost hst
  exact homEval_pos_of_controls_pos hu0 hu1
    (fun k hk => by exact_mod_cast hall_nn k hk)
    (by exact_mod_cast hpos0)
    (by exact_mod_cast hposm)

end Navier.HomPolyCapture.Refinement
