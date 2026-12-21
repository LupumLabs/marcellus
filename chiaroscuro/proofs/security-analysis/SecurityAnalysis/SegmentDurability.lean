/-
  Machine-checked proofs of Ch. 38 segment earnings durability, temporary vs.
  permanent profit conservation, Freeport Sulphur royalty drag compression,
  Calumet & Hecla finite-life exhaustion, and Interborough masked-deficit
  senior-charge traps (Graham and Dodd, Security Analysis, Ch. 38, pp. 487-495).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.BookTaxDivergence

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.book_tax_divergence
open SecurityAnalysis.Generated.segment_durability

namespace SecurityAnalysis

private theorem sd_ok_wp {α : Type} {x : α} {P : α → Prop} (h : P x) : ok x ⦃ P ⦄ := by
  rw [WP.spec_ok]; exact h

private theorem sd_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) : m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]; exact himp x hx_prop

private theorem sd_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem sd_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem sd_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem sd_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem sd_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem sd_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem sd_usize_add1_wp (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    (a + 1#usize) ⦃ z => z.val = a.val + 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hmax : UScalar.max UScalarTy.Usize = Usize.max := by scalar_tac
  have hspec := UScalar.add_spec (x := a) (y := 1#usize) (by omega)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; rw [h1] at hz_val; exact hz_val

private theorem sd_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem sd_slice_index (segments : Slice KernelOperatingSegment) (idx : Std.Usize)
    (hlt : idx.val < segments.length) :
    Slice.index_usize segments idx ⦃ s => segments.val[idx.val]? = some s ⦄ := by
  have hspec := Slice.index_usize_spec segments idx hlt
  obtain ⟨s, hs_eq, hs_val⟩ := WP.spec_imp_exists hspec
  rw [hs_eq, WP.spec_ok]
  have hlen : idx.val < segments.val.length := hlt
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some hs_val.symm

private theorem sd_try_ok_wp {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Continue v ⦄ := rfl

private theorem sd_try_err_wp {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) ⦄ := rfl

private theorem sd_i128_gt_zero_iff (x : Std.I128) : x > 0#i128 ↔ 0 < x.val := by
  constructor <;> intro h <;> scalar_tac

private theorem sd_i128_ge_zero_iff (x : Std.I128) : x >= 0#i128 ↔ 0 ≤ x.val := by
  constructor <;> intro h <;> scalar_tac

private theorem sd_i128_lt_zero_iff (x : Std.I128) : x < 0#i128 ↔ x.val < 0 := by
  constructor <;> intro h <;> scalar_tac

private theorem sd_ite_ok_wp {α : Type} {P : Prop} [Decidable P] {a b : α} {Q : α → Prop}
    (ha : P → Q a) (hb : ¬P → Q b) :
    (if P then ok a else ok b) ⦃ Q ⦄ := by
  by_cases h : P
  · rw [if_pos h, WP.spec_ok]; exact ha h
  · rw [if_neg h, WP.spec_ok]; exact hb h

private theorem sd_u256_zero : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; simp

/-! ### Domain definitions for operating segments and prefix sums -/

/-- Default zero operating segment for total out-of-bounds indexing. -/
def sdZeroSegment : KernelOperatingSegment :=
  { current_operating_profit := 0#i128,
    durability := KernelSegmentDurabilityKind.Permanent,
    royalty_share_num := 0#u128,
    royalty_share_den := 1#u128,
    contractual_profit_cap := none }

/-- Operating segment at index `k` (or `sdZeroSegment` if out of bounds). -/
def sdSegAt (segments : Slice KernelOperatingSegment) (k : ℕ) : KernelOperatingSegment :=
  (segments.val[k]?).getD sdZeroSegment

/-- Pre-royalty permanent profit contribution of one operating segment. -/
def sdSegPermPre (s : KernelOperatingSegment) : ℤ :=
  match s.durability with
  | KernelSegmentDurabilityKind.Permanent =>
      match s.contractual_profit_cap with
      | none => s.current_operating_profit.val
      | some cap =>
          if 0 < s.current_operating_profit.val ∧ (cap.val : ℤ) < s.current_operating_profit.val
          then (cap.val : ℤ)
          else s.current_operating_profit.val
  | KernelSegmentDurabilityKind.FiniteLife _ => 0
  | KernelSegmentDurabilityKind.Nonrecurring => 0

/-- Exact rational royalty drag for one operating segment. -/
def sdSegRoyaltyDragQ (s : KernelOperatingSegment) : ℚ :=
  match s.durability with
  | KernelSegmentDurabilityKind.Permanent =>
      if 0 < sdSegPermPre s then
        ((sdSegPermPre s : ℚ) * (s.royalty_share_num.val : ℚ)) / (s.royalty_share_den.val : ℚ)
      else 0
  | KernelSegmentDurabilityKind.FiniteLife _ => 0
  | KernelSegmentDurabilityKind.Nonrecurring => 0

/-- Finite-life cumulative runoff profit `max(0, profit) * remaining_periods` for one segment. -/
def sdSegFiniteRunoff (s : KernelOperatingSegment) : ℕ :=
  match s.durability with
  | KernelSegmentDurabilityKind.FiniteLife rem =>
      if 0 < s.current_operating_profit.val then s.current_operating_profit.val.natAbs * rem.val
      else 0
  | KernelSegmentDurabilityKind.Permanent => 0
  | KernelSegmentDurabilityKind.Nonrecurring => 0

/-- Indicator `1` if a segment is permanent, `0` otherwise. -/
def sdSegIsPermanent (s : KernelOperatingSegment) : ℕ :=
  match s.durability with
  | KernelSegmentDurabilityKind.Permanent => 1
  | KernelSegmentDurabilityKind.FiniteLife _ => 0
  | KernelSegmentDurabilityKind.Nonrecurring => 0

/-- Indicator `1` if a segment is finite-life or nonrecurring, `0` if permanent. -/
def sdSegIsExpiring (s : KernelOperatingSegment) : ℕ :=
  match s.durability with
  | KernelSegmentDurabilityKind.Permanent => 0
  | KernelSegmentDurabilityKind.FiniteLife _ => 1
  | KernelSegmentDurabilityKind.Nonrecurring => 1

/-- Prefix count of permanent segments over the first `k` segments. -/
def sdPermCount (segments : Slice KernelOperatingSegment) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sdPermCount segments k + sdSegIsPermanent (sdSegAt segments k)

/-- Prefix count of expiring or nonrecurring segments over the first `k` segments. -/
def sdExpCount (segments : Slice KernelOperatingSegment) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sdExpCount segments k + sdSegIsExpiring (sdSegAt segments k)

/-- Prefix sum of reported operating profit over the first `k` segments. -/
def sdReportedSum (segments : Slice KernelOperatingSegment) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sdReportedSum segments k + (sdSegAt segments k).current_operating_profit.val

/-- Prefix sum of permanent pre-royalty profit over the first `k` segments. -/
def sdPermPreSum (segments : Slice KernelOperatingSegment) : ℕ → ℤ
  | 0 => 0
  | k + 1 => sdPermPreSum segments k + sdSegPermPre (sdSegAt segments k)

/-- Prefix sum of exact rational royalty drag over the first `k` segments. -/
def sdRoyaltyDragSumQ (segments : Slice KernelOperatingSegment) : ℕ → ℚ
  | 0 => 0
  | k + 1 => sdRoyaltyDragSumQ segments k + sdSegRoyaltyDragQ (sdSegAt segments k)

/-- Prefix sum of finite-life runoff profit over the first `k` segments. -/
def sdFiniteRunoffSum (segments : Slice KernelOperatingSegment) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sdFiniteRunoffSum segments k + sdSegFiniteRunoff (sdSegAt segments k)

private theorem sd_counts_sum (segments : Slice KernelOperatingSegment) :
    ∀ k, sdPermCount segments k + sdExpCount segments k = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sdPermCount, sdExpCount]
    have h1 : sdSegIsPermanent (sdSegAt segments k) + sdSegIsExpiring (sdSegAt segments k) = 1 := by
      unfold sdSegIsPermanent sdSegIsExpiring
      cases (sdSegAt segments k).durability <;> rfl
    omega

/-! ### Helper function specifications -/

private theorem sd_validate_segments_loop_aux
    (segments : Slice KernelOperatingSegment) (hlen : segments.length ≤ 32) :
    ∀ (rem : ℕ) (i : Std.Usize),
      i.val + rem = segments.length →
      (∀ j < i.val, 0 < (sdSegAt segments j).royalty_share_den.val ∧
        (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val) →
      segment_durability.validate_segments_loop segments i ⦃ res =>
        match res with
        | core.result.Result.Ok () =>
            ∀ j < segments.length, 0 < (sdSegAt segments j).royalty_share_den.val ∧
              (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
        | core.result.Result.Err (SegmentDurabilityKernelError.InvalidRoyaltyShare idx) =>
            idx.val < segments.length ∧
            ((sdSegAt segments idx.val).royalty_share_den.val = 0 ∨
              (sdSegAt segments idx.val).royalty_share_den.val <
                (sdSegAt segments idx.val).royalty_share_num.val) ∧
            ∀ j < idx.val, 0 < (sdSegAt segments j).royalty_share_den.val ∧
              (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
        | core.result.Result.Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum hprev
    unfold segment_durability.validate_segments_loop; rw [loop]
    have hnot : ¬(i < Slice.len segments) := by
      have : (Slice.len segments).val = segments.length := by scalar_tac
      scalar_tac
    have hbody : segment_durability.validate_segments_loop.body segments i =
        ok (done (core.result.Result.Ok ())) := by
      unfold segment_durability.validate_segments_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ rem ih =>
    intro i hsum hprev
    unfold segment_durability.validate_segments_loop; rw [loop]
    have hlt_len : i.val < segments.length := by omega
    have hlt : i < Slice.len segments := by
      have : (Slice.len segments).val = segments.length := by scalar_tac
      scalar_tac
    have husize : 64 ≤ Usize.max := by scalar_tac
    have hbody_spec : segment_durability.validate_segments_loop.body segments i ⦃ cf =>
        match cf with
        | done (core.result.Result.Err (SegmentDurabilityKernelError.InvalidRoyaltyShare idx)) =>
            idx.val < segments.length ∧
            ((sdSegAt segments idx.val).royalty_share_den.val = 0 ∨
              (sdSegAt segments idx.val).royalty_share_den.val <
                (sdSegAt segments idx.val).royalty_share_num.val) ∧
            ∀ j < idx.val, 0 < (sdSegAt segments j).royalty_share_den.val ∧
              (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
        | done _ => False
        | cont i2 =>
            i2.val = i.val + 1 ∧
            ∀ j < i2.val, 0 < (sdSegAt segments j).royalty_share_den.val ∧
              (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val ⦄ := by
      unfold segment_durability.validate_segments_loop.body; simp only [hlt, ↓reduceIte]
      apply sd_bind_wp (sd_slice_index segments i hlt_len); intro s hs_mem
      have hs_at : sdSegAt segments i.val = s := by unfold sdSegAt; rw [hs_mem]; rfl
      by_cases hden0 : s.royalty_share_den = 0#u128
      · rw [if_pos hden0, WP.spec_ok]
        exact ⟨hlt_len, Or.inl (by rw [hs_at]; exact sd_u128_val_zero hden0), hprev⟩
      · rw [if_neg hden0]
        have hden_pos : 0 < s.royalty_share_den.val := sd_u128_pos hden0
        by_cases hgt : s.royalty_share_num > s.royalty_share_den
        · rw [if_pos hgt, WP.spec_ok]
          have hgt_n : s.royalty_share_den.val < s.royalty_share_num.val := by scalar_tac
          exact ⟨hlt_len, Or.inr (by rw [hs_at]; exact hgt_n), hprev⟩
        · rw [if_neg hgt]
          have hle_n : s.royalty_share_num.val ≤ s.royalty_share_den.val := by scalar_tac
          apply sd_bind_wp (sd_usize_add1_wp i (by omega)); intro i2 hi2
          simp only [WP.spec_ok]
          refine ⟨hi2, ?_⟩
          intro j hj
          by_cases hji : j < i.val
          · exact hprev j hji
          · have hjeq : j = i.val := by omega
            rw [hjeq, hs_at]; exact ⟨hden_pos, hle_n⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | InvalidRoyaltyShare idx => exact hcf
        | EmptySegments => exact False.elim hcf
        | TooManySegments => exact False.elim hcf
        | ZeroCommonShares => exact False.elim hcf
        | Overflow => exact False.elim hcf
    | cont i2 =>
      dsimp only
      have hrec := ih i2 (by omega) hcf.2
      unfold segment_durability.validate_segments_loop at hrec
      exact hrec

private theorem sd_div_rational_i128_by_u128_spec (r : RationalI128) (d : Std.U128) :
    segment_durability.div_rational_i128_by_u128 r d ⦃ opt =>
      match opt with
      | none => True
      | some out =>
          0 < r.den.val ∧ 0 < d.val ∧ 0 < out.den.val ∧
          (out.num.val : ℚ) / (out.den.val : ℚ) =
            ((r.num.val : ℚ) / (r.den.val : ℚ)) / (d.val : ℚ) ⦄ := by
  unfold segment_durability.div_rational_i128_by_u128
  by_cases hrd0 : r.den = 0#u128
  · rw [if_pos hrd0, WP.spec_ok]; trivial
  · rw [if_neg hrd0]
    have hrd_pos : 0 < r.den.val := sd_u128_pos hrd0
    by_cases hd0 : d = 0#u128
    · rw [if_pos hd0, WP.spec_ok]; trivial
    · rw [if_neg hd0]
      have hd_pos : 0 < d.val := sd_u128_pos hd0
      by_cases hn0 : r.num = 0#i128
      · rw [if_pos hn0, WP.spec_ok]
        have hn0_z : r.num.val = 0 := by rw [hn0]; decide
        refine ⟨hrd_pos, hd_pos, by decide, ?_⟩
        simp [hn0_z]
      · rw [if_neg hn0]
        apply sd_bind_wp (abs_i128_to_u128_spec r.num); intro mag hmag
        apply sd_bind_wp (gcd_u128_spec mag r.den); intro g1 hg1
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hrd_pos
        have hg1_dvd_m : g1.val ∣ mag.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_rd : g1.val ∣ r.den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
        apply sd_bind_wp (sd_u128_div_wp mag g1 (Nat.ne_of_gt hg1_pos)); intro m1 hm1
        apply sd_bind_wp (sd_u128_div_wp r.den g1 (Nat.ne_of_gt hg1_pos)); intro rd1 hrd1
        have hrd1_pos : 0 < rd1.val := by
          rw [hrd1]; exact Nat.div_pos (Nat.le_of_dvd hrd_pos hg1_dvd_rd) hg1_pos
        apply sd_bind_wp (gcd_u128_spec m1 d); intro g2 hg2
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hd_pos
        have hg2_dvd_m1 : g2.val ∣ m1.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
        have hg2_dvd_d : g2.val ∣ d.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
        apply sd_bind_wp (sd_u128_div_wp m1 g2 (Nat.ne_of_gt hg2_pos)); intro m2 hm2
        apply sd_bind_wp (sd_u128_div_wp d g2 (Nat.ne_of_gt hg2_pos)); intro d2 hd2
        have hd2_pos : 0 < d2.val := by
          rw [hd2]; exact Nat.div_pos (Nat.le_of_dvd hd_pos hg2_dvd_d) hg2_pos
        apply sd_bind_wp (sd_checked_mul_wp rd1 d2); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some den =>
          dsimp only at ho
          have hden_pos : 0 < den.val := by rw [ho]; exact Nat.mul_pos hrd1_pos hd2_pos
          have hcross_nat : m2.val * (r.den.val * d.val) = mag.val * den.val := by
            have e1 : m1.val * g1.val = mag.val := by rw [hm1]; exact Nat.div_mul_cancel hg1_dvd_m
            have e2 : rd1.val * g1.val = r.den.val := by rw [hrd1]; exact Nat.div_mul_cancel hg1_dvd_rd
            have e3 : m2.val * g2.val = m1.val := by rw [hm2]; exact Nat.div_mul_cancel hg2_dvd_m1
            have e4 : d2.val * g2.val = d.val := by rw [hd2]; exact Nat.div_mul_cancel hg2_dvd_d
            rw [ho]
            calc m2.val * (r.den.val * d.val)
                = m2.val * ((rd1.val * g1.val) * (d2.val * g2.val)) := by rw [← e2, ← e4]
              _ = (m2.val * g2.val * g1.val) * (rd1.val * d2.val) := by ring
              _ = mag.val * (rd1.val * d2.val) := by rw [e3, e1]
          have hden_q : (den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
          have hrd_q : (r.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrd_pos)
          have hd_q : (d.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          have hcross_q : (m2.val : ℚ) * ((r.den.val : ℚ) * (d.val : ℚ)) =
              (mag.val : ℚ) * (den.val : ℚ) := by exact_mod_cast hcross_nat
          dsimp only
          by_cases hlt : r.num < 0#i128
          · rw [if_pos hlt]
            apply sd_bind_wp (negate_u128_to_i128_spec m2); intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho1; simp only [WP.spec_ok]
              have hrn_lt : r.num.val < 0 := by scalar_tac
              have hmag_z : (mag.val : ℤ) = -r.num.val := by
                have : (mag.val : ℤ) = |r.num.val| := by rw [hmag]; exact Int.natCast_natAbs r.num.val
                rw [this, abs_of_neg hrn_lt]
              have hmag_q : (mag.val : ℚ) = -(r.num.val : ℚ) := by exact_mod_cast hmag_z
              have hn_q : (n.val : ℚ) = -(m2.val : ℚ) := by exact_mod_cast ho1
              refine ⟨hrd_pos, hd_pos, hden_pos, ?_⟩
              rw [hn_q]; rw [hmag_q] at hcross_q
              field_simp [hden_q, hrd_q, hd_q]; linarith
          · rw [if_neg hlt]
            apply sd_bind_wp (u128_to_non_negative_i128_spec m2); intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho1; simp only [WP.spec_ok]
              have hrn_nn : 0 ≤ r.num.val := by scalar_tac
              have hmag_z : (mag.val : ℤ) = r.num.val := by
                have : (mag.val : ℤ) = |r.num.val| := by rw [hmag]; exact Int.natCast_natAbs r.num.val
                rw [this, abs_of_nonneg hrn_nn]
              have hmag_q : (mag.val : ℚ) = (r.num.val : ℚ) := by exact_mod_cast hmag_z
              have hn_q : (n.val : ℚ) = (m2.val : ℚ) := by exact_mod_cast ho1.1
              refine ⟨hrd_pos, hd_pos, hden_pos, ?_⟩
              rw [hn_q]; rw [hmag_q] at hcross_q
              field_simp [hden_q, hrd_q, hd_q]; linarith

private theorem sd_royalty_div_algebra (pre_u r_num r_den g1 p1 d1 g2 r1 d2 : Std.U128)
    (drag_wide whole : U256) (rem : Std.U128)
    (hden : 0 < r_den.val)
    (hg1 : g1.val = Nat.gcd pre_u.val r_den.val)
    (hp1 : p1.val = pre_u.val / g1.val) (hd1 : d1.val = r_den.val / g1.val)
    (hg2 : g2.val = Nat.gcd r_num.val d1.val)
    (hr1 : r1.val = r_num.val / g2.val) (hd2 : d2.val = d1.val / g2.val)
    (hdw : u256Val drag_wide = p1.val * r1.val)
    (hdiv : u256Val whole * d2.val + rem.val = u256Val drag_wide) :
    0 < d2.val ∧
    (u256Val whole : ℚ) + (rem.val : ℚ) / (d2.val : ℚ) =
      ((pre_u.val : ℚ) * (r_num.val : ℚ)) / (r_den.val : ℚ) := by
  have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hden
  have hg1_dvd_p : g1.val ∣ pre_u.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
  have hg1_dvd_d : g1.val ∣ r_den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
  have hd1_pos : 0 < d1.val := by
    rw [hd1]; exact Nat.div_pos (Nat.le_of_dvd hden hg1_dvd_d) hg1_pos
  have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hd1_pos
  have hg2_dvd_r : g2.val ∣ r_num.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
  have hg2_dvd_d1 : g2.val ∣ d1.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
  have hd2_pos : 0 < d2.val := by
    rw [hd2]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg2_dvd_d1) hg2_pos
  have e1 : p1.val * g1.val = pre_u.val := by rw [hp1]; exact Nat.div_mul_cancel hg1_dvd_p
  have e2 : d1.val * g1.val = r_den.val := by rw [hd1]; exact Nat.div_mul_cancel hg1_dvd_d
  have e3 : r1.val * g2.val = r_num.val := by rw [hr1]; exact Nat.div_mul_cancel hg2_dvd_r
  have e4 : d2.val * g2.val = d1.val := by rw [hd2]; exact Nat.div_mul_cancel hg2_dvd_d1
  have hnat : (u256Val whole * d2.val + rem.val) * r_den.val = pre_u.val * r_num.val * d2.val := by
    rw [hdiv, hdw]
    calc p1.val * r1.val * r_den.val
        = p1.val * r1.val * (d2.val * g2.val * g1.val) := by rw [← e2, ← e4]
      _ = (p1.val * g1.val) * (r1.val * g2.val) * d2.val := by ring
      _ = pre_u.val * r_num.val * d2.val := by rw [e1, e3]
  have hq : ((u256Val whole : ℚ) * (d2.val : ℚ) + (rem.val : ℚ)) * (r_den.val : ℚ) =
      (pre_u.val : ℚ) * (r_num.val : ℚ) * (d2.val : ℚ) := by exact_mod_cast hnat
  have hd2_q : (d2.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd2_pos)
  have hrden_q : (r_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  exact ⟨hd2_pos, by field_simp [hd2_q, hrden_q]; linarith⟩

private theorem sd_eval_permanent_segment_spec (s : KernelOperatingSegment)
    (hperm : s.durability = KernelSegmentDurabilityKind.Permanent)
    (hden : 0 < s.royalty_share_den.val) :
    segment_durability.eval_permanent_segment s ⦃ opt =>
      match opt with
      | none => True
      | some (pre, whole, rem, d2) =>
          pre.val = sdSegPermPre s ∧
          0 < d2.val ∧
          (u256Val whole : ℚ) + (rem.val : ℚ) / (d2.val : ℚ) = sdSegRoyaltyDragQ s ⦄ := by
  unfold segment_durability.eval_permanent_segment
  cases hcap : s.contractual_profit_cap with
  | none =>
    have hpre_def : sdSegPermPre s = s.current_operating_profit.val := by
      unfold sdSegPermPre; rw [hperm, hcap]
    by_cases hle : s.current_operating_profit <= 0#i128
    · rw [if_pos hle, WP.spec_ok]
      have hle_z : s.current_operating_profit.val ≤ 0 := by scalar_tac
      refine ⟨hpre_def.symm, by decide, ?_⟩
      unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_neg (by omega), sd_u256_zero]
      simp
    · rw [if_neg hle]
      have hpos_z : 0 < s.current_operating_profit.val := by scalar_tac
      by_cases hr0 : s.royalty_share_num = 0#u128
      · rw [if_pos hr0, WP.spec_ok]
        have hr0_v : s.royalty_share_num.val = 0 := sd_u128_val_zero hr0
        refine ⟨hpre_def.symm, by decide, ?_⟩
        unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_pos hpos_z, hr0_v, sd_u256_zero]
        simp
      · rw [if_neg hr0]
        apply sd_bind_wp (abs_i128_to_u128_spec s.current_operating_profit); intro pre_u hpre_u
        have hpu_z : (pre_u.val : ℤ) = s.current_operating_profit.val := by
          have : (pre_u.val : ℤ) = |s.current_operating_profit.val| := by
            rw [hpre_u]; exact Int.natCast_natAbs _
          rw [this, abs_of_pos hpos_z]
        apply sd_bind_wp (gcd_u128_spec pre_u s.royalty_share_den); intro g1 hg1
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hden
        apply sd_bind_wp (sd_u128_div_wp pre_u g1 (Nat.ne_of_gt hg1_pos)); intro p1 hp1
        apply sd_bind_wp (sd_u128_div_wp s.royalty_share_den g1 (Nat.ne_of_gt hg1_pos)); intro d1 hd1
        have hd1_pos : 0 < d1.val := by
          rw [hd1]; exact Nat.div_pos (Nat.le_of_dvd hden (by rw [hg1]; exact Nat.gcd_dvd_right _ _)) hg1_pos
        apply sd_bind_wp (gcd_u128_spec s.royalty_share_num d1); intro g2 hg2
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hd1_pos
        apply sd_bind_wp (sd_u128_div_wp s.royalty_share_num g2 (Nat.ne_of_gt hg2_pos)); intro r1 hr1
        apply sd_bind_wp (sd_u128_div_wp d1 g2 (Nat.ne_of_gt hg2_pos)); intro d2 hd2
        apply sd_bind_wp (sd_mul_u128_wide_spec p1 r1); intro drag_wide hdw
        apply sd_bind_wp (div_rem_u256_by_u128_spec drag_wide d2); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨whole, rem⟩; dsimp only at ho; apply sd_ok_wp
          obtain ⟨hd2_pos, hdrag_q⟩ := sd_royalty_div_algebra pre_u s.royalty_share_num
            s.royalty_share_den g1 p1 d1 g2 r1 d2 drag_wide whole rem hden hg1 hp1 hd1 hg2 hr1 hd2 hdw ho.2.2
          refine ⟨hpre_def.symm, hd2_pos, ?_⟩
          unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_pos hpos_z]
          have hpu_q : (pre_u.val : ℚ) = (s.current_operating_profit.val : ℚ) := by exact_mod_cast hpu_z
          rw [← hpu_q]; exact hdrag_q
  | some cap =>
    dsimp only
    by_cases hgt0 : s.current_operating_profit > 0#i128
    · rw [if_pos hgt0]
      have hpos_z : 0 < s.current_operating_profit.val := by scalar_tac
      apply sd_bind_wp (abs_i128_to_u128_spec s.current_operating_profit); intro i hi
      have hi_z : (i.val : ℤ) = s.current_operating_profit.val := by
        have : (i.val : ℤ) = |s.current_operating_profit.val| := by rw [hi]; exact Int.natCast_natAbs _
        rw [this, abs_of_pos hpos_z]
      by_cases hgt_cap : i > cap
      · rw [if_pos hgt_cap]
        have hcap_lt : (cap.val : ℤ) < s.current_operating_profit.val := by
          have : cap.val < i.val := by scalar_tac
          omega
        have hpre_def : sdSegPermPre s = (cap.val : ℤ) := by
          unfold sdSegPermPre; rw [hperm, hcap]; dsimp only; rw [if_pos ⟨hpos_z, hcap_lt⟩]
        apply sd_bind_wp (u128_to_non_negative_i128_spec cap); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some c =>
          dsimp only at ho ⊢
          have hc_eq : c.val = (cap.val : ℤ) := ho.1
          by_cases hcle : c <= 0#i128
          · rw [if_pos hcle, WP.spec_ok]
            have hcle_z : c.val ≤ 0 := by scalar_tac
            refine ⟨by rw [hpre_def, hc_eq], by decide, ?_⟩
            unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, ← hc_eq, if_neg (by omega), sd_u256_zero]
            simp
          · rw [if_neg hcle]
            have hc_pos : 0 < c.val := by scalar_tac
            by_cases hr0 : s.royalty_share_num = 0#u128
            · rw [if_pos hr0, WP.spec_ok]
              have hr0_v : s.royalty_share_num.val = 0 := sd_u128_val_zero hr0
              refine ⟨by rw [hpre_def, hc_eq], by decide, ?_⟩
              unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, ← hc_eq, if_pos hc_pos, hr0_v, sd_u256_zero]
              simp
            · rw [if_neg hr0]
              apply sd_bind_wp (abs_i128_to_u128_spec c); intro pre_u hpre_u
              have hpu_z : (pre_u.val : ℤ) = c.val := by
                have : (pre_u.val : ℤ) = |c.val| := by rw [hpre_u]; exact Int.natCast_natAbs _
                rw [this, abs_of_pos hc_pos]
              apply sd_bind_wp (gcd_u128_spec pre_u s.royalty_share_den); intro g1 hg1
              have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hden
              apply sd_bind_wp (sd_u128_div_wp pre_u g1 (Nat.ne_of_gt hg1_pos)); intro p1 hp1
              apply sd_bind_wp (sd_u128_div_wp s.royalty_share_den g1 (Nat.ne_of_gt hg1_pos)); intro d1 hd1
              have hd1_pos : 0 < d1.val := by
                rw [hd1]; exact Nat.div_pos (Nat.le_of_dvd hden (by rw [hg1]; exact Nat.gcd_dvd_right _ _)) hg1_pos
              apply sd_bind_wp (gcd_u128_spec s.royalty_share_num d1); intro g2 hg2
              have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hd1_pos
              apply sd_bind_wp (sd_u128_div_wp s.royalty_share_num g2 (Nat.ne_of_gt hg2_pos)); intro r1 hr1
              apply sd_bind_wp (sd_u128_div_wp d1 g2 (Nat.ne_of_gt hg2_pos)); intro d2 hd2
              apply sd_bind_wp (sd_mul_u128_wide_spec p1 r1); intro drag_wide hdw
              apply sd_bind_wp (div_rem_u256_by_u128_spec drag_wide d2); intro o1 ho1
              cases o1 with
              | none => simp only [WP.spec_ok]
              | some p =>
                rcases p with ⟨whole, rem⟩; dsimp only at ho1; apply sd_ok_wp
                obtain ⟨hd2_pos, hdrag_q⟩ := sd_royalty_div_algebra pre_u s.royalty_share_num
                  s.royalty_share_den g1 p1 d1 g2 r1 d2 drag_wide whole rem hden hg1 hp1 hd1 hg2 hr1 hd2 hdw ho1.2.2
                refine ⟨by rw [hpre_def, hc_eq], hd2_pos, ?_⟩
                unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, ← hc_eq, if_pos hc_pos]
                have hpu_q : (pre_u.val : ℚ) = (c.val : ℚ) := by exact_mod_cast hpu_z
                rw [← hpu_q]; exact hdrag_q
      · rw [if_neg hgt_cap]
        have hnot_cap : ¬((cap.val : ℤ) < s.current_operating_profit.val) := by
          have : i.val ≤ cap.val := by scalar_tac
          omega
        have hpre_def : sdSegPermPre s = s.current_operating_profit.val := by
          unfold sdSegPermPre; rw [hperm, hcap]; dsimp only; rw [if_neg (fun h => hnot_cap h.2)]
        have hnot_le : ¬(s.current_operating_profit <= 0#i128) := by scalar_tac
        rw [if_neg hnot_le]
        by_cases hr0 : s.royalty_share_num = 0#u128
        · rw [if_pos hr0, WP.spec_ok]
          have hr0_v : s.royalty_share_num.val = 0 := sd_u128_val_zero hr0
          refine ⟨hpre_def.symm, by decide, ?_⟩
          unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_pos hpos_z, hr0_v, sd_u256_zero]
          simp
        · rw [if_neg hr0]
          apply sd_bind_wp (gcd_u128_spec i s.royalty_share_den); intro g1 hg1
          have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hden
          apply sd_bind_wp (sd_u128_div_wp i g1 (Nat.ne_of_gt hg1_pos)); intro p1 hp1
          apply sd_bind_wp (sd_u128_div_wp s.royalty_share_den g1 (Nat.ne_of_gt hg1_pos)); intro d1 hd1
          have hd1_pos : 0 < d1.val := by
            rw [hd1]; exact Nat.div_pos (Nat.le_of_dvd hden (by rw [hg1]; exact Nat.gcd_dvd_right _ _)) hg1_pos
          apply sd_bind_wp (gcd_u128_spec s.royalty_share_num d1); intro g2 hg2
          have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hd1_pos
          apply sd_bind_wp (sd_u128_div_wp s.royalty_share_num g2 (Nat.ne_of_gt hg2_pos)); intro r1 hr1
          apply sd_bind_wp (sd_u128_div_wp d1 g2 (Nat.ne_of_gt hg2_pos)); intro d2 hd2
          apply sd_bind_wp (sd_mul_u128_wide_spec p1 r1); intro drag_wide hdw
          apply sd_bind_wp (div_rem_u256_by_u128_spec drag_wide d2); intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some p =>
            rcases p with ⟨whole, rem⟩; dsimp only at ho; apply sd_ok_wp
            obtain ⟨hd2_pos, hdrag_q⟩ := sd_royalty_div_algebra i s.royalty_share_num
              s.royalty_share_den g1 p1 d1 g2 r1 d2 drag_wide whole rem hden hg1 hp1 hd1 hg2 hr1 hd2 hdw ho.2.2
            refine ⟨hpre_def.symm, hd2_pos, ?_⟩
            unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_pos hpos_z]
            have hi_q : (i.val : ℚ) = (s.current_operating_profit.val : ℚ) := by exact_mod_cast hi_z
            rw [← hi_q]; exact hdrag_q
    · rw [if_neg hgt0]
      have hle_z : s.current_operating_profit.val ≤ 0 := by scalar_tac
      have hle : s.current_operating_profit <= 0#i128 := by scalar_tac
      rw [if_pos hle, WP.spec_ok]
      have hpre_def : sdSegPermPre s = s.current_operating_profit.val := by
        unfold sdSegPermPre; rw [hperm, hcap]; dsimp only; rw [if_neg (by omega)]
      refine ⟨hpre_def.symm, by decide, ?_⟩
      unfold sdSegRoyaltyDragQ; rw [hperm, hpre_def, if_neg (by omega), sd_u256_zero]
      simp

private theorem sd_rat_sub_i128_u128_q {n p : ℤ} {d dn dd : ℕ}
    (hd : 0 < d) (hdd : 0 < dd)
    (hcross : (n : ℚ) * (dd : ℚ) = ((p : ℚ) * (dd : ℚ) - (dn : ℚ)) * (d : ℚ)) :
    (n : ℚ) / (d : ℚ) = (p : ℚ) - (dn : ℚ) / (dd : ℚ) := by
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hdd_q : (dd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdd)
  field_simp [hd_q, hdd_q]; linarith

private theorem sd_rat_sub_rat_u128_q {n rn : ℤ} {d rd c : ℕ}
    (hd : 0 < d) (hrd : 0 < rd)
    (hcross : (n : ℚ) * (rd : ℚ) = ((rn : ℚ) - (c : ℚ) * (rd : ℚ)) * (d : ℚ)) :
    (n : ℚ) / (d : ℚ) = (rn : ℚ) / (rd : ℚ) - (c : ℚ) := by
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hrd_q : (rd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrd)
  field_simp [hd_q, hrd_q]; linarith

private theorem sd_sub_i128_rational_u128_spec (pre : Std.I128) (drag : RationalU128) :
    segment_durability.sub_i128_rational_u128 pre drag ⦃ opt =>
      match opt with
      | none => True
      | some out =>
          0 < drag.den.val ∧ 0 < out.den.val ∧
          (out.num.val : ℚ) / (out.den.val : ℚ) =
            (pre.val : ℚ) - (drag.num.val : ℚ) / (drag.den.val : ℚ) ⦄ := by
  unfold segment_durability.sub_i128_rational_u128
  by_cases hd0 : drag.den = 0#u128
  · rw [if_pos hd0, WP.spec_ok]; trivial
  · rw [if_neg hd0]
    have hd_pos : 0 < drag.den.val := sd_u128_pos hd0
    apply sd_bind_wp (abs_i128_to_u128_spec pre); intro pre_mag hpm
    apply sd_bind_wp (sd_mul_u128_wide_spec pre_mag drag.den); intro pre_scaled hps
    have hlo : u256Val { hi := 0#u128, lo := drag.num } = drag.num.val := by unfold u256Val; simp
    by_cases hge : pre >= 0#i128
    · rw [if_pos hge]
      apply sd_bind_wp (reduce_signed_u256_over_u128_spec pre_scaled { hi := 0#u128, lo := drag.num } drag.den)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨num, den⟩; dsimp only at ho; apply sd_ok_wp
        obtain ⟨_, hden_pos, _, hcross⟩ := ho
        have hnn : 0 ≤ pre.val := (sd_i128_ge_zero_iff _).mp hge
        have hpm_z : (pre_mag.val : ℤ) = pre.val := by
          have : (pre_mag.val : ℤ) = |pre.val| := by rw [hpm]; exact Int.natCast_natAbs _
          rw [this, abs_of_nonneg hnn]
        have hps_q : (u256Val pre_scaled : ℚ) = (pre.val : ℚ) * (drag.den.val : ℚ) := by
          have h1 : (u256Val pre_scaled : ℚ) = (pre_mag.val : ℚ) * (drag.den.val : ℚ) := by
            have := congrArg (fun n : ℕ => (n : ℚ)) hps
            simpa only [Nat.cast_mul] using this
          have h2 : (pre_mag.val : ℚ) = (pre.val : ℚ) := by exact_mod_cast hpm_z
          rw [h1, h2]
        have hcross_q : (num.val : ℚ) * (drag.den.val : ℚ) =
            ((pre.val : ℚ) * (drag.den.val : ℚ) - (drag.num.val : ℚ)) * (den.val : ℚ) := by
          have hc : (num.val : ℚ) * (drag.den.val : ℚ) =
              ((u256Val pre_scaled : ℚ) - (drag.num.val : ℚ)) * (den.val : ℚ) := by
            rw [hlo] at hcross
            have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
            simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hz
          rwa [hps_q] at hc
        exact ⟨hd_pos, hden_pos, sd_rat_sub_i128_u128_q hden_pos hd_pos hcross_q⟩
    · rw [if_neg hge]
      apply sd_bind_wp (add_u256_spec pre_scaled { hi := 0#u128, lo := drag.num }); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some neg_sum =>
        dsimp only at ho
        apply sd_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } neg_sum drag.den)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨num, den⟩; dsimp only at ho1; apply sd_ok_wp
          obtain ⟨_, hden_pos, _, hcross⟩ := ho1
          have hlt : pre.val < 0 := Int.not_le.mp (mt (sd_i128_ge_zero_iff _).mpr hge)
          have hpm_z : (pre_mag.val : ℤ) = -pre.val := by
            have : (pre_mag.val : ℤ) = |pre.val| := by rw [hpm]; exact Int.natCast_natAbs _
            rw [this, abs_of_neg hlt]
          have hns_q : (u256Val neg_sum : ℚ) = -(pre.val : ℚ) * (drag.den.val : ℚ) + (drag.num.val : ℚ) := by
            have h1 : (u256Val neg_sum : ℚ) = (u256Val pre_scaled : ℚ) + (drag.num.val : ℚ) := by
              rw [hlo] at ho
              have := congrArg (fun n : ℕ => (n : ℚ)) ho
              simpa only [Nat.cast_add] using this
            have h2 : (u256Val pre_scaled : ℚ) = (pre_mag.val : ℚ) * (drag.den.val : ℚ) := by
              have := congrArg (fun n : ℕ => (n : ℚ)) hps
              simpa only [Nat.cast_mul] using this
            have h3 : (pre_mag.val : ℚ) = -(pre.val : ℚ) := by exact_mod_cast hpm_z
            rw [h1, h2, h3]
          have hcross_q : (num.val : ℚ) * (drag.den.val : ℚ) =
              ((pre.val : ℚ) * (drag.den.val : ℚ) - (drag.num.val : ℚ)) * (den.val : ℚ) := by
            have hc : (num.val : ℚ) * (drag.den.val : ℚ) = (-(u256Val neg_sum : ℚ)) * (den.val : ℚ) := by
              rw [sd_u256_zero] at hcross; simp only [Nat.cast_zero, zero_sub] at hcross
              have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
              simpa only [Int.cast_mul, Int.cast_neg, Int.cast_natCast] using hz
            rw [hns_q] at hc; rw [hc]; ring
          exact ⟨hd_pos, hden_pos, sd_rat_sub_i128_u128_q hden_pos hd_pos hcross_q⟩

private theorem sd_sub_rational_i128_u128_spec (r : RationalI128) (charge : Std.U128) :
    segment_durability.sub_rational_i128_u128 r charge ⦃ opt =>
      match opt with
      | none => True
      | some out =>
          0 < r.den.val ∧ 0 < out.den.val ∧
          (out.num.val : ℚ) / (out.den.val : ℚ) =
            (r.num.val : ℚ) / (r.den.val : ℚ) - (charge.val : ℚ) ⦄ := by
  unfold segment_durability.sub_rational_i128_u128
  by_cases hd0 : r.den = 0#u128
  · rw [if_pos hd0, WP.spec_ok]; trivial
  · rw [if_neg hd0]
    have hd_pos : 0 < r.den.val := sd_u128_pos hd0
    apply sd_bind_wp (sd_mul_u128_wide_spec charge r.den); intro charge_s hcs
    apply sd_bind_wp (abs_i128_to_u128_spec r.num); intro r_mag hrm
    have hlo : u256Val { hi := 0#u128, lo := r_mag } = r_mag.val := by unfold u256Val; simp
    by_cases hge : r.num >= 0#i128
    · rw [if_pos hge]
      apply sd_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := r_mag } charge_s r.den)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨num, den⟩; dsimp only at ho; apply sd_ok_wp
        obtain ⟨_, hden_pos, _, hcross⟩ := ho
        have hnn : 0 ≤ r.num.val := (sd_i128_ge_zero_iff _).mp hge
        have hrm_z : (r_mag.val : ℤ) = r.num.val := by
          have : (r_mag.val : ℤ) = |r.num.val| := by rw [hrm]; exact Int.natCast_natAbs _
          rw [this, abs_of_nonneg hnn]
        have hcross_q : (num.val : ℚ) * (r.den.val : ℚ) =
            ((r.num.val : ℚ) - (charge.val : ℚ) * (r.den.val : ℚ)) * (den.val : ℚ) := by
          rw [hlo, hcs] at hcross
          have h1 : (num.val : ℚ) * (r.den.val : ℚ) =
              ((r_mag.val : ℚ) - (charge.val : ℚ) * (r.den.val : ℚ)) * (den.val : ℚ) := by
            have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
            simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
          have h2 : (r_mag.val : ℚ) = (r.num.val : ℚ) := by exact_mod_cast hrm_z
          rwa [h2] at h1
        exact ⟨hd_pos, hden_pos, sd_rat_sub_rat_u128_q hden_pos hd_pos hcross_q⟩
    · rw [if_neg hge]
      apply sd_bind_wp (add_u256_spec { hi := 0#u128, lo := r_mag } charge_s); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some neg_sum =>
        dsimp only at ho
        apply sd_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } neg_sum r.den)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨num, den⟩; dsimp only at ho1; apply sd_ok_wp
          obtain ⟨_, hden_pos, _, hcross⟩ := ho1
          have hlt : r.num.val < 0 := Int.not_le.mp (mt (sd_i128_ge_zero_iff _).mpr hge)
          have hrm_z : (r_mag.val : ℤ) = -r.num.val := by
            have : (r_mag.val : ℤ) = |r.num.val| := by rw [hrm]; exact Int.natCast_natAbs _
            rw [this, abs_of_neg hlt]
          have hns_q : (u256Val neg_sum : ℚ) = -(r.num.val : ℚ) + (charge.val : ℚ) * (r.den.val : ℚ) := by
            rw [hlo, hcs] at ho
            have h1 : (u256Val neg_sum : ℚ) = (r_mag.val : ℚ) + (charge.val : ℚ) * (r.den.val : ℚ) := by
              have := congrArg (fun n : ℕ => (n : ℚ)) ho
              simpa only [Nat.cast_add, Nat.cast_mul] using this
            have h2 : (r_mag.val : ℚ) = -(r.num.val : ℚ) := by exact_mod_cast hrm_z
            rw [h1, h2]
          have hcross_q : (num.val : ℚ) * (r.den.val : ℚ) =
              ((r.num.val : ℚ) - (charge.val : ℚ) * (r.den.val : ℚ)) * (den.val : ℚ) := by
            have hc : (num.val : ℚ) * (r.den.val : ℚ) = (-(u256Val neg_sum : ℚ)) * (den.val : ℚ) := by
              rw [sd_u256_zero] at hcross; simp only [Nat.cast_zero, zero_sub] at hcross
              have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
              simpa only [Int.cast_mul, Int.cast_neg, Int.cast_natCast] using hz
            rw [hns_q] at hc; rw [hc]; ring
          exact ⟨hd_pos, hden_pos, sd_rat_sub_rat_u128_q hden_pos hd_pos hcross_q⟩

/-! ### Loop invariant and accumulation specification -/

private structure SdAccInv (segments : Slice KernelOperatingSegment) (k : ℕ)
    (acc : DurabilityAcc) (frac : ExactFracAcc) : Prop where
  perm_eq : acc.permanent_count.val = sdPermCount segments k
  exp_eq : acc.expiring_count.val = sdExpCount segments k
  rep_eq : accVal acc.reported_acc = sdReportedSum segments k
  pre_eq : accVal acc.perm_pre_acc = sdPermPreSum segments k
  frac_inv : ExactFracInv k frac
  drag_eq : (u256Val acc.royalty_int_pos : ℚ) +
      (bigVal frac.num.val : ℚ) / (bigVal frac.den.val : ℚ) =
    sdRoyaltyDragSumQ segments k
  runoff_eq : acc.finite_runoff.val = sdFiniteRunoffSum segments k

private theorem exactFracInv_succ {k : ℕ} {frac : ExactFracAcc} (h : ExactFracInv k frac) :
    ExactFracInv (k + 1) frac := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, by omega, by omega, by omega⟩

private theorem sd_step_durability_segment_spec
    (segments : Slice KernelOperatingSegment) (k : ℕ)
    (acc : DurabilityAcc) (frac : ExactFracAcc) (s : KernelOperatingSegment)
    (hk_len : k < segments.length) (hlen : segments.length ≤ 32)
    (hs_at : sdSegAt segments k = s)
    (hden : 0 < s.royalty_share_den.val)
    (hinv : SdAccInv segments k acc frac) :
    segment_durability.step_durability_segment acc frac s ⦃ res =>
      match res.1 with
      | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next_acc => SdAccInv segments (k + 1) next_acc res.2 ⦄ := by
  unfold segment_durability.step_durability_segment
  have husize : 64 ≤ Usize.max := by scalar_tac
  have hcnt_sum := sd_counts_sum segments k
  apply sd_bind_wp (acc_add_i128_spec acc.reported_acc s.current_operating_profit); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some next_rep =>
    dsimp only at ho ⊢
    have hrep_next : accVal next_rep = sdReportedSum segments (k + 1) := by
      simp only [sdReportedSum, hs_at, ho, hinv.rep_eq]
    cases hdur : s.durability with
    | Permanent =>
      apply sd_bind_wp (sd_eval_permanent_segment_spec s hdur hden); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some t =>
        rcases t with ⟨pre, drag_whole, drag_rem, drag_den⟩
        rcases ho1 with ⟨hpre_eq, hdd_pos, hdrag_seg⟩
        apply sd_bind_wp (acc_add_i128_spec acc.perm_pre_acc pre); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some next_pre =>
          dsimp only at ho2
          apply sd_bind_wp (add_u256_spec acc.royalty_int_pos drag_whole); intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some next_roy_int =>
            dsimp only at ho3
            apply sd_bind_wp (add_proper_frac_exact_spec k (Nat.lt_of_lt_of_le hk_len hlen)
              frac drag_rem drag_den hinv.frac_inv hdd_pos)
            intro p hp
            rcases p with ⟨r, frac1⟩; dsimp only at hp
            cases r with
            | Err _ => apply sd_ok_wp; trivial
            | Ok _ =>
              rcases hp with ⟨hfrac1_inv, hfrac1_eq⟩
              have hpc_bound : acc.permanent_count.val + 1 ≤ Usize.max := by
                have hpk : acc.permanent_count.val ≤ k := by
                  rw [hinv.perm_eq]; exact Nat.le_of_add_right_le hcnt_sum.le
                have hk32 : k < 32 := Nat.lt_of_lt_of_le hk_len hlen
                exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hpk (Nat.le_of_lt hk32)))
                  (Nat.le_trans (by decide : 33 ≤ 64) husize)
              apply sd_bind_wp (sd_usize_add1_wp acc.permanent_count hpc_bound)
              intro i hi
              simp only [WP.spec_ok]
              refine
                { perm_eq := by
                    simp only [sdPermCount, hs_at, sdSegIsPermanent, hdur, hi, hinv.perm_eq],
                  exp_eq := by
                    simp only [sdExpCount, hs_at, sdSegIsExpiring, hdur, hinv.exp_eq, add_zero],
                  rep_eq := hrep_next,
                  pre_eq := by
                    simp only [sdPermPreSum, hs_at, ho2, hinv.pre_eq, hpre_eq],
                  frac_inv := hfrac1_inv,
                  drag_eq := by
                    simp only [sdRoyaltyDragSumQ, hs_at]
                    have hint_q : (u256Val next_roy_int : ℚ) =
                        (u256Val acc.royalty_int_pos : ℚ) + (u256Val drag_whole : ℚ) := by
                      have := congrArg (fun n : ℕ => (n : ℚ)) ho3
                      simpa only [Nat.cast_add] using this
                    rw [hint_q, hfrac1_eq, ← hinv.drag_eq, ← hdrag_seg]; ring,
                  runoff_eq := by
                    simp only [sdFiniteRunoffSum, hs_at, sdSegFiniteRunoff, hdur, hinv.runoff_eq, add_zero] }
    | FiniteLife rem_periods =>
      dsimp only
      have hpre_zero : sdSegPermPre s = 0 := by unfold sdSegPermPre; rw [hdur]
      have hdrag_zero : sdSegRoyaltyDragQ s = 0 := by unfold sdSegRoyaltyDragQ; rw [hdur]
      have hec_bound : acc.expiring_count.val + 1 ≤ Usize.max := by
        have hek : acc.expiring_count.val ≤ k := by
          rw [hinv.exp_eq]; exact Nat.le_of_add_left_le hcnt_sum.le
        have hk32 : k < 32 := Nat.lt_of_lt_of_le hk_len hlen
        exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hek (Nat.le_of_lt hk32)))
          (Nat.le_trans (by decide : 33 ≤ 64) husize)
      by_cases hgt0 : s.current_operating_profit > 0#i128
      · rw [if_pos hgt0]
        have hpos_z : 0 < s.current_operating_profit.val := (sd_i128_gt_zero_iff _).mp hgt0
        apply sd_bind_wp (abs_i128_to_u128_spec s.current_operating_profit); intro i hi
        apply sd_bind_wp (sd_checked_mul_wp i rem_periods); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some seg_runoff =>
          dsimp only at ho1
          apply sd_bind_wp (sd_checked_add_wp acc.finite_runoff seg_runoff); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some sum_runoff =>
            dsimp only at ho2
            apply sd_bind_wp (sd_usize_add1_wp acc.expiring_count hec_bound)
            intro i1 hi1
            simp only [WP.spec_ok]
            refine
              { perm_eq := by
                  simp only [sdPermCount, hs_at, sdSegIsPermanent, hdur, hinv.perm_eq, add_zero],
                exp_eq := by
                  simp only [sdExpCount, hs_at, sdSegIsExpiring, hdur, hi1, hinv.exp_eq],
                rep_eq := hrep_next,
                pre_eq := by
                  simp only [sdPermPreSum, hs_at, hpre_zero, hinv.pre_eq, add_zero],
                frac_inv := exactFracInv_succ hinv.frac_inv,
                drag_eq := by
                  simp only [sdRoyaltyDragSumQ, hs_at, hdrag_zero, hinv.drag_eq, add_zero],
                runoff_eq := by
                  simp only [sdFiniteRunoffSum, hs_at, sdSegFiniteRunoff, hdur, if_pos hpos_z,
                    ho2, hinv.runoff_eq, ho1, hi] }
      · rw [if_neg hgt0]
        have hle_z : ¬(0 < s.current_operating_profit.val) := mt (sd_i128_gt_zero_iff _).mpr hgt0
        apply sd_bind_wp (sd_usize_add1_wp acc.expiring_count hec_bound)
        intro i hi
        simp only [WP.spec_ok]
        refine
          { perm_eq := by
              simp only [sdPermCount, hs_at, sdSegIsPermanent, hdur, hinv.perm_eq, add_zero],
            exp_eq := by
              simp only [sdExpCount, hs_at, sdSegIsExpiring, hdur, hi, hinv.exp_eq],
            rep_eq := hrep_next,
            pre_eq := by
              simp only [sdPermPreSum, hs_at, hpre_zero, hinv.pre_eq, add_zero],
            frac_inv := exactFracInv_succ hinv.frac_inv,
            drag_eq := by
              simp only [sdRoyaltyDragSumQ, hs_at, hdrag_zero, hinv.drag_eq, add_zero],
            runoff_eq := by
              simp only [sdFiniteRunoffSum, hs_at, sdSegFiniteRunoff, hdur, if_neg hle_z,
                hinv.runoff_eq, add_zero] }
    | Nonrecurring =>
      have hpre_zero : sdSegPermPre s = 0 := by unfold sdSegPermPre; rw [hdur]
      have hdrag_zero : sdSegRoyaltyDragQ s = 0 := by unfold sdSegRoyaltyDragQ; rw [hdur]
      have hec_bound : acc.expiring_count.val + 1 ≤ Usize.max := by
        have hek : acc.expiring_count.val ≤ k := by
          rw [hinv.exp_eq]; exact Nat.le_of_add_left_le hcnt_sum.le
        have hk32 : k < 32 := Nat.lt_of_lt_of_le hk_len hlen
        exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hek (Nat.le_of_lt hk32)))
          (Nat.le_trans (by decide : 33 ≤ 64) husize)
      apply sd_bind_wp (sd_usize_add1_wp acc.expiring_count hec_bound)
      intro i hi
      simp only [WP.spec_ok]
      refine
        { perm_eq := by
            simp only [sdPermCount, hs_at, sdSegIsPermanent, hdur, hinv.perm_eq, add_zero],
          exp_eq := by
            simp only [sdExpCount, hs_at, sdSegIsExpiring, hdur, hi, hinv.exp_eq],
          rep_eq := hrep_next,
          pre_eq := by
            simp only [sdPermPreSum, hs_at, hpre_zero, hinv.pre_eq, add_zero],
          frac_inv := exactFracInv_succ hinv.frac_inv,
          drag_eq := by
            simp only [sdRoyaltyDragSumQ, hs_at, hdrag_zero, hinv.drag_eq, add_zero],
          runoff_eq := by
            simp only [sdFiniteRunoffSum, hs_at, sdSegFiniteRunoff, hdur, hinv.runoff_eq, add_zero] }

private structure SdAccumOk (segments : Slice KernelOperatingSegment)
    (acc : DurabilityAcc) (fnum fden : Std.U128) : Prop where
  perm_eq : acc.permanent_count.val = sdPermCount segments segments.length
  exp_eq : acc.expiring_count.val = sdExpCount segments segments.length
  rep_eq : accVal acc.reported_acc = sdReportedSum segments segments.length
  pre_eq : accVal acc.perm_pre_acc = sdPermPreSum segments segments.length
  fden_pos : 0 < fden.val
  drag_eq : (u256Val acc.royalty_int_pos : ℚ) + (fnum.val : ℚ) / (fden.val : ℚ) =
    sdRoyaltyDragSumQ segments segments.length
  runoff_eq : acc.finite_runoff.val = sdFiniteRunoffSum segments segments.length

private theorem sd_accumulate_durability_segments_loop_aux
    (segments : Slice KernelOperatingSegment) (hlen : segments.length ≤ 32)
    (hall_valid : ∀ j < segments.length, 0 < (sdSegAt segments j).royalty_share_den.val ∧
      (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val) :
    ∀ (rem : ℕ) (acc : DurabilityAcc) (frac : ExactFracAcc) (i : Std.Usize),
      i.val + rem = segments.length →
      SdAccInv segments i.val acc frac →
      segment_durability.accumulate_durability_segments_loop segments acc frac i ⦃ res =>
        match res with
        | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok (final_acc, fnum, fden) =>
            SdAccumOk segments final_acc fnum fden ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro acc frac i hsum hinv
    unfold segment_durability.accumulate_durability_segments_loop; rw [loop]
    have hieq : i.val = segments.length := by omega
    have hnot : ¬(i < Slice.len segments) := by
      have : (Slice.len segments).val = segments.length := by scalar_tac
      scalar_tac
    have hbody_spec : segment_durability.accumulate_durability_segments_loop.body
        segments acc frac i ⦃ cf =>
          match cf with
          | done (core.result.Result.Err SegmentDurabilityKernelError.Overflow) => True
          | done (core.result.Result.Ok (final_acc, fnum, fden)) =>
              SdAccumOk segments final_acc fnum fden
          | _ => False ⦄ := by
      unfold segment_durability.accumulate_durability_segments_loop.body
      simp only [hnot, ↓reduceIte]
      apply sd_bind_wp (finalize_exact_frac_spec i.val (by rw [hieq]; exact hlen) frac acc.royalty_int_pos hinv.frac_inv)
      intro r hr
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok t =>
        rcases t with ⟨final_int, fnum, fden⟩
        rcases hr with ⟨hfden_pos, hfin_eq⟩
        apply sd_ok_wp
        exact
          { perm_eq := by rw [← hieq]; exact hinv.perm_eq,
            exp_eq := by rw [← hieq]; exact hinv.exp_eq,
            rep_eq := by rw [← hieq]; exact hinv.rep_eq,
            pre_eq := by rw [← hieq]; exact hinv.pre_eq,
            fden_pos := hfden_pos,
            drag_eq := by rw [hfin_eq, hinv.drag_eq, hieq],
            runoff_eq := by rw [← hieq]; exact hinv.runoff_eq }
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    dsimp only; rw [hbody_eq]
    cases cf with
    | cont _ => exact False.elim hcf
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok p => exact hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptySegments => exact False.elim hcf
        | TooManySegments => exact False.elim hcf
        | ZeroCommonShares => exact False.elim hcf
        | InvalidRoyaltyShare _ => exact False.elim hcf
  | succ rem ih =>
    intro acc frac i hsum hinv
    unfold segment_durability.accumulate_durability_segments_loop; rw [loop]
    have hlt_len : i.val < segments.length := by omega
    have hlt : i < Slice.len segments := by
      have : (Slice.len segments).val = segments.length := by scalar_tac
      scalar_tac
    have husize : 64 ≤ Usize.max := by scalar_tac
    have hbody_spec : segment_durability.accumulate_durability_segments_loop.body
        segments acc frac i ⦃ cf =>
          match cf with
          | done (core.result.Result.Err SegmentDurabilityKernelError.Overflow) => True
          | done _ => False
          | cont (next_acc, frac1, i2) =>
              i2.val = i.val + 1 ∧ SdAccInv segments i2.val next_acc frac1 ⦄ := by
      unfold segment_durability.accumulate_durability_segments_loop.body
      simp only [hlt, ↓reduceIte]
      apply sd_bind_wp (sd_slice_index segments i hlt_len); intro s hs_mem
      have hs_at : sdSegAt segments i.val = s := by unfold sdSegAt; rw [hs_mem]; rfl
      have hden : 0 < s.royalty_share_den.val := by rw [← hs_at]; exact (hall_valid i.val hlt_len).1
      apply sd_bind_wp (sd_step_durability_segment_spec segments i.val acc frac s hlt_len hlen
        hs_at hden hinv)
      intro p hp
      rcases p with ⟨r, frac1⟩; dsimp only at hp
      cases r with
      | Err err =>
        cases err with
        | Overflow =>
          apply sd_bind_wp (sd_try_err_wp SegmentDurabilityKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        | EmptySegments => exact False.elim hp
        | TooManySegments => exact False.elim hp
        | ZeroCommonShares => exact False.elim hp
        | InvalidRoyaltyShare _ => exact False.elim hp
      | Ok next_acc =>
        apply sd_bind_wp (sd_try_ok_wp next_acc); intro cf hcf; rw [hcf]
        apply sd_bind_wp (sd_usize_add1_wp i (by omega)); intro i2 hi2
        simp only [WP.spec_ok]
        exact ⟨hi2, by rw [hi2]; exact hp⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    dsimp only; rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptySegments => exact False.elim hcf
        | TooManySegments => exact False.elim hcf
        | ZeroCommonShares => exact False.elim hcf
        | InvalidRoyaltyShare _ => exact False.elim hcf
    | cont st =>
      rcases st with ⟨next_acc, frac1, i2⟩; dsimp only
      have hrec := ih next_acc frac1 i2 (by omega) hcf.2
      unfold segment_durability.accumulate_durability_segments_loop at hrec
      exact hrec

private theorem sd_rat_finalize_drag_q {dn dd fd : ℕ} {w fn : ℚ}
    (hdd : 0 < dd) (hfd : 0 < fd)
    (hcross : (dn : ℚ) * (fd : ℚ) = (w * (fd : ℚ) + fn) * (dd : ℚ)) :
    (dn : ℚ) / (dd : ℚ) = w + fn / (fd : ℚ) := by
  have hd_q : (dd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdd)
  have hfd_q : (fd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfd)
  field_simp [hd_q, hfd_q]; linarith

private theorem sd_finalize_royalty_drag_spec
    (royalty_int_pos : U256) (drag_frac_num drag_frac_den : Std.U128)
    (hfden : 0 < drag_frac_den.val) :
    segment_durability.finalize_royalty_drag royalty_int_pos drag_frac_num drag_frac_den ⦃ res =>
      match res with
      | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok drag =>
          0 < drag.den.val ∧
          (drag.num.val : ℚ) / (drag.den.val : ℚ) =
            (u256Val royalty_int_pos : ℚ) + (drag_frac_num.val : ℚ) / (drag_frac_den.val : ℚ) ⦄ := by
  unfold segment_durability.finalize_royalty_drag
  apply sd_bind_wp (sub_u256_to_u128_spec royalty_int_pos { hi := 0#u128, lo := 0#u128 })
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some drag_int =>
    dsimp only at ho
    have hint_eq : drag_int.val = u256Val royalty_int_pos := by
      rw [sd_u256_zero, Nat.add_zero] at ho; exact ho
    apply sd_bind_wp (sd_checked_mul_wp drag_int drag_frac_den); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some drag_scaled =>
      dsimp only at ho1
      apply sd_bind_wp (sd_checked_add_wp drag_scaled drag_frac_num); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some drag_total_num =>
        dsimp only at ho2
        apply sd_bind_wp (reduce_rational_u128_spec drag_total_num drag_frac_den); intro r hr
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok drag =>
          dsimp only at hr; simp only [WP.spec_ok]
          refine ⟨hr.2.1, ?_⟩
          have htot_q : (drag_total_num.val : ℚ) =
              (u256Val royalty_int_pos : ℚ) * (drag_frac_den.val : ℚ) + (drag_frac_num.val : ℚ) := by
            rw [ho2, ho1, hint_eq]; push_cast; rfl
          have hcross_q : (drag.num.val : ℚ) * (drag_frac_den.val : ℚ) =
              ((u256Val royalty_int_pos : ℚ) * (drag_frac_den.val : ℚ) + (drag_frac_num.val : ℚ)) *
                (drag.den.val : ℚ) := by
            have h1 : (drag.num.val : ℚ) * (drag_frac_den.val : ℚ) =
                (drag_total_num.val : ℚ) * (drag.den.val : ℚ) := by exact_mod_cast hr.2.2.1
            rwa [htot_q] at h1
          exact sd_rat_finalize_drag_q hr.2.1 hfden hcross_q

private theorem sd_compute_senior_coverages_spec
    (rep : Std.I128) (perm_post : RationalI128) (charges : Std.U128) :
    segment_durability.compute_senior_coverages rep perm_post charges ⦃ res =>
      match res with
      | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok (rep_cov, perm_cov) =>
          if charges.val = 0 then
            rep_cov = none ∧ perm_cov = none
          else
            ∃ rc pc, rep_cov = some rc ∧ perm_cov = some pc ∧
              0 < rc.den.val ∧ 0 < pc.den.val ∧
              (rc.num.val : ℚ) / (rc.den.val : ℚ) = (rep.val : ℚ) / (charges.val : ℚ) ∧
              (pc.num.val : ℚ) / (pc.den.val : ℚ) =
                ((perm_post.num.val : ℚ) / (perm_post.den.val : ℚ)) / (charges.val : ℚ) ⦄ := by
  unfold segment_durability.compute_senior_coverages
  by_cases hc0 : charges = 0#u128
  · rw [if_pos hc0, WP.spec_ok]
    dsimp only; rw [if_pos (sd_u128_val_zero hc0)]; exact ⟨rfl, rfl⟩
  · rw [if_neg hc0]
    have hc_pos : 0 < charges.val := sd_u128_pos hc0
    apply sd_bind_wp (reduce_rational_i128_spec rep charges); intro r hr
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok rep_cov =>
      dsimp only at hr
      apply sd_bind_wp (sd_div_rational_i128_by_u128_spec perm_post charges); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some perm_cov =>
        dsimp only at ho; simp only [WP.spec_ok]
        rw [if_neg (Nat.ne_of_gt hc_pos)]
        have hrc_q : (rep_cov.num.val : ℚ) / (rep_cov.den.val : ℚ) =
            (rep.val : ℚ) / (charges.val : ℚ) := by
          have hd1 : (rep_cov.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr.2.1)
          have hd2 : (charges.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
          rw [div_eq_div_iff hd1 hd2]; exact_mod_cast hr.2.2.1
        exact ⟨rep_cov, perm_cov, rfl, rfl, hr.2.1, ho.2.2.1, hrc_q, ho.2.2.2⟩

/-! ### Complete audit postcondition -/

/-- Complete exact specification of a succeeded `evaluate_segment_durability` audit. -/
structure SegmentDurabilityOk (input : KernelSegmentDurabilityInput)
    (segments : Slice KernelOperatingSegment) (a : KernelSegmentDurabilityAudit) : Prop where
  seg_pos : 0 < segments.length
  seg_bound : segments.length ≤ 32
  common_pos : 0 < input.common_shares.val
  all_royalty_valid : ∀ j < segments.length,
    0 < (sdSegAt segments j).royalty_share_den.val ∧
      (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
  seg_count_eq : a.segment_count.val = segments.length
  perm_count_eq : a.permanent_segment_count.val = sdPermCount segments segments.length
  exp_count_eq : a.expiring_or_nonrecurring_count.val = sdExpCount segments segments.length
  rep_eq : a.total_reported_profit.val = sdReportedSum segments segments.length
  perm_pre_eq : a.permanent_pre_royalty_profit.val = sdPermPreSum segments segments.length
  exp_cap_eq : a.expiring_and_capped_profit.val =
    a.total_reported_profit.val - a.permanent_pre_royalty_profit.val
  royalty_den : 0 < a.total_royalty_drag.den.val
  royalty_eq : (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) =
    sdRoyaltyDragSumQ segments segments.length
  perm_post_den : 0 < a.permanent_post_royalty_profit.den.val
  perm_post_eq : (a.permanent_post_royalty_profit.num.val : ℚ) /
      (a.permanent_post_royalty_profit.den.val : ℚ) =
    (a.permanent_pre_royalty_profit.val : ℚ) -
      (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ)
  runoff_eq : a.total_finite_runoff_profit.val = sdFiniteRunoffSum segments segments.length
  perm_share_ok : if 0 < a.total_reported_profit.val then
      ∃ ps, a.permanent_profit_share = some ps ∧ 0 < ps.den.val ∧
        (ps.num.val : ℚ) / (ps.den.val : ℚ) =
          ((a.permanent_post_royalty_profit.num.val : ℚ) /
            (a.permanent_post_royalty_profit.den.val : ℚ)) / (a.total_reported_profit.val : ℚ)
    else a.permanent_profit_share = none
  senior_cov_ok : if input.senior_fixed_charges.val = 0 then
      a.reported_senior_coverage = none ∧ a.permanent_senior_coverage = none
    else
      ∃ rc pc, a.reported_senior_coverage = some rc ∧ a.permanent_senior_coverage = some pc ∧
        0 < rc.den.val ∧ 0 < pc.den.val ∧
        (rc.num.val : ℚ) / (rc.den.val : ℚ) =
          (a.total_reported_profit.val : ℚ) / (input.senior_fixed_charges.val : ℚ) ∧
        (pc.num.val : ℚ) / (pc.den.val : ℚ) =
          ((a.permanent_post_royalty_profit.num.val : ℚ) /
            (a.permanent_post_royalty_profit.den.val : ℚ)) / (input.senior_fixed_charges.val : ℚ)
  rep_bal_eq : a.reported_common_balance.val =
    a.total_reported_profit.val - (input.senior_fixed_charges.val : ℤ)
  perm_bal_den : 0 < a.permanent_common_balance.den.val
  perm_bal_eq : (a.permanent_common_balance.num.val : ℚ) / (a.permanent_common_balance.den.val : ℚ) =
    (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) -
      (input.senior_fixed_charges.val : ℚ)
  rep_eps_den : 0 < a.reported_common_eps.den.val
  rep_eps_eq : (a.reported_common_eps.num.val : ℚ) / (a.reported_common_eps.den.val : ℚ) =
    (a.reported_common_balance.val : ℚ) / (input.common_shares.val : ℚ)
  perm_eps_den : 0 < a.permanent_common_eps.den.val
  perm_eps_eq : (a.permanent_common_eps.num.val : ℚ) / (a.permanent_common_eps.den.val : ℚ) =
    ((a.permanent_common_balance.num.val : ℚ) / (a.permanent_common_balance.den.val : ℚ)) /
      (input.common_shares.val : ℚ)
  masked_iff : a.permanent_deficit_masked_by_expiring = true ↔
    0 ≤ a.reported_common_balance.val ∧
      (a.permanent_common_balance.num.val : ℚ) / (a.permanent_common_balance.den.val : ℚ) < 0

private theorem sd_num_lt_zero_iff (r : RationalI128) (hd : 0 < r.den.val) :
    decide (r.num < 0#i128) = true ↔ (r.num.val : ℚ) / (r.den.val : ℚ) < 0 := by
  have hd_pos : (0 : ℚ) < (r.den.val : ℚ) := Nat.cast_pos.mpr hd
  rw [decide_eq_true_eq, sd_i128_lt_zero_iff, div_lt_iff₀ hd_pos, zero_mul]
  exact_mod_cast Iff.rfl

private theorem sd_finalize_durability_audit_spec
    (segment_count : Std.Usize) (input : KernelSegmentDurabilityInput)
    (segments : Slice KernelOperatingSegment)
    (acc : DurabilityAcc) (fnum fden : Std.U128)
    (hcnt_eq : segment_count.val = segments.length)
    (hspos : 0 < segments.length) (hsbound : segments.length ≤ 32)
    (hcs : 0 < input.common_shares.val)
    (hall_valid : ∀ j < segments.length, 0 < (sdSegAt segments j).royalty_share_den.val ∧
      (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val)
    (hacc : SdAccumOk segments acc fnum fden) :
    segment_durability.finalize_durability_audit segment_count input acc fnum fden ⦃ res =>
      match res with
      | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok a => SegmentDurabilityOk input segments a ⦄ := by
  unfold segment_durability.finalize_durability_audit
  apply sd_bind_wp (acc_to_i128_spec acc.reported_acc); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some rep =>
    dsimp only at ho
    have hrep_eq : rep.val = sdReportedSum segments segments.length := by rw [ho, hacc.rep_eq]
    apply sd_bind_wp (acc_to_i128_spec acc.perm_pre_acc); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some perm_pre =>
      dsimp only at ho1
      have hpre_eq : perm_pre.val = sdPermPreSum segments segments.length := by rw [ho1, hacc.pre_eq]
      apply sd_bind_wp (sd_finalize_royalty_drag_spec acc.royalty_int_pos fnum fden hacc.fden_pos)
      intro r hr
      cases r with
      | Err err =>
        cases err with
        | Overflow =>
          apply sd_bind_wp (sd_try_err_wp SegmentDurabilityKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        | EmptySegments => exact False.elim hr
        | TooManySegments => exact False.elim hr
        | ZeroCommonShares => exact False.elim hr
        | InvalidRoyaltyShare _ => exact False.elim hr
      | Ok drag =>
        obtain ⟨hdrag_den, hdrag_eq⟩ := hr
        rw [hacc.drag_eq] at hdrag_eq
        apply sd_bind_wp (sd_try_ok_wp drag); intro cf hcf; rw [hcf]
        apply sd_bind_wp (sd_sub_i128_rational_u128_spec perm_pre drag); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some perm_post =>
          dsimp only at ho2
          obtain ⟨_, hpp_den, hpp_eq⟩ := ho2
          apply sd_bind_wp (add_u256_spec acc.reported_acc.pos acc.perm_pre_acc.neg); intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some exp_pos =>
            dsimp only at ho3
            apply sd_bind_wp (add_u256_spec acc.reported_acc.neg acc.perm_pre_acc.pos); intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some exp_neg =>
              dsimp only at ho4
              apply sd_bind_wp (acc_to_i128_spec { pos := exp_pos, neg := exp_neg }); intro o5 ho5
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some exp_cap =>
                dsimp only at ho5
                have hexp_eq : exp_cap.val = rep.val - perm_pre.val := by
                  unfold accVal at ho ho1 ho5; dsimp only at ho5
                  have h1 : (u256Val exp_pos : ℤ) = (u256Val acc.reported_acc.pos : ℤ) +
                      (u256Val acc.perm_pre_acc.neg : ℤ) := by
                    have := congrArg (fun n : ℕ => (n : ℤ)) ho3
                    simpa only [Int.natCast_add] using this
                  have h2 : (u256Val exp_neg : ℤ) = (u256Val acc.reported_acc.neg : ℤ) +
                      (u256Val acc.perm_pre_acc.pos : ℤ) := by
                    have := congrArg (fun n : ℕ => (n : ℤ)) ho4
                    simpa only [Int.natCast_add] using this
                  rw [ho5, h1, h2, ho, ho1]; ring
                dsimp only
                by_cases hrep_gt : rep > 0#i128
                · rw [if_pos hrep_gt]
                  have hrep_pos : 0 < rep.val := (sd_i128_gt_zero_iff _).mp hrep_gt
                  apply sd_bind_wp (abs_i128_to_u128_spec rep); intro rep_u hru
                  have hru_z : (rep_u.val : ℤ) = rep.val := by
                    have : (rep_u.val : ℤ) = |rep.val| := by rw [hru]; exact Int.natCast_natAbs _
                    rw [this, abs_of_pos hrep_pos]
                  apply sd_bind_wp (sd_div_rational_i128_by_u128_spec perm_post rep_u); intro o6 ho6
                  cases o6 with
                  | none => simp only [WP.spec_ok]
                  | some psh =>
                    dsimp only at ho6
                    have hpsh_eq : (psh.num.val : ℚ) / (psh.den.val : ℚ) =
                        ((perm_post.num.val : ℚ) / (perm_post.den.val : ℚ)) / (rep.val : ℚ) := by
                      have hru_q : (rep_u.val : ℚ) = (rep.val : ℚ) := by exact_mod_cast hru_z
                      rw [← hru_q]; exact ho6.2.2.2
                    apply sd_bind_wp (sd_compute_senior_coverages_spec rep perm_post input.senior_fixed_charges)
                    intro r1 hr1
                    cases r1 with
                    | Err err =>
                      cases err with
                      | Overflow =>
                        apply sd_bind_wp (sd_try_err_wp SegmentDurabilityKernelError.Overflow)
                        intro cf1 hcf1; rw [hcf1]
                        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                          core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                      | EmptySegments => exact False.elim hr1
                      | TooManySegments => exact False.elim hr1
                      | ZeroCommonShares => exact False.elim hr1
                      | InvalidRoyaltyShare _ => exact False.elim hr1
                    | Ok covs =>
                      rcases covs with ⟨rep_cov, perm_cov⟩
                      apply sd_bind_wp (sd_try_ok_wp (rep_cov, perm_cov)); intro cf1 hcf1; rw [hcf1]
                      apply sd_bind_wp (add_u256_spec acc.reported_acc.neg { hi := 0#u128, lo := input.senior_fixed_charges })
                      intro o7 ho7
                      cases o7 with
                      | none => simp only [WP.spec_ok]
                      | some rep_bal_neg =>
                        dsimp only at ho7
                        apply sd_bind_wp (acc_to_i128_spec { acc.reported_acc with neg := rep_bal_neg })
                        intro o8 ho8
                        cases o8 with
                        | none => simp only [WP.spec_ok]
                        | some rep_bal =>
                          dsimp only at ho8
                          have hrb_eq : rep_bal.val = rep.val - (input.senior_fixed_charges.val : ℤ) := by
                            unfold accVal at ho ho8; dsimp only at ho8
                            have hlo : u256Val { hi := 0#u128, lo := input.senior_fixed_charges } =
                                input.senior_fixed_charges.val := by unfold u256Val; simp
                            have hneg_z : (u256Val rep_bal_neg : ℤ) =
                                (u256Val acc.reported_acc.neg : ℤ) + (input.senior_fixed_charges.val : ℤ) := by
                              rw [hlo] at ho7
                              have := congrArg (fun n : ℕ => (n : ℤ)) ho7
                              simpa only [Int.natCast_add] using this
                            rw [ho8, hneg_z, ho]; ring
                          apply sd_bind_wp (sd_sub_rational_i128_u128_spec perm_post input.senior_fixed_charges)
                          intro o9 ho9
                          cases o9 with
                          | none => simp only [WP.spec_ok]
                          | some perm_bal =>
                            dsimp only at ho9
                            apply sd_bind_wp (reduce_rational_i128_spec rep_bal input.common_shares)
                            intro r2 hr2
                            cases r2 with
                            | Err _ => apply sd_ok_wp; trivial
                            | Ok rep_eps =>
                              dsimp only at hr2
                              have hre_q : (rep_eps.num.val : ℚ) / (rep_eps.den.val : ℚ) =
                                  (rep_bal.val : ℚ) / (input.common_shares.val : ℚ) := by
                                have hd1 : (rep_eps.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr2.2.1)
                                have hd2 : (input.common_shares.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcs)
                                rw [div_eq_div_iff hd1 hd2]; exact_mod_cast hr2.2.2.1
                              apply sd_bind_wp (sd_div_rational_i128_by_u128_spec perm_bal input.common_shares)
                              intro o10 ho10
                              cases o10 with
                              | none => simp only [WP.spec_ok]
                              | some perm_eps =>
                                dsimp only at ho10 ⊢
                                apply sd_ite_ok_wp
                                · intro hrb_ge
                                  dsimp only
                                  have hrb_nn : 0 ≤ rep_bal.val := (sd_i128_ge_zero_iff _).mp hrb_ge
                                  exact SegmentDurabilityOk.mk
                                    hspos hsbound hcs hall_valid hcnt_eq
                                    hacc.perm_eq hacc.exp_eq hrep_eq hpre_eq hexp_eq
                                    hdrag_den hdrag_eq hpp_den hpp_eq hacc.runoff_eq
                                    (by rw [if_pos hrep_pos]; exact ⟨psh, rfl, ho6.2.2.1, hpsh_eq⟩)
                                    hr1 hrb_eq ho9.2.1 ho9.2.2 hr2.2.1 hre_q ho10.2.2.1 ho10.2.2.2
                                    (by dsimp only; rw [sd_num_lt_zero_iff perm_bal ho9.2.1]
                                        exact ⟨fun h => ⟨hrb_nn, h⟩, fun h => h.2⟩)
                                · intro hrb_ge
                                  dsimp only
                                  have hrb_lt : rep_bal.val < 0 :=
                                    Int.not_le.mp (mt (sd_i128_ge_zero_iff rep_bal).mpr hrb_ge)
                                  exact SegmentDurabilityOk.mk
                                    hspos hsbound hcs hall_valid hcnt_eq
                                    hacc.perm_eq hacc.exp_eq hrep_eq hpre_eq hexp_eq
                                    hdrag_den hdrag_eq hpp_den hpp_eq hacc.runoff_eq
                                    (by rw [if_pos hrep_pos]; exact ⟨psh, rfl, ho6.2.2.1, hpsh_eq⟩)
                                    hr1 hrb_eq ho9.2.1 ho9.2.2 hr2.2.1 hre_q ho10.2.2.1 ho10.2.2.2
                                    (by dsimp only
                                        exact ⟨fun h => Bool.noConfusion h,
                                          fun h => absurd h.1 (Int.not_le.mpr hrb_lt)⟩)
                · rw [if_neg hrep_gt]
                  have hrep_le : ¬(0 < rep.val) := mt (sd_i128_gt_zero_iff rep).mpr hrep_gt
                  apply sd_bind_wp (sd_compute_senior_coverages_spec rep perm_post input.senior_fixed_charges)
                  intro r1 hr1
                  cases r1 with
                  | Err err =>
                    cases err with
                    | Overflow =>
                      apply sd_bind_wp (sd_try_err_wp SegmentDurabilityKernelError.Overflow)
                      intro cf1 hcf1; rw [hcf1]
                      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                    | EmptySegments => exact False.elim hr1
                    | TooManySegments => exact False.elim hr1
                    | ZeroCommonShares => exact False.elim hr1
                    | InvalidRoyaltyShare _ => exact False.elim hr1
                  | Ok covs =>
                    rcases covs with ⟨rep_cov, perm_cov⟩
                    apply sd_bind_wp (sd_try_ok_wp (rep_cov, perm_cov)); intro cf1 hcf1; rw [hcf1]
                    apply sd_bind_wp (add_u256_spec acc.reported_acc.neg { hi := 0#u128, lo := input.senior_fixed_charges })
                    intro o6 ho6
                    cases o6 with
                    | none => simp only [WP.spec_ok]
                    | some rep_bal_neg =>
                      dsimp only at ho6
                      apply sd_bind_wp (acc_to_i128_spec { acc.reported_acc with neg := rep_bal_neg })
                      intro o7 ho7
                      cases o7 with
                      | none => simp only [WP.spec_ok]
                      | some rep_bal =>
                        dsimp only at ho7
                        have hrb_eq : rep_bal.val = rep.val - (input.senior_fixed_charges.val : ℤ) := by
                          unfold accVal at ho ho7; dsimp only at ho7
                          have hlo : u256Val { hi := 0#u128, lo := input.senior_fixed_charges } =
                              input.senior_fixed_charges.val := by unfold u256Val; simp
                          have hneg_z : (u256Val rep_bal_neg : ℤ) =
                              (u256Val acc.reported_acc.neg : ℤ) + (input.senior_fixed_charges.val : ℤ) := by
                            rw [hlo] at ho6
                            have := congrArg (fun n : ℕ => (n : ℤ)) ho6
                            simpa only [Int.natCast_add] using this
                          rw [ho7, hneg_z, ho]; ring
                        apply sd_bind_wp (sd_sub_rational_i128_u128_spec perm_post input.senior_fixed_charges)
                        intro o8 ho8
                        cases o8 with
                        | none => simp only [WP.spec_ok]
                        | some perm_bal =>
                          dsimp only at ho8
                          apply sd_bind_wp (reduce_rational_i128_spec rep_bal input.common_shares)
                          intro r2 hr2
                          cases r2 with
                          | Err _ => apply sd_ok_wp; trivial
                          | Ok rep_eps =>
                            dsimp only at hr2
                            have hre_q : (rep_eps.num.val : ℚ) / (rep_eps.den.val : ℚ) =
                                (rep_bal.val : ℚ) / (input.common_shares.val : ℚ) := by
                              have hd1 : (rep_eps.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr2.2.1)
                              have hd2 : (input.common_shares.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcs)
                              rw [div_eq_div_iff hd1 hd2]; exact_mod_cast hr2.2.2.1
                            apply sd_bind_wp (sd_div_rational_i128_by_u128_spec perm_bal input.common_shares)
                            intro o9 ho9
                            cases o9 with
                            | none => simp only [WP.spec_ok]
                            | some perm_eps =>
                              dsimp only at ho9 ⊢
                              apply sd_ite_ok_wp
                              · intro hrb_ge
                                dsimp only
                                have hrb_nn : 0 ≤ rep_bal.val := (sd_i128_ge_zero_iff _).mp hrb_ge
                                exact SegmentDurabilityOk.mk
                                  hspos hsbound hcs hall_valid hcnt_eq
                                  hacc.perm_eq hacc.exp_eq hrep_eq hpre_eq hexp_eq
                                  hdrag_den hdrag_eq hpp_den hpp_eq hacc.runoff_eq
                                  (by rw [if_neg hrep_le])
                                  hr1 hrb_eq ho8.2.1 ho8.2.2 hr2.2.1 hre_q ho9.2.2.1 ho9.2.2.2
                                  (by dsimp only; rw [sd_num_lt_zero_iff perm_bal ho8.2.1]
                                      exact ⟨fun h => ⟨hrb_nn, h⟩, fun h => h.2⟩)
                              · intro hrb_ge
                                dsimp only
                                have hrb_lt : rep_bal.val < 0 :=
                                  Int.not_le.mp (mt (sd_i128_ge_zero_iff rep_bal).mpr hrb_ge)
                                exact SegmentDurabilityOk.mk
                                  hspos hsbound hcs hall_valid hcnt_eq
                                  hacc.perm_eq hacc.exp_eq hrep_eq hpre_eq hexp_eq
                                  hdrag_den hdrag_eq hpp_den hpp_eq hacc.runoff_eq
                                  (by rw [if_neg hrep_le])
                                  hr1 hrb_eq ho8.2.1 ho8.2.2 hr2.2.1 hre_q ho9.2.2.1 ho9.2.2.2
                                  (by dsimp only
                                      exact ⟨fun h => Bool.noConfusion h,
                                        fun h => absurd h.1 (Int.not_le.mpr hrb_lt)⟩)

/-! ### Top-level theorems -/

/-- Full functional and validation-precedence specification of `evaluate_segment_durability`. -/
theorem evaluate_segment_durability_spec
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment) :
    segment_durability.evaluate_segment_durability input segments ⦃ res =>
      match res with
      | core.result.Result.Err SegmentDurabilityKernelError.EmptySegments =>
          segments.length = 0
      | core.result.Result.Err SegmentDurabilityKernelError.TooManySegments =>
          32 < segments.length
      | core.result.Result.Err SegmentDurabilityKernelError.ZeroCommonShares =>
          0 < segments.length ∧ segments.length ≤ 32 ∧ input.common_shares.val = 0
      | core.result.Result.Err (SegmentDurabilityKernelError.InvalidRoyaltyShare idx) =>
          0 < segments.length ∧ segments.length ≤ 32 ∧ 0 < input.common_shares.val ∧
          idx.val < segments.length ∧
          ((sdSegAt segments idx.val).royalty_share_den.val = 0 ∨
            (sdSegAt segments idx.val).royalty_share_den.val <
              (sdSegAt segments idx.val).royalty_share_num.val) ∧
          ∀ j < idx.val, 0 < (sdSegAt segments j).royalty_share_den.val ∧
            (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
      | core.result.Result.Err SegmentDurabilityKernelError.Overflow =>
          0 < segments.length ∧ segments.length ≤ 32 ∧ 0 < input.common_shares.val ∧
          ∀ j < segments.length, 0 < (sdSegAt segments j).royalty_share_den.val ∧
            (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val
      | core.result.Result.Ok a => SegmentDurabilityOk input segments a ⦄ := by
  unfold segment_durability.evaluate_segment_durability
  have his_empty : core.slice.Slice.is_empty segments ⦃ b => b = true ↔ segments.length = 0 ⦄ := by
    step as ⟨b, hb⟩; simpa using hb
  apply sd_bind_wp his_empty; intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]; exact hb.mp rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hspos : 0 < segments.length := by
      have hne : segments.length ≠ 0 := by intro h; exact Bool.noConfusion (hb.mpr h)
      omega
    have hmax_val : (segment_durability.MAX_DURABILITY_SEGMENTS : Std.Usize).val = 32 := by
      unfold segment_durability.MAX_DURABILITY_SEGMENTS; decide
    by_cases htoo : Slice.len segments > segment_durability.MAX_DURABILITY_SEGMENTS
    · rw [if_pos htoo, WP.spec_ok]
      have hlen_eq : (Slice.len segments).val = segments.length := by scalar_tac
      have hgt : (segment_durability.MAX_DURABILITY_SEGMENTS : Std.Usize).val < (Slice.len segments).val := by
        scalar_tac
      omega
    · rw [if_neg htoo]
      have hsbound : segments.length ≤ 32 := by
        have hlen_eq : (Slice.len segments).val = segments.length := by scalar_tac
        have hle : (Slice.len segments).val ≤ (segment_durability.MAX_DURABILITY_SEGMENTS : Std.Usize).val := by
          scalar_tac
        omega
      by_cases hcs0 : input.common_shares = 0#u128
      · rw [if_pos hcs0, WP.spec_ok]
        exact ⟨hspos, hsbound, sd_u128_val_zero hcs0⟩
      · rw [if_neg hcs0]
        have hcs : 0 < input.common_shares.val := sd_u128_pos hcs0
        have h0z : (0#usize : Std.Usize).val = 0 := by decide
        have hval_spec := sd_validate_segments_loop_aux segments hsbound segments.length 0#usize
          (by rw [h0z, Nat.zero_add]) (by intro j hj; rw [h0z] at hj; exact absurd hj (Nat.not_lt_zero _))
        apply sd_bind_wp hval_spec; intro r hr
        cases r with
        | Err err =>
          cases err with
          | InvalidRoyaltyShare idx =>
            apply sd_bind_wp (sd_try_err_wp (SegmentDurabilityKernelError.InvalidRoyaltyShare idx))
            intro cf hcf; rw [hcf]
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            exact ⟨hspos, hsbound, hcs, hr.1, hr.2.1, hr.2.2⟩
          | EmptySegments => exact False.elim hr
          | TooManySegments => exact False.elim hr
          | ZeroCommonShares => exact False.elim hr
          | Overflow => exact False.elim hr
        | Ok _ =>
          apply sd_bind_wp (sd_try_ok_wp ()); intro cf hcf; rw [hcf]
          have hacc_spec : segment_durability.accumulate_durability_segments segments ⦃ r1 =>
              match r1 with
              | core.result.Result.Err SegmentDurabilityKernelError.Overflow => True
              | core.result.Result.Err _ => False
              | core.result.Result.Ok (final_acc, fnum, fden) =>
                  SdAccumOk segments final_acc fnum fden ⦄ := by
            unfold segment_durability.accumulate_durability_segments
            have husize : 64 ≤ Usize.max := by scalar_tac
            have h0len : (alloc.vec.Vec.new Std.U128).length < Usize.max := by
              change ([] : List Std.U128).length < Usize.max; simp; omega
            apply sd_bind_wp (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U128) 1#u128 h0len)
            intro init_den hinit_den
            have h0z : (0#usize : Std.Usize).val = 0 := by decide
            have hinit_den_val : init_den.val = [1#u128] := by
              simpa [alloc.vec.Vec.new] using hinit_den
            have h1u : (1#u128 : Std.U128).val = 1 := by decide
            have hbig_den : bigVal init_den.val = 1 := by
              rw [hinit_den_val]; simp [bigVal, h1u]
            have hinit_frac : ExactFracInv 0
                { num := alloc.vec.Vec.new Std.U128,
                  den := init_den,
                  den_factors := alloc.vec.Vec.new Std.U128 } := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro x hx; simp at hx
              · intro x hx; rw [hinit_den_val] at hx; simp at hx; rw [hx, h1u]; norm_num
              · rw [hbig_den]; exact Nat.zero_lt_one
              · rw [hbig_den]; simp [u128ListProd]
              · intro f hf; simp at hf
              · change init_den.val.length ≤ 1; rw [hinit_den_val]; simp
              · change ([] : List Std.U128).length ≤ 1; simp
              · change ([] : List Std.U128).length ≤ 0; simp
            have hinit : SdAccInv segments (0#usize : Std.Usize).val
                { permanent_count := 0#usize, expiring_count := 0#usize,
                  reported_acc := wide.SignedAcc256.ZERO,
                  perm_pre_acc := wide.SignedAcc256.ZERO,
                  royalty_int_pos := { hi := 0#u128, lo := 0#u128 },
                  finite_runoff := 0#u128 }
                { num := alloc.vec.Vec.new Std.U128,
                  den := init_den,
                  den_factors := alloc.vec.Vec.new Std.U128 } := by
              rw [h0z]
              refine
                { perm_eq := by dsimp only [sdPermCount]; decide,
                  exp_eq := by dsimp only [sdExpCount]; decide,
                  rep_eq := by simp [accVal, wide.SignedAcc256.ZERO, sd_u256_zero, sdReportedSum],
                  pre_eq := by simp [accVal, wide.SignedAcc256.ZERO, sd_u256_zero, sdPermPreSum],
                  frac_inv := hinit_frac,
                  drag_eq := by
                    dsimp only
                    rw [sd_u256_zero, hbig_den]
                    simp [bigVal, sdRoyaltyDragSumQ],
                  runoff_eq := by dsimp only [sdFiniteRunoffSum]; decide }
            exact sd_accumulate_durability_segments_loop_aux segments hsbound hr segments.length _ _ 0#usize
              (by omega) hinit
          apply sd_bind_wp hacc_spec; intro r1 hr1
          cases r1 with
          | Err err =>
            cases err with
            | Overflow =>
              apply sd_bind_wp (sd_try_err_wp SegmentDurabilityKernelError.Overflow)
              intro cf1 hcf1; rw [hcf1]
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
              exact ⟨hspos, hsbound, hcs, hr⟩
            | EmptySegments => exact False.elim hr1
            | TooManySegments => exact False.elim hr1
            | ZeroCommonShares => exact False.elim hr1
            | InvalidRoyaltyShare _ => exact False.elim hr1
          | Ok st =>
            rcases st with ⟨final_acc, fnum, fden⟩
            apply sd_bind_wp (sd_try_ok_wp (final_acc, fnum, fden)); intro cf1 hcf1; rw [hcf1]
            have hcnt_eq : (Slice.len segments).val = segments.length := by scalar_tac
            have hfin := sd_finalize_durability_audit_spec (Slice.len segments) input segments
              final_acc fnum fden hcnt_eq hspos hsbound hcs hr hr1
            apply sd_mono_wp hfin
            intro res hres_prop
            cases res with
            | Ok a => exact hres_prop
            | Err err =>
              cases err with
              | Overflow => exact ⟨hspos, hsbound, hcs, hr⟩
              | EmptySegments => exact False.elim hres_prop
              | TooManySegments => exact False.elim hres_prop
              | ZeroCommonShares => exact False.elim hres_prop
              | InvalidRoyaltyShare _ => exact False.elim hres_prop

/-- Exact profit and segment-count conservation: total reported profit decomposes without
    loss into permanent post-royalty profit plus total royalty drag plus expiring-and-capped
    profit, permanent pre-royalty profit equals permanent post-royalty profit plus royalty
    drag, and total segment count equals permanent count plus expiring/nonrecurring count. -/
theorem segment_durability_profit_conservation
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a) :
    (a.total_reported_profit.val : ℚ) =
      (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) +
        (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) +
        (a.expiring_and_capped_profit.val : ℚ) ∧
    (a.permanent_pre_royalty_profit.val : ℚ) =
      (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) +
        (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) ∧
    a.segment_count.val = a.permanent_segment_count.val + a.expiring_or_nonrecurring_count.val := by
  have hexp_q : (a.expiring_and_capped_profit.val : ℚ) =
      (a.total_reported_profit.val : ℚ) - (a.permanent_pre_royalty_profit.val : ℚ) := by
    exact_mod_cast hok.exp_cap_eq
  refine ⟨by rw [hok.perm_post_eq, hexp_q]; ring, by rw [hok.perm_post_eq]; ring, ?_⟩
  rw [hok.seg_count_eq, hok.perm_count_eq, hok.exp_count_eq]
  exact (sd_counts_sum segments segments.length).symm

private theorem sd_seg_perm_pre_le_profit (s : KernelOperatingSegment)
    (hnn : 0 ≤ s.current_operating_profit.val) :
    sdSegPermPre s ≤ s.current_operating_profit.val := by
  unfold sdSegPermPre
  cases s.durability with
  | Permanent =>
    cases s.contractual_profit_cap with
    | none => exact le_refl _
    | some cap =>
      dsimp only
      split_ifs with h
      · exact le_of_lt h.2
      · exact le_refl _
  | FiniteLife _ => exact hnn
  | Nonrecurring => exact hnn

private theorem sd_prefix_perm_pre_le_rep (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k, 0 ≤ (sdSegAt segments j).current_operating_profit.val) →
      sdPermPreSum segments k ≤ sdReportedSum segments k := by
  intro k
  induction k with
  | zero => intro _; exact le_refl 0
  | succ k ih =>
    intro hall
    have hprev := ih (fun j hj => hall j (by omega))
    have hcur := sd_seg_perm_pre_le_profit (sdSegAt segments k) (hall k (Nat.lt_succ_self k))
    simp only [sdPermPreSum, sdReportedSum]; omega

private theorem sd_prefix_perm_pre_lt_rep (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k, 0 ≤ (sdSegAt segments j).current_operating_profit.val) →
      (∃ j < k, 0 < (sdSegAt segments j).current_operating_profit.val ∧
        (sdSegAt segments j).durability ≠ KernelSegmentDurabilityKind.Permanent) →
      sdPermPreSum segments k < sdReportedSum segments k := by
  intro k
  induction k with
  | zero => intro _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hall ⟨j0, hj0, hpos0, hne0⟩
    have hcur := sd_seg_perm_pre_le_profit (sdSegAt segments k) (hall k (Nat.lt_succ_self k))
    by_cases hjk : j0 < k
    · have hprev := ih (fun j hj => hall j (by omega)) ⟨j0, hjk, hpos0, hne0⟩
      simp only [sdPermPreSum, sdReportedSum]; omega
    · have hjeq : j0 = k := by omega
      subst hjeq
      have hprev := sd_prefix_perm_pre_le_rep segments j0 (fun j hj => hall j (by omega))
      have hcur_zero : sdSegPermPre (sdSegAt segments j0) = 0 := by
        unfold sdSegPermPre
        cases hdur : (sdSegAt segments j0).durability with
        | Permanent => exact absurd hdur hne0
        | FiniteLife _ => rfl
        | Nonrecurring => rfl
      simp only [sdPermPreSum, sdReportedSum, hcur_zero]; omega

/-- Calumet & Hecla finite-life exhaustion law (Ch. 38, pp. 490-493): whenever all
    segments have non-negative operating profit and at least one strictly profitable
    finite-life or nonrecurring segment exists, permanent post-royalty profit is strictly
    less than reported profit, permanent profit share is strictly below `1`, and permanent
    common EPS is strictly below reported common EPS. -/
theorem segment_durability_calumet_hecla_exhaustion_law
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a)
    (hnn : ∀ j < segments.length, 0 ≤ (sdSegAt segments j).current_operating_profit.val)
    (hex : ∃ j < segments.length, 0 < (sdSegAt segments j).current_operating_profit.val ∧
      (sdSegAt segments j).durability ≠ KernelSegmentDurabilityKind.Permanent) :
    (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) <
      (a.total_reported_profit.val : ℚ) ∧
    (∃ ps, a.permanent_profit_share = some ps ∧ (ps.num.val : ℚ) / (ps.den.val : ℚ) < 1) ∧
    (a.permanent_common_eps.num.val : ℚ) / (a.permanent_common_eps.den.val : ℚ) <
      (a.reported_common_eps.num.val : ℚ) / (a.reported_common_eps.den.val : ℚ) := by
  have hlt_z := sd_prefix_perm_pre_lt_rep segments segments.length hnn hex
  have hrep_pos_z : 0 < a.total_reported_profit.val := by
    have hpre_nn : ∀ k, (∀ j < k, 0 ≤ (sdSegAt segments j).current_operating_profit.val) →
        0 ≤ sdPermPreSum segments k := by
      intro k
      induction k with
      | zero => intro _; exact le_refl 0
      | succ k ih =>
        intro h
        have hp := ih (fun j hj => h j (by omega))
        have hc : 0 ≤ sdSegPermPre (sdSegAt segments k) := by
          unfold sdSegPermPre
          cases (sdSegAt segments k).durability with
          | Permanent =>
            cases (sdSegAt segments k).contractual_profit_cap with
            | none => exact h k (Nat.lt_succ_self k)
            | some cap =>
              dsimp only
              split_ifs
              · exact Int.natCast_nonneg _
              · exact h k (Nat.lt_succ_self k)
          | FiniteLife _ => exact le_refl 0
          | Nonrecurring => exact le_refl 0
        simp only [sdPermPreSum]; omega
    have h1 := hpre_nn segments.length hnn
    rw [hok.rep_eq]; omega
  have hdrag_nn : (0 : ℚ) ≤ (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlt_q : (a.permanent_pre_royalty_profit.val : ℚ) < (a.total_reported_profit.val : ℚ) := by
    rw [hok.perm_pre_eq, hok.rep_eq]; exact_mod_cast hlt_z
  have hpost_lt : (a.permanent_post_royalty_profit.num.val : ℚ) /
      (a.permanent_post_royalty_profit.den.val : ℚ) < (a.total_reported_profit.val : ℚ) := by
    rw [hok.perm_post_eq]; linarith
  have hrep_pos_q : (0 : ℚ) < (a.total_reported_profit.val : ℚ) := Int.cast_pos.mpr hrep_pos_z
  have hcs_pos_q : (0 : ℚ) < (input.common_shares.val : ℚ) := Nat.cast_pos.mpr hok.common_pos
  refine ⟨hpost_lt, ?_, ?_⟩
  · have hps := hok.perm_share_ok
    rw [if_pos hrep_pos_z] at hps
    rcases hps with ⟨ps, hps_eq, _, hps_val⟩
    refine ⟨ps, hps_eq, ?_⟩
    rw [hps_val, div_lt_iff₀ hrep_pos_q, one_mul]; exact hpost_lt
  · rw [hok.perm_eps_eq, hok.rep_eps_eq, hok.perm_bal_eq]
    have hrb_q : (a.reported_common_balance.val : ℚ) =
        (a.total_reported_profit.val : ℚ) - (input.senior_fixed_charges.val : ℚ) := by
      exact_mod_cast hok.rep_bal_eq
    rw [hrb_q]
    exact div_lt_div_of_pos_right (by linarith) hcs_pos_q

private theorem sd_royalty_drag_seg_bounds (s : KernelOperatingSegment)
    (hden : 0 < s.royalty_share_den.val) (hle : s.royalty_share_num.val ≤ s.royalty_share_den.val) :
    0 ≤ sdSegRoyaltyDragQ s ∧ sdSegRoyaltyDragQ s ≤ max 0 (sdSegPermPre s : ℚ) := by
  unfold sdSegRoyaltyDragQ
  cases s.durability with
  | FiniteLife _ => exact ⟨le_refl 0, le_max_left _ _⟩
  | Nonrecurring => exact ⟨le_refl 0, le_max_left _ _⟩
  | Permanent =>
    split_ifs with hpos
    · have hpre_q : (0 : ℚ) < (sdSegPermPre s : ℚ) := Int.cast_pos.mpr hpos
      have hden_q : (0 : ℚ) < (s.royalty_share_den.val : ℚ) := Nat.cast_pos.mpr hden
      have hfrac_le : (s.royalty_share_num.val : ℚ) / (s.royalty_share_den.val : ℚ) ≤ 1 := by
        rw [div_le_iff₀ hden_q, one_mul]; exact_mod_cast hle
      constructor
      · exact div_nonneg (mul_nonneg (le_of_lt hpre_q) (Nat.cast_nonneg _)) (le_of_lt hden_q)
      · calc ((sdSegPermPre s : ℚ) * (s.royalty_share_num.val : ℚ)) / (s.royalty_share_den.val : ℚ)
            = (sdSegPermPre s : ℚ) * ((s.royalty_share_num.val : ℚ) / (s.royalty_share_den.val : ℚ)) := by ring
          _ ≤ (sdSegPermPre s : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le (le_of_lt hpre_q)
          _ = (sdSegPermPre s : ℚ) := mul_one _
          _ ≤ max 0 (sdSegPermPre s : ℚ) := le_max_right _ _
    · exact ⟨le_refl 0, le_max_left _ _⟩

private theorem sd_royalty_drag_sum_nonneg (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k, 0 < (sdSegAt segments j).royalty_share_den.val ∧
        (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val) →
      0 ≤ sdRoyaltyDragSumQ segments k := by
  intro k
  induction k with
  | zero => intro _; exact le_refl 0
  | succ k ih =>
    intro hall
    have hp := ih (fun j hj => hall j (by omega))
    have hc := (sd_royalty_drag_seg_bounds (sdSegAt segments k)
      (hall k (Nat.lt_succ_self k)).1 (hall k (Nat.lt_succ_self k)).2).1
    simp only [sdRoyaltyDragSumQ]; linarith

private theorem sd_royalty_drag_sum_pos (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k, 0 < (sdSegAt segments j).royalty_share_den.val ∧
        (sdSegAt segments j).royalty_share_num.val ≤ (sdSegAt segments j).royalty_share_den.val) →
      (∃ j < k, (sdSegAt segments j).durability = KernelSegmentDurabilityKind.Permanent ∧
        0 < sdSegPermPre (sdSegAt segments j) ∧ 0 < (sdSegAt segments j).royalty_share_num.val) →
      0 < sdRoyaltyDragSumQ segments k := by
  intro k
  induction k with
  | zero => intro _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hall ⟨j0, hj0, hperm0, hpre0, hrn0⟩
    have hc_nn := (sd_royalty_drag_seg_bounds (sdSegAt segments k)
      (hall k (Nat.lt_succ_self k)).1 (hall k (Nat.lt_succ_self k)).2).1
    by_cases hjk : j0 < k
    · have hp := ih (fun j hj => hall j (by omega)) ⟨j0, hjk, hperm0, hpre0, hrn0⟩
      simp only [sdRoyaltyDragSumQ]; linarith
    · have hjeq : j0 = k := by omega
      subst hjeq
      have hp := sd_royalty_drag_sum_nonneg segments j0 (fun j hj => hall j (by omega))
      have hc_pos : 0 < sdSegRoyaltyDragQ (sdSegAt segments j0) := by
        unfold sdSegRoyaltyDragQ; rw [hperm0, if_pos hpre0]
        exact div_pos (mul_pos (Int.cast_pos.mpr hpre0) (Nat.cast_pos.mpr hrn0))
          (Nat.cast_pos.mpr (hall j0 (Nat.lt_succ_self j0)).1)
      simp only [sdRoyaltyDragSumQ]; linarith

/-- Freeport Sulphur royalty compression law (Ch. 38, pp. 492-494): total royalty drag is
    always non-negative, permanent post-royalty profit is at most permanent pre-royalty
    profit, and whenever any permanent segment earns strictly positive pre-royalty profit
    under a positive royalty share, total royalty drag is strictly positive and strictly
    compresses permanent profit below permanent pre-royalty profit. -/
theorem segment_durability_freeport_royalty_compression_law
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a) :
    0 ≤ (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) ∧
    (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) ≤
      (a.permanent_pre_royalty_profit.val : ℚ) ∧
    ((∃ j < segments.length,
        (sdSegAt segments j).durability = KernelSegmentDurabilityKind.Permanent ∧
        0 < sdSegPermPre (sdSegAt segments j) ∧
        0 < (sdSegAt segments j).royalty_share_num.val) →
      0 < (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) ∧
      (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) <
        (a.permanent_pre_royalty_profit.val : ℚ)) := by
  have hdrag_nn : (0 : ℚ) ≤ (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hdrag_nn, by rw [hok.perm_post_eq]; linarith, ?_⟩
  intro hex
  have hpos := sd_royalty_drag_sum_pos segments segments.length hok.all_royalty_valid hex
  rw [← hok.royalty_eq] at hpos
  exact ⟨hpos, by rw [hok.perm_post_eq]; linarith⟩

/-- Interborough masked-deficit trap law (Ch. 38, pp. 488-490): the masked-deficit flag
    holds iff reported common balance is non-negative while permanent common balance is
    strictly negative; when triggered, permanent common EPS is strictly negative while
    reported common EPS is non-negative, and if senior fixed charges are positive then
    permanent senior coverage is strictly below `1` while reported senior coverage is at
    least `1`. -/
theorem segment_durability_interborough_trap_law
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a) :
    (a.permanent_deficit_masked_by_expiring = true ↔
      0 ≤ a.reported_common_balance.val ∧
        (a.permanent_common_balance.num.val : ℚ) / (a.permanent_common_balance.den.val : ℚ) < 0) ∧
    (a.permanent_deficit_masked_by_expiring = true →
      (a.permanent_common_eps.num.val : ℚ) / (a.permanent_common_eps.den.val : ℚ) < 0 ∧
      0 ≤ (a.reported_common_eps.num.val : ℚ) / (a.reported_common_eps.den.val : ℚ) ∧
      (0 < input.senior_fixed_charges.val →
        ∃ rc pc, a.reported_senior_coverage = some rc ∧ a.permanent_senior_coverage = some pc ∧
          (pc.num.val : ℚ) / (pc.den.val : ℚ) < 1 ∧
          1 ≤ (rc.num.val : ℚ) / (rc.den.val : ℚ))) := by
  refine ⟨hok.masked_iff, ?_⟩
  intro hmask
  obtain ⟨hrb_nn, hpb_lt⟩ := hok.masked_iff.mp hmask
  have hcs_pos : (0 : ℚ) < (input.common_shares.val : ℚ) := Nat.cast_pos.mpr hok.common_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [hok.perm_eps_eq, div_lt_iff₀ hcs_pos, zero_mul]; exact hpb_lt
  · rw [hok.rep_eps_eq]; exact div_nonneg (by exact_mod_cast hrb_nn) (le_of_lt hcs_pos)
  · intro hchg_pos
    have hsc := hok.senior_cov_ok
    rw [if_neg (Nat.ne_of_gt hchg_pos)] at hsc
    rcases hsc with ⟨rc, pc, hrc, hpc, _, _, hrc_q, hpc_q⟩
    have hchg_q : (0 : ℚ) < (input.senior_fixed_charges.val : ℚ) := Nat.cast_pos.mpr hchg_pos
    have hrep_ge : (input.senior_fixed_charges.val : ℚ) ≤ (a.total_reported_profit.val : ℚ) := by
      have : (a.reported_common_balance.val : ℚ) =
          (a.total_reported_profit.val : ℚ) - (input.senior_fixed_charges.val : ℚ) := by
        exact_mod_cast hok.rep_bal_eq
      have hrb_q : (0 : ℚ) ≤ (a.reported_common_balance.val : ℚ) := by exact_mod_cast hrb_nn
      linarith
    have hpp_lt : (a.permanent_post_royalty_profit.num.val : ℚ) /
        (a.permanent_post_royalty_profit.den.val : ℚ) < (input.senior_fixed_charges.val : ℚ) := by
      rw [hok.perm_bal_eq] at hpb_lt; linarith
    refine ⟨rc, pc, hrc, hpc, ?_, ?_⟩
    · rw [hpc_q, div_lt_iff₀ hchg_q, one_mul]; exact hpp_lt
    · rw [hrc_q, le_div_iff₀ hchg_q, one_mul]; exact hrep_ge

private theorem sd_clean_permanent_prefix (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k,
        (sdSegAt segments j).durability = KernelSegmentDurabilityKind.Permanent ∧
        (sdSegAt segments j).royalty_share_num.val = 0 ∧
        (∀ cap, (sdSegAt segments j).contractual_profit_cap = some cap →
          (sdSegAt segments j).current_operating_profit.val ≤ (cap.val : ℤ))) →
      sdPermPreSum segments k = sdReportedSum segments k ∧
      sdRoyaltyDragSumQ segments k = 0 ∧
      sdFiniteRunoffSum segments k = 0 ∧
      sdExpCount segments k = 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro hall
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun j hj => hall j (by omega))
    obtain ⟨hperm, hr0, hcap⟩ := hall k (Nat.lt_succ_self k)
    have hseg_pre : sdSegPermPre (sdSegAt segments k) =
        (sdSegAt segments k).current_operating_profit.val := by
      unfold sdSegPermPre; rw [hperm]
      cases hc : (sdSegAt segments k).contractual_profit_cap with
      | none => rfl
      | some cap =>
        dsimp only
        have hle := hcap cap hc
        rw [if_neg (by omega)]
    have hseg_drag : sdSegRoyaltyDragQ (sdSegAt segments k) = 0 := by
      unfold sdSegRoyaltyDragQ; rw [hperm]; dsimp only; split_ifs <;> simp [hr0]
    have hseg_run : sdSegFiniteRunoff (sdSegAt segments k) = 0 := by
      unfold sdSegFiniteRunoff; rw [hperm]
    have hseg_exp : sdSegIsExpiring (sdSegAt segments k) = 0 := by
      unfold sdSegIsExpiring; rw [hperm]
    simp only [sdPermPreSum, sdReportedSum, sdRoyaltyDragSumQ, sdFiniteRunoffSum, sdExpCount,
      hseg_pre, hseg_drag, hseg_run, hseg_exp, h1, h2, h3, h4, add_zero, and_self]

/-- Clean permanent identity: when every operating segment is permanent with zero royalty
    share and no binding profit cap, expiring/capped profit, royalty drag, and finite runoff
    all vanish, permanent post-royalty profit and common EPS equal their reported
    counterparts, and `permanent_deficit_masked_by_expiring` is false. -/
theorem segment_durability_clean_permanent_identity
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a)
    (hclean : ∀ j < segments.length,
      (sdSegAt segments j).durability = KernelSegmentDurabilityKind.Permanent ∧
      (sdSegAt segments j).royalty_share_num.val = 0 ∧
      (∀ cap, (sdSegAt segments j).contractual_profit_cap = some cap →
        (sdSegAt segments j).current_operating_profit.val ≤ (cap.val : ℤ))) :
    a.expiring_and_capped_profit.val = 0 ∧
    (a.total_royalty_drag.num.val : ℚ) / (a.total_royalty_drag.den.val : ℚ) = 0 ∧
    a.total_finite_runoff_profit.val = 0 ∧
    (a.permanent_post_royalty_profit.num.val : ℚ) / (a.permanent_post_royalty_profit.den.val : ℚ) =
      (a.total_reported_profit.val : ℚ) ∧
    (a.permanent_common_eps.num.val : ℚ) / (a.permanent_common_eps.den.val : ℚ) =
      (a.reported_common_eps.num.val : ℚ) / (a.reported_common_eps.den.val : ℚ) ∧
    a.permanent_deficit_masked_by_expiring = false := by
  obtain ⟨hpre_rep, hdrag0, hrun0, _⟩ := sd_clean_permanent_prefix segments segments.length hclean
  have hpp_eq_rep : (a.permanent_post_royalty_profit.num.val : ℚ) /
      (a.permanent_post_royalty_profit.den.val : ℚ) = (a.total_reported_profit.val : ℚ) := by
    rw [hok.perm_post_eq, hok.royalty_eq, hdrag0, sub_zero, hok.perm_pre_eq, hok.rep_eq, hpre_rep]
  have hpb_eq_rb : (a.permanent_common_balance.num.val : ℚ) /
      (a.permanent_common_balance.den.val : ℚ) = (a.reported_common_balance.val : ℚ) := by
    have hrb_q : (a.reported_common_balance.val : ℚ) =
        (a.total_reported_profit.val : ℚ) - (input.senior_fixed_charges.val : ℚ) := by
      exact_mod_cast hok.rep_bal_eq
    rw [hok.perm_bal_eq, hpp_eq_rep, hrb_q]
  refine ⟨by rw [hok.exp_cap_eq, hok.rep_eq, hok.perm_pre_eq, hpre_rep, sub_self],
    by rw [hok.royalty_eq, hdrag0],
    by rw [hok.runoff_eq, hrun0],
    hpp_eq_rep,
    by rw [hok.perm_eps_eq, hok.rep_eps_eq, hpb_eq_rb],
    ?_⟩
  cases hm : a.permanent_deficit_masked_by_expiring with
  | false => rfl
  | true =>
    obtain ⟨hrb_nn, hpb_lt⟩ := hok.masked_iff.mp hm
    rw [hpb_eq_rb] at hpb_lt
    have : (0 : ℚ) ≤ (a.reported_common_balance.val : ℚ) := by exact_mod_cast hrb_nn
    linarith

private theorem sd_finite_runoff_zero_prefix (segments : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k, ∀ rem,
        (sdSegAt segments j).durability = KernelSegmentDurabilityKind.FiniteLife rem →
        (sdSegAt segments j).current_operating_profit.val ≤ 0 ∨ rem.val = 0) →
      sdFiniteRunoffSum segments k = 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hall
    have hp := ih (fun j hj => hall j (by omega))
    have hc : sdSegFiniteRunoff (sdSegAt segments k) = 0 := by
      unfold sdSegFiniteRunoff
      cases hdur : (sdSegAt segments k).durability with
      | Permanent => rfl
      | Nonrecurring => rfl
      | FiniteLife rem =>
        dsimp only
        rcases hall k (Nat.lt_succ_self k) rem hdur with hle | h0
        · rw [if_neg (by omega)]
        · split_ifs <;> simp [h0]
    simp only [sdFiniteRunoffSum, hp, hc]

/-- Finite-life runoff conservation: `total_finite_runoff_profit` equals the exact sum of
    `current_operating_profit * remaining_periods` over strictly profitable finite-life
    segments, and vanishes whenever no finite-life segment has both positive profit and
    positive remaining periods. -/
theorem segment_durability_finite_runoff_conservation
    (input : KernelSegmentDurabilityInput) (segments : Slice KernelOperatingSegment)
    (a : KernelSegmentDurabilityAudit) (hok : SegmentDurabilityOk input segments a) :
    a.total_finite_runoff_profit.val = sdFiniteRunoffSum segments segments.length ∧
    ((∀ j < segments.length, ∀ rem,
        (sdSegAt segments j).durability = KernelSegmentDurabilityKind.FiniteLife rem →
        (sdSegAt segments j).current_operating_profit.val ≤ 0 ∨ rem.val = 0) →
      a.total_finite_runoff_profit.val = 0) := by
  refine ⟨hok.runoff_eq, fun h => by rw [hok.runoff_eq]; exact sd_finite_runoff_zero_prefix segments segments.length h⟩

private theorem sd_cap_tightening_seg (s1 s2 : KernelOperatingSegment)
    (hprof : s1.current_operating_profit = s2.current_operating_profit)
    (hdur : s1.durability = s2.durability)
    (hrn : s1.royalty_share_num = s2.royalty_share_num)
    (hrd : s1.royalty_share_den = s2.royalty_share_den)
    (hden : 0 < s1.royalty_share_den.val)
    (hle_r : s1.royalty_share_num.val ≤ s1.royalty_share_den.val)
    (hcap_le : match s1.contractual_profit_cap, s2.contractual_profit_cap with
      | _, none => True
      | some c1, some c2 => c1.val ≤ c2.val
      | none, some _ => False) :
    sdSegPermPre s1 ≤ sdSegPermPre s2 ∧
    (sdSegPermPre s1 : ℚ) - sdSegRoyaltyDragQ s1 ≤ (sdSegPermPre s2 : ℚ) - sdSegRoyaltyDragQ s2 := by
  have hpre_le : sdSegPermPre s1 ≤ sdSegPermPre s2 := by
    unfold sdSegPermPre; rw [hdur, hprof]
    cases s2.durability with
    | FiniteLife _ => exact le_refl 0
    | Nonrecurring => exact le_refl 0
    | Permanent =>
      cases hc1 : s1.contractual_profit_cap with
      | none =>
        cases hc2 : s2.contractual_profit_cap with
        | none => exact le_refl _
        | some c2 => rw [hc1, hc2] at hcap_le; exact False.elim hcap_le
      | some c1 =>
        cases hc2 : s2.contractual_profit_cap with
        | none =>
          dsimp only
          split_ifs with h
          · exact le_of_lt h.2
          · exact le_refl _
        | some c2 =>
          rw [hc1, hc2] at hcap_le
          dsimp only at hcap_le ⊢
          split_ifs with h1 h2
          · exact_mod_cast hcap_le
          · exact le_of_lt h1.2
          · omega
          · exact le_refl _
  refine ⟨hpre_le, ?_⟩
  unfold sdSegRoyaltyDragQ
  rw [hdur]
  cases hdur2 : s2.durability with
  | FiniteLife _ =>
    have h1 : sdSegPermPre s1 = 0 := by unfold sdSegPermPre; rw [hdur, hdur2]
    have h2 : sdSegPermPre s2 = 0 := by unfold sdSegPermPre; rw [hdur2]
    simp [h1, h2]
  | Nonrecurring =>
    have h1 : sdSegPermPre s1 = 0 := by unfold sdSegPermPre; rw [hdur, hdur2]
    have h2 : sdSegPermPre s2 = 0 := by unfold sdSegPermPre; rw [hdur2]
    simp [h1, h2]
  | Permanent =>
    rw [hrn, hrd]
    dsimp only
    have hden2 : (0 : ℚ) < (s2.royalty_share_den.val : ℚ) := by rw [← hrd]; exact Nat.cast_pos.mpr hden
    have hfrac_le1 : (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) ≤ 1 := by
      rw [← hrn, ← hrd, div_le_iff₀ (Nat.cast_pos.mpr hden), one_mul]; exact_mod_cast hle_r
    have hfrac_nn : (0 : ℚ) ≤ (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hden2)
    have hpre_q : (sdSegPermPre s1 : ℚ) ≤ (sdSegPermPre s2 : ℚ) := Int.cast_le.mpr hpre_le
    by_cases h1 : 0 < sdSegPermPre s1 <;> by_cases h2 : 0 < sdSegPermPre s2 <;>
      simp only [h1, h2, ↓reduceIte]
    · have hdiff_nn : (0 : ℚ) ≤ (sdSegPermPre s2 : ℚ) - (sdSegPermPre s1 : ℚ) := by linarith
      have hfactor_nn : (0 : ℚ) ≤ 1 - (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) := by
        linarith
      have hprod := mul_nonneg hdiff_nn hfactor_nn
      have hid1 : (sdSegPermPre s1 : ℚ) -
          (sdSegPermPre s1 : ℚ) * (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) =
          (sdSegPermPre s1 : ℚ) * (1 - (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ)) := by
        ring
      have hid2 : (sdSegPermPre s2 : ℚ) -
          (sdSegPermPre s2 : ℚ) * (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) =
          (sdSegPermPre s2 : ℚ) * (1 - (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ)) := by
        ring
      rw [hid1, hid2]; linarith
    · omega
    · have hp1 : (sdSegPermPre s1 : ℚ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
      have hp2 : (0 : ℚ) < (sdSegPermPre s2 : ℚ) := Int.cast_pos.mpr h2
      have hpos_post2 : (0 : ℚ) ≤ (sdSegPermPre s2 : ℚ) -
          (sdSegPermPre s2 : ℚ) * (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) := by
        have : (sdSegPermPre s2 : ℚ) * ((s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ)) ≤
            (sdSegPermPre s2 : ℚ) * 1 := mul_le_mul_of_nonneg_left hfrac_le1 (le_of_lt hp2)
        have hrew : (sdSegPermPre s2 : ℚ) * (s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ) =
            (sdSegPermPre s2 : ℚ) * ((s2.royalty_share_num.val : ℚ) / (s2.royalty_share_den.val : ℚ)) := by
          ring
        linarith
      linarith
    · linarith

private theorem sd_cap_tightening_prefix (s1 s2 : Slice KernelOperatingSegment) :
    ∀ k, (∀ j < k,
        0 < (sdSegAt s1 j).royalty_share_den.val ∧
        (sdSegAt s1 j).royalty_share_num.val ≤ (sdSegAt s1 j).royalty_share_den.val ∧
        (sdSegAt s1 j).current_operating_profit = (sdSegAt s2 j).current_operating_profit ∧
        (sdSegAt s1 j).durability = (sdSegAt s2 j).durability ∧
        (sdSegAt s1 j).royalty_share_num = (sdSegAt s2 j).royalty_share_num ∧
        (sdSegAt s1 j).royalty_share_den = (sdSegAt s2 j).royalty_share_den ∧
        match (sdSegAt s1 j).contractual_profit_cap, (sdSegAt s2 j).contractual_profit_cap with
        | _, none => True
        | some c1, some c2 => c1.val ≤ c2.val
        | none, some _ => False) →
      sdPermPreSum s1 k ≤ sdPermPreSum s2 k ∧
      (sdPermPreSum s1 k : ℚ) - sdRoyaltyDragSumQ s1 k ≤
        (sdPermPreSum s2 k : ℚ) - sdRoyaltyDragSumQ s2 k := by
  intro k
  induction k with
  | zero => intro _; simp [sdPermPreSum, sdRoyaltyDragSumQ]
  | succ k ih =>
    intro hall
    obtain ⟨hp1, hp2⟩ := ih (fun j hj => hall j (by omega))
    obtain ⟨hden, hle_r, hprof, hdur, hrn, hrd, hcap⟩ := hall k (Nat.lt_succ_self k)
    obtain ⟨hc1, hc2⟩ := sd_cap_tightening_seg (sdSegAt s1 k) (sdSegAt s2 k)
      hprof hdur hrn hrd hden hle_r hcap
    simp only [sdPermPreSum, sdRoyaltyDragSumQ]
    push_cast
    exact ⟨by omega, by linarith⟩

/-- Monotonicity in senior fixed charges and contractual profit caps: raising senior fixed
    charges (holding segments and common shares fixed) lowers reported and permanent common
    balances and EPS; tightening contractual profit caps on segments (holding profits,
    durability, royalty shares, charges, and shares fixed) lowers permanent pre-royalty and
    post-royalty profits and permanent common EPS. -/
theorem segment_durability_senior_charge_and_cap_monotonicity
    (in1 in2 : KernelSegmentDurabilityInput)
    (s1 s2 : Slice KernelOperatingSegment)
    (a1 a2 : KernelSegmentDurabilityAudit)
    (hok1 : SegmentDurabilityOk in1 s1 a1) (hok2 : SegmentDurabilityOk in2 s2 a2)
    (hcs : in1.common_shares = in2.common_shares) :
    (s1 = s2 → in1.senior_fixed_charges.val ≤ in2.senior_fixed_charges.val →
      a2.reported_common_balance.val ≤ a1.reported_common_balance.val ∧
      (a2.reported_common_eps.num.val : ℚ) / (a2.reported_common_eps.den.val : ℚ) ≤
        (a1.reported_common_eps.num.val : ℚ) / (a1.reported_common_eps.den.val : ℚ) ∧
      (a2.permanent_common_balance.num.val : ℚ) / (a2.permanent_common_balance.den.val : ℚ) ≤
        (a1.permanent_common_balance.num.val : ℚ) / (a1.permanent_common_balance.den.val : ℚ) ∧
      (a2.permanent_common_eps.num.val : ℚ) / (a2.permanent_common_eps.den.val : ℚ) ≤
        (a1.permanent_common_eps.num.val : ℚ) / (a1.permanent_common_eps.den.val : ℚ)) ∧
    (in1.senior_fixed_charges = in2.senior_fixed_charges →
      s1.length = s2.length →
      (∀ j < s1.length,
        (sdSegAt s1 j).current_operating_profit = (sdSegAt s2 j).current_operating_profit ∧
        (sdSegAt s1 j).durability = (sdSegAt s2 j).durability ∧
        (sdSegAt s1 j).royalty_share_num = (sdSegAt s2 j).royalty_share_num ∧
        (sdSegAt s1 j).royalty_share_den = (sdSegAt s2 j).royalty_share_den ∧
        match (sdSegAt s1 j).contractual_profit_cap, (sdSegAt s2 j).contractual_profit_cap with
        | _, none => True
        | some c1, some c2 => c1.val ≤ c2.val
        | none, some _ => False) →
      a1.permanent_pre_royalty_profit.val ≤ a2.permanent_pre_royalty_profit.val ∧
      (a1.permanent_post_royalty_profit.num.val : ℚ) / (a1.permanent_post_royalty_profit.den.val : ℚ) ≤
        (a2.permanent_post_royalty_profit.num.val : ℚ) / (a2.permanent_post_royalty_profit.den.val : ℚ) ∧
      (a1.permanent_common_eps.num.val : ℚ) / (a1.permanent_common_eps.den.val : ℚ) ≤
        (a2.permanent_common_eps.num.val : ℚ) / (a2.permanent_common_eps.den.val : ℚ)) := by
  have hcs_pos : (0 : ℚ) < (in1.common_shares.val : ℚ) := Nat.cast_pos.mpr hok1.common_pos
  constructor
  · intro hs_eq hchg_le
    subst hs_eq
    have hrep_eq : a1.total_reported_profit.val = a2.total_reported_profit.val := by
      rw [hok1.rep_eq, hok2.rep_eq]
    have hpp_eq : (a1.permanent_post_royalty_profit.num.val : ℚ) /
        (a1.permanent_post_royalty_profit.den.val : ℚ) =
        (a2.permanent_post_royalty_profit.num.val : ℚ) /
        (a2.permanent_post_royalty_profit.den.val : ℚ) := by
      rw [hok1.perm_post_eq, hok2.perm_post_eq, hok1.perm_pre_eq, hok2.perm_pre_eq,
        hok1.royalty_eq, hok2.royalty_eq]
    have hrb_le : a2.reported_common_balance.val ≤ a1.reported_common_balance.val := by
      rw [hok1.rep_bal_eq, hok2.rep_bal_eq, hrep_eq]; omega
    have hpb_le : (a2.permanent_common_balance.num.val : ℚ) / (a2.permanent_common_balance.den.val : ℚ) ≤
        (a1.permanent_common_balance.num.val : ℚ) / (a1.permanent_common_balance.den.val : ℚ) := by
      rw [hok1.perm_bal_eq, hok2.perm_bal_eq, hpp_eq]
      have : (in1.senior_fixed_charges.val : ℚ) ≤ (in2.senior_fixed_charges.val : ℚ) :=
        Nat.cast_le.mpr hchg_le
      linarith
    refine ⟨hrb_le, ?_, hpb_le, ?_⟩
    · rw [hok1.rep_eps_eq, hok2.rep_eps_eq, ← hcs]
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr hrb_le) (le_of_lt hcs_pos)
    · rw [hok1.perm_eps_eq, hok2.perm_eps_eq, ← hcs]
      exact div_le_div_of_nonneg_right hpb_le (le_of_lt hcs_pos)
  · intro hchg_eq hlen hsegs
    have hpref := sd_cap_tightening_prefix s1 s2 s1.length (fun j hj => by
      obtain ⟨hd, hle⟩ := hok1.all_royalty_valid j hj
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsegs j hj
      exact ⟨hd, hle, h1, h2, h3, h4, h5⟩)
    have hpost_le : (a1.permanent_post_royalty_profit.num.val : ℚ) /
        (a1.permanent_post_royalty_profit.den.val : ℚ) ≤
        (a2.permanent_post_royalty_profit.num.val : ℚ) /
        (a2.permanent_post_royalty_profit.den.val : ℚ) := by
      rw [hok1.perm_post_eq, hok2.perm_post_eq, hok1.perm_pre_eq, hok2.perm_pre_eq,
        hok1.royalty_eq, hok2.royalty_eq, ← hlen]
      exact hpref.2
    refine ⟨by rw [hok1.perm_pre_eq, hok2.perm_pre_eq, ← hlen]; exact hpref.1, hpost_le, ?_⟩
    rw [hok1.perm_eps_eq, hok2.perm_eps_eq, hok1.perm_bal_eq, hok2.perm_bal_eq, ← hcs, hchg_eq]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hcs_pos)

end SecurityAnalysis
