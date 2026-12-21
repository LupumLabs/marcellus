/-
  Machine-checked proofs of Ch. 37 earnings-record stability, L1 mean absolute
  deviation (MAD), peak-to-trough drawdown, half-record trend conservation,
  and deficit qualitative guards (Graham and Dodd, Security Analysis, Ch. 37,
  pp. 472-481: S. H. Kress vs. Hudson Motors vs. J. I. Case, Continental Baking
  vs. American Laundry Machinery).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.Participating
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.earnings_record

namespace SecurityAnalysis

private theorem er_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem er_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem er_u128_add_wp (a b : Std.U128) (h : a.val + b.val ≤ U128.max) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) (by simpa [U128.max] using h)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem er_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem er_u128_mul_wp (a b : Std.U128) (h : a.val * b.val ≤ U128.max) :
    (a * b) ⦃ z => z.val = a.val * b.val ⦄ := by
  have hspec := UScalar.mul_spec (x := a) (y := b) (by simpa [U128.max] using h)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem er_usize_add1_wp (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    (a + 1#usize) ⦃ z => z.val = a.val + 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hbound : a.val + (1#usize : Std.Usize).val ≤ UScalar.max UScalarTy.Usize := by
    have hmax : UScalar.max UScalarTy.Usize = Usize.max := by scalar_tac
    omega
  have hspec := UScalar.add_spec (x := a) (y := 1#usize) hbound
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; rw [h1] at hz_val; exact hz_val

private theorem er_usize_sub_wp (a b : Std.Usize) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem er_try_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

private theorem er_try_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := rfl

private theorem er_from_residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      T (core.convert.FromSame E) (core.result.Result.Err e) =
      ok (core.result.Result.Err e) := rfl

private theorem er_index_val (periods : Slice KernelEarningsPeriod) (idx : Std.Usize)
    (hlt : idx.val < periods.length) :
    Slice.index_usize periods idx ⦃ p => periods.val[idx.val]? = some p ⦄ := by
  have hspec := Slice.index_usize_spec periods idx hlt
  obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists hspec
  rw [hp_eq, WP.spec_ok]
  have hlen : idx.val < periods.val.length := hlt
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some hp_val.symm

/-- Integer earnings at index `k` of a period slice (`0` if out of bounds). -/
def erAt (periods : Slice KernelEarningsPeriod) (k : ℕ) : ℤ :=
  (periods.val[k]?.map (fun p => p.earnings.val)).getD 0

/-- Exact prefix sum of earnings over indices `0 .. k - 1`. -/
def erSumPrefix (periods : Slice KernelEarningsPeriod) : ℕ → ℤ
  | 0 => 0
  | k + 1 => erSumPrefix periods k + erAt periods k

/-- Exact second-half prefix sum over indices `fh ≤ j < k`. -/
def erSecondHalfSumPrefix (periods : Slice KernelEarningsPeriod) (fh : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => erSecondHalfSumPrefix periods fh k + (if k < fh then 0 else erAt periods k)

/-- Count of strictly negative (`< 0`) periods in `0 .. k - 1`. -/
def erDeficitCount (periods : Slice KernelEarningsPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => erDeficitCount periods k + (if erAt periods k < 0 then 1 else 0)

/-- Count of non-positive (`≤ 0`) periods in `0 .. k - 1`. -/
def erNonPosCount (periods : Slice KernelEarningsPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => erNonPosCount periods k + (if erAt periods k ≤ 0 then 1 else 0)

/-- Count of strictly positive (`> 0`) periods in `0 .. k - 1`. -/
def erPosCount (periods : Slice KernelEarningsPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => erPosCount periods k + (if 0 < erAt periods k then 1 else 0)

/-- Length of the trailing contiguous positive (`> 0`) run ending at prefix length `k`. -/
def erCurrentPosStreak (periods : Slice KernelEarningsPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if 0 < erAt periods k then erCurrentPosStreak periods k + 1 else 0

/-- Maximum contiguous positive (`> 0`) earnings run within `0 .. k - 1`. -/
def erLongestPosStreak (periods : Slice KernelEarningsPeriod) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (erLongestPosStreak periods k) (erCurrentPosStreak periods (k + 1))

private theorem er_streak_bounds (periods : Slice KernelEarningsPeriod) :
    ∀ k, erCurrentPosStreak periods k ≤ erLongestPosStreak periods k ∧
         erLongestPosStreak periods k ≤ erPosCount periods k := by
  intro k
  induction k with
  | zero => simp [erCurrentPosStreak, erLongestPosStreak, erPosCount]
  | succ k ih =>
    rcases ih with ⟨hcur_le, hlong_le⟩
    have hstep_cur : erCurrentPosStreak periods (k + 1) =
        if 0 < erAt periods k then erCurrentPosStreak periods k + 1 else 0 := rfl
    have hstep_pos : erPosCount periods (k + 1) =
        erPosCount periods k + (if 0 < erAt periods k then 1 else 0) := rfl
    have hstep_long : erLongestPosStreak periods (k + 1) =
        max (erLongestPosStreak periods k) (erCurrentPosStreak periods (k + 1)) := rfl
    have hcur_pos : erCurrentPosStreak periods (k + 1) ≤ erPosCount periods (k + 1) := by
      rw [hstep_cur, hstep_pos]; split_ifs <;> omega
    have hpos_mono : erPosCount periods k ≤ erPosCount periods (k + 1) := by
      rw [hstep_pos]; split_ifs <;> omega
    rw [hstep_long]
    exact ⟨le_max_right _ _, max_le (le_trans hlong_le hpos_mono) hcur_pos⟩

/-- Exact scaled L1 deviation numerator `∑_{j < k} |n * e_j - S|`. -/
def erMadNumPrefix (periods : Slice KernelEarningsPeriod) (S : ℤ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => erMadNumPrefix periods S n k + Int.natAbs ((n : ℤ) * erAt periods k - S)

private theorem er_count_partition (periods : Slice KernelEarningsPeriod) :
    ∀ k, erPosCount periods k + erNonPosCount periods k = k ∧
         erDeficitCount periods k ≤ erNonPosCount periods k := by
  intro k
  induction k with
  | zero => simp [erPosCount, erNonPosCount, erDeficitCount]
  | succ k ih =>
    rcases ih with ⟨hpart, hdef⟩
    unfold erPosCount erNonPosCount erDeficitCount
    split_ifs <;> omega

private theorem er_nonpos_zero_iff (periods : Slice KernelEarningsPeriod) :
    ∀ k, erNonPosCount periods k = 0 ↔ ∀ j < k, 0 < erAt periods j := by
  intro k
  induction k with
  | zero => simp [erNonPosCount]
  | succ k ih =>
    unfold erNonPosCount
    constructor
    · intro h j hj
      have h1 : erNonPosCount periods k = 0 := by omega
      have h2 : (if erAt periods k ≤ 0 then 1 else 0) = 0 := by omega
      by_cases hjk : j < k
      · exact ih.mp h1 j hjk
      · have heq : j = k := by omega
        rw [heq]
        by_contra hle
        have : erAt periods k ≤ 0 := by omega
        simp [this] at h2
    · intro hall
      have h1 : erNonPosCount periods k = 0 := ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      have hk : 0 < erAt periods k := hall k (Nat.lt_succ_self k)
      have hnot : ¬(erAt periods k ≤ 0) := by omega
      simp [h1, hnot]

private theorem er_half_sum_split (periods : Slice KernelEarningsPeriod) (fh : ℕ) :
    ∀ k, erSumPrefix periods k = erSumPrefix periods (min k fh) + erSecondHalfSumPrefix periods fh k := by
  intro k
  induction k with
  | zero => simp [erSumPrefix, erSecondHalfSumPrefix]
  | succ k ih =>
    by_cases hlt : k < fh
    · have hm1 : min (k + 1) fh = k + 1 := by omega
      have hm2 : min k fh = k := by omega
      rw [hm1]
      rw [hm2] at ih
      simp only [erSumPrefix, erSecondHalfSumPrefix, hlt, ↓reduceIte, add_zero]
      linarith
    · have hm1 : min (k + 1) fh = fh := by omega
      have hm2 : min k fh = fh := by omega
      rw [hm1]
      rw [hm2] at ih
      simp only [erSumPrefix, erSecondHalfSumPrefix, hlt, ↓reduceIte]
      linarith

private theorem er_sum_bounds (periods : Slice KernelEarningsPeriod) (lo hi : ℤ) :
    ∀ k, (∀ j < k, lo ≤ erAt periods j ∧ erAt periods j ≤ hi) →
      (k : ℤ) * lo ≤ erSumPrefix periods k ∧ erSumPrefix periods k ≤ (k : ℤ) * hi := by
  intro k
  induction k with
  | zero => intro _; simp [erSumPrefix]
  | succ k ih =>
    intro h
    have ⟨hlo, hhi⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have ⟨hklo, hkhi⟩ := h k (Nat.lt_succ_self k)
    unfold erSumPrefix
    push_cast
    exact ⟨by linarith, by linarith⟩

private theorem sub_i128_ge_to_u128_spec (hi lo : Std.I128) :
    sub_i128_ge_to_u128 hi lo ⦃ res =>
      (hi.val ≤ lo.val → res.val = 0) ∧
      (lo.val ≤ hi.val → (res.val : ℤ) = hi.val - lo.val) ⦄ := by
  unfold sub_i128_ge_to_u128
  by_cases hle : hi ≤ lo
  · simp only [hle, ↓reduceIte, WP.spec_ok]
    have hlev : hi.val ≤ lo.val := by scalar_tac
    have h0 : (0#u128 : Std.U128).val = 0 := by decide
    refine ⟨fun _ => h0, fun hge => by rw [h0]; omega⟩
  · simp only [hle, ↓reduceIte]
    have hltv : lo.val < hi.val := by scalar_tac
    apply er_bind_wp (non_negative_i128_to_u128_spec hi); intro o ho
    cases o with
    | none =>
      have hhi_neg : hi.val < 0 := ho
      apply er_bind_wp (negative_i128_magnitude_spec hi); intro o1 ho1
      cases o1 with
      | none => omega
      | some hi_mag =>
        rcases ho1 with ⟨_, hhi_mag⟩
        apply er_bind_wp (negative_i128_magnitude_spec lo); intro o2 ho2
        cases o2 with
        | none => omega
        | some lo_mag =>
          rcases ho2 with ⟨_, hlo_mag⟩
          dsimp only
          apply er_mono_wp (er_u128_sub_wp lo_mag hi_mag (by omega)); intro res hres_val
          exact ⟨fun h => by omega, fun _ => by omega⟩
    | some hi_u =>
      rcases ho with ⟨hhi_u, hhi_nn⟩
      apply er_bind_wp (non_negative_i128_to_u128_spec lo); intro o1 ho1
      cases o1 with
      | none =>
        have hlo_neg : lo.val < 0 := ho1
        apply er_bind_wp (negative_i128_magnitude_spec lo); intro o2 ho2
        cases o2 with
        | none => omega
        | some lo_mag =>
          rcases ho2 with ⟨_, hlo_mag⟩
          dsimp only
          have hadd_le : hi_u.val + lo_mag.val ≤ U128.max := by
            have h1 : hi.val ≤ 2 ^ 127 - 1 := by scalar_tac
            have h2 : -(2 ^ 127 : ℤ) ≤ lo.val := by scalar_tac
            have h3 : U128.max = 2 ^ 128 - 1 := by scalar_tac
            omega
          apply er_mono_wp (er_u128_add_wp hi_u lo_mag hadd_le); intro res hres_val
          exact ⟨fun h => by omega, fun _ => by omega⟩
      | some lo_u =>
        rcases ho1 with ⟨hlo_u, hlo_nn⟩
        dsimp only
        apply er_mono_wp (er_u128_sub_wp hi_u lo_u (by omega)); intro res hres_val
        exact ⟨fun h => by omega, fun _ => by omega⟩

private theorem acc_abs_u256_spec (acc : SignedAcc256) :
    acc_abs_u256 acc ⦃ opt =>
      match opt with
      | none => True
      | some out => u256Val out = Int.natAbs (accVal acc) ⦄ := by
  unfold acc_abs_u256
  apply er_bind_wp (cmp_u256_spec acc.pos acc.neg); intro ro hro
  rcases hro with ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt_v : u256Val acc.pos < u256Val acc.neg := hlt.mp rfl
    apply er_mono_wp (sub_u256_spec acc.neg acc.pos); intro o ho
    cases o with
    | none => trivial
    | some out =>
      dsimp only at ho ⊢
      unfold accVal
      have h1 : (u256Val out : ℤ) + (u256Val acc.pos : ℤ) = (u256Val acc.neg : ℤ) := by exact_mod_cast ho
      have h2 : (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = -(u256Val out : ℤ) := by linarith
      rw [h2, Int.natAbs_neg, Int.natAbs_natCast]
  | Equal =>
    have heq_v : u256Val acc.pos = u256Val acc.neg := heq.mp rfl
    simp only [WP.spec_ok]
    unfold accVal
    rw [heq_v, sub_self, Int.natAbs_zero]
    unfold u256Val; decide
  | Greater =>
    have hgt_v : u256Val acc.neg < u256Val acc.pos := hgt.mp rfl
    apply er_mono_wp (sub_u256_spec acc.pos acc.neg); intro o ho
    cases o with
    | none => trivial
    | some out =>
      dsimp only at ho ⊢
      unfold accVal
      have h1 : (u256Val out : ℤ) + (u256Val acc.neg : ℤ) = (u256Val acc.pos : ℤ) := by exact_mod_cast ho
      have h2 : (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = (u256Val out : ℤ) := by linarith
      rw [h2, Int.natAbs_natCast]

private def ScanInv (periods : Slice KernelEarningsPeriod) (fh k : ℕ) (acc : EarningsScanAcc) : Prop :=
  1 ≤ k ∧ k ≤ periods.length ∧
  accVal acc.sum_acc = erSumPrefix periods k ∧
  accVal acc.first_half_acc = erSumPrefix periods (min k fh) ∧
  accVal acc.second_half_acc = erSecondHalfSumPrefix periods fh k ∧
  acc.min_idx.val < k ∧
  acc.min_val.val = erAt periods acc.min_idx.val ∧
  (∀ j < k, acc.min_val.val ≤ erAt periods j) ∧
  (∀ j < acc.min_idx.val, acc.min_val.val < erAt periods j) ∧
  acc.max_idx.val < k ∧
  acc.max_val.val = erAt periods acc.max_idx.val ∧
  (∀ j < k, erAt periods j ≤ acc.max_val.val) ∧
  (∀ j < acc.max_idx.val, erAt periods j < acc.max_val.val) ∧
  acc.running_peak.val = acc.max_val.val ∧
  (∀ i j, i ≤ j → j < k → erAt periods i - erAt periods j ≤ (acc.max_drawdown.val : ℤ)) ∧
  (∃ i j, i ≤ j ∧ j < k ∧ erAt periods i - erAt periods j = (acc.max_drawdown.val : ℤ)) ∧
  acc.deficit_count.val = erDeficitCount periods k ∧
  acc.non_positive_count.val = erNonPosCount periods k ∧
  acc.positive_count.val = erPosCount periods k ∧
  acc.current_pos_streak.val = erCurrentPosStreak periods k ∧
  acc.longest_pos_streak.val = erLongestPosStreak periods k

private theorem step_earnings_scan_body_spec
    (periods : Slice KernelEarningsPeriod) (fh : Std.Usize) (idx : Std.Usize)
    (acc : EarningsScanAcc) (e : Std.I128)
    (hk_lt : idx.val < periods.length)
    (hlen_le : periods.length ≤ 32)
    (he_at : e.val = erAt periods idx.val)
    (hsum : accVal acc.sum_acc = erSumPrefix periods idx.val)
    (hfh : accVal acc.first_half_acc = erSumPrefix periods (min idx.val fh.val))
    (hsh : accVal acc.second_half_acc = erSecondHalfSumPrefix periods fh.val idx.val)
    (hmin_idx : idx.val = 0 → acc.min_idx.val = 0 ∧ acc.min_val = e)
    (hmin_pos : 0 < idx.val →
      acc.min_idx.val < idx.val ∧
      acc.min_val.val = erAt periods acc.min_idx.val ∧
      (∀ j < idx.val, acc.min_val.val ≤ erAt periods j) ∧
      (∀ j < acc.min_idx.val, acc.min_val.val < erAt periods j))
    (hmax_idx : idx.val = 0 → acc.max_idx.val = 0 ∧ acc.max_val = e)
    (hmax_pos : 0 < idx.val →
      acc.max_idx.val < idx.val ∧
      acc.max_val.val = erAt periods acc.max_idx.val ∧
      (∀ j < idx.val, erAt periods j ≤ acc.max_val.val) ∧
      (∀ j < acc.max_idx.val, erAt periods j < acc.max_val.val))
    (hpeak : acc.running_peak.val = acc.max_val.val)
    (hdd0 : idx.val = 0 → acc.max_drawdown.val = 0)
    (hdd_pos : 0 < idx.val →
      (∀ i j, i ≤ j → j < idx.val → erAt periods i - erAt periods j ≤ (acc.max_drawdown.val : ℤ)) ∧
      (∃ i j, i ≤ j ∧ j < idx.val ∧ erAt periods i - erAt periods j = (acc.max_drawdown.val : ℤ)))
    (hdef : acc.deficit_count.val = erDeficitCount periods idx.val)
    (hnp : acc.non_positive_count.val = erNonPosCount periods idx.val)
    (hpos : acc.positive_count.val = erPosCount periods idx.val)
    (hcur : acc.current_pos_streak.val = erCurrentPosStreak periods idx.val)
    (hlong : acc.longest_pos_streak.val = erLongestPosStreak periods idx.val) :
    step_earnings_scan acc e idx fh ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next => ScanInv periods fh.val (idx.val + 1) next ⦄ := by
  have hpart_k := er_count_partition periods idx.val
  have hstreak_k := er_streak_bounds periods idx.val
  have hdef_le_k : acc.deficit_count.val ≤ idx.val := by omega
  have hnp_le_k : acc.non_positive_count.val ≤ idx.val := by omega
  have hpos_le_k : acc.positive_count.val ≤ idx.val := by omega
  have hcur_le_k : acc.current_pos_streak.val ≤ idx.val := by omega
  have husize_32 : 32 ≤ Usize.max := by scalar_tac
  have hmin_spec :
      (if e < acc.min_val then ok (e, idx) else ok (acc.min_val, acc.min_idx)) ⦃ p =>
        p.2.val < idx.val + 1 ∧
        p.1.val = erAt periods p.2.val ∧
        (∀ j < idx.val + 1, p.1.val ≤ erAt periods j) ∧
        (∀ j < p.2.val, p.1.val < erAt periods j) ⦄ := by
    by_cases hlt : e < acc.min_val
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hltv : e.val < acc.min_val.val := by scalar_tac
      have hidx_pos : 0 < idx.val := by
        by_contra h0
        have hz : idx.val = 0 := by omega
        have := (hmin_idx hz).2; rw [this] at hltv; omega
      rcases hmin_pos hidx_pos with ⟨_, _, hall, _⟩
      refine ⟨Nat.lt_succ_self _, he_at, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j < idx.val
        · have := hall j hjk; omega
        · have : j = idx.val := by omega
          rw [this, he_at]
      · intro j hj; have := hall j hj; omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hgev : acc.min_val.val ≤ e.val := by scalar_tac
      by_cases hz : idx.val = 0
      · rcases hmin_idx hz with ⟨hi0, hv0⟩
        refine ⟨by omega, by rw [hi0, ← hz, ← he_at, hv0], ?_, ?_⟩
        · intro j hj
          have : j = 0 := by omega
          rw [this, ← hz, ← he_at, hv0]
        · intro j hj; omega
      · have hidx_pos : 0 < idx.val := by omega
        rcases hmin_pos hidx_pos with ⟨hmi, hmv, hall, hfirst⟩
        refine ⟨Nat.lt_succ_of_lt hmi, hmv, ?_, hfirst⟩
        intro j hj
        by_cases hjk : j < idx.val
        · exact hall j hjk
        · have : j = idx.val := by omega
          rw [this, ← he_at]; omega
  have hmax_spec :
      (if e > acc.max_val then ok (e, idx) else ok (acc.max_val, acc.max_idx)) ⦃ p =>
        p.2.val < idx.val + 1 ∧
        p.1.val = erAt periods p.2.val ∧
        (∀ j < idx.val + 1, erAt periods j ≤ p.1.val) ∧
        (∀ j < p.2.val, erAt periods j < p.1.val) ∧
        p.1.val = (if acc.max_val.val < e.val then e.val else acc.max_val.val) ⦄ := by
    by_cases hgt : e > acc.max_val
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hgtv : acc.max_val.val < e.val := by scalar_tac
      have hidx_pos : 0 < idx.val := by
        by_contra h0
        have hz : idx.val = 0 := by omega
        have := (hmax_idx hz).2; rw [this] at hgtv; omega
      rcases hmax_pos hidx_pos with ⟨_, _, hall, _⟩
      refine ⟨Nat.lt_succ_self _, he_at, ?_, ?_, by simp only [hgtv, ↓reduceIte]⟩
      · intro j hj
        by_cases hjk : j < idx.val
        · have := hall j hjk; omega
        · have : j = idx.val := by omega
          rw [this, he_at]
      · intro j hj; have := hall j hj; omega
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hlev : e.val ≤ acc.max_val.val := by scalar_tac
      have hnotlt : ¬(acc.max_val.val < e.val) := by omega
      by_cases hz : idx.val = 0
      · rcases hmax_idx hz with ⟨hi0, hv0⟩
        refine ⟨by omega, by rw [hi0, ← hz, ← he_at, hv0], ?_, ?_, by simp only [hnotlt, ↓reduceIte]⟩
        · intro j hj
          have : j = 0 := by omega
          rw [this, ← hz, ← he_at, hv0]
        · intro j hj; omega
      · have hidx_pos : 0 < idx.val := by omega
        rcases hmax_pos hidx_pos with ⟨hmi, hmv, hall, hfirst⟩
        refine ⟨Nat.lt_succ_of_lt hmi, hmv, ?_, hfirst, by simp only [hnotlt, ↓reduceIte]⟩
        intro j hj
        by_cases hjk : j < idx.val
        · exact hall j hjk
        · have : j = idx.val := by omega
          rw [this, ← he_at]; omega
  have hdd_spec :
      (if e ≥ acc.running_peak then ok (e, acc.max_drawdown)
        else do
          let dd ← sub_i128_ge_to_u128 acc.running_peak e
          let i ← if dd > acc.max_drawdown then ok dd else ok acc.max_drawdown
          ok (acc.running_peak, i)) ⦃ p =>
        p.1.val = (if acc.max_val.val < e.val then e.val else acc.max_val.val) ∧
        (∀ i j, i ≤ j → j < idx.val + 1 → erAt periods i - erAt periods j ≤ (p.2.val : ℤ)) ∧
        (∃ i j, i ≤ j ∧ j < idx.val + 1 ∧ erAt periods i - erAt periods j = (p.2.val : ℤ)) ⦄ := by
    by_cases hge : e ≥ acc.running_peak
    · simp only [hge, ↓reduceIte, WP.spec_ok]
      have hgev : acc.max_val.val ≤ e.val := by
        have : acc.running_peak.val ≤ e.val := by scalar_tac
        omega
      refine ⟨by split_ifs <;> omega, ?_, ?_⟩
      · intro i j hij hjk
        by_cases hj : j < idx.val
        · have hidx_pos : 0 < idx.val := by omega
          exact (hdd_pos hidx_pos).1 i j hij hj
        · have hjeq : j = idx.val := by omega
          rw [hjeq, ← he_at]
          by_cases hi : i < idx.val
          · have hidx_pos : 0 < idx.val := by omega
            have := (hmax_pos hidx_pos).2.2.1 i hi
            omega
          · have hieq : i = idx.val := by omega
            rw [hieq, ← he_at]; omega
      · by_cases hz : idx.val = 0
        · refine ⟨0, 0, le_refl 0, by omega, ?_⟩
          rw [hdd0 hz]; simp
        · rcases (hdd_pos (by omega)).2 with ⟨i, j, hij, hj, heq⟩
          exact ⟨i, j, hij, Nat.lt_succ_of_lt hj, heq⟩
    · simp only [hge, ↓reduceIte]
      have hltv : e.val < acc.running_peak.val := by scalar_tac
      have hidx_pos : 0 < idx.val := by
        by_contra h0
        have hz : idx.val = 0 := by omega
        have := (hmax_idx hz).2; rw [this] at hpeak; omega
      rcases hmax_pos hidx_pos with ⟨hmi, hmv, hmax_all, _⟩
      rcases hdd_pos hidx_pos with ⟨hdd_ub, hdd_wit⟩
      apply er_bind_wp (sub_i128_ge_to_u128_spec acc.running_peak e); intro dd hdd
      have hdd_val : (dd.val : ℤ) = acc.max_val.val - e.val := by
        have := hdd.2 (by omega); omega
      by_cases hgt_dd : dd > acc.max_drawdown
      · simp only [hgt_dd, ↓reduceIte, bind_tc_ok, WP.spec_ok]
        have hgt_ddv : acc.max_drawdown.val < dd.val := by scalar_tac
        refine ⟨by split_ifs <;> omega, ?_, ?_⟩
        · intro i j hij hjk
          by_cases hj : j < idx.val
          · have := hdd_ub i j hij hj; omega
          · have hjeq : j = idx.val := by omega
            rw [hjeq, ← he_at]
            by_cases hi : i < idx.val
            · have := hmax_all i hi; omega
            · have hieq : i = idx.val := by omega
              rw [hieq, ← he_at]; omega
        · exact ⟨acc.max_idx.val, idx.val, Nat.le_of_lt hmi, Nat.lt_succ_self _,
            by rw [← hmv, ← he_at, hdd_val]⟩
      · simp only [hgt_dd, ↓reduceIte, bind_tc_ok, WP.spec_ok]
        have hle_ddv : dd.val ≤ acc.max_drawdown.val := by scalar_tac
        refine ⟨by split_ifs <;> omega, ?_, ?_⟩
        · intro i j hij hjk
          by_cases hj : j < idx.val
          · exact hdd_ub i j hij hj
          · have hjeq : j = idx.val := by omega
            rw [hjeq, ← he_at]
            by_cases hi : i < idx.val
            · have := hmax_all i hi; omega
            · have hieq : i = idx.val := by omega
              rw [hieq, ← he_at]; omega
        · rcases hdd_wit with ⟨i, j, hij, hj, heq⟩
          exact ⟨i, j, hij, Nat.lt_succ_of_lt hj, heq⟩
  have hdef_spec :
      (if e < 0#i128 then acc.deficit_count + 1#usize else ok acc.deficit_count) ⦃ d =>
        d.val = erDeficitCount periods (idx.val + 1) ⦄ := by
    by_cases h : e < 0#i128
    · simp only [h, ↓reduceIte]
      have hv : e.val < 0 := by scalar_tac
      apply er_mono_wp (er_usize_add1_wp acc.deficit_count (by omega)); intro d hd_val
      unfold erDeficitCount; rw [← he_at]; simp only [hv, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have hv : ¬(e.val < 0) := by scalar_tac
      unfold erDeficitCount; rw [← he_at]; simp only [hv, ↓reduceIte]; omega
  have hnp_spec :
      (if e ≤ 0#i128 then acc.non_positive_count + 1#usize else ok acc.non_positive_count) ⦃ np =>
        np.val = erNonPosCount periods (idx.val + 1) ⦄ := by
    by_cases h : e ≤ 0#i128
    · simp only [h, ↓reduceIte]
      have hv : e.val ≤ 0 := by scalar_tac
      apply er_mono_wp (er_usize_add1_wp acc.non_positive_count (by omega)); intro np hnp_val
      unfold erNonPosCount; rw [← he_at]; simp only [hv, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, WP.spec_ok]
      have hv : ¬(e.val ≤ 0) := by scalar_tac
      unfold erNonPosCount; rw [← he_at]; simp only [hv, ↓reduceIte]; omega
  unfold step_earnings_scan
  apply er_bind_wp (acc_add_i128_spec acc.sum_acc e); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some sum_acc =>
    dsimp only at ho ⊢
    have hsum_next : accVal sum_acc = erSumPrefix periods (idx.val + 1) := by
      unfold erSumPrefix; rw [ho, hsum, he_at]
    by_cases hlt_fh : idx < fh
    · simp only [hlt_fh, ↓reduceIte]
      have hlt_fhv : idx.val < fh.val := by scalar_tac
      apply er_bind_wp (acc_add_i128_spec acc.first_half_acc e); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some fh_acc =>
        dsimp only at ho1 ⊢
        have hfh_next : accVal fh_acc = erSumPrefix periods (min (idx.val + 1) fh.val) := by
          have hm1 : min (idx.val + 1) fh.val = idx.val + 1 := by omega
          have hm2 : min idx.val fh.val = idx.val := by omega
          rw [hm1]; rw [hm2] at hfh; unfold erSumPrefix; rw [ho1, hfh, he_at]
        have hsh_next : accVal acc.second_half_acc = erSecondHalfSumPrefix periods fh.val (idx.val + 1) := by
          unfold erSecondHalfSumPrefix; simp only [hlt_fhv, ↓reduceIte, add_zero]; exact hsh
        apply er_bind_wp hmin_spec; rintro ⟨min_val, min_idx⟩ ⟨hm1, hm2, hm3, hm4⟩
        dsimp only at hm1 hm2 hm3 hm4 ⊢
        apply er_bind_wp hmax_spec; rintro ⟨max_val, max_idx⟩ ⟨hM1, hM2, hM3, hM4, hM5⟩
        dsimp only at hM1 hM2 hM3 hM4 hM5 ⊢
        apply er_bind_wp hdd_spec; rintro ⟨running_peak, max_drawdown⟩ ⟨hD1, hD2, hD3⟩
        dsimp only at hD1 hD2 hD3 ⊢
        apply er_bind_wp hdef_spec; intro deficit_count hdef_v
        apply er_bind_wp hnp_spec; intro non_positive_count hnp_v
        have hpeak_eq : running_peak.val = max_val.val := by rw [hD1, hM5]
        by_cases hpos_e : e > 0#i128
        · simp only [hpos_e, ↓reduceIte]
          have hpos_ev : 0 < e.val := by scalar_tac
          apply er_bind_wp (er_usize_add1_wp acc.current_pos_streak (by omega)); intro cur hcur_v
          have hcur_eq_er : cur.val = erCurrentPosStreak periods (idx.val + 1) := by
            unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hlong_spec : (if cur > acc.longest_pos_streak then ok cur else ok acc.longest_pos_streak) ⦃ l =>
              l.val = max acc.longest_pos_streak.val cur.val ⦄ := by
            by_cases hgt_l : cur > acc.longest_pos_streak
            · simp only [hgt_l, ↓reduceIte, WP.spec_ok]
              have : acc.longest_pos_streak.val < cur.val := by scalar_tac
              omega
            · simp only [hgt_l, ↓reduceIte, WP.spec_ok]
              have : cur.val ≤ acc.longest_pos_streak.val := by scalar_tac
              omega
          apply er_bind_wp hlong_spec; intro longest hlong_v
          apply er_bind_wp (er_usize_add1_wp acc.positive_count (by omega)); intro positive_count hpc_v
          simp only [WP.spec_ok]
          unfold ScanInv; dsimp only
          have hpc_eq_er : positive_count.val = erPosCount periods (idx.val + 1) := by
            unfold erPosCount; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hlong_eq_er : longest.val = erLongestPosStreak periods (idx.val + 1) := by
            unfold erLongestPosStreak; rw [hlong_v, hlong, hcur_eq_er]
          exact ⟨by omega, by omega, hsum_next, hfh_next, hsh_next,
            hm1, hm2, hm3, hm4, hM1, hM2, hM3, hM4, hpeak_eq, hD2, hD3,
            hdef_v, hnp_v, hpc_eq_er, hcur_eq_er, hlong_eq_er⟩
        · simp only [hpos_e, ↓reduceIte, WP.spec_ok]
          have hpos_ev : ¬(0 < e.val) := by scalar_tac
          unfold ScanInv; dsimp only
          have hpc_eq_er : acc.positive_count.val = erPosCount periods (idx.val + 1) := by
            unfold erPosCount; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hcur_eq_er : (0#usize : Std.Usize).val = erCurrentPosStreak periods (idx.val + 1) := by
            unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; decide
          have hlong_eq_er : acc.longest_pos_streak.val = erLongestPosStreak periods (idx.val + 1) := by
            unfold erLongestPosStreak
            have hcur0 : erCurrentPosStreak periods (idx.val + 1) = 0 := by
              unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]
            rw [hcur0, Nat.max_zero, hlong]
          exact ⟨by omega, by omega, hsum_next, hfh_next, hsh_next,
            hm1, hm2, hm3, hm4, hM1, hM2, hM3, hM4, hpeak_eq, hD2, hD3,
            hdef_v, hnp_v, hpc_eq_er, hcur_eq_er, hlong_eq_er⟩
    · simp only [hlt_fh, ↓reduceIte]
      have hge_fhv : ¬(idx.val < fh.val) := by scalar_tac
      apply er_bind_wp (acc_add_i128_spec acc.second_half_acc e); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some sh_acc =>
        dsimp only at ho1 ⊢
        have hfh_next : accVal acc.first_half_acc = erSumPrefix periods (min (idx.val + 1) fh.val) := by
          have hm1 : min (idx.val + 1) fh.val = fh.val := by omega
          have hm2 : min idx.val fh.val = fh.val := by omega
          rw [hm1]; rw [hm2] at hfh; exact hfh
        have hsh_next : accVal sh_acc = erSecondHalfSumPrefix periods fh.val (idx.val + 1) := by
          unfold erSecondHalfSumPrefix; simp only [hge_fhv, ↓reduceIte]; rw [ho1, hsh, he_at]
        apply er_bind_wp hmin_spec; rintro ⟨min_val, min_idx⟩ ⟨hm1, hm2, hm3, hm4⟩
        dsimp only at hm1 hm2 hm3 hm4 ⊢
        apply er_bind_wp hmax_spec; rintro ⟨max_val, max_idx⟩ ⟨hM1, hM2, hM3, hM4, hM5⟩
        dsimp only at hM1 hM2 hM3 hM4 hM5 ⊢
        apply er_bind_wp hdd_spec; rintro ⟨running_peak, max_drawdown⟩ ⟨hD1, hD2, hD3⟩
        dsimp only at hD1 hD2 hD3 ⊢
        apply er_bind_wp hdef_spec; intro deficit_count hdef_v
        apply er_bind_wp hnp_spec; intro non_positive_count hnp_v
        have hpeak_eq : running_peak.val = max_val.val := by rw [hD1, hM5]
        by_cases hpos_e : e > 0#i128
        · simp only [hpos_e, ↓reduceIte]
          have hpos_ev : 0 < e.val := by scalar_tac
          apply er_bind_wp (er_usize_add1_wp acc.current_pos_streak (by omega)); intro cur hcur_v
          have hcur_eq_er : cur.val = erCurrentPosStreak periods (idx.val + 1) := by
            unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hlong_spec : (if cur > acc.longest_pos_streak then ok cur else ok acc.longest_pos_streak) ⦃ l =>
              l.val = max acc.longest_pos_streak.val cur.val ⦄ := by
            by_cases hgt_l : cur > acc.longest_pos_streak
            · simp only [hgt_l, ↓reduceIte, WP.spec_ok]
              have : acc.longest_pos_streak.val < cur.val := by scalar_tac
              omega
            · simp only [hgt_l, ↓reduceIte, WP.spec_ok]
              have : cur.val ≤ acc.longest_pos_streak.val := by scalar_tac
              omega
          apply er_bind_wp hlong_spec; intro longest hlong_v
          apply er_bind_wp (er_usize_add1_wp acc.positive_count (by omega)); intro positive_count hpc_v
          simp only [WP.spec_ok]
          unfold ScanInv; dsimp only
          have hpc_eq_er : positive_count.val = erPosCount periods (idx.val + 1) := by
            unfold erPosCount; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hlong_eq_er : longest.val = erLongestPosStreak periods (idx.val + 1) := by
            unfold erLongestPosStreak; rw [hlong_v, hlong, hcur_eq_er]
          exact ⟨by omega, by omega, hsum_next, hfh_next, hsh_next,
            hm1, hm2, hm3, hm4, hM1, hM2, hM3, hM4, hpeak_eq, hD2, hD3,
            hdef_v, hnp_v, hpc_eq_er, hcur_eq_er, hlong_eq_er⟩
        · simp only [hpos_e, ↓reduceIte, WP.spec_ok]
          have hpos_ev : ¬(0 < e.val) := by scalar_tac
          unfold ScanInv; dsimp only
          have hpc_eq_er : acc.positive_count.val = erPosCount periods (idx.val + 1) := by
            unfold erPosCount; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; omega
          have hcur_eq_er : (0#usize : Std.Usize).val = erCurrentPosStreak periods (idx.val + 1) := by
            unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]; decide
          have hlong_eq_er : acc.longest_pos_streak.val = erLongestPosStreak periods (idx.val + 1) := by
            unfold erLongestPosStreak
            have hcur0 : erCurrentPosStreak periods (idx.val + 1) = 0 := by
              unfold erCurrentPosStreak; rw [← he_at]; simp only [hpos_ev, ↓reduceIte]
            rw [hcur0, Nat.max_zero, hlong]
          exact ⟨by omega, by omega, hsum_next, hfh_next, hsh_next,
            hm1, hm2, hm3, hm4, hM1, hM2, hM3, hM4, hpeak_eq, hD2, hD3,
            hdef_v, hnp_v, hpc_eq_er, hcur_eq_er, hlong_eq_er⟩

private theorem scan_earnings_periods_loop_aux
    (periods : Slice KernelEarningsPeriod) (fh : Std.Usize) (hlen_le : periods.length ≤ 32) :
    ∀ (rem : ℕ) (acc : EarningsScanAcc) (i : Std.Usize),
      i.val + rem = periods.length →
      ScanInv periods fh.val i.val acc →
      scan_earnings_periods_loop periods fh acc i ⦃ res =>
        match res with
        | core.result.Result.Err .Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok final_acc => ScanInv periods fh.val periods.length final_acc ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro acc i hsum hinv
    unfold scan_earnings_periods_loop
    rw [loop]
    dsimp only
    have hnotlt : ¬(i < Slice.len periods) := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have hbody : scan_earnings_periods_loop.body periods fh acc i = ok (done (core.result.Result.Ok acc)) := by
      unfold scan_earnings_periods_loop.body
      simp only [hnotlt, ↓reduceIte]
    rw [hbody]
    simp only [WP.spec_ok]
    have hieq : i.val = periods.length := by omega
    rw [← hieq]
    exact hinv
  | succ rem ih =>
    intro acc i hsum hinv
    unfold scan_earnings_periods_loop
    rw [loop]
    dsimp only
    have hlt_len : i.val < periods.length := by omega
    have hlt_s : i < Slice.len periods := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have husize_32 : 32 ≤ Usize.max := by scalar_tac
    have hstep_body : scan_earnings_periods_loop.body periods fh acc i ⦃ cf =>
        match cf with
        | cont (next_acc, i2) => i2.val = i.val + 1 ∧ ScanInv periods fh.val i2.val next_acc
        | done (core.result.Result.Err .Overflow) => True
        | done _ => False ⦄ := by
      unfold scan_earnings_periods_loop.body
      simp only [hlt_s, ↓reduceIte]
      apply er_bind_wp (er_index_val periods i hlt_len); intro kep hkep
      have he_at : kep.earnings.val = erAt periods i.val := by
        unfold erAt; rw [hkep]; rfl
      rcases hinv with ⟨hi_pos, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        h15, h16, h17, h18, h19⟩
      apply er_bind_wp (step_earnings_scan_body_spec periods fh i acc kep.earnings hlt_len hlen_le he_at
        h1 h2 h3 (fun h0 => by omega) (fun _ => ⟨h4, h5, h6, h7⟩)
        (fun h0 => by omega) (fun _ => ⟨h8, h9, h10, h11⟩)
        h12 (fun h0 => by omega) (fun _ => ⟨h13, h14⟩)
        h15 h16 h17 h18 h19)
      intro r hr
      cases r with
      | Ok val =>
        rw [er_try_branch_ok, bind_tc_ok]
        apply er_bind_wp (er_usize_add1_wp i (by omega)); intro i2 hi2_val
        simp only [WP.spec_ok]
        exact ⟨hi2_val, by rw [hi2_val]; exact hr⟩
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr
        | TooManyPeriods => exact False.elim hr
        | Overflow =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hstep_body
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptyPeriods => exact False.elim hcf
        | TooManyPeriods => exact False.elim hcf
    | cont st =>
      rcases st with ⟨next_acc, i2⟩
      rcases hcf with ⟨hi2_val, hinv_next⟩
      dsimp only
      have hrec := ih next_acc i2 (by omega) hinv_next
      unfold scan_earnings_periods_loop at hrec
      exact hrec

private theorem scan_earnings_periods_spec
    (periods : Slice KernelEarningsPeriod) (fh : Std.Usize)
    (hpos : 0 < periods.length) (hlen_le : periods.length ≤ 32) :
    scan_earnings_periods periods fh ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok acc => ScanInv periods fh.val periods.length acc ⦄ := by
  unfold scan_earnings_periods
  apply er_bind_wp (er_index_val periods 0#usize (by scalar_tac)); intro kep hkep
  have h0v : (0#usize : Std.Usize).val = 0 := by decide
  have he_at : kep.earnings.val = erAt periods (0#usize : Std.Usize).val := by
    unfold erAt; rw [hkep]; rfl
  apply er_bind_wp (step_earnings_scan_body_spec periods fh 0#usize
    { sum_acc := SignedAcc256.ZERO, first_half_acc := SignedAcc256.ZERO,
      second_half_acc := SignedAcc256.ZERO, min_val := kep.earnings, max_val := kep.earnings,
      min_idx := 0#usize, max_idx := 0#usize, running_peak := kep.earnings,
      max_drawdown := 0#u128, deficit_count := 0#usize, non_positive_count := 0#usize,
      positive_count := 0#usize, current_pos_streak := 0#usize, longest_pos_streak := 0#usize }
    kep.earnings (by scalar_tac) hlen_le he_at
    (by simp [accVal_zero, h0v, erSumPrefix])
    (by simp [accVal_zero, h0v, erSumPrefix])
    (by simp [accVal_zero, h0v, erSecondHalfSumPrefix])
    (fun _ => ⟨h0v, rfl⟩) (fun h => by omega)
    (fun _ => ⟨h0v, rfl⟩) (fun h => by omega)
    rfl (fun _ => by dsimp only; decide) (fun h => by omega)
    (by simp [h0v, erDeficitCount])
    (by simp [h0v, erNonPosCount])
    (by simp [h0v, erPosCount])
    (by simp [h0v, erCurrentPosStreak]) (by simp [h0v, erLongestPosStreak]))
  intro r hr
  cases r with
  | Ok val =>
    rw [er_try_branch_ok, bind_tc_ok]
    exact scan_earnings_periods_loop_aux periods fh hlen_le (periods.length - 1) val 1#usize
      (by scalar_tac) hr
  | Err err =>
    cases err with
    | EmptyPeriods => exact False.elim hr
    | TooManyPeriods => exact False.elim hr
    | Overflow =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

private theorem sum_scaled_abs_deviations_wide_loop_aux
    (periods : Slice KernelEarningsPeriod) (sum_acc : SignedAcc256) (n_u : Std.U128)
    (hn_eq : n_u.val = periods.length) (hlen_le : periods.length ≤ 32) :
    ∀ (rem : ℕ) (total_dev : U256) (i : Std.Usize),
      i.val + rem = periods.length →
      u256Val total_dev = erMadNumPrefix periods (accVal sum_acc) periods.length i.val →
      sum_scaled_abs_deviations_wide_loop periods sum_acc n_u total_dev i ⦃ res =>
        match res with
        | core.result.Result.Err .Overflow => True
        | core.result.Result.Err _ => False
        | core.result.Result.Ok out =>
            u256Val out = erMadNumPrefix periods (accVal sum_acc) periods.length periods.length ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro total_dev i hsum hinv
    unfold sum_scaled_abs_deviations_wide_loop
    rw [loop]
    dsimp only
    have hnotlt : ¬(i < Slice.len periods) := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have hbody : sum_scaled_abs_deviations_wide_loop.body periods sum_acc n_u total_dev i =
        ok (done (core.result.Result.Ok total_dev)) := by
      unfold sum_scaled_abs_deviations_wide_loop.body
      simp only [hnotlt, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    have hieq : i.val = periods.length := by omega
    rw [hieq] at hinv
    exact hinv
  | succ rem ih =>
    intro total_dev i hsum hinv
    unfold sum_scaled_abs_deviations_wide_loop
    rw [loop]
    dsimp only
    have hlt_len : i.val < periods.length := by omega
    have hlt_s : i < Slice.len periods := by
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    have husize_32 : 32 ≤ Usize.max := by scalar_tac
    have hstep_body : sum_scaled_abs_deviations_wide_loop.body periods sum_acc n_u total_dev i ⦃ cf =>
        match cf with
        | cont (next_total, i2) =>
            i2.val = i.val + 1 ∧
            u256Val next_total = erMadNumPrefix periods (accVal sum_acc) periods.length i2.val
        | done (core.result.Result.Err .Overflow) => True
        | done _ => False ⦄ := by
      unfold sum_scaled_abs_deviations_wide_loop.body
      simp only [hlt_s, ↓reduceIte]
      apply er_bind_wp (er_index_val periods i hlt_len); intro kep hkep
      have he_at : kep.earnings.val = erAt periods i.val := by
        unfold erAt; rw [hkep]; rfl
      apply er_bind_wp (abs_i128_to_u128_spec kep.earnings); intro mag hmag
      apply er_bind_wp (mul_u128_wide_spec n_u mag); intro scaled hscaled
      have hsc_val : u256Val scaled = periods.length * Int.natAbs kep.earnings.val := by
        unfold u256Val; rw [hscaled, hn_eq, hmag]
      by_cases hnn : kep.earnings ≥ 0#i128
      · simp only [hnn, ↓reduceIte]
        have hnn_v : 0 ≤ kep.earnings.val := by scalar_tac
        apply er_bind_wp (add_u256_spec scaled sum_acc.neg); intro o ho
        cases o with | none => simp only [WP.spec_ok] | some pos =>
        dsimp only at ho
        apply er_bind_wp (acc_abs_u256_spec { pos, neg := sum_acc.pos }); intro o1 ho1
        cases o1 with | none => simp only [WP.spec_ok] | some dev =>
        dsimp only at ho1
        apply er_bind_wp (add_u256_spec total_dev dev); intro o2 ho2
        cases o2 with | none => simp only [WP.spec_ok] | some next_total =>
        dsimp only at ho2 ⊢
        apply er_bind_wp (er_usize_add1_wp i (by omega)); intro i2 hi2_val
        simp only [WP.spec_ok]
        refine ⟨hi2_val, ?_⟩
        have hnat_e : (Int.natAbs kep.earnings.val : ℤ) = kep.earnings.val := Int.natAbs_of_nonneg hnn_v
        have hdev_eq : accVal { pos, neg := sum_acc.pos } =
            (periods.length : ℤ) * erAt periods i.val - accVal sum_acc := by
          unfold accVal; dsimp only
          have hpos_i : (u256Val pos : ℤ) = (periods.length : ℤ) * (Int.natAbs kep.earnings.val : ℤ) +
              (u256Val sum_acc.neg : ℤ) := by
            have : u256Val pos = periods.length * Int.natAbs kep.earnings.val + u256Val sum_acc.neg := by
              rw [ho, hsc_val]
            exact_mod_cast this
          rw [hpos_i, hnat_e, he_at]; ring
        rw [hi2_val]; unfold erMadNumPrefix
        rw [ho2, hinv, ho1, hdev_eq]
      · simp only [hnn, ↓reduceIte]
        have hneg_v : kep.earnings.val < 0 := by scalar_tac
        apply er_bind_wp (add_u256_spec scaled sum_acc.pos); intro o ho
        cases o with | none => simp only [WP.spec_ok] | some neg =>
        dsimp only at ho
        apply er_bind_wp (acc_abs_u256_spec { pos := sum_acc.neg, neg }); intro o1 ho1
        cases o1 with | none => simp only [WP.spec_ok] | some dev =>
        dsimp only at ho1
        apply er_bind_wp (add_u256_spec total_dev dev); intro o2 ho2
        cases o2 with | none => simp only [WP.spec_ok] | some next_total =>
        dsimp only at ho2 ⊢
        apply er_bind_wp (er_usize_add1_wp i (by omega)); intro i2 hi2_val
        simp only [WP.spec_ok]
        refine ⟨hi2_val, ?_⟩
        have hnat_e : (Int.natAbs kep.earnings.val : ℤ) = -kep.earnings.val := by omega
        have hdev_eq : accVal { pos := sum_acc.neg, neg } =
            (periods.length : ℤ) * erAt periods i.val - accVal sum_acc := by
          unfold accVal; dsimp only
          have hneg_i : (u256Val neg : ℤ) = (periods.length : ℤ) * (Int.natAbs kep.earnings.val : ℤ) +
              (u256Val sum_acc.pos : ℤ) := by
            have : u256Val neg = periods.length * Int.natAbs kep.earnings.val + u256Val sum_acc.pos := by
              rw [ho, hsc_val]
            exact_mod_cast this
          rw [hneg_i, hnat_e, he_at]; ring
        rw [hi2_val]; unfold erMadNumPrefix
        rw [ho2, hinv, ho1, hdev_eq]
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hstep_body
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptyPeriods => exact False.elim hcf
        | TooManyPeriods => exact False.elim hcf
    | cont st =>
      rcases st with ⟨next_total, i2⟩
      rcases hcf with ⟨hi2_val, hinv_next⟩
      dsimp only
      have hrec := ih next_total i2 (by omega) hinv_next
      unfold sum_scaled_abs_deviations_wide_loop at hrec
      exact hrec

private theorem sum_scaled_abs_deviations_wide_spec
    (periods : Slice KernelEarningsPeriod) (sum_acc : SignedAcc256)
    (hlen_le : periods.length ≤ 32) :
    sum_scaled_abs_deviations_wide periods sum_acc ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok out =>
          u256Val out = erMadNumPrefix periods (accVal sum_acc) periods.length periods.length ⦄ := by
  unfold sum_scaled_abs_deviations_wide
  have hcast_val : (UScalar.cast .U128 (Slice.len periods)).val = periods.length := by
    have : (Slice.len periods).val = periods.length := by scalar_tac
    scalar_tac
  simp only [lift, bind_tc_ok]
  exact sum_scaled_abs_deviations_wide_loop_aux periods sum_acc (UScalar.cast .U128 (Slice.len periods))
    hcast_val hlen_le periods.length { hi := 0#u128, lo := 0#u128 } 0#usize
    (by scalar_tac) (by simp [u256Val, erMadNumPrefix])

private theorem reduce_u256_over_product_spec (x : U256) (a b : Std.U128) :
    reduce_u256_over_product x a b ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < a.val ∧ 0 < b.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
          ratU128Q r = (u256Val x : ℚ) / ((a.val : ℚ) * (b.val : ℚ)) ⦄ := by
  unfold reduce_u256_over_product
  apply er_bind_wp (gcd_u256_u128_spec x a); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some g1 =>
  rcases ho with ⟨ha_pos, hg1_pos, hg1_eq⟩
  apply er_bind_wp (div_rem_u256_by_u128_spec x g1); intro o1 ho1
  cases o1 with | none => simp only [WP.spec_ok] | some p =>
  rcases p with ⟨x1, r1⟩
  rcases ho1 with ⟨_, hr1_lt, hx1_id⟩
  change (do
    let a1 ← a / g1
    let o2 ← gcd_u256_u128 x1 b
    match o2 with
    | none => ok none
    | some g2 =>
      let o3 ← div_rem_u256_by_u128 x1 g2
      match o3 with
      | none => ok none
      | some p1 =>
        let (x2, _) := p1
        let b1 ← b / g2
        if x2.hi != 0#u128 then ok none
        else
          let o4 ← lift (U128.checked_mul a1 b1)
          match o4 with
          | none => ok none
          | some den => ok (some ({ num := x2.lo, den } : RationalU128))) ⦃ _ ⦄
  have hg1_dvd_x : g1.val ∣ u256Val x := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
  have hg1_dvd_a : g1.val ∣ a.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
  have hr1_0 : r1.val = 0 := by
    have hmod : u256Val x % g1.val = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_x
    have hrm : r1.val = u256Val x % g1.val := by
      rw [← hx1_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
    rw [hrm, hmod]
  have hx1_mul : u256Val x1 * g1.val = u256Val x := by rw [hr1_0, add_zero] at hx1_id; exact hx1_id
  have hx1_div : u256Val x1 = u256Val x / g1.val := by rw [← hx1_mul, Nat.mul_div_cancel _ hg1_pos]
  obtain ⟨a1, ha1_eq, ha1_val⟩ := UScalar.div_spec (x := a) (y := g1) (Nat.ne_of_gt hg1_pos)
  rw [ha1_eq, bind_tc_ok]
  have ha1_mul : a1.val * g1.val = a.val := by rw [ha1_val, Nat.div_mul_cancel hg1_dvd_a]
  have ha1_pos : 0 < a1.val := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at ha1_mul
    exact Nat.ne_of_gt ha_pos ha1_mul.symm
  have hcop1 : Nat.Coprime (u256Val x1) a1.val := by
    rw [hx1_div, ha1_val, hg1_eq]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hg1_eq]; exact hg1_pos)
  apply er_bind_wp (gcd_u256_u128_spec x1 b); intro o2 ho2
  cases o2 with | none => simp only [WP.spec_ok] | some g2 =>
  rcases ho2 with ⟨hb_pos, hg2_pos, hg2_eq⟩
  apply er_bind_wp (div_rem_u256_by_u128_spec x1 g2); intro o3 ho3
  cases o3 with | none => simp only [WP.spec_ok] | some p1 =>
  rcases p1 with ⟨x2, r2⟩
  rcases ho3 with ⟨_, hr2_lt, hx2_id⟩
  change (do
    let b1 ← b / g2
    if x2.hi != 0#u128 then ok none
    else
      let o4 ← lift (U128.checked_mul a1 b1)
      match o4 with
      | none => ok none
      | some den => ok (some ({ num := x2.lo, den } : RationalU128))) ⦃ _ ⦄
  have hg2_dvd_x1 : g2.val ∣ u256Val x1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
  have hg2_dvd_b : g2.val ∣ b.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
  have hr2_0 : r2.val = 0 := by
    have hmod : u256Val x1 % g2.val = 0 := Nat.mod_eq_zero_of_dvd hg2_dvd_x1
    have hrm : r2.val = u256Val x1 % g2.val := by
      rw [← hx2_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
    rw [hrm, hmod]
  have hx2_mul : u256Val x2 * g2.val = u256Val x1 := by rw [hr2_0, add_zero] at hx2_id; exact hx2_id
  have hx2_div : u256Val x2 = u256Val x1 / g2.val := by rw [← hx2_mul, Nat.mul_div_cancel _ hg2_pos]
  obtain ⟨b1, hb1_eq, hb1_val⟩ := UScalar.div_spec (x := b) (y := g2) (Nat.ne_of_gt hg2_pos)
  rw [hb1_eq, bind_tc_ok]
  have hb1_mul : b1.val * g2.val = b.val := by rw [hb1_val, Nat.div_mul_cancel hg2_dvd_b]
  have hb1_pos : 0 < b1.val := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hb1_mul
    exact Nat.ne_of_gt hb_pos hb1_mul.symm
  have hcop2 : Nat.Coprime (u256Val x2) b1.val := by
    rw [hx2_div, hb1_val, hg2_eq]
    exact Nat.coprime_div_gcd_div_gcd (by rw [← hg2_eq]; exact hg2_pos)
  have hx2_dvd_x1 : u256Val x2 ∣ u256Val x1 := ⟨g2.val, hx2_mul.symm⟩
  have hcop_x2_a1 : Nat.Coprime (u256Val x2) a1.val := hcop1.coprime_dvd_left hx2_dvd_x1
  have hcop_prod : Nat.Coprime (u256Val x2) (a1.val * b1.val) := hcop_x2_a1.mul_right hcop2
  by_cases hne : (x2.hi != 0#u128) = true
  · simp only [hne, ↓reduceIte, WP.spec_ok]
  · simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hhi0 : x2.hi = 0#u128 := by
      by_contra h
      have : (x2.hi != 0#u128) = true := by simp [bne_iff_ne, h]
      exact hne this
    have hx2_lo : u256Val x2 = x2.lo.val := by
      unfold u256Val; rw [hhi0]; simp
    have hcmul_spec : lift (U128.checked_mul a1 b1) ⦃ o =>
        match o with | none => True | some den => den.val = a1.val * b1.val ⦄ := by
      step as ⟨o, ho⟩
      cases o with | none => trivial | some den => scalar_tac
    apply er_bind_wp hcmul_spec; intro o4 ho4
    cases o4 with | none => simp only [WP.spec_ok] | some den =>
    dsimp only at ho4
    simp only [WP.spec_ok]
    have hden_pos : 0 < den.val := by rw [ho4]; exact Nat.mul_pos ha1_pos hb1_pos
    have hcross : x2.lo.val * (a.val * b.val) = u256Val x * den.val := by
      rw [← hx2_lo, ho4, ← ha1_mul, ← hb1_mul, ← hx1_mul, ← hx2_mul]; ring
    refine ⟨ha_pos, hb_pos, hden_pos, by rw [← hx2_lo, ho4]; exact hcop_prod, ?_⟩
    unfold ratU128Q; dsimp only
    have h1 : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
    have h2 : (a.val : ℚ) * (b.val : ℚ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt ha_pos)) (by exact_mod_cast (Nat.ne_of_gt hb_pos))
    rw [div_eq_div_iff h1 h2]
    exact_mod_cast hcross

/-- Postcondition satisfied by every `Ok audit` returned by `evaluate_earnings_record`. -/
def EarningsRecordOk (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit) : Prop :=
  0 < periods.length ∧
  periods.length ≤ 32 ∧
  a.period_count.val = periods.length ∧
  a.cumulative_earnings.val = erSumPrefix periods periods.length ∧
  0 < a.average_earnings.den.val ∧
  Nat.Coprime a.average_earnings.num.val.natAbs a.average_earnings.den.val ∧
  ratVal a.average_earnings = (a.cumulative_earnings.val : ℚ) / (periods.length : ℚ) ∧
  a.min_period_index.val < periods.length ∧
  a.min_earnings.val = erAt periods a.min_period_index.val ∧
  (∀ j < periods.length, a.min_earnings.val ≤ erAt periods j) ∧
  (∀ j < a.min_period_index.val, a.min_earnings.val < erAt periods j) ∧
  a.max_period_index.val < periods.length ∧
  a.max_earnings.val = erAt periods a.max_period_index.val ∧
  (∀ j < periods.length, erAt periods j ≤ a.max_earnings.val) ∧
  (∀ j < a.max_period_index.val, erAt periods j < a.max_earnings.val) ∧
  (a.earnings_range.val : ℤ) = a.max_earnings.val - a.min_earnings.val ∧
  0 < a.mean_absolute_deviation.den.val ∧
  Nat.Coprime a.mean_absolute_deviation.num.val a.mean_absolute_deviation.den.val ∧
  ratU128Q a.mean_absolute_deviation =
    (erMadNumPrefix periods a.cumulative_earnings.val periods.length periods.length : ℚ) /
      ((periods.length : ℚ) * (periods.length : ℚ)) ∧
  (∀ i j, i ≤ j → j < periods.length → erAt periods i - erAt periods j ≤ (a.peak_to_trough_drawdown.val : ℤ)) ∧
  (∃ i j, i ≤ j ∧ j < periods.length ∧ erAt periods i - erAt periods j = (a.peak_to_trough_drawdown.val : ℤ)) ∧
  a.deficit_period_count.val = erDeficitCount periods periods.length ∧
  a.non_positive_period_count.val = erNonPosCount periods periods.length ∧
  a.positive_period_count.val = erPosCount periods periods.length ∧
  a.longest_positive_streak.val = erLongestPosStreak periods periods.length ∧
  (a.all_periods_positive = true ↔ a.non_positive_period_count.val = 0) ∧
  (match a.first_half_average, a.second_half_average with
   | some fh, some sh =>
       2 ≤ periods.length ∧
       0 < fh.den.val ∧ Nat.Coprime fh.num.val.natAbs fh.den.val ∧
       ratVal fh = (erSumPrefix periods (periods.length / 2) : ℚ) / ((periods.length / 2 : ℕ) : ℚ) ∧
       0 < sh.den.val ∧ Nat.Coprime sh.num.val.natAbs sh.den.val ∧
       ratVal sh = (erSecondHalfSumPrefix periods (periods.length / 2) periods.length : ℚ) /
         ((periods.length - periods.length / 2 : ℕ) : ℚ)
   | none, none => periods.length < 2
   | _, _ => False) ∧
  (match a.range_to_average_ratio, a.mad_to_average_ratio with
   | some r_rat, some m_rat =>
       0 < a.cumulative_earnings.val ∧
       0 < r_rat.den.val ∧ Nat.Coprime r_rat.num.val r_rat.den.val ∧
       ratU128Q r_rat = (a.earnings_range.val : ℚ) * (periods.length : ℚ) / (a.cumulative_earnings.val : ℚ) ∧
       0 < m_rat.den.val ∧ Nat.Coprime m_rat.num.val m_rat.den.val ∧
       ratU128Q m_rat =
         (erMadNumPrefix periods a.cumulative_earnings.val periods.length periods.length : ℚ) /
           ((periods.length : ℚ) * (a.cumulative_earnings.val : ℚ))
   | none, none => a.cumulative_earnings.val ≤ 0
   | _, _ => False)

private theorem finalize_earnings_record_spec
    (periods : Slice KernelEarningsPeriod) (period_count first_half_len : Std.Usize)
    (scan : EarningsScanAcc) (mad_num_wide : U256)
    (hpos : 0 < periods.length) (hlen_le : periods.length ≤ 32)
    (hpc : period_count.val = periods.length)
    (hfh : first_half_len.val = periods.length / 2)
    (hinv : ScanInv periods first_half_len.val periods.length scan)
    (hmad : u256Val mad_num_wide = erMadNumPrefix periods (accVal scan.sum_acc) periods.length periods.length) :
    finalize_earnings_record period_count first_half_len scan mad_num_wide ⦃ res =>
      match res with
      | core.result.Result.Err .Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok audit => EarningsRecordOk periods audit ⦄ := by
  unfold finalize_earnings_record
  rcases hinv with ⟨_, _, hsum, hfh_acc, hsh_acc, hmin_i, hmin_v, hmin_all, hmin_first,
    hmax_i, hmax_v, hmax_all, hmax_first, _, hdd_ub, hdd_wit, hdef, hnp, hpc_er, _, hlong⟩
  apply er_bind_wp (acc_to_i128_spec scan.sum_acc); intro o ho
  cases o with | none => simp only [WP.spec_ok] | some cum =>
  dsimp only at ho
  have hcum_eq : cum.val = erSumPrefix periods periods.length := by rw [ho, hsum]
  have hmad_cum : u256Val mad_num_wide = erMadNumPrefix periods cum.val periods.length periods.length := by
    rw [ho]; exact hmad
  simp only [lift, bind_tc_ok]
  set n_u : Std.U128 := UScalar.cast .U128 period_count
  have hn_u_val : n_u.val = periods.length := by
    have : n_u.val = period_count.val := by scalar_tac
    omega
  apply er_bind_wp (reduce_rational_i128_spec cum n_u); intro r hr
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok avg =>
    rcases hr with ⟨_, havg_d, _, havg_cop, havg_q⟩
    have havg_rat : ratVal avg = (cum.val : ℚ) / (periods.length : ℚ) := by
      rw [havg_q, hn_u_val]
    apply er_bind_wp (sub_i128_ge_to_u128_spec scan.max_val scan.min_val); intro erange herange
    have hmin_le_max : scan.min_val.val ≤ scan.max_val.val := by
      have := hmin_all scan.max_idx.val hmax_i; rw [← hmax_v] at this; exact this
    have herange_val : (erange.val : ℤ) = scan.max_val.val - scan.min_val.val := herange.2 hmin_le_max
    have hnsq_le : n_u.val * n_u.val ≤ U128.max := by
      have hmax : U128.max = 2 ^ 128 - 1 := by scalar_tac
      have hle : n_u.val * n_u.val ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
      omega
    apply er_bind_wp (er_u128_mul_wp n_u n_u hnsq_le); intro n_sq hnsq_val
    apply er_bind_wp (reduce_u256_over_u128_spec mad_num_wide n_sq); intro o1 ho1
    cases o1 with | none => simp only [WP.spec_ok] | some p_mad =>
    rcases p_mad with ⟨mad_n, mad_d⟩
    rcases ho1 with ⟨hnsq_pos, hmad_d_pos, hmad_cop, hmad_cross⟩
    have hmad_rat : ratU128Q { num := mad_n, den := mad_d } =
        (erMadNumPrefix periods cum.val periods.length periods.length : ℚ) /
          ((periods.length : ℚ) * (periods.length : ℚ)) := by
      unfold ratU128Q; dsimp only
      have h1 : (mad_d.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmad_d_pos)
      have h2 : (periods.length : ℚ) * (periods.length : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hpos)) (by exact_mod_cast (Nat.ne_of_gt hpos))
      rw [div_eq_div_iff h1 h2]
      have hcr : mad_n.val * (periods.length * periods.length) =
          erMadNumPrefix periods cum.val periods.length periods.length * mad_d.val := by
        rw [← hmad_cum, ← hn_u_val, ← hnsq_val]; exact hmad_cross
      exact_mod_cast hcr
    have hall_pos_iff : (decide (scan.non_positive_count = 0#usize) = true ↔ scan.non_positive_count.val = 0) := by
      rw [decide_eq_true_iff]
      constructor
      · intro h; rw [h]; decide
      · intro h; scalar_tac
    have hratio_branch :
        ∀ (fh_opt sh_opt : Option RationalI128)
          (hhalves : match fh_opt, sh_opt with
            | some fh, some sh =>
                2 ≤ periods.length ∧
                0 < fh.den.val ∧ Nat.Coprime fh.num.val.natAbs fh.den.val ∧
                ratVal fh = (erSumPrefix periods (periods.length / 2) : ℚ) / ((periods.length / 2 : ℕ) : ℚ) ∧
                0 < sh.den.val ∧ Nat.Coprime sh.num.val.natAbs sh.den.val ∧
                ratVal sh = (erSecondHalfSumPrefix periods (periods.length / 2) periods.length : ℚ) /
                  ((periods.length - periods.length / 2 : ℕ) : ℚ)
            | none, none => periods.length < 2
            | _, _ => False),
        (if cum > 0#i128 then do
          let o4 ← non_negative_i128_to_u128 cum
          match o4 with
          | none => ok (core.result.Result.Err EarningsRecordKernelError.Overflow)
          | some cum_u =>
            let range_scaled ← mul_u128_wide erange n_u
            let o5 ← reduce_u256_over_u128 range_scaled cum_u
            match o5 with
            | none => ok (core.result.Result.Err EarningsRecordKernelError.Overflow)
            | some p3 =>
              let (rn, rd) := p3
              let o6 ← reduce_u256_over_product mad_num_wide n_u cum_u
              match o6 with
              | none => ok (core.result.Result.Err EarningsRecordKernelError.Overflow)
              | some _ =>
                ok (core.result.Result.Ok
                  ({ period_count, cumulative_earnings := cum, average_earnings := avg,
                     min_earnings := scan.min_val, max_earnings := scan.max_val,
                     min_period_index := scan.min_idx, max_period_index := scan.max_idx,
                     earnings_range := erange, mean_absolute_deviation := { num := mad_n, den := mad_d },
                     peak_to_trough_drawdown := scan.max_drawdown,
                     deficit_period_count := scan.deficit_count,
                     non_positive_period_count := scan.non_positive_count,
                     positive_period_count := scan.positive_count,
                     longest_positive_streak := scan.longest_pos_streak,
                     all_periods_positive := decide (scan.non_positive_count = 0#usize),
                     first_half_average := fh_opt, second_half_average := sh_opt,
                     range_to_average_ratio := some { num := rn, den := rd },
                     mad_to_average_ratio := o6 } : KernelEarningsRecordAudit))
         else
          ok (core.result.Result.Ok
            ({ period_count, cumulative_earnings := cum, average_earnings := avg,
               min_earnings := scan.min_val, max_earnings := scan.max_val,
               min_period_index := scan.min_idx, max_period_index := scan.max_idx,
               earnings_range := erange, mean_absolute_deviation := { num := mad_n, den := mad_d },
               peak_to_trough_drawdown := scan.max_drawdown,
               deficit_period_count := scan.deficit_count,
               non_positive_period_count := scan.non_positive_count,
               positive_period_count := scan.positive_count,
               longest_positive_streak := scan.longest_pos_streak,
               all_periods_positive := decide (scan.non_positive_count = 0#usize),
               first_half_average := fh_opt, second_half_average := sh_opt,
               range_to_average_ratio := none, mad_to_average_ratio := none } : KernelEarningsRecordAudit))) ⦃ res =>
          match res with
          | core.result.Result.Err .Overflow => True
          | core.result.Result.Err _ => False
          | core.result.Result.Ok audit => EarningsRecordOk periods audit ⦄ := by
      intro fh_opt sh_opt hhalves
      by_cases hcum_pos : cum > 0#i128
      · simp only [hcum_pos, ↓reduceIte]
        have hcum_pos_v : 0 < cum.val := by scalar_tac
        apply er_bind_wp (non_negative_i128_to_u128_spec cum); intro o4 ho4
        cases o4 with | none => simp only [WP.spec_ok] | some cum_u =>
        rcases ho4 with ⟨hcum_u_val, _⟩
        apply er_bind_wp (mul_u128_wide_spec erange n_u); intro rsc hrsc
        apply er_bind_wp (reduce_u256_over_u128_spec rsc cum_u); intro o5 ho5
        cases o5 with | none => simp only [WP.spec_ok] | some p3 =>
        rcases p3 with ⟨rn, rd⟩
        rcases ho5 with ⟨hcum_u_pos, hrd_pos, hr_cop, hr_cross⟩
        change (do
          let o6 ← reduce_u256_over_product mad_num_wide n_u cum_u
          match o6 with
          | none => ok (core.result.Result.Err EarningsRecordKernelError.Overflow)
          | some _ => _) ⦃ _ ⦄
        apply er_bind_wp (reduce_u256_over_product_spec mad_num_wide n_u cum_u); intro o6 ho6
        cases o6 with | none => simp only [WP.spec_ok] | some m_rat =>
        rcases ho6 with ⟨_, _, hm_d_pos, hm_cop, hm_q⟩
        simp only [WP.spec_ok]
        unfold EarningsRecordOk; dsimp only
        have hr_rat : ratU128Q { num := rn, den := rd } =
            (erange.val : ℚ) * (periods.length : ℚ) / (cum.val : ℚ) := by
          unfold ratU128Q; dsimp only
          have h1 : (rd.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
          have h2 : (cum.val : ℚ) ≠ 0 := by exact_mod_cast (Int.ne_of_gt hcum_pos_v)
          rw [div_eq_div_iff h1 h2]
          have hcr_nat : rn.val * cum_u.val = (erange.val * periods.length) * rd.val := by
            rw [← hn_u_val, ← hrsc]; exact hr_cross
          have hcr_q : (rn.val : ℚ) * (cum_u.val : ℚ) =
              ((erange.val : ℚ) * (periods.length : ℚ)) * (rd.val : ℚ) := by exact_mod_cast hcr_nat
          have hcu_q : (cum_u.val : ℚ) = (cum.val : ℚ) := by exact_mod_cast hcum_u_val
          rw [← hcu_q]; exact hcr_q
        have hm_rat_eq : ratU128Q m_rat =
            (erMadNumPrefix periods cum.val periods.length periods.length : ℚ) /
              ((periods.length : ℚ) * (cum.val : ℚ)) := by
          rw [hm_q, hmad_cum, hn_u_val]
          have hcu_q : (cum_u.val : ℚ) = (cum.val : ℚ) := by exact_mod_cast hcum_u_val
          rw [hcu_q]
        exact ⟨hpos, hlen_le, hpc, hcum_eq, havg_d, havg_cop, havg_rat,
          hmin_i, hmin_v, hmin_all, hmin_first, hmax_i, hmax_v, hmax_all, hmax_first,
          herange_val, hmad_d_pos, hmad_cop, hmad_rat, hdd_ub, hdd_wit,
          hdef, hnp, hpc_er, hlong, hall_pos_iff, hhalves,
          ⟨hcum_pos_v, hrd_pos, hr_cop, hr_rat, hm_d_pos, hm_cop, hm_rat_eq⟩⟩
      · simp only [hcum_pos, ↓reduceIte]
        have hcum_le : cum.val ≤ 0 := by scalar_tac
        simp only [WP.spec_ok]
        unfold EarningsRecordOk; dsimp only
        exact ⟨hpos, hlen_le, hpc, hcum_eq, havg_d, havg_cop, havg_rat,
          hmin_i, hmin_v, hmin_all, hmin_first, hmax_i, hmax_v, hmax_all, hmax_first,
          herange_val, hmad_d_pos, hmad_cop, hmad_rat, hdd_ub, hdd_wit,
          hdef, hnp, hpc_er, hlong, hall_pos_iff, hhalves, hcum_le⟩
    change (if period_count ≥ 2#usize then _ else _) ⦃ _ ⦄
    by_cases hge2 : period_count ≥ 2#usize
    · simp only [hge2, ↓reduceIte]
      have hge2v : 2 ≤ periods.length := by scalar_tac
      set fh_u : Std.U128 := UScalar.cast .U128 first_half_len
      have hfh_u_val : fh_u.val = periods.length / 2 := by
        have : fh_u.val = first_half_len.val := by scalar_tac
        omega
      apply er_bind_wp (reduce_signed_u256_over_u128_spec scan.first_half_acc.pos scan.first_half_acc.neg fh_u)
      intro o2 ho2; cases o2 with | none => simp only [WP.spec_ok] | some p1 =>
      rcases p1 with ⟨fh_n, fh_d⟩
      rcases ho2 with ⟨hfh_u_pos, hfh_d_pos, hfh_cop, hfh_cross⟩
      dsimp only
      apply er_bind_wp (er_usize_sub_wp period_count first_half_len (by omega)); intro sh_len hsh_val
      set sh_u : Std.U128 := UScalar.cast .U128 sh_len
      have hsh_u_val : sh_u.val = periods.length - periods.length / 2 := by
        have : sh_u.val = sh_len.val := by scalar_tac
        omega
      apply er_bind_wp (reduce_signed_u256_over_u128_spec scan.second_half_acc.pos scan.second_half_acc.neg sh_u)
      intro o3 ho3; cases o3 with | none => simp only [WP.spec_ok] | some p2 =>
      rcases p2 with ⟨sh_n, sh_d⟩
      rcases ho3 with ⟨hsh_u_pos, hsh_d_pos, hsh_cop, hsh_cross⟩
      have hfh_rat : ratVal { num := fh_n, den := fh_d } =
          (erSumPrefix periods (periods.length / 2) : ℚ) / ((periods.length / 2 : ℕ) : ℚ) := by
        unfold ratVal; dsimp only
        have h1 : (fh_d.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hfh_d_pos)
        have h2 : ((periods.length / 2 : ℕ) : ℚ) ≠ 0 := by
          rw [← hfh_u_val]; exact_mod_cast (Nat.ne_of_gt hfh_u_pos)
        rw [div_eq_div_iff h1 h2]
        have hmin_eq : min periods.length first_half_len.val = periods.length / 2 := by omega
        have hacc_eq : (u256Val scan.first_half_acc.pos : ℤ) - (u256Val scan.first_half_acc.neg : ℤ) =
            erSumPrefix periods (periods.length / 2) := by
          unfold accVal at hfh_acc; rw [hmin_eq] at hfh_acc; exact hfh_acc
        rw [hacc_eq, hfh_u_val] at hfh_cross
        have hq : ((fh_n.val * ((periods.length / 2 : ℕ) : ℤ) : ℤ) : ℚ) =
            ((erSumPrefix periods (periods.length / 2) * (fh_d.val : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hfh_cross
        rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hq
        exact hq
      have hsh_rat : ratVal { num := sh_n, den := sh_d } =
          (erSecondHalfSumPrefix periods (periods.length / 2) periods.length : ℚ) /
            ((periods.length - periods.length / 2 : ℕ) : ℚ) := by
        unfold ratVal; dsimp only
        have h1 : (sh_d.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hsh_d_pos)
        have h2 : ((periods.length - periods.length / 2 : ℕ) : ℚ) ≠ 0 := by
          rw [← hsh_u_val]; exact_mod_cast (Nat.ne_of_gt hsh_u_pos)
        rw [div_eq_div_iff h1 h2]
        have hacc_eq : (u256Val scan.second_half_acc.pos : ℤ) - (u256Val scan.second_half_acc.neg : ℤ) =
            erSecondHalfSumPrefix periods (periods.length / 2) periods.length := by
          unfold accVal at hsh_acc; rw [hfh] at hsh_acc; exact hsh_acc
        rw [hacc_eq, hsh_u_val] at hsh_cross
        have hq : ((sh_n.val * ((periods.length - periods.length / 2 : ℕ) : ℤ) : ℤ) : ℚ) =
            ((erSecondHalfSumPrefix periods (periods.length / 2) periods.length * (sh_d.val : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hsh_cross
        rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hq
        exact hq
      exact hratio_branch (some { num := fh_n, den := fh_d }) (some { num := sh_n, den := sh_d })
        ⟨hge2v, hfh_d_pos, hfh_cop, hfh_rat, hsh_d_pos, hsh_cop, hsh_rat⟩
    · simp only [hge2, ↓reduceIte]
      have hlt2v : periods.length < 2 := by scalar_tac
      exact hratio_branch none none hlt2v

/-- Theorem 1: Full functional specification of `evaluate_earnings_record`. -/
@[step]
theorem evaluate_earnings_record_spec (periods : Slice KernelEarningsPeriod) :
    evaluate_earnings_record periods ⦃ res =>
      match res with
      | core.result.Result.Err .EmptyPeriods => periods.length = 0
      | core.result.Result.Err .TooManyPeriods => 32 < periods.length
      | core.result.Result.Err .Overflow => 0 < periods.length ∧ periods.length ≤ 32
      | core.result.Result.Ok audit => EarningsRecordOk periods audit ⦄ := by
  unfold evaluate_earnings_record
  apply er_bind_wp (core.slice.Slice.is_empty_spec periods); intro b hb_val
  by_cases hbe : b = true
  · simp only [hbe, ↓reduceIte, WP.spec_ok]
    exact hb_val.mp hbe
  · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < periods.length := by
      by_contra h0
      have hz : periods.length = 0 := by omega
      exact hbe (hb_val.mpr hz)
    have hmax_val : (MAX_EARNINGS_RECORD_PERIODS : Std.Usize).val = 32 := by
      unfold MAX_EARNINGS_RECORD_PERIODS; decide
    by_cases hgt : Slice.len periods > MAX_EARNINGS_RECORD_PERIODS
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have : (Slice.len periods).val = periods.length := by scalar_tac
      scalar_tac
    · simp only [hgt, ↓reduceIte]
      have hlen_le : periods.length ≤ 32 := by
        have : (Slice.len periods).val = periods.length := by scalar_tac
        scalar_tac
      obtain ⟨fh, hfh_eq, hfh_val⟩ := UScalar.div_spec (x := Slice.len periods) (y := 2#usize) (by decide)
      rw [hfh_eq, bind_tc_ok]
      have hfh_eq_n : fh.val = periods.length / 2 := by
        have hlen : (Slice.len periods).val = periods.length := by scalar_tac
        have h2 : (2#usize : Std.Usize).val = 2 := by decide
        rw [hfh_val, hlen, h2]
      apply er_bind_wp (scan_earnings_periods_spec periods fh hpos hlen_le); intro r hr
      cases r with
      | Err err =>
        cases err with
        | EmptyPeriods => exact False.elim hr
        | TooManyPeriods => exact False.elim hr
        | Overflow =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
          exact ⟨hpos, hlen_le⟩
      | Ok scan =>
        rw [er_try_branch_ok, bind_tc_ok]
        apply er_bind_wp (sum_scaled_abs_deviations_wide_spec periods scan.sum_acc hlen_le); intro r1 hr1
        cases r1 with
        | Err err =>
          cases err with
          | EmptyPeriods => exact False.elim hr1
          | TooManyPeriods => exact False.elim hr1
          | Overflow =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
            exact ⟨hpos, hlen_le⟩
        | Ok mad_w =>
          rw [er_try_branch_ok, bind_tc_ok]
          apply er_mono_wp (finalize_earnings_record_spec periods (Slice.len periods) fh scan mad_w
            hpos hlen_le (by scalar_tac) hfh_eq_n hr hr1)
          intro res hres
          cases res with
          | Ok audit => exact hres
          | Err err =>
            cases err with
            | Overflow => exact ⟨hpos, hlen_le⟩
            | EmptyPeriods => exact False.elim hres
            | TooManyPeriods => exact False.elim hres

/-- Theorem 2: Order-statistic bracket (`min ≤ avg ≤ max`), exact range identity,
    and first-index attainment witnesses for both minimum and maximum earnings. -/
theorem earnings_record_order_and_average_bracket
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) :
    (a.min_earnings.val : ℚ) ≤ ratVal a.average_earnings ∧
    ratVal a.average_earnings ≤ (a.max_earnings.val : ℚ) ∧
    (a.earnings_range.val : ℤ) = a.max_earnings.val - a.min_earnings.val ∧
    a.min_period_index.val < periods.length ∧
    a.min_earnings.val = erAt periods a.min_period_index.val ∧
    (∀ j < a.min_period_index.val, a.min_earnings.val < erAt periods j) ∧
    a.max_period_index.val < periods.length ∧
    a.max_earnings.val = erAt periods a.max_period_index.val ∧
    (∀ j < a.max_period_index.val, erAt periods j < a.max_earnings.val) := by
  rcases hok with ⟨hpos, _, _, hcum, _, _, havg, hmi, hmv, hmall, hmfirst,
    hMi, hMv, hMall, hMfirst, hrange, _⟩
  have ⟨hlo, hhi⟩ := er_sum_bounds periods a.min_earnings.val a.max_earnings.val periods.length
    (fun j hj => ⟨hmall j hj, hMall j hj⟩)
  rw [← hcum] at hlo hhi
  have hn_pos : (0 : ℚ) < (periods.length : ℚ) := by exact_mod_cast hpos
  have hlo_q : (periods.length : ℚ) * (a.min_earnings.val : ℚ) ≤ (a.cumulative_earnings.val : ℚ) := by
    exact_mod_cast hlo
  have hhi_q : (a.cumulative_earnings.val : ℚ) ≤ (periods.length : ℚ) * (a.max_earnings.val : ℚ) := by
    exact_mod_cast hhi
  refine ⟨?_, ?_, hrange, hmi, hmv, hmfirst, hMi, hMv, hMfirst⟩
  · rw [havg, le_div_iff₀ hn_pos]; linarith
  · rw [havg, div_le_iff₀ hn_pos]; linarith

private def erPosDevSum (periods : Slice KernelEarningsPeriod) (S : ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := (n : ℤ) * erAt periods k - S
      erPosDevSum periods S n k + (if 0 ≤ d then d else 0)

private def erNegDevSum (periods : Slice KernelEarningsPeriod) (S : ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      let d := (n : ℤ) * erAt periods k - S
      erNegDevSum periods S n k + (if 0 ≤ d then 0 else -d)

private def erPosDevCount (periods : Slice KernelEarningsPeriod) (S : ℤ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let d := (n : ℤ) * erAt periods k - S
      erPosDevCount periods S n k + (if 0 ≤ d then 1 else 0)

private theorem er_dev_split_aux (periods : Slice KernelEarningsPeriod) (S lo hi : ℤ) (n : ℕ) :
    ∀ k, (∀ j < k, lo ≤ erAt periods j ∧ erAt periods j ≤ hi) →
      erPosDevSum periods S n k - erNegDevSum periods S n k =
        (n : ℤ) * erSumPrefix periods k - (k : ℤ) * S ∧
      (erMadNumPrefix periods S n k : ℤ) =
        erPosDevSum periods S n k + erNegDevSum periods S n k ∧
      0 ≤ erPosDevSum periods S n k ∧
      0 ≤ erNegDevSum periods S n k ∧
      erPosDevCount periods S n k ≤ k ∧
      erPosDevSum periods S n k ≤ (erPosDevCount periods S n k : ℤ) * ((n : ℤ) * hi - S) ∧
      erNegDevSum periods S n k ≤ ((k - erPosDevCount periods S n k : ℕ) : ℤ) * (S - (n : ℤ) * lo) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [erPosDevSum, erNegDevSum, erPosDevCount, erSumPrefix, erMadNumPrefix]
  | succ k ih =>
    intro hb
    rcases ih (fun j hj => hb j (Nat.lt_succ_of_lt hj)) with ⟨hdiff, hsum, hP0, hN0, hc_le, hPub, hNub⟩
    rcases hb k (Nat.lt_succ_self k) with ⟨hklo, hkhi⟩
    unfold erPosDevSum erNegDevSum erPosDevCount erSumPrefix erMadNumPrefix
    dsimp only
    set d : ℤ := (n : ℤ) * erAt periods k - S
    have hhi_bound : d ≤ (n : ℤ) * hi - S := by
      have : (n : ℤ) * erAt periods k ≤ (n : ℤ) * hi := mul_le_mul_of_nonneg_left hkhi (Int.natCast_nonneg n)
      linarith
    have hlo_bound : -d ≤ S - (n : ℤ) * lo := by
      have : (n : ℤ) * lo ≤ (n : ℤ) * erAt periods k := mul_le_mul_of_nonneg_left hklo (Int.natCast_nonneg n)
      linarith
    by_cases hd0 : 0 ≤ d
    · simp only [hd0, ↓reduceIte, add_zero]
      have habs : (Int.natAbs d : ℤ) = d := Int.natAbs_of_nonneg hd0
      have hsub_eq : k + 1 - (erPosDevCount periods S n k + 1) = k - erPosDevCount periods S n k := by omega
      rw [hsub_eq]
      refine ⟨by push_cast; linarith, ?_, by linarith, hN0,
        by omega, by push_cast; nlinarith, hNub⟩
      rw [Nat.cast_add, habs]; linarith
    · simp only [hd0, ↓reduceIte, add_zero]
      have habs : (Int.natAbs d : ℤ) = -d := by omega
      have hsub_eq : ((k + 1 - erPosDevCount periods S n k : ℕ) : ℤ) =
          ((k - erPosDevCount periods S n k : ℕ) : ℤ) + 1 := by omega
      rw [hsub_eq]
      refine ⟨by push_cast; linarith, ?_, hP0, by linarith,
        by omega, hPub, by nlinarith⟩
      rw [Nat.cast_add, habs]; linarith

private theorem mad_amgm_algebra (n P c1 c2 A B R : ℤ)
    (hn : 0 < n) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hR0 : 0 ≤ R)
    (hc : c1 + c2 = n) (hAB : A + B = n * R)
    (hPub : P ≤ c1 * A) (hNub : P ≤ c2 * B) :
    4 * P ≤ n * n * R := by
  by_cases hRz : R = 0
  · have hA_eq : A = 0 := by rw [hRz, mul_zero] at hAB; linarith
    have hP_le : P ≤ 0 := by rw [hA_eq, mul_zero] at hPub; exact hPub
    rw [hRz, mul_zero]; linarith
  · have hR_pos : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hRz)
    have hAB_pos : 0 < A + B := by rw [hAB]; exact mul_pos hn hR_pos
    have hPB : P * B ≤ c1 * A * B := by nlinarith
    have hPA : P * A ≤ c2 * B * A := by nlinarith
    have hPAB : P * (A + B) ≤ n * (A * B) := by
      calc
        P * (A + B) = P * A + P * B := by ring
        _ ≤ c2 * B * A + c1 * A * B := by linarith
        _ = (c1 + c2) * (A * B) := by ring
        _ = n * (A * B) := by rw [hc]
    have hamgm : 4 * (A * B) ≤ (A + B) * (A + B) := by nlinarith [sq_nonneg (A - B)]
    have h4PAB : 4 * P * (A + B) ≤ n * (A + B) * (A + B) := by nlinarith
    have h4P_le : 4 * P ≤ n * (A + B) := by nlinarith
    rw [hAB] at h4P_le
    nlinarith

/-- Theorem 3: Universal L1 dispersion bound (`0 ≤ MAD ≤ earnings_range / 2`), and for
    positive cumulative earnings, `0 ≤ mad_to_average_ratio ≤ (1 / 2) * range_to_average_ratio`. -/
theorem earnings_record_mad_half_range_bound
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) :
    0 ≤ ratU128Q a.mean_absolute_deviation ∧
    ratU128Q a.mean_absolute_deviation ≤ (a.earnings_range.val : ℚ) / 2 ∧
    (∀ r_rat m_rat,
      a.range_to_average_ratio = some r_rat →
      a.mad_to_average_ratio = some m_rat →
      0 ≤ ratU128Q m_rat ∧ ratU128Q m_rat ≤ ratU128Q r_rat / 2) := by
  rcases hok with ⟨hpos, _, _, hcum, _, _, _, hmi, hmv, hmall, _, hMi, hMv, hMall, _, hrange,
    hmad_d, _, hmad_q, _, _, _, _, _, _, _, _, hrat_spec⟩
  set n := periods.length
  set S := a.cumulative_earnings.val
  set lo := a.min_earnings.val
  set hi := a.max_earnings.val
  have hdev := er_dev_split_aux periods S lo hi n n (fun j hj => ⟨hmall j hj, hMall j hj⟩)
  rcases hdev with ⟨hdiff, hsum, hP0, hN0, hc_le, hPub, hNub⟩
  rw [← hcum] at hdiff
  have hPN : erPosDevSum periods S n n = erNegDevSum periods S n n := by linarith
  have hmad_2P : (erMadNumPrefix periods S n n : ℤ) = 2 * erPosDevSum periods S n n := by linarith
  have hsum_bounds := er_sum_bounds periods lo hi n (fun j hj => ⟨hmall j hj, hMall j hj⟩)
  rw [← hcum] at hsum_bounds
  have hc_sum : (erPosDevCount periods S n n : ℤ) + ((n - erPosDevCount periods S n n : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast (Nat.add_sub_of_le hc_le)
  have h4P : 4 * erPosDevSum periods S n n ≤ (n : ℤ) * (n : ℤ) * (a.earnings_range.val : ℤ) :=
    mad_amgm_algebra (n : ℤ) (erPosDevSum periods S n n)
      (erPosDevCount periods S n n : ℤ) ((n - erPosDevCount periods S n n : ℕ) : ℤ)
      ((n : ℤ) * hi - S) (S - (n : ℤ) * lo) (a.earnings_range.val : ℤ)
      (by exact_mod_cast hpos) (by linarith [hsum_bounds.2]) (by linarith [hsum_bounds.1])
      (Int.natCast_nonneg _) hc_sum
      (by
        have hdiff_hl : hi - lo = (a.earnings_range.val : ℤ) := hrange.symm
        calc ((n : ℤ) * hi - S) + (S - (n : ℤ) * lo) = (n : ℤ) * (hi - lo) := by ring
          _ = (n : ℤ) * (a.earnings_range.val : ℤ) := by rw [hdiff_hl])
      hPub (by rw [hPN]; exact hNub)
  have h2mad_le : 2 * (erMadNumPrefix periods S n n : ℤ) ≤
      (n : ℤ) * (n : ℤ) * (a.earnings_range.val : ℤ) := by linarith [hmad_2P, h4P]
  have h2mad_q : 2 * (erMadNumPrefix periods S n n : ℚ) ≤
      (n : ℚ) * (n : ℚ) * (a.earnings_range.val : ℚ) := by exact_mod_cast h2mad_le
  have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hpos
  have hnsq_pos_q : (0 : ℚ) < (n : ℚ) * (n : ℚ) := mul_pos hn_pos_q hn_pos_q
  refine ⟨?_, ?_, ?_⟩
  · rw [hmad_q]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hnsq_pos_q)
  · rw [hmad_q, div_le_div_iff₀ hnsq_pos_q (by norm_num : (0 : ℚ) < 2)]; linarith
  · intro r_rat m_rat hr_eq hm_eq
    rw [hr_eq, hm_eq] at hrat_spec
    rcases hrat_spec with ⟨hS_pos, _, _, hr_q, _, _, hm_q⟩
    have hS_pos_q : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
    have hnS_pos_q : (0 : ℚ) < (n : ℚ) * (S : ℚ) := mul_pos hn_pos_q hS_pos_q
    refine ⟨by rw [hm_q]; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hnS_pos_q), ?_⟩
    rw [hm_q, hr_q, div_div, div_le_div_iff₀ hnS_pos_q (by exact mul_pos hS_pos_q (by norm_num : (0 : ℚ) < 2))]
    have hmul : 2 * (erMadNumPrefix periods S n n : ℚ) * (S : ℚ) ≤
        ((n : ℚ) * (n : ℚ) * (a.earnings_range.val : ℚ)) * (S : ℚ) :=
      mul_le_mul_of_nonneg_right h2mad_q (le_of_lt hS_pos_q)
    linarith

private theorem er_mad_zero_iff (periods : Slice KernelEarningsPeriod) (S : ℤ) (n : ℕ) :
    ∀ k, erMadNumPrefix periods S n k = 0 ↔ ∀ j < k, (n : ℤ) * erAt periods j = S := by
  intro k
  induction k with
  | zero => simp [erMadNumPrefix]
  | succ k ih =>
    unfold erMadNumPrefix
    constructor
    · intro h j hj
      have h1 : erMadNumPrefix periods S n k = 0 := by omega
      have h2 : Int.natAbs ((n : ℤ) * erAt periods k - S) = 0 := by omega
      by_cases hjk : j < k
      · exact ih.mp h1 j hjk
      · have heq : j = k := by omega
        rw [heq]; omega
    · intro hall
      have h1 : erMadNumPrefix periods S n k = 0 := ih.mpr (fun j hj => hall j (Nat.lt_succ_of_lt hj))
      have hk : (n : ℤ) * erAt periods k = S := hall k (Nat.lt_succ_self k)
      rw [h1, hk, sub_self, Int.natAbs_zero]

/-- Theorem 4: Stability characterization (Ch. 37): zero range, zero MAD, and
    constant earnings across all periods are logically equivalent, and imply
    `average_earnings = e_0` and `peak_to_trough_drawdown = 0`. -/
theorem earnings_record_stability_characterization
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) :
    (a.earnings_range.val = 0 ↔ ratU128Q a.mean_absolute_deviation = 0) ∧
    (a.earnings_range.val = 0 ↔ ∀ j < periods.length, erAt periods j = erAt periods 0) ∧
    (a.earnings_range.val = 0 →
      ratVal a.average_earnings = (erAt periods 0 : ℚ) ∧ a.peak_to_trough_drawdown.val = 0) := by
  have ⟨hmad_nn, hmad_ub, _⟩ := earnings_record_mad_half_range_bound periods a hok
  have ⟨hmin_le_avg, havg_le_max, _, _, _, _, _, _, _⟩ :=
    earnings_record_order_and_average_bracket periods a hok
  rcases hok with ⟨hpos, _, _, hcum, _, _, havg, hmi, hmv, hmall, _, hMi, hMv, hMall, _, hrange,
    _, _, hmad_q, hdd_ub, hdd_wit, _⟩
  have hconst_iff : a.earnings_range.val = 0 ↔ ∀ j < periods.length, erAt periods j = erAt periods 0 := by
    constructor
    · intro hr0 j hj
      have h0_lo := hmall 0 hpos
      have h0_hi := hMall 0 hpos
      have hj_lo := hmall j hj
      have hj_hi := hMall j hj
      omega
    · intro hconst
      have hmin0 : a.min_earnings.val = erAt periods 0 := by rw [hmv]; exact hconst a.min_period_index.val hmi
      have hmax0 : a.max_earnings.val = erAt periods 0 := by rw [hMv]; exact hconst a.max_period_index.val hMi
      omega
  have hrange_iff_mad : a.earnings_range.val = 0 ↔ ratU128Q a.mean_absolute_deviation = 0 := by
    constructor
    · intro hr0
      rw [hr0] at hmad_ub; norm_num at hmad_ub; linarith
    · intro hmad0
      rw [hmad_q] at hmad0
      have hnsq_ne : (periods.length : ℚ) * (periods.length : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hpos)) (by exact_mod_cast (Nat.ne_of_gt hpos))
      have hnum0_q : (erMadNumPrefix periods a.cumulative_earnings.val periods.length periods.length : ℚ) = 0 := by
        exact (div_eq_zero_iff.mp hmad0).resolve_right hnsq_ne
      have hnum0 : erMadNumPrefix periods a.cumulative_earnings.val periods.length periods.length = 0 := by
        exact_mod_cast hnum0_q
      have hall := (er_mad_zero_iff periods a.cumulative_earnings.val periods.length periods.length).mp hnum0
      apply hconst_iff.mpr
      intro j hj
      have h0 := hall 0 hpos
      have hjj := hall j hj
      have hn_ne : (periods.length : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
      exact mul_left_cancel₀ hn_ne (by linarith)
  refine ⟨hrange_iff_mad, hconst_iff, ?_⟩
  intro hr0
  have hconst := hconst_iff.mp hr0
  have hmin0 : a.min_earnings.val = erAt periods 0 := by rw [hmv]; exact hconst a.min_period_index.val hmi
  have hmax0 : a.max_earnings.val = erAt periods 0 := by rw [hMv]; exact hconst a.max_period_index.val hMi
  constructor
  · rw [hmin0] at hmin_le_avg; rw [hmax0] at havg_le_max; linarith
  · rcases hdd_wit with ⟨i, j, hij, hj, heq⟩
    have hi0 := hconst i (Nat.lt_of_le_of_lt hij hj)
    have hj0 := hconst j hj
    omega

/-- Theorem 5: Chronological peak-to-trough drawdown bounds and monotonicity laws:
    always `drawdown ≤ earnings_range`; non-decreasing earnings have zero drawdown;
    non-increasing earnings have drawdown equal to the full `earnings_range`. -/
theorem earnings_record_drawdown_and_monotonicity_law
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) :
    a.peak_to_trough_drawdown.val ≤ a.earnings_range.val ∧
    ((∀ i j, i ≤ j → j < periods.length → erAt periods i ≤ erAt periods j) →
      a.peak_to_trough_drawdown.val = 0) ∧
    ((∀ i j, i ≤ j → j < periods.length → erAt periods j ≤ erAt periods i) →
      a.peak_to_trough_drawdown.val = a.earnings_range.val) := by
  rcases hok with ⟨hpos, _, _, _, _, _, _, hmi, hmv, hmall, _, hMi, hMv, hMall, _, hrange,
    _, _, _, hdd_ub, hdd_wit, _⟩
  have hdd_le : a.peak_to_trough_drawdown.val ≤ a.earnings_range.val := by
    rcases hdd_wit with ⟨i, j, hij, hj, heq⟩
    have hi_ub := hMall i (Nat.lt_of_le_of_lt hij hj)
    have hj_lb := hmall j hj
    omega
  refine ⟨hdd_le, ?_, ?_⟩
  · intro hnondec
    rcases hdd_wit with ⟨i, j, hij, hj, heq⟩
    have := hnondec i j hij hj
    omega
  · intro hnoninc
    have h0_max : erAt periods 0 = a.max_earnings.val := by
      have h1 := hMall 0 hpos
      have h2 := hnoninc 0 a.max_period_index.val (Nat.zero_le _) hMi
      omega
    have hlast_min : erAt periods (periods.length - 1) = a.min_earnings.val := by
      have h1 := hmall (periods.length - 1) (by omega)
      have h2 := hnoninc a.min_period_index.val (periods.length - 1) (by omega) (by omega)
      omega
    have hdd_ge := hdd_ub 0 (periods.length - 1) (Nat.zero_le _) (by omega)
    omega

/-- Theorem 6: Period-sign partition, streak bound, all-positive equivalence, and
    Ch. 37 qualitative deficit guard (`cumulative_earnings ≤ 0 → ratios = none`). -/
theorem earnings_record_partition_and_deficit_qualitative_law
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) :
    a.positive_period_count.val + a.non_positive_period_count.val = a.period_count.val ∧
    a.deficit_period_count.val ≤ a.non_positive_period_count.val ∧
    a.longest_positive_streak.val ≤ a.positive_period_count.val ∧
    (a.all_periods_positive = true ↔ a.positive_period_count.val = a.period_count.val) ∧
    (a.all_periods_positive = true ↔ 0 < a.min_earnings.val) ∧
    (a.cumulative_earnings.val ≤ 0 →
      a.range_to_average_ratio = none ∧ a.mad_to_average_ratio = none) := by
  rcases hok with ⟨hpos, _, hpc, _, _, _, _, hmi, hmv, hmall, _, _, _, _, _, _,
    _, _, _, _, _, hdef, hnp, hpc_er, hlong, hall_pos, _, hrat_spec⟩
  have ⟨hpart, hdef_le⟩ := er_count_partition periods periods.length
  have ⟨_, hlong_le_pos⟩ := er_streak_bounds periods periods.length
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hall_pos]; omega
  · rw [hall_pos, hnp, er_nonpos_zero_iff]
    constructor
    · intro hall; rw [hmv]; exact hall a.min_period_index.val hmi
    · intro hmin j hj; have := hmall j hj; omega
  · intro hcum_le
    cases hr : a.range_to_average_ratio <;> cases hm : a.mad_to_average_ratio <;>
      rw [hr, hm] at hrat_spec
    · exact ⟨rfl, rfl⟩
    · exact False.elim hrat_spec
    · exact False.elim hrat_spec
    · omega

/-- Theorem 7: Half-record average conservation (Ch. 37 trend comparison). For `n ≥ 2`,
    both half-record averages exist, satisfy `(n/2) * h1 + (n - n/2) * h2 = n * avg`,
    and bracket the full-period average (`min h1 h2 ≤ avg ≤ max h1 h2`). -/
theorem earnings_record_half_period_conservation
    (periods : Slice KernelEarningsPeriod) (a : KernelEarningsRecordAudit)
    (hok : EarningsRecordOk periods a) (hge2 : 2 ≤ periods.length) :
    ∃ fh sh,
      a.first_half_average = some fh ∧
      a.second_half_average = some sh ∧
      ((periods.length / 2 : ℕ) : ℚ) * ratVal fh +
        ((periods.length - periods.length / 2 : ℕ) : ℚ) * ratVal sh =
        (periods.length : ℚ) * ratVal a.average_earnings ∧
      min (ratVal fh) (ratVal sh) ≤ ratVal a.average_earnings ∧
      ratVal a.average_earnings ≤ max (ratVal fh) (ratVal sh) := by
  rcases hok with ⟨hpos, _, _, hcum, _, _, havg, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hhalves, _⟩
  cases hfh : a.first_half_average <;> cases hsh : a.second_half_average <;>
    rw [hfh, hsh] at hhalves
  · omega
  · exact False.elim hhalves
  · exact False.elim hhalves
  · rename_i fh sh
    rcases hhalves with ⟨_, _, _, hfh_q, _, _, hsh_q⟩
    have hsplit := er_half_sum_split periods (periods.length / 2) periods.length
    have hmin_eq : min periods.length (periods.length / 2) = periods.length / 2 := by omega
    rw [hmin_eq, ← hcum] at hsplit
    have hn1_pos : (0 : ℚ) < ((periods.length / 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < periods.length / 2)
    have hn2_pos : (0 : ℚ) < ((periods.length - periods.length / 2 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < periods.length - periods.length / 2)
    have hn_pos : (0 : ℚ) < (periods.length : ℚ) := by exact_mod_cast hpos
    have hn_sum : ((periods.length / 2 : ℕ) : ℚ) + ((periods.length - periods.length / 2 : ℕ) : ℚ) =
        (periods.length : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le (Nat.div_le_self periods.length 2))
    have hcons : ((periods.length / 2 : ℕ) : ℚ) * ratVal fh +
        ((periods.length - periods.length / 2 : ℕ) : ℚ) * ratVal sh =
        (periods.length : ℚ) * ratVal a.average_earnings := by
      rw [hfh_q, hsh_q, havg, mul_div_cancel₀ _ (ne_of_gt hn1_pos),
        mul_div_cancel₀ _ (ne_of_gt hn2_pos), mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      exact_mod_cast hsplit.symm
    refine ⟨fh, sh, rfl, rfl, hcons, ?_, ?_⟩
    · have h1 : ((periods.length / 2 : ℕ) : ℚ) * min (ratVal fh) (ratVal sh) ≤
          ((periods.length / 2 : ℕ) : ℚ) * ratVal fh :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hn1_pos)
      have h2 : ((periods.length - periods.length / 2 : ℕ) : ℚ) * min (ratVal fh) (ratVal sh) ≤
          ((periods.length - periods.length / 2 : ℕ) : ℚ) * ratVal sh :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn2_pos)
      have h3 : (periods.length : ℚ) * min (ratVal fh) (ratVal sh) ≤ (periods.length : ℚ) * ratVal a.average_earnings := by
        have hsum_m : (periods.length : ℚ) * min (ratVal fh) (ratVal sh) =
            ((periods.length / 2 : ℕ) : ℚ) * min (ratVal fh) (ratVal sh) +
              ((periods.length - periods.length / 2 : ℕ) : ℚ) * min (ratVal fh) (ratVal sh) := by
          rw [← hn_sum]; ring
        linarith
      exact le_of_mul_le_mul_left h3 hn_pos
    · have h1 : ((periods.length / 2 : ℕ) : ℚ) * ratVal fh ≤
          ((periods.length / 2 : ℕ) : ℚ) * max (ratVal fh) (ratVal sh) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hn1_pos)
      have h2 : ((periods.length - periods.length / 2 : ℕ) : ℚ) * ratVal sh ≤
          ((periods.length - periods.length / 2 : ℕ) : ℚ) * max (ratVal fh) (ratVal sh) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hn2_pos)
      have h3 : (periods.length : ℚ) * ratVal a.average_earnings ≤ (periods.length : ℚ) * max (ratVal fh) (ratVal sh) := by
        have hsum_M : (periods.length : ℚ) * max (ratVal fh) (ratVal sh) =
            ((periods.length / 2 : ℕ) : ℚ) * max (ratVal fh) (ratVal sh) +
              ((periods.length - periods.length / 2 : ℕ) : ℚ) * max (ratVal fh) (ratVal sh) := by
          rw [← hn_sum]; ring
        linarith
      exact le_of_mul_le_mul_left h3 hn_pos

private theorem er_sum_shift (p1 p2 : Slice KernelEarningsPeriod) (c : ℤ) :
    ∀ k, (∀ j < k, erAt p2 j = erAt p1 j + c) →
      erSumPrefix p2 k = erSumPrefix p1 k + (k : ℤ) * c := by
  intro k
  induction k with
  | zero => intro _; simp [erSumPrefix]
  | succ k ih =>
    intro h
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    unfold erSumPrefix; rw [h1, hk]; push_cast; ring

private theorem er_second_half_shift (p1 p2 : Slice KernelEarningsPeriod) (fh : ℕ) (c : ℤ) :
    ∀ k, (∀ j < k, erAt p2 j = erAt p1 j + c) →
      erSecondHalfSumPrefix p2 fh k =
        erSecondHalfSumPrefix p1 fh k + ((k - fh : ℕ) : ℤ) * c := by
  intro k
  induction k with
  | zero => intro _; simp [erSecondHalfSumPrefix]
  | succ k ih =>
    intro h
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    unfold erSecondHalfSumPrefix
    by_cases hlt : k < fh
    · have hs1 : k + 1 - fh = 0 := by omega
      have hs2 : k - fh = 0 := by omega
      simp only [hlt, ↓reduceIte, add_zero, hs1, Nat.cast_zero, zero_mul]
      rw [h1, hs2]; simp
    · have hs : ((k + 1 - fh : ℕ) : ℤ) = ((k - fh : ℕ) : ℤ) + 1 := by omega
      simp only [hlt, ↓reduceIte]
      rw [h1, hk, hs]; ring

private theorem er_mad_shift (p1 p2 : Slice KernelEarningsPeriod) (S1 c : ℤ) (n : ℕ) :
    ∀ k, (∀ j < k, erAt p2 j = erAt p1 j + c) →
      erMadNumPrefix p2 (S1 + (n : ℤ) * c) n k = erMadNumPrefix p1 S1 n k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hk := h k (Nat.lt_succ_self k)
    unfold erMadNumPrefix
    rw [h1, hk]
    have halg : (n : ℤ) * (erAt p1 k + c) - (S1 + (n : ℤ) * c) = (n : ℤ) * erAt p1 k - S1 := by ring
    rw [halg]

/-- Theorem 8: Translation (shift) invariance. Adding a constant `c` to every period's
    earnings shifts `min_earnings`, `max_earnings`, `average_earnings`, and (for `n ≥ 2`)
    both half-period averages by `c`, while leaving `earnings_range`,
    `mean_absolute_deviation`, and `peak_to_trough_drawdown` strictly invariant. -/
theorem earnings_record_shift_invariance
    (p1 p2 : Slice KernelEarningsPeriod)
    (a1 a2 : KernelEarningsRecordAudit) (c : ℤ)
    (hok1 : EarningsRecordOk p1 a1) (hok2 : EarningsRecordOk p2 a2)
    (hlen : p2.length = p1.length)
    (hshift : ∀ j < p1.length, erAt p2 j = erAt p1 j + c) :
    a2.min_earnings.val = a1.min_earnings.val + c ∧
    a2.max_earnings.val = a1.max_earnings.val + c ∧
    ratVal a2.average_earnings = ratVal a1.average_earnings + (c : ℚ) ∧
    a2.earnings_range.val = a1.earnings_range.val ∧
    ratU128Q a2.mean_absolute_deviation = ratU128Q a1.mean_absolute_deviation ∧
    a2.peak_to_trough_drawdown.val = a1.peak_to_trough_drawdown.val ∧
    (∀ fh1 fh2, a1.first_half_average = some fh1 → a2.first_half_average = some fh2 →
      ratVal fh2 = ratVal fh1 + (c : ℚ)) ∧
    (∀ sh1 sh2, a1.second_half_average = some sh1 → a2.second_half_average = some sh2 →
      ratVal sh2 = ratVal sh1 + (c : ℚ)) := by
  rcases hok1 with ⟨hpos1, _, _, hcum1, _, _, havg1, hmi1, hmv1, hmall1, _, hMi1, hMv1, hMall1, _, hrange1,
    _, _, hmad1, hdd_ub1, hdd_wit1, _, _, _, _, _, hhalves1, _⟩
  rcases hok2 with ⟨hpos2, _, _, hcum2, _, _, havg2, hmi2, hmv2, hmall2, _, hMi2, hMv2, hMall2, _, hrange2,
    _, _, hmad2, hdd_ub2, hdd_wit2, _, _, _, _, _, hhalves2, _⟩
  have hmin_eq : a2.min_earnings.val = a1.min_earnings.val + c := by
    have h1 : a2.min_earnings.val ≤ erAt p2 a1.min_period_index.val := hmall2 _ (by omega)
    have h2 : erAt p2 a1.min_period_index.val = a1.min_earnings.val + c := by
      rw [hshift _ hmi1, hmv1]
    have h3 : a1.min_earnings.val ≤ erAt p1 a2.min_period_index.val := hmall1 _ (by omega)
    have h4 : a2.min_earnings.val = erAt p1 a2.min_period_index.val + c := by
      rw [hmv2, hshift _ (by omega)]
    omega
  have hmax_eq : a2.max_earnings.val = a1.max_earnings.val + c := by
    have h1 : erAt p2 a1.max_period_index.val ≤ a2.max_earnings.val := hMall2 _ (by omega)
    have h2 : erAt p2 a1.max_period_index.val = a1.max_earnings.val + c := by
      rw [hshift _ hMi1, hMv1]
    have h3 : erAt p1 a2.max_period_index.val ≤ a1.max_earnings.val := hMall1 _ (by omega)
    have h4 : a2.max_earnings.val = erAt p1 a2.max_period_index.val + c := by
      rw [hMv2, hshift _ (by omega)]
    omega
  have hcum_shift : a2.cumulative_earnings.val = a1.cumulative_earnings.val + (p1.length : ℤ) * c := by
    rw [hcum2, hlen, er_sum_shift p1 p2 c p1.length hshift, hcum1]
  have hn_ne : (p1.length : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos1)
  have havg_eq : ratVal a2.average_earnings = ratVal a1.average_earnings + (c : ℚ) := by
    rw [havg2, havg1, hlen, hcum_shift]
    push_cast
    field_simp [hn_ne]
  have hrange_eq : a2.earnings_range.val = a1.earnings_range.val := by omega
  have hmad_eq : ratU128Q a2.mean_absolute_deviation = ratU128Q a1.mean_absolute_deviation := by
    rw [hmad2, hmad1, hlen, hcum_shift, er_mad_shift p1 p2 a1.cumulative_earnings.val c p1.length p1.length hshift]
  have hdd_eq : a2.peak_to_trough_drawdown.val = a1.peak_to_trough_drawdown.val := by
    rcases hdd_wit1 with ⟨i1, j1, hij1, hj1, heq1⟩
    rcases hdd_wit2 with ⟨i2, j2, hij2, hj2, heq2⟩
    have hub2 := hdd_ub2 i1 j1 hij1 (by omega)
    have hs_i1 := hshift i1 (Nat.lt_of_le_of_lt hij1 hj1)
    have hs_j1 := hshift j1 hj1
    have hub1 := hdd_ub1 i2 j2 hij2 (by omega)
    have hs_i2 := hshift i2 (Nat.lt_of_le_of_lt hij2 (by omega))
    have hs_j2 := hshift j2 (by omega)
    omega
  refine ⟨hmin_eq, hmax_eq, havg_eq, hrange_eq, hmad_eq, hdd_eq, ?_, ?_⟩
  · intro fh1 fh2 h1 h2
    rw [h1] at hhalves1; rw [h2] at hhalves2
    cases hsh1 : a1.second_half_average <;> rw [hsh1] at hhalves1
    · exact False.elim hhalves1
    · cases hsh2 : a2.second_half_average <;> rw [hsh2] at hhalves2
      · exact False.elim hhalves2
      · rcases hhalves1 with ⟨hge2, _, _, hfh1_q, _⟩
        rcases hhalves2 with ⟨_, _, _, hfh2_q, _⟩
        have hfh_pos : (0 : ℚ) < ((p1.length / 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p1.length / 2)
        have hfh_ne : ((p1.length / 2 : ℕ) : ℚ) ≠ 0 := ne_of_gt hfh_pos
        have hsh_i := er_sum_shift p1 p2 c (p1.length / 2) (fun j hj => hshift j (by omega))
        have hsh_q : (erSumPrefix p2 (p1.length / 2) : ℚ) =
            (erSumPrefix p1 (p1.length / 2) : ℚ) + ((p1.length / 2 : ℕ) : ℚ) * (c : ℚ) := by
          rw [hsh_i]; push_cast; rfl
        rw [hfh2_q, hfh1_q, hlen, hsh_q]
        field_simp [hfh_ne]
  · intro sh1 sh2 h1 h2
    rw [h1] at hhalves1; rw [h2] at hhalves2
    cases hfh1 : a1.first_half_average <;> rw [hfh1] at hhalves1
    · exact False.elim hhalves1
    · cases hfh2 : a2.first_half_average <;> rw [hfh2] at hhalves2
      · exact False.elim hhalves2
      · rcases hhalves1 with ⟨hge2, _, _, _, _, _, hsh1_q⟩
        rcases hhalves2 with ⟨_, _, _, _, _, _, hsh2_q⟩
        have hsh_pos : (0 : ℚ) < ((p1.length - p1.length / 2 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : 0 < p1.length - p1.length / 2)
        have hsh_ne : ((p1.length - p1.length / 2 : ℕ) : ℚ) ≠ 0 := ne_of_gt hsh_pos
        have hsh_i := er_second_half_shift p1 p2 (p1.length / 2) c p1.length hshift
        have hsh_q : (erSecondHalfSumPrefix p2 (p1.length / 2) p1.length : ℚ) =
            (erSecondHalfSumPrefix p1 (p1.length / 2) p1.length : ℚ) +
              ((p1.length - p1.length / 2 : ℕ) : ℚ) * (c : ℚ) := by
          rw [hsh_i]; push_cast; rfl
        rw [hsh2_q, hsh1_q, hlen, hsh_q]
        field_simp [hsh_ne]

end SecurityAnalysis
