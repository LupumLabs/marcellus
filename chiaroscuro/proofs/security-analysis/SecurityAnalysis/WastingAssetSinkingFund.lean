/-
  Machine-checked proofs of Ch. 19-20 sinking-fund sufficiency for senior
  issues backed by wasting assets or expiring leases (Graham and Dodd,
  Security Analysis, Ch. 19-20, pp. 249-251: Iron Steamboat Co. General 4s
  due 1932, Federal Mining & Smelting Co. Preferred, and Tobacco Products
  Corp. 6.5s due 2022).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.wasting_asset_sinking_fund

namespace SecurityAnalysis

private theorem wsf_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem wsf_loop_unfold_done {α β : Type} {f : α → Result (ControlFlow α β)}
    {x : α} {r : β} (h : f x = ok (done r)) :
    loop f x = ok r := by
  rw [loop]; simp [h]

private theorem wsf_loop_unfold_cont {α β : Type} {f : α → Result (ControlFlow α β)}
    {x x' : α} (h : f x = ok (cont x')) :
    loop f x = loop f x' := by
  rw [loop]; simp [h]

private theorem wsf_slice_is_empty_wp {α : Type} (s : Slice α) :
    core.slice.Slice.is_empty s ⦃ b => b = true ↔ s.val.length = 0 ⦄ := by
  obtain ⟨b, hb_eq, hb_val⟩ := WP.spec_imp_exists (core.slice.Slice.is_empty_spec s)
  rw [hb_eq, WP.spec_ok, hb_val]

private theorem wsf_slice_index_wp {α : Type} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]'hi ⦄ := by
  obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec s i (by scalar_tac))
  rw [hx_eq, WP.spec_ok]
  simpa using hx_val

private theorem wsf_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem wsf_u256_of_u128_wp (v : Std.U128) :
    wasting_asset_sinking_fund.u256_of_u128 v ⦃ out =>
      out.hi = 0#u128 ∧ out.lo = v ∧ u256Val out = v.val ⦄ := by
  unfold wasting_asset_sinking_fund.u256_of_u128
  rw [WP.spec_ok]; refine ⟨rfl, rfl, ?_⟩; unfold u256Val; scalar_tac

private theorem wsf_add_u256_u128_wp (acc : U256) (rhs : Std.U128) :
    wide.add_u256_u128 acc rhs ⦃ out =>
      match out with
      | none => 2 ^ 256 ≤ u256Val acc + rhs.val
      | some s => u256Val s = u256Val acc + rhs.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (add_u256_u128_spec acc rhs)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => exact hout_prop
  | some s => exact hout_prop

private theorem wsf_cmp_u256_wp (lhs rhs : U256) :
    wide.cmp_u256 lhs rhs ⦃ ro =>
      match ro with
      | RatioOrdering.Less => u256Val lhs < u256Val rhs
      | RatioOrdering.Equal => u256Val lhs = u256Val rhs
      | RatioOrdering.Greater => u256Val rhs < u256Val lhs ⦄ := by
  obtain ⟨ro, hro_eq, hlt, heq, hgt⟩ := WP.spec_imp_exists (cmp_u256_spec lhs rhs)
  rw [hro_eq, WP.spec_ok]
  cases ro with
  | Less => unfold u256Val; exact hlt.mp rfl
  | Equal => unfold u256Val; exact heq.mp rfl
  | Greater => unfold u256Val; exact hgt.mp rfl

private theorem wsf_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem wsf_reduce_u256_over_u128_wp (x : U256) (d : Std.U128) :
    wide.reduce_u256_over_u128 x d ⦃ out =>
      match out with
      | none => True
      | some p =>
        0 < d.val ∧ 0 < p.2.val ∧
        p.1.val * d.val = u256Val x * p.2.val ∧
        Nat.Coprime p.1.val p.2.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (reduce_u256_over_u128_spec x d)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some p =>
    rcases hout_prop with ⟨hd, hrden, hcop, hcr⟩
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem wsf_reduce_u128_over_u128_wp (num den : Std.U128) :
    wasting_asset_sinking_fund.reduce_u128_over_u128 num den ⦃ res =>
      match res with
      | core.result.Result.Err WastingSinkingFundKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok r =>
        0 < den.val ∧ 0 < r.den.val ∧
        r.num.val * den.val = num.val * r.den.val ∧
        Nat.Coprime r.num.val r.den.val ⦄ := by
  unfold wasting_asset_sinking_fund.reduce_u128_over_u128
  apply wsf_bind_wp (wsf_u256_of_u128_wp num); intro u ⟨_, _, hu⟩
  apply wsf_bind_wp (wsf_reduce_u256_over_u128_wp u den); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some p =>
    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
    rcases ho with ⟨hd, hrden, hcr, hcop⟩
    rw [hu] at hcr
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem wsf_checked_add_u128_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ out =>
      match out with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem wsf_checked_mul_u128_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ out =>
      match out with
      | none => True
      | some p => p.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some p => scalar_tac

private theorem wsf_usize_add_one_wp (i : Std.Usize) (hb : i.val + 1 ≤ UScalar.max .Usize) :
    i + 1#usize ⦃ i2 => i2.val = i.val + 1 ⦄ := by
  step as ⟨i2, hi2⟩; omega

/-- Cumulative asset decay across the first `k` periods. -/
def wsfDecayPrefix (ps : List KernelWastingSinkingFundPeriod) (k : ℕ) : ℕ :=
  ((ps.take k).map fun p => p.depletion_or_decay.val).sum

/-- Cumulative sinking-fund principal retirement across the first `k` periods. -/
def wsfRetPrefix (ps : List KernelWastingSinkingFundPeriod) (k : ℕ) : ℕ :=
  ((ps.take k).map fun p => p.scheduled_sinking_fund_retirement.val).sum

/-- Cumulative junior common dividends paid across the first `k` periods. -/
def wsfCommonPrefix (ps : List KernelWastingSinkingFundPeriod) (k : ℕ) : ℕ :=
  ((ps.take k).map fun p => p.common_dividends_paid.val).sum

/-- Cumulative net cash available across the first `k` periods. -/
def wsfCashPrefix (ps : List KernelWastingSinkingFundPeriod) (k : ℕ) : ℕ :=
  ((ps.take k).map fun p => p.net_cash_available.val).sum

/-- Total asset decay across all periods. -/
def wsfDecaySum (ps : List KernelWastingSinkingFundPeriod) : ℕ :=
  wsfDecayPrefix ps ps.length

/-- Total sinking-fund retirement across all periods. -/
def wsfRetSum (ps : List KernelWastingSinkingFundPeriod) : ℕ :=
  wsfRetPrefix ps ps.length

/-- Total junior common dividends across all periods. -/
def wsfCommonSum (ps : List KernelWastingSinkingFundPeriod) : ℕ :=
  wsfCommonPrefix ps ps.length

/-- Total net cash available across all periods. -/
def wsfCashSum (ps : List KernelWastingSinkingFundPeriod) : ℕ :=
  wsfCashPrefix ps ps.length

/-- True iff some period `t < k` paid a positive junior common dividend while
    post-retirement senior principal in period `t` still exceeded `salvage`. -/
def wsfPrematurePrefix (opening salvage : ℕ)
    (ps : List KernelWastingSinkingFundPeriod) (k : ℕ) : Prop :=
  ∃ t, ∃ ht : t < ps.length, t < k ∧
    salvage < opening - wsfRetPrefix ps (t + 1) ∧
    0 < (ps[t]'ht).common_dividends_paid.val

private theorem wsf_prefix_zero (ps : List KernelWastingSinkingFundPeriod) :
    wsfDecayPrefix ps 0 = 0 ∧ wsfRetPrefix ps 0 = 0 ∧
    wsfCommonPrefix ps 0 = 0 ∧ wsfCashPrefix ps 0 = 0 := by
  simp [wsfDecayPrefix, wsfRetPrefix, wsfCommonPrefix, wsfCashPrefix]

private theorem wsf_prefix_succ (ps : List KernelWastingSinkingFundPeriod)
    (k : ℕ) (hk : k < ps.length) :
    wsfDecayPrefix ps (k + 1) = wsfDecayPrefix ps k + (ps[k]'hk).depletion_or_decay.val ∧
    wsfRetPrefix ps (k + 1) = wsfRetPrefix ps k + (ps[k]'hk).scheduled_sinking_fund_retirement.val ∧
    wsfCommonPrefix ps (k + 1) = wsfCommonPrefix ps k + (ps[k]'hk).common_dividends_paid.val ∧
    wsfCashPrefix ps (k + 1) = wsfCashPrefix ps k + (ps[k]'hk).net_cash_available.val := by
  have htake : ps.take (k + 1) = ps.take k ++ [ps[k]'hk] := List.take_succ_eq_append_getElem hk
  unfold wsfDecayPrefix wsfRetPrefix wsfCommonPrefix wsfCashPrefix
  rw [htake]
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, Nat.add_zero, and_self]

private theorem wsf_val_loop_spec
    (totalDecay : ℕ) (openP salv : Std.U128)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (hlen_le : periods.val.length ≤ 32)
    (dcap rcap : U256)
    (hdcap : u256Val dcap = totalDecay)
    (hdcap_lt : totalDecay < 2 ^ 128)
    (hrcap : u256Val rcap = openP.val) :
    ∀ (rem : ℕ) (cdec : U256) (ri rlo : Std.U128) (prem : Bool) (idx : Std.Usize),
      idx.val + rem = periods.val.length →
      u256Val cdec = wsfDecayPrefix periods.val idx.val →
      u256Val { hi := ri, lo := rlo } = wsfRetPrefix periods.val idx.val →
      u256Val cdec ≤ totalDecay →
      u256Val { hi := ri, lo := rlo } ≤ openP.val →
      (prem = true ↔ wsfPrematurePrefix openP.val salv.val periods.val idx.val) →
      (∀ k < idx.val,
        wsfDecayPrefix periods.val (k + 1) ≤ totalDecay ∧
        wsfRetPrefix periods.val (k + 1) ≤ openP.val) →
      wasting_asset_sinking_fund.validate_decay_and_retirement_loop
        openP salv periods dcap rcap cdec ri rlo prem idx ⦃ res =>
        match res with
        | core.result.Result.Err (WastingSinkingFundKernelError.AssetOverDepleted badIdx) =>
          badIdx.val < periods.val.length ∧
          totalDecay < wsfDecayPrefix periods.val (badIdx.val + 1) ∧
          (∀ k < badIdx.val,
            wsfDecayPrefix periods.val (k + 1) ≤ totalDecay ∧
            wsfRetPrefix periods.val (k + 1) ≤ openP.val)
        | core.result.Result.Err (WastingSinkingFundKernelError.PrincipalOverRetired badIdx) =>
          badIdx.val < periods.val.length ∧
          wsfDecayPrefix periods.val (badIdx.val + 1) ≤ totalDecay ∧
          openP.val < wsfRetPrefix periods.val (badIdx.val + 1) ∧
          (∀ k < badIdx.val,
            wsfDecayPrefix periods.val (k + 1) ≤ totalDecay ∧
            wsfRetPrefix periods.val (k + 1) ≤ openP.val)
        | core.result.Result.Err _ => False
        | core.result.Result.Ok (decLo, retLo, premOut) =>
          decLo.val = wsfDecaySum periods.val ∧
          retLo.val = wsfRetSum periods.val ∧
          decLo.val ≤ totalDecay ∧
          retLo.val ≤ openP.val ∧
          (premOut = true ↔ wsfPrematurePrefix openP.val salv.val periods.val periods.val.length) ∧
          (∀ k < periods.val.length,
            wsfDecayPrefix periods.val (k + 1) ≤ totalDecay ∧
            wsfRetPrefix periods.val (k + 1) ≤ openP.val) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro cdec ri rlo prem idx hrem hcdec hret hcdec_le hret_le hprem hpref
    have hidx_eq : idx.val = periods.val.length := by omega
    have hnot : ¬ (idx < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      intro hlt; have : idx.val < (Slice.len periods).val := by clear * - hlt; scalar_tac
      omega
    have hbody_eq : wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
        openP salv periods dcap rcap cdec ri rlo prem idx =
        ok (done (core.result.Result.Ok (cdec.lo, rlo, prem))) := by
      unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
      simp only [hnot, ↓reduceIte]
    unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop
    rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]
    have hchi0 : cdec.hi.val = 0 := by
      unfold u256Val at hcdec_le
      by_contra hne
      have hge1 : 1 ≤ cdec.hi.val := by omega
      have : 2 ^ 128 ≤ cdec.hi.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ hge1
      omega
    have hri0 : ri.val = 0 := by
      have hop_lt : openP.val < 2 ^ 128 := by scalar_tac
      unfold u256Val at hret_le; dsimp only at hret_le
      by_contra hne
      have hge1 : 1 ≤ ri.val := by omega
      have : 2 ^ 128 ≤ ri.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ hge1
      omega
    have hdeclo : cdec.lo.val = wsfDecaySum periods.val := by
      unfold wsfDecaySum; rw [← hidx_eq, ← hcdec]; unfold u256Val; rw [hchi0]; omega
    have hretlo : rlo.val = wsfRetSum periods.val := by
      unfold wsfRetSum; rw [← hidx_eq, ← hret]; unfold u256Val; dsimp only; rw [hri0]; omega
    have hdeclo_le : cdec.lo.val ≤ totalDecay := by
      unfold u256Val at hcdec_le; rw [hchi0] at hcdec_le; omega
    have hretlo_le : rlo.val ≤ openP.val := by
      unfold u256Val at hret_le; dsimp only at hret_le; rw [hri0] at hret_le; omega
    rw [← hidx_eq]
    exact ⟨hdeclo, hretlo, hdeclo_le, hretlo_le, hprem, hpref⟩
  | succ rem ih =>
    intro cdec ri rlo prem idx hrem hcdec hret hcdec_le hret_le hprem hpref
    have hidx_lt : idx.val < periods.val.length := by omega
    have hlt_b : idx < Slice.len periods := by clear * - hidx_lt; scalar_tac
    obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists (wsf_slice_index_wp periods idx hidx_lt)
    have hps := wsf_prefix_succ periods.val idx.val hidx_lt
    obtain ⟨o, ho_eq, ho_prop⟩ := WP.spec_imp_exists (wsf_add_u256_u128_wp cdec p.depletion_or_decay)
    cases o with
    | none =>
      exfalso
      have hp_lt : p.depletion_or_decay.val < 2 ^ 128 := by scalar_tac
      have hpow : 2 ^ 128 + 2 ^ 128 < 2 ^ 256 := by decide
      omega
    | some next_decay =>
      have hnd_eq : u256Val next_decay = wsfDecayPrefix periods.val (idx.val + 1) := by
        rw [ho_prop, hcdec, hp_val, hps.1]
      obtain ⟨ro, hro_eq, hro_prop⟩ := WP.spec_imp_exists (wsf_cmp_u256_wp next_decay dcap)
      cases ro with
      | Greater =>
        have hbody_eq : wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
            openP salv periods dcap rcap cdec ri rlo prem idx =
            ok (done (core.result.Result.Err (WastingSinkingFundKernelError.AssetOverDepleted idx))) := by
          unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
          simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, hro_eq]
        unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop
        rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]
        rw [hdcap, hnd_eq] at hro_prop
        exact ⟨hidx_lt, hro_prop, hpref⟩
      | _ =>
        have hnd_le : u256Val next_decay ≤ totalDecay := by
          rw [hdcap] at hro_prop; omega
        obtain ⟨o1, ho1_eq, ho1_prop⟩ := WP.spec_imp_exists
          (wsf_add_u256_u128_wp { hi := ri, lo := rlo } p.scheduled_sinking_fund_retirement)
        cases o1 with
        | none =>
          exfalso
          have hop_lt : openP.val < 2 ^ 128 := by scalar_tac
          have hp_lt : p.scheduled_sinking_fund_retirement.val < 2 ^ 128 := by scalar_tac
          have hpow : 2 ^ 128 + 2 ^ 128 < 2 ^ 256 := by decide
          omega
        | some next_ret =>
          have hnr_eq : u256Val next_ret = wsfRetPrefix periods.val (idx.val + 1) := by
            rw [ho1_prop, hret, hp_val, hps.2.1]
          obtain ⟨ro1, hro1_eq, hro1_prop⟩ := WP.spec_imp_exists (wsf_cmp_u256_wp next_ret rcap)
          cases ro1 with
          | Greater =>
            have hbody_eq : wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
                openP salv periods dcap rcap cdec ri rlo prem idx =
                ok (done (core.result.Result.Err (WastingSinkingFundKernelError.PrincipalOverRetired idx))) := by
              unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
              simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, hro_eq, ho1_eq, hro1_eq]
            unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop
            rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]
            rw [hrcap, hnr_eq] at hro1_prop
            exact ⟨hidx_lt, by omega, hro1_prop, hpref⟩
          | _ =>
            have hnr_le : u256Val next_ret ≤ openP.val := by
              rw [hrcap] at hro1_prop; omega
            have hnr_hi0 : next_ret.hi.val = 0 := by
              have hop_lt : openP.val < 2 ^ 128 := by scalar_tac
              unfold u256Val at hnr_le
              by_contra hne
              have hge1 : 1 ≤ next_ret.hi.val := by omega
              have : 2 ^ 128 ≤ next_ret.hi.val * 2 ^ 128 := Nat.le_mul_of_pos_left _ hge1
              omega
            have hnr_lo_eq : next_ret.lo.val = wsfRetPrefix periods.val (idx.val + 1) := by
              rw [← hnr_eq]; unfold u256Val; rw [hnr_hi0]; omega
            have hsub_rem_wp : openP - next_ret.lo ⦃ remP => remP.val = openP.val - next_ret.lo.val ⦄ := by
              have hle : next_ret.lo.val ≤ openP.val := by omega
              step as ⟨remP, hremP⟩; omega
            obtain ⟨remP, hremP_eq, hremP_val⟩ := WP.spec_imp_exists hsub_rem_wp
            have hprem_step_wp :
                (if remP > salv then
                  if p.common_dividends_paid > 0#u128 then ok true else ok prem
                else ok prem) ⦃ prem1 =>
                  prem1 = true ↔ wsfPrematurePrefix openP.val salv.val periods.val (idx.val + 1) ⦄ := by
              split
              · rename_i hgt_s
                have hgt_s' : salv.val < openP.val - wsfRetPrefix periods.val (idx.val + 1) := by
                  have : salv.val < remP.val := by clear * - hgt_s; scalar_tac
                  omega
                split
                · rename_i hdiv_pos
                  have hdiv_pos' : 0 < (periods.val[idx.val]'hidx_lt).common_dividends_paid.val := by
                    rw [← hp_val]; clear * - hdiv_pos; scalar_tac
                  rw [WP.spec_ok]
                  exact ⟨fun _ => ⟨idx.val, hidx_lt, by omega, hgt_s', hdiv_pos'⟩, fun _ => rfl⟩
                · rename_i hdiv_z
                  have hdiv_z' : (periods.val[idx.val]'hidx_lt).common_dividends_paid.val = 0 := by
                    rw [← hp_val]; clear * - hdiv_z; scalar_tac
                  rw [WP.spec_ok]
                  constructor
                  · intro hp1
                    rcases hprem.mp hp1 with ⟨t, ht, htk, h1, h2⟩
                    exact ⟨t, ht, by omega, h1, h2⟩
                  · rintro ⟨t, ht, htk, h1, h2⟩
                    by_cases heq : t = idx.val
                    · subst heq; omega
                    · exact hprem.mpr ⟨t, ht, by omega, h1, h2⟩
              · rename_i hle_s
                have hle_s' : openP.val - wsfRetPrefix periods.val (idx.val + 1) ≤ salv.val := by
                  have : remP.val ≤ salv.val := by clear * - hle_s; scalar_tac
                  omega
                rw [WP.spec_ok]
                constructor
                · intro hp1
                  rcases hprem.mp hp1 with ⟨t, ht, htk, h1, h2⟩
                  exact ⟨t, ht, by omega, h1, h2⟩
                · rintro ⟨t, ht, htk, h1, h2⟩
                  by_cases heq : t = idx.val
                  · subst heq; omega
                  · exact hprem.mpr ⟨t, ht, by omega, h1, h2⟩
            obtain ⟨prem1, hprem1_eq, hprem1_iff⟩ := WP.spec_imp_exists hprem_step_wp
            have hinc_bound : idx.val + 1 ≤ UScalar.max .Usize := by
              have hlen_b : periods.val.length ≤ UScalar.max .Usize := by scalar_tac
              omega
            obtain ⟨idx1, hidx1_eq, hidx1_val⟩ := WP.spec_imp_exists (wsf_usize_add_one_wp idx hinc_bound)
            have hbody_eq : wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
                openP salv periods dcap rcap cdec ri rlo prem idx =
                ok (cont (next_decay, next_ret.hi, next_ret.lo, prem1, idx1)) := by
              unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop.body
              simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, hro_eq, ho1_eq, hro1_eq,
                hremP_eq, hprem1_eq, hidx1_eq]
            unfold wasting_asset_sinking_fund.validate_decay_and_retirement_loop
            rw [wsf_loop_unfold_cont hbody_eq]
            apply ih next_decay next_ret.hi next_ret.lo prem1 idx1 (by omega)
            · rw [hidx1_val]; exact hnd_eq
            · rw [hidx1_val]; exact hnr_eq
            · exact hnd_le
            · exact hnr_le
            · rw [hidx1_val]; exact hprem1_iff
            · intro k hk
              by_cases hkeq : k = idx.val
              · subst hkeq; exact ⟨by omega, by omega⟩
              · exact hpref k (by omega)

private theorem wsf_sum_loop_spec
    (periods : Slice KernelWastingSinkingFundPeriod)
    (hlen_le : periods.val.length ≤ 32) :
    ∀ (rem : ℕ) (cumCommon cumCash : Std.U128) (idx : Std.Usize),
      idx.val + rem = periods.val.length →
      cumCommon.val = wsfCommonPrefix periods.val idx.val →
      cumCash.val = wsfCashPrefix periods.val idx.val →
      wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop periods cumCommon cumCash idx
        ⦃ res =>
          match res with
          | core.result.Result.Err WastingSinkingFundKernelError.Overflow => True
          | core.result.Result.Err _ => False
          | core.result.Result.Ok (cOut, kOut) =>
            cOut.val = wsfCommonSum periods.val ∧ kOut.val = wsfCashSum periods.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro cumCommon cumCash idx hrem hc hk
    have hidx_eq : idx.val = periods.val.length := by omega
    have hnot : ¬ (idx < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      intro hlt; have : idx.val < (Slice.len periods).val := by clear * - hlt; scalar_tac
      omega
    have hbody_eq : wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
        periods cumCommon cumCash idx = ok (done (core.result.Result.Ok (cumCommon, cumCash))) := by
      unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
      simp only [hnot, ↓reduceIte]
    unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop
    rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]
    exact ⟨by unfold wsfCommonSum; rw [← hidx_eq]; exact hc,
      by unfold wsfCashSum; rw [← hidx_eq]; exact hk⟩
  | succ rem ih =>
    intro cumCommon cumCash idx hrem hc hk
    have hidx_lt : idx.val < periods.val.length := by omega
    have hlt_b : idx < Slice.len periods := by clear * - hidx_lt; scalar_tac
    obtain ⟨p, hp_eq, hp_val⟩ := WP.spec_imp_exists (wsf_slice_index_wp periods idx hidx_lt)
    have hps := wsf_prefix_succ periods.val idx.val hidx_lt
    obtain ⟨o, ho_eq, ho_prop⟩ := WP.spec_imp_exists (wsf_checked_add_u128_wp cumCommon p.common_dividends_paid)
    cases o with
    | none =>
      have hbody_eq : wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
          periods cumCommon cumCash idx =
          ok (done (core.result.Result.Err WastingSinkingFundKernelError.Overflow)) := by
        unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
        simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq]
      unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop
      rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]; trivial
    | some next_common =>
      obtain ⟨o1, ho1_eq, ho1_prop⟩ := WP.spec_imp_exists (wsf_checked_add_u128_wp cumCash p.net_cash_available)
      cases o1 with
      | none =>
        have hbody_eq : wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
            periods cumCommon cumCash idx =
            ok (done (core.result.Result.Err WastingSinkingFundKernelError.Overflow)) := by
          unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
          simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, ho1_eq]
        unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop
        rw [wsf_loop_unfold_done hbody_eq, WP.spec_ok]; trivial
      | some next_cash =>
        have hinc_bound : idx.val + 1 ≤ UScalar.max .Usize := by
          have hlen_b : periods.val.length ≤ UScalar.max .Usize := by scalar_tac
          omega
        obtain ⟨idx1, hidx1_eq, hidx1_val⟩ := WP.spec_imp_exists (wsf_usize_add_one_wp idx hinc_bound)
        have hbody_eq : wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
            periods cumCommon cumCash idx = ok (cont (next_common, next_cash, idx1)) := by
          unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop.body
          simp only [hlt_b, ↓reduceIte, hp_eq, bind_tc_ok, ho_eq, ho1_eq, hidx1_eq]
        unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash_loop
        rw [wsf_loop_unfold_cont hbody_eq]
        apply ih next_common next_cash idx1 (by omega)
        · rw [hidx1_val, ho_prop, hc, hp_val, hps.2.2.1]
        · rw [hidx1_val, ho1_prop, hk, hp_val, hps.2.2.2]

/-- Exact mathematical specification for a valid Ch. 19-20 wasting-asset
    sinking-fund audit output. -/
structure WastingSinkingFundAuditSpec
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit) : Prop where
  opening_pos : 0 < input.senior_principal_opening.val
  len_pos : 0 < periods.val.length
  len_le : periods.val.length ≤ 32
  salvage_le : input.terminal_salvage_value.val ≤ input.asset_opening_value.val
  life_ge : periods.val.length ≤ input.total_useful_life_periods.val
  prefix_bounds : ∀ k < periods.val.length,
    wsfDecayPrefix periods.val (k + 1) ≤
      input.asset_opening_value.val - input.terminal_salvage_value.val ∧
    wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val
  period_count_eq : out.period_count.val = periods.val.length
  total_decay_eq : out.total_wasting_decay.val =
    input.asset_opening_value.val - input.terminal_salvage_value.val
  cum_decay_eq : out.cumulative_decay.val = wsfDecaySum periods.val
  ending_asset_eq : out.ending_asset_value.val =
    input.asset_opening_value.val - out.cumulative_decay.val
  cum_ret_eq : out.cumulative_sinking_fund_retirement.val = wsfRetSum periods.val
  ending_principal_eq : out.ending_senior_principal.val =
    input.senior_principal_opening.val - out.cumulative_sinking_fund_retirement.val
  cum_common_eq : out.cumulative_common_dividends.val = wsfCommonSum periods.val
  cum_cash_eq : out.cumulative_cash_available.val = wsfCashSum periods.val
  unprotected_eq : out.unprotected_principal_at_salvage.val =
    input.senior_principal_opening.val - input.terminal_salvage_value.val
  def_salvage_eq : out.ending_principal_deficiency_vs_salvage.val =
    out.ending_senior_principal.val - input.terminal_salvage_value.val
  def_asset_eq : out.ending_principal_deficiency_vs_asset.val =
    out.ending_senior_principal.val - out.ending_asset_value.val
  asset_cov_spec : match out.ending_asset_coverage with
    | none => out.ending_senior_principal.val = 0
    | some r =>
      0 < out.ending_senior_principal.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      r.num.val * out.ending_senior_principal.val = out.ending_asset_value.val * r.den.val
  salvage_cov_spec : match out.terminal_salvage_coverage with
    | none => out.ending_senior_principal.val = 0
    | some r =>
      0 < out.ending_senior_principal.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      r.num.val * out.ending_senior_principal.val = input.terminal_salvage_value.val * r.den.val
  req_avg_spec : 0 < out.required_average_annual_sinking_fund.den.val ∧
    Nat.Coprime out.required_average_annual_sinking_fund.num.val
      out.required_average_annual_sinking_fund.den.val ∧
    out.required_average_annual_sinking_fund.num.val * input.total_useful_life_periods.val =
      out.unprotected_principal_at_salvage.val * out.required_average_annual_sinking_fund.den.val
  act_avg_spec : 0 < out.actual_average_sinking_fund.den.val ∧
    Nat.Coprime out.actual_average_sinking_fund.num.val out.actual_average_sinking_fund.den.val ∧
    out.actual_average_sinking_fund.num.val * periods.val.length =
      out.cumulative_sinking_fund_retirement.val * out.actual_average_sinking_fund.den.val
  pace_ratio_spec : match out.sinking_fund_pace_ratio with
    | none => out.unprotected_principal_at_salvage.val = 0
    | some r =>
      0 < out.unprotected_principal_at_salvage.val ∧ 0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      r.num.val * (out.unprotected_principal_at_salvage.val * periods.val.length) =
        (out.cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val) * r.den.val
  divertible_eq : out.divertible_common_dividends_for_retirement.val =
    min out.cumulative_common_dividends.val out.ending_principal_deficiency_vs_salvage.val
  pro_forma_eq : out.pro_forma_ending_principal_if_dividends_redirected.val =
    out.ending_senior_principal.val - out.cumulative_common_dividends.val
  cash_shortfall_eq : out.cumulative_cash_shortfall.val =
    (out.cumulative_sinking_fund_retirement.val + out.cumulative_common_dividends.val) -
      out.cumulative_cash_available.val
  undercoll_iff : out.senior_undercollateralized_at_end = true ↔
    out.ending_asset_value.val < out.ending_senior_principal.val
  behind_iff : out.sinking_fund_behind_expiration_pace = true ↔
    0 < out.unprotected_principal_at_salvage.val ∧
    out.cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val <
      out.unprotected_principal_at_salvage.val * periods.val.length
  iron_iff : out.iron_steamboat_full_retirement_forgone = true ↔
    0 < out.ending_senior_principal.val ∧
    out.ending_senior_principal.val ≤ out.cumulative_common_dividends.val
  premature_iff : out.federal_mining_premature_common_dividend_detected = true ↔
    wsfPrematurePrefix input.senior_principal_opening.val input.terminal_salvage_value.val
      periods.val periods.val.length

/-- Postcondition for `evaluate_wasting_asset_sinking_fund`, enforcing strict
    validation precedence across all error variants including prefix invariants
    on `Overflow`. -/
def WastingSinkingFundPost
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (res : core.result.Result KernelWastingSinkingFundAudit WastingSinkingFundKernelError) : Prop :=
  match res with
  | core.result.Result.Err WastingSinkingFundKernelError.ZeroOpeningSeniorPrincipal =>
    input.senior_principal_opening.val = 0
  | core.result.Result.Err WastingSinkingFundKernelError.EmptyPeriods =>
    0 < input.senior_principal_opening.val ∧ periods.val.length = 0
  | core.result.Result.Err WastingSinkingFundKernelError.TooManyPeriods =>
    0 < input.senior_principal_opening.val ∧ 32 < periods.val.length
  | core.result.Result.Err WastingSinkingFundKernelError.SalvageExceedsOpeningAsset =>
    0 < input.senior_principal_opening.val ∧
    0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
    input.asset_opening_value.val < input.terminal_salvage_value.val
  | core.result.Result.Err WastingSinkingFundKernelError.PeriodsExceedUsefulLife =>
    0 < input.senior_principal_opening.val ∧
    0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
    input.terminal_salvage_value.val ≤ input.asset_opening_value.val ∧
    input.total_useful_life_periods.val < periods.val.length
  | core.result.Result.Err (WastingSinkingFundKernelError.AssetOverDepleted idx) =>
    0 < input.senior_principal_opening.val ∧
    0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
    input.terminal_salvage_value.val ≤ input.asset_opening_value.val ∧
    periods.val.length ≤ input.total_useful_life_periods.val ∧
    idx.val < periods.val.length ∧
    input.asset_opening_value.val - input.terminal_salvage_value.val <
      wsfDecayPrefix periods.val (idx.val + 1) ∧
    (∀ k < idx.val,
      wsfDecayPrefix periods.val (k + 1) ≤
        input.asset_opening_value.val - input.terminal_salvage_value.val ∧
      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
  | core.result.Result.Err (WastingSinkingFundKernelError.PrincipalOverRetired idx) =>
    0 < input.senior_principal_opening.val ∧
    0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
    input.terminal_salvage_value.val ≤ input.asset_opening_value.val ∧
    periods.val.length ≤ input.total_useful_life_periods.val ∧
    idx.val < periods.val.length ∧
    wsfDecayPrefix periods.val (idx.val + 1) ≤
      input.asset_opening_value.val - input.terminal_salvage_value.val ∧
    input.senior_principal_opening.val < wsfRetPrefix periods.val (idx.val + 1) ∧
    (∀ k < idx.val,
      wsfDecayPrefix periods.val (k + 1) ≤
        input.asset_opening_value.val - input.terminal_salvage_value.val ∧
      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
  | core.result.Result.Err WastingSinkingFundKernelError.Overflow =>
    0 < input.senior_principal_opening.val ∧
    0 < periods.val.length ∧ periods.val.length ≤ 32 ∧
    input.terminal_salvage_value.val ≤ input.asset_opening_value.val ∧
    periods.val.length ≤ input.total_useful_life_periods.val ∧
    (∀ k < periods.val.length,
      wsfDecayPrefix periods.val (k + 1) ≤
        input.asset_opening_value.val - input.terminal_salvage_value.val ∧
      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
  | core.result.Result.Ok out => WastingSinkingFundAuditSpec input periods out

private theorem wsf_finish_wp
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (total_wasting_decay cumulative_decay ending_asset_value
     cumulative_sinking_fund_retirement ending_senior_principal
     cumulative_common_dividends cumulative_cash_available
     unprotected_principal_at_salvage ending_principal_deficiency_vs_salvage
     ending_principal_deficiency_vs_asset : Std.U128)
    (ending_asset_coverage terminal_salvage_coverage : Option RationalU128)
    (req_avg act_avg : RationalU128)
    (pace_ratio : Option RationalU128)
    (behind prem : Bool)
    (hop : 0 < input.senior_principal_opening.val)
    (hlen_pos : 0 < periods.val.length)
    (hlen_le : periods.val.length ≤ 32)
    (hsalv_le : input.terminal_salvage_value.val ≤ input.asset_opening_value.val)
    (hlife_ge : periods.val.length ≤ input.total_useful_life_periods.val)
    (hpref : ∀ k < periods.val.length,
      wsfDecayPrefix periods.val (k + 1) ≤
        input.asset_opening_value.val - input.terminal_salvage_value.val ∧
      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
    (htwd : total_wasting_decay.val =
      input.asset_opening_value.val - input.terminal_salvage_value.val)
    (hcdec : cumulative_decay.val = wsfDecaySum periods.val)
    (heav : ending_asset_value.val = input.asset_opening_value.val - cumulative_decay.val)
    (hcret : cumulative_sinking_fund_retirement.val = wsfRetSum periods.val)
    (hesp : ending_senior_principal.val =
      input.senior_principal_opening.val - cumulative_sinking_fund_retirement.val)
    (hccom : cumulative_common_dividends.val = wsfCommonSum periods.val)
    (hccash : cumulative_cash_available.val = wsfCashSum periods.val)
    (hunp : unprotected_principal_at_salvage.val =
      input.senior_principal_opening.val - input.terminal_salvage_value.val)
    (hdefs : ending_principal_deficiency_vs_salvage.val =
      ending_senior_principal.val - input.terminal_salvage_value.val)
    (hdefa : ending_principal_deficiency_vs_asset.val =
      ending_senior_principal.val - ending_asset_value.val)
    (hacov : match ending_asset_coverage with
      | none => ending_senior_principal.val = 0
      | some r =>
        0 < ending_senior_principal.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        r.num.val * ending_senior_principal.val = ending_asset_value.val * r.den.val)
    (hscov : match terminal_salvage_coverage with
      | none => ending_senior_principal.val = 0
      | some r =>
        0 < ending_senior_principal.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        r.num.val * ending_senior_principal.val = input.terminal_salvage_value.val * r.den.val)
    (hreq : 0 < req_avg.den.val ∧ Nat.Coprime req_avg.num.val req_avg.den.val ∧
      req_avg.num.val * input.total_useful_life_periods.val =
        unprotected_principal_at_salvage.val * req_avg.den.val)
    (hact : 0 < act_avg.den.val ∧ Nat.Coprime act_avg.num.val act_avg.den.val ∧
      act_avg.num.val * periods.val.length =
        cumulative_sinking_fund_retirement.val * act_avg.den.val)
    (hpace : match pace_ratio with
      | none => unprotected_principal_at_salvage.val = 0
      | some r =>
        0 < unprotected_principal_at_salvage.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        r.num.val * (unprotected_principal_at_salvage.val * periods.val.length) =
          (cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val) * r.den.val)
    (hbehind : behind = true ↔
      0 < unprotected_principal_at_salvage.val ∧
      cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val <
        unprotected_principal_at_salvage.val * periods.val.length)
    (hprem : prem = true ↔
      wsfPrematurePrefix input.senior_principal_opening.val input.terminal_salvage_value.val
        periods.val periods.val.length) :
    (do
      let divertible_common_dividends_for_retirement ←
        if cumulative_common_dividends < ending_principal_deficiency_vs_salvage
        then ok cumulative_common_dividends
        else ok ending_principal_deficiency_vs_salvage
      let pro_forma_ending_principal_if_dividends_redirected ←
        if cumulative_common_dividends < ending_senior_principal
        then ending_senior_principal - cumulative_common_dividends
        else ok 0#u128
      let o ← lift (U128.checked_add cumulative_sinking_fund_retirement cumulative_common_dividends)
      match o with
      | none => ok (core.result.Result.Err WastingSinkingFundKernelError.Overflow)
      | some total_cash_outflow =>
        let cumulative_cash_shortfall ←
          if total_cash_outflow > cumulative_cash_available
          then total_cash_outflow - cumulative_cash_available
          else ok 0#u128
        let iron_steamboat_full_retirement_forgone ←
          if ending_senior_principal > 0#u128
          then ok (decide (cumulative_common_dividends >= ending_senior_principal))
          else ok false
        let i2 := Slice.len periods
        ok (core.result.Result.Ok ({
          period_count := i2,
          total_wasting_decay,
          cumulative_decay,
          ending_asset_value,
          cumulative_sinking_fund_retirement,
          ending_senior_principal,
          cumulative_common_dividends,
          cumulative_cash_available,
          unprotected_principal_at_salvage,
          ending_principal_deficiency_vs_salvage,
          ending_principal_deficiency_vs_asset,
          ending_asset_coverage,
          terminal_salvage_coverage,
          required_average_annual_sinking_fund := req_avg,
          actual_average_sinking_fund := act_avg,
          sinking_fund_pace_ratio := pace_ratio,
          divertible_common_dividends_for_retirement,
          pro_forma_ending_principal_if_dividends_redirected,
          cumulative_cash_shortfall,
          senior_undercollateralized_at_end := decide (ending_asset_value < ending_senior_principal),
          sinking_fund_behind_expiration_pace := behind,
          iron_steamboat_full_retirement_forgone,
          federal_mining_premature_common_dividend_detected := prem
        } : KernelWastingSinkingFundAudit)))
      ⦃ res => WastingSinkingFundPost input periods res ⦄ := by
  have hdiv :
      (if cumulative_common_dividends < ending_principal_deficiency_vs_salvage
       then ok cumulative_common_dividends
       else ok ending_principal_deficiency_vs_salvage)
      ⦃ d => d.val = min cumulative_common_dividends.val ending_principal_deficiency_vs_salvage.val ⦄ := by
    split
    · rename_i hlt
      rw [WP.spec_ok]; have : cumulative_common_dividends.val < ending_principal_deficiency_vs_salvage.val := by
        clear * - hlt; scalar_tac
      omega
    · rename_i hge
      rw [WP.spec_ok]; have : ending_principal_deficiency_vs_salvage.val ≤ cumulative_common_dividends.val := by
        clear * - hge; scalar_tac
      omega
  apply wsf_bind_wp hdiv; intro divertible hdiv_val
  have hpf :
      (if cumulative_common_dividends < ending_senior_principal
       then ending_senior_principal - cumulative_common_dividends
       else ok 0#u128)
      ⦃ pf => pf.val = ending_senior_principal.val - cumulative_common_dividends.val ⦄ := by
    split
    · rename_i hlt
      have : cumulative_common_dividends.val < ending_senior_principal.val := by
        clear * - hlt; scalar_tac
      step as ⟨pf, hpf⟩; omega
    · rename_i hge
      rw [WP.spec_ok]
      have h0 : (0#u128).val = 0 := by scalar_tac
      have : ending_senior_principal.val ≤ cumulative_common_dividends.val := by
        clear * - hge; scalar_tac
      omega
  apply wsf_bind_wp hpf; intro pro_forma hpf_val
  apply wsf_bind_wp (wsf_checked_add_u128_wp
    cumulative_sinking_fund_retirement cumulative_common_dividends)
  intro o ho
  cases o with
  | none =>
    rw [WP.spec_ok]
    exact ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hpref⟩
  | some total_cash_outflow =>
    have hsf :
        (if total_cash_outflow > cumulative_cash_available
         then total_cash_outflow - cumulative_cash_available
         else ok 0#u128)
        ⦃ sf => sf.val = (cumulative_sinking_fund_retirement.val + cumulative_common_dividends.val) -
            cumulative_cash_available.val ⦄ := by
      split
      · rename_i hgt
        have : cumulative_cash_available.val < total_cash_outflow.val := by
          clear * - hgt; scalar_tac
        step as ⟨sf, hsf⟩; omega
      · rename_i hle
        rw [WP.spec_ok]
        have h0 : (0#u128).val = 0 := by scalar_tac
        have : total_cash_outflow.val ≤ cumulative_cash_available.val := by
          clear * - hle; scalar_tac
        omega
    apply wsf_bind_wp hsf; intro cash_shortfall hsf_val
    have hiron :
        (if ending_senior_principal > 0#u128
         then ok (decide (cumulative_common_dividends >= ending_senior_principal))
         else ok false)
        ⦃ ir => ir = true ↔
          0 < ending_senior_principal.val ∧
          ending_senior_principal.val ≤ cumulative_common_dividends.val ⦄ := by
      split
      · rename_i hgt
        have hpos : 0 < ending_senior_principal.val := by clear * - hgt; scalar_tac
        rw [WP.spec_ok]; simp only [decide_eq_true_eq]
        constructor
        · intro hge; exact ⟨hpos, by clear * - hge; scalar_tac⟩
        · rintro ⟨_, hge⟩; clear * - hge; scalar_tac
      · rename_i hng
        have hz : ending_senior_principal.val = 0 := by clear * - hng; scalar_tac
        rw [WP.spec_ok]
        exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩
    apply wsf_bind_wp hiron; intro iron hiron_iff
    rw [WP.spec_ok]
    have hlen_val : (Slice.len periods).val = periods.val.length := by scalar_tac
    have hunder_iff :
        decide (ending_asset_value < ending_senior_principal) = true ↔
          ending_asset_value.val < ending_senior_principal.val := by
      simp only [decide_eq_true_eq]
      constructor
      · intro hlt; clear * - hlt; scalar_tac
      · intro hlt; clear * - hlt; scalar_tac
    exact ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hpref, hlen_val, htwd, hcdec, heav,
      hcret, hesp, hccom, hccash, hunp, hdefs, hdefa, hacov, hscov, hreq, hact, hpace,
      hdiv_val, hpf_val, hsf_val, hunder_iff, hbehind, hiron_iff, hprem⟩

/-- Theorem 1: Full WP specification and strict validation precedence of
    `evaluate_wasting_asset_sinking_fund`, including enforcing all six
    validation and prefix invariants on `Overflow`. -/
theorem evaluate_wasting_asset_sinking_fund_spec
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod) :
    wasting_asset_sinking_fund.evaluate_wasting_asset_sinking_fund input periods
      ⦃ res => WastingSinkingFundPost input periods res ⦄ := by
  unfold wasting_asset_sinking_fund.evaluate_wasting_asset_sinking_fund
  by_cases hz : input.senior_principal_opening = 0#u128
  · simp only [hz, ↓reduceIte, WP.spec_ok]; unfold WastingSinkingFundPost; dsimp only; rw [hz]; scalar_tac
  · simp only [hz, ↓reduceIte]
    have hop : 0 < input.senior_principal_opening.val := wsf_u128_pos hz
    apply wsf_bind_wp (wsf_slice_is_empty_wp periods); intro b hb
    by_cases hb_t : b = true
    · simp only [hb_t, ↓reduceIte, WP.spec_ok]; exact ⟨hop, hb.mp hb_t⟩
    · simp only [hb_t]
      have hlen_pos : 0 < periods.val.length := by
        have : periods.val.length ≠ 0 := fun h => hb_t (hb.mpr h)
        omega
      by_cases hgt32 : Slice.len periods > wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS
      · simp only [hgt32, ↓reduceIte]
        have h32 : wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS.val = 32 := by
          unfold wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS; scalar_tac
        have hlen_eq : (Slice.len periods).val = periods.val.length := by scalar_tac
        have : wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS.val < (Slice.len periods).val := by
          clear * - hgt32; scalar_tac
        exact ⟨hop, by omega⟩
      · simp only [hgt32, ↓reduceIte]
        have hlen_le : periods.val.length ≤ 32 := by
          have h32 : wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS.val = 32 := by
            unfold wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS; scalar_tac
          have hlen_eq : (Slice.len periods).val = periods.val.length := by scalar_tac
          have : (Slice.len periods).val ≤ wasting_asset_sinking_fund.MAX_WASTING_SF_PERIODS.val := by
            clear * - hgt32; scalar_tac
          omega
        by_cases hsalv_gt : input.terminal_salvage_value > input.asset_opening_value
        · simp only [hsalv_gt, ↓reduceIte]
          exact ⟨hop, hlen_pos, hlen_le, by clear * - hsalv_gt; scalar_tac⟩
        · simp only [hsalv_gt, ↓reduceIte]
          have hsalv_le : input.terminal_salvage_value.val ≤ input.asset_opening_value.val := by
            clear * - hsalv_gt; scalar_tac
          have hcast : lift (UScalar.cast .U128 (Slice.len periods))
              ⦃ pc => pc.val = periods.val.length ⦄ := by
            step as ⟨pc, hpc⟩; scalar_tac
          apply wsf_bind_wp hcast; intro period_count_u128 hpc_val
          by_cases hlife_lt : input.total_useful_life_periods < period_count_u128
          · simp only [hlife_lt, ↓reduceIte, WP.spec_ok]
            have : input.total_useful_life_periods.val < period_count_u128.val := by
              clear * - hlife_lt; scalar_tac
            exact ⟨hop, hlen_pos, hlen_le, hsalv_le, by omega⟩
          · simp only [hlife_lt, ↓reduceIte]
            have hlife_ge : periods.val.length ≤ input.total_useful_life_periods.val := by
              have : period_count_u128.val ≤ input.total_useful_life_periods.val := by
                clear * - hlife_lt; scalar_tac
              omega
            have hsub_twd : input.asset_opening_value - input.terminal_salvage_value
                ⦃ twd => twd.val = input.asset_opening_value.val - input.terminal_salvage_value.val ⦄ := by
              step as ⟨twd, htwd⟩; omega
            apply wsf_bind_wp hsub_twd; intro total_wasting_decay htwd
            have hval_wp :
                wasting_asset_sinking_fund.validate_decay_and_retirement
                  total_wasting_decay input.senior_principal_opening input.terminal_salvage_value periods
                ⦃ r =>
                  match r with
                  | core.result.Result.Err (WastingSinkingFundKernelError.AssetOverDepleted badIdx) =>
                    badIdx.val < periods.val.length ∧
                    total_wasting_decay.val < wsfDecayPrefix periods.val (badIdx.val + 1) ∧
                    (∀ k < badIdx.val,
                      wsfDecayPrefix periods.val (k + 1) ≤ total_wasting_decay.val ∧
                      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
                  | core.result.Result.Err (WastingSinkingFundKernelError.PrincipalOverRetired badIdx) =>
                    badIdx.val < periods.val.length ∧
                    wsfDecayPrefix periods.val (badIdx.val + 1) ≤ total_wasting_decay.val ∧
                    input.senior_principal_opening.val < wsfRetPrefix periods.val (badIdx.val + 1) ∧
                    (∀ k < badIdx.val,
                      wsfDecayPrefix periods.val (k + 1) ≤ total_wasting_decay.val ∧
                      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val)
                  | core.result.Result.Err _ => False
                  | core.result.Result.Ok (decLo, retLo, premOut) =>
                    decLo.val = wsfDecaySum periods.val ∧
                    retLo.val = wsfRetSum periods.val ∧
                    decLo.val ≤ total_wasting_decay.val ∧
                    retLo.val ≤ input.senior_principal_opening.val ∧
                    (premOut = true ↔
                      wsfPrematurePrefix input.senior_principal_opening.val
                        input.terminal_salvage_value.val periods.val periods.val.length) ∧
                    (∀ k < periods.val.length,
                      wsfDecayPrefix periods.val (k + 1) ≤ total_wasting_decay.val ∧
                      wsfRetPrefix periods.val (k + 1) ≤ input.senior_principal_opening.val) ⦄ := by
              unfold wasting_asset_sinking_fund.validate_decay_and_retirement
              apply wsf_bind_wp (wsf_u256_of_u128_wp total_wasting_decay); intro dcap ⟨_, _, hdcap⟩
              apply wsf_bind_wp (wsf_u256_of_u128_wp input.senior_principal_opening); intro rcap ⟨_, _, hrcap⟩
              have h0_u : (0#usize).val = 0 := by scalar_tac
              have hz_u : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; scalar_tac
              have htwd_lt : total_wasting_decay.val < 2 ^ 128 := by scalar_tac
              apply wsf_val_loop_spec total_wasting_decay.val input.senior_principal_opening
                input.terminal_salvage_value periods hlen_le dcap rcap hdcap htwd_lt hrcap
                periods.val.length { hi := 0#u128, lo := 0#u128 } 0#u128 0#u128 false 0#usize
              · omega
              · rw [h0_u, hz_u]; exact (wsf_prefix_zero periods.val).1.symm
              · rw [h0_u, hz_u]; exact (wsf_prefix_zero periods.val).2.1.symm
              · omega
              · omega
              · rw [h0_u]; exact ⟨fun h => (by cases h), fun ⟨t, _, ht0, _, _⟩ => (by omega)⟩
              · intro k hk; omega
            apply wsf_bind_wp hval_wp; intro r hr
            cases r with
            | Err err =>
              rw [WP.spec_ok]
              cases err with
              | AssetOverDepleted idx =>
                rcases hr with ⟨hlt, hov, hprev⟩
                rw [htwd] at hov hprev
                exact ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hlt, hov, hprev⟩
              | PrincipalOverRetired idx =>
                rcases hr with ⟨hlt, hdle, hov, hprev⟩
                rw [htwd] at hdle hprev
                exact ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hlt, hdle, hov, hprev⟩
              | _ => exact False.elim hr
            | Ok v =>
              rcases v with ⟨cumulative_decay, cumulative_sinking_fund_retirement, prem⟩
              rcases hr with ⟨hcdec, hcret, hcdec_le, hcret_le, hprem, hpref⟩
              rw [htwd] at hpref
              have hsum_wp :
                  wasting_asset_sinking_fund.sum_common_dividends_and_cash periods ⦃ r1 =>
                    match r1 with
                    | core.result.Result.Err WastingSinkingFundKernelError.Overflow => True
                    | core.result.Result.Err _ => False
                    | core.result.Result.Ok (cOut, kOut) =>
                      cOut.val = wsfCommonSum periods.val ∧ kOut.val = wsfCashSum periods.val ⦄ := by
                unfold wasting_asset_sinking_fund.sum_common_dividends_and_cash
                have h0_u : (0#usize).val = 0 := by scalar_tac
                have h0_128 : (0#u128).val = 0 := by scalar_tac
                apply wsf_sum_loop_spec periods hlen_le periods.val.length 0#u128 0#u128 0#usize
                · omega
                · rw [h0_u, h0_128]; exact (wsf_prefix_zero periods.val).2.2.1.symm
                · rw [h0_u, h0_128]; exact (wsf_prefix_zero periods.val).2.2.2.symm
              dsimp only
              apply wsf_bind_wp hsum_wp; intro r1 hr1
              cases r1 with
              | Err err =>
                cases err with
                | Overflow => rw [WP.spec_ok]; exact ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hpref⟩
                | _ => exact False.elim hr1
              | Ok v1 =>
                rcases v1 with ⟨cumulative_common_dividends, cumulative_cash_available⟩
                rcases hr1 with ⟨hccom, hccash⟩
                dsimp only
                have hsub_eav : input.asset_opening_value - cumulative_decay
                    ⦃ eav => eav.val = input.asset_opening_value.val - cumulative_decay.val ⦄ := by
                  have : cumulative_decay.val ≤ input.asset_opening_value.val := by omega
                  step as ⟨eav, heav⟩; omega
                apply wsf_bind_wp hsub_eav; intro ending_asset_value heav
                have hsub_esp : input.senior_principal_opening - cumulative_sinking_fund_retirement
                    ⦃ esp => esp.val = input.senior_principal_opening.val - cumulative_sinking_fund_retirement.val ⦄ := by
                  step as ⟨esp, hesp⟩; omega
                apply wsf_bind_wp hsub_esp; intro ending_senior_principal hesp
                have hunp_wp :
                    (if input.senior_principal_opening > input.terminal_salvage_value
                     then input.senior_principal_opening - input.terminal_salvage_value
                     else ok 0#u128)
                    ⦃ u => u.val = input.senior_principal_opening.val - input.terminal_salvage_value.val ⦄ := by
                  split
                  · rename_i hgt
                    have : input.terminal_salvage_value.val < input.senior_principal_opening.val := by
                      clear * - hgt; scalar_tac
                    step as ⟨u, hu⟩; omega
                  · rename_i hle
                    rw [WP.spec_ok]
                    have h0 : (0#u128).val = 0 := by scalar_tac
                    have : input.senior_principal_opening.val ≤ input.terminal_salvage_value.val := by
                      clear * - hle; scalar_tac
                    omega
                apply wsf_bind_wp hunp_wp; intro unprotected_principal_at_salvage hunp
                have hdefs_wp :
                    (if ending_senior_principal > input.terminal_salvage_value
                     then ending_senior_principal - input.terminal_salvage_value
                     else ok 0#u128)
                    ⦃ d => d.val = ending_senior_principal.val - input.terminal_salvage_value.val ⦄ := by
                  split
                  · rename_i hgt
                    have : input.terminal_salvage_value.val < ending_senior_principal.val := by
                      clear * - hgt; scalar_tac
                    step as ⟨d, hd⟩; omega
                  · rename_i hle
                    rw [WP.spec_ok]
                    have h0 : (0#u128).val = 0 := by scalar_tac
                    have : ending_senior_principal.val ≤ input.terminal_salvage_value.val := by
                      clear * - hle; scalar_tac
                    omega
                apply wsf_bind_wp hdefs_wp; intro ending_principal_deficiency_vs_salvage hdefs
                have hdefa_wp :
                    (if ending_senior_principal > ending_asset_value
                     then ending_senior_principal - ending_asset_value
                     else ok 0#u128)
                    ⦃ d => d.val = ending_senior_principal.val - ending_asset_value.val ⦄ := by
                  split
                  · rename_i hgt
                    have : ending_asset_value.val < ending_senior_principal.val := by
                      clear * - hgt; scalar_tac
                    step as ⟨d, hd⟩; omega
                  · rename_i hle
                    rw [WP.spec_ok]
                    have h0 : (0#u128).val = 0 := by scalar_tac
                    have : ending_senior_principal.val ≤ ending_asset_value.val := by
                      clear * - hle; scalar_tac
                    omega
                apply wsf_bind_wp hdefa_wp; intro ending_principal_deficiency_vs_asset hdefa
                have hov_base :
                    WastingSinkingFundPost input periods
                      (core.result.Result.Err WastingSinkingFundKernelError.Overflow) :=
                  ⟨hop, hlen_pos, hlen_le, hsalv_le, hlife_ge, hpref⟩
                have hpace_branch :
                    ∀ (acov scov : Option RationalU128) (req_avg act_avg : RationalU128),
                      (match acov with
                       | none => ending_senior_principal.val = 0
                       | some r =>
                         0 < ending_senior_principal.val ∧ 0 < r.den.val ∧
                         Nat.Coprime r.num.val r.den.val ∧
                         r.num.val * ending_senior_principal.val = ending_asset_value.val * r.den.val) →
                      (match scov with
                       | none => ending_senior_principal.val = 0
                       | some r =>
                         0 < ending_senior_principal.val ∧ 0 < r.den.val ∧
                         Nat.Coprime r.num.val r.den.val ∧
                         r.num.val * ending_senior_principal.val = input.terminal_salvage_value.val * r.den.val) →
                      (0 < req_avg.den.val ∧ Nat.Coprime req_avg.num.val req_avg.den.val ∧
                        req_avg.num.val * input.total_useful_life_periods.val =
                          unprotected_principal_at_salvage.val * req_avg.den.val) →
                      (0 < act_avg.den.val ∧ Nat.Coprime act_avg.num.val act_avg.den.val ∧
                        act_avg.num.val * periods.val.length =
                          cumulative_sinking_fund_retirement.val * act_avg.den.val) →
                      (if unprotected_principal_at_salvage = 0#u128 then
                        (do
                          let divertible_common_dividends_for_retirement ←
                            if cumulative_common_dividends < ending_principal_deficiency_vs_salvage
                            then ok cumulative_common_dividends
                            else ok ending_principal_deficiency_vs_salvage
                          let pro_forma_ending_principal_if_dividends_redirected ←
                            if cumulative_common_dividends < ending_senior_principal
                            then ending_senior_principal - cumulative_common_dividends
                            else ok 0#u128
                          let o ← lift (U128.checked_add cumulative_sinking_fund_retirement cumulative_common_dividends)
                          match o with
                          | none => ok (core.result.Result.Err WastingSinkingFundKernelError.Overflow)
                          | some total_cash_outflow =>
                            let cumulative_cash_shortfall ←
                              if total_cash_outflow > cumulative_cash_available
                              then total_cash_outflow - cumulative_cash_available
                              else ok 0#u128
                            let iron_steamboat_full_retirement_forgone ←
                              if ending_senior_principal > 0#u128
                              then ok (decide (cumulative_common_dividends >= ending_senior_principal))
                              else ok false
                            let i2 := Slice.len periods
                            ok (core.result.Result.Ok ({
                              period_count := i2,
                              total_wasting_decay,
                              cumulative_decay,
                              ending_asset_value,
                              cumulative_sinking_fund_retirement,
                              ending_senior_principal,
                              cumulative_common_dividends,
                              cumulative_cash_available,
                              unprotected_principal_at_salvage,
                              ending_principal_deficiency_vs_salvage,
                              ending_principal_deficiency_vs_asset,
                              ending_asset_coverage := acov,
                              terminal_salvage_coverage := scov,
                              required_average_annual_sinking_fund := req_avg,
                              actual_average_sinking_fund := act_avg,
                              sinking_fund_pace_ratio := none,
                              divertible_common_dividends_for_retirement,
                              pro_forma_ending_principal_if_dividends_redirected,
                              cumulative_cash_shortfall,
                              senior_undercollateralized_at_end := decide (ending_asset_value < ending_senior_principal),
                              sinking_fund_behind_expiration_pace := false,
                              iron_steamboat_full_retirement_forgone,
                              federal_mining_premature_common_dividend_detected := prem
                            } : KernelWastingSinkingFundAudit)))
                      else
                        (do
                          let pace_num ← wide.mul_u128_wide cumulative_sinking_fund_retirement input.total_useful_life_periods
                          let o ← lift (U128.checked_mul unprotected_principal_at_salvage period_count_u128)
                          match o with
                          | none => ok (core.result.Result.Err WastingSinkingFundKernelError.Overflow)
                          | some pace_den =>
                            let o1 ← wide.reduce_u256_over_u128 pace_num pace_den
                            match o1 with
                            | none => ok (core.result.Result.Err WastingSinkingFundKernelError.Overflow)
                            | some p =>
                              let (rnum, rden) := p
                              let u ← wasting_asset_sinking_fund.u256_of_u128 pace_den
                              let ro ← wide.cmp_u256 pace_num u
                              let behind ←
                                match ro with
                                | RatioOrdering.Less => ok true
                                | RatioOrdering.Equal => ok false
                                | RatioOrdering.Greater => ok false
                              let divertible_common_dividends_for_retirement ←
                                if cumulative_common_dividends < ending_principal_deficiency_vs_salvage
                                then ok cumulative_common_dividends
                                else ok ending_principal_deficiency_vs_salvage
                              let pro_forma_ending_principal_if_dividends_redirected ←
                                if cumulative_common_dividends < ending_senior_principal
                                then ending_senior_principal - cumulative_common_dividends
                                else ok 0#u128
                              let o2 ← lift (U128.checked_add cumulative_sinking_fund_retirement cumulative_common_dividends)
                              match o2 with
                              | none => ok (core.result.Result.Err WastingSinkingFundKernelError.Overflow)
                              | some total_cash_outflow =>
                                let cumulative_cash_shortfall ←
                                  if total_cash_outflow > cumulative_cash_available
                                  then total_cash_outflow - cumulative_cash_available
                                  else ok 0#u128
                                let iron_steamboat_full_retirement_forgone ←
                                  if ending_senior_principal > 0#u128
                                  then ok (decide (cumulative_common_dividends >= ending_senior_principal))
                                  else ok false
                                let i2 := Slice.len periods
                                ok (core.result.Result.Ok ({
                                  period_count := i2,
                                  total_wasting_decay,
                                  cumulative_decay,
                                  ending_asset_value,
                                  cumulative_sinking_fund_retirement,
                                  ending_senior_principal,
                                  cumulative_common_dividends,
                                  cumulative_cash_available,
                                  unprotected_principal_at_salvage,
                                  ending_principal_deficiency_vs_salvage,
                                  ending_principal_deficiency_vs_asset,
                                  ending_asset_coverage := acov,
                                  terminal_salvage_coverage := scov,
                                  required_average_annual_sinking_fund := req_avg,
                                  actual_average_sinking_fund := act_avg,
                                  sinking_fund_pace_ratio := (some { num := rnum, den := rden }),
                                  divertible_common_dividends_for_retirement,
                                  pro_forma_ending_principal_if_dividends_redirected,
                                  cumulative_cash_shortfall,
                                  senior_undercollateralized_at_end := decide (ending_asset_value < ending_senior_principal),
                                  sinking_fund_behind_expiration_pace := behind,
                                  iron_steamboat_full_retirement_forgone,
                                  federal_mining_premature_common_dividend_detected := prem
                                } : KernelWastingSinkingFundAudit))))
                      ⦃ res => WastingSinkingFundPost input periods res ⦄ := by
                  intro acov scov req_avg act_avg hacov hscov hreq hact
                  split
                  · rename_i hunp_z
                    have hunp0 : unprotected_principal_at_salvage.val = 0 := by
                      clear * - hunp_z; scalar_tac
                    exact wsf_finish_wp input periods total_wasting_decay cumulative_decay
                      ending_asset_value cumulative_sinking_fund_retirement ending_senior_principal
                      cumulative_common_dividends cumulative_cash_available
                      unprotected_principal_at_salvage ending_principal_deficiency_vs_salvage
                      ending_principal_deficiency_vs_asset acov scov req_avg act_avg none false prem
                      hop hlen_pos hlen_le hsalv_le hlife_ge hpref htwd hcdec heav hcret hesp hccom
                      hccash hunp hdefs hdefa hacov hscov hreq hact hunp0
                      ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by omega)⟩ hprem
                  · rename_i hunp_ne
                    have hunp_pos : 0 < unprotected_principal_at_salvage.val := wsf_u128_pos hunp_ne
                    apply wsf_bind_wp (wsf_mul_u128_wide_wp
                      cumulative_sinking_fund_retirement input.total_useful_life_periods)
                    intro pace_num hpn
                    apply wsf_bind_wp (wsf_checked_mul_u128_wp
                      unprotected_principal_at_salvage period_count_u128)
                    intro o ho
                    cases o with
                    | none => rw [WP.spec_ok]; exact hov_base
                    | some pace_den =>
                      rw [hpc_val] at ho
                      apply wsf_bind_wp (wsf_reduce_u256_over_u128_wp pace_num pace_den)
                      intro o1 ho1
                      cases o1 with
                      | none => rw [WP.spec_ok]; exact hov_base
                      | some p =>
                        rcases ho1 with ⟨_, hpd, hpcr, hpcop⟩
                        rw [hpn, ho] at hpcr
                        dsimp only
                        apply wsf_bind_wp (wsf_u256_of_u128_wp pace_den); intro u ⟨_, _, hu⟩
                        apply wsf_bind_wp (wsf_cmp_u256_wp pace_num u); intro ro hro
                        have hbeh_wp :
                            (match ro with
                             | RatioOrdering.Less => ok true
                             | RatioOrdering.Equal => ok false
                             | RatioOrdering.Greater => ok false)
                            ⦃ behind => behind = true ↔
                              0 < unprotected_principal_at_salvage.val ∧
                              cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val <
                                unprotected_principal_at_salvage.val * periods.val.length ⦄ := by
                          cases ro with
                          | Less =>
                            rw [WP.spec_ok]; rw [hpn, hu, ho] at hro
                            exact ⟨fun _ => ⟨hunp_pos, hro⟩, fun _ => rfl⟩
                          | Equal =>
                            rw [WP.spec_ok]; rw [hpn, hu, ho] at hro
                            exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by omega)⟩
                          | Greater =>
                            rw [WP.spec_ok]; rw [hpn, hu, ho] at hro
                            exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by omega)⟩
                        apply wsf_bind_wp hbeh_wp; intro behind hbeh_iff
                        exact wsf_finish_wp input periods total_wasting_decay cumulative_decay
                          ending_asset_value cumulative_sinking_fund_retirement ending_senior_principal
                          cumulative_common_dividends cumulative_cash_available
                          unprotected_principal_at_salvage ending_principal_deficiency_vs_salvage
                          ending_principal_deficiency_vs_asset acov scov req_avg act_avg
                          (some { num := p.1, den := p.2 }) behind prem
                          hop hlen_pos hlen_le hsalv_le hlife_ge hpref htwd hcdec heav hcret hesp
                          hccom hccash hunp hdefs hdefa hacov hscov hreq hact
                          ⟨hunp_pos, hpd, hpcop, hpcr⟩ hbeh_iff hprem
                split
                · rename_i hesp_z
                  have hesp0 : ending_senior_principal.val = 0 := by clear * - hesp_z; scalar_tac
                  apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                    unprotected_principal_at_salvage input.total_useful_life_periods)
                  intro r2 hr2
                  cases r2 with
                  | Err err =>
                    cases err with
                    | Overflow => rw [WP.spec_ok]; exact hov_base
                    | _ => exact False.elim hr2
                  | Ok v2 =>
                    rcases hr2 with ⟨_, hv2_d, hv2_x, hv2_c⟩
                    apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                      cumulative_sinking_fund_retirement period_count_u128)
                    intro r3 hr3
                    cases r3 with
                    | Err err =>
                      cases err with
                      | Overflow => rw [WP.spec_ok]; exact hov_base
                      | _ => exact False.elim hr3
                    | Ok v3 =>
                      rcases hr3 with ⟨_, hv3_d, hv3_x, hv3_c⟩
                      rw [hpc_val] at hv3_x
                      exact hpace_branch none none v2 v3 hesp0 hesp0
                        ⟨hv2_d, hv2_c, hv2_x⟩ ⟨hv3_d, hv3_c, hv3_x⟩
                · rename_i hesp_ne
                  have hesp_pos : 0 < ending_senior_principal.val := wsf_u128_pos hesp_ne
                  apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                    ending_asset_value ending_senior_principal)
                  intro r2 hr2
                  cases r2 with
                  | Err err =>
                    cases err with
                    | Overflow => rw [WP.spec_ok]; exact hov_base
                    | _ => exact False.elim hr2
                  | Ok v2 =>
                    rcases hr2 with ⟨_, hv2_d, hv2_x, hv2_c⟩
                    apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                      input.terminal_salvage_value ending_senior_principal)
                    intro r3 hr3
                    cases r3 with
                    | Err err =>
                      cases err with
                      | Overflow => rw [WP.spec_ok]; exact hov_base
                      | _ => exact False.elim hr3
                    | Ok v3 =>
                      rcases hr3 with ⟨_, hv3_d, hv3_x, hv3_c⟩
                      apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                        unprotected_principal_at_salvage input.total_useful_life_periods)
                      intro r4 hr4
                      cases r4 with
                      | Err err =>
                        cases err with
                        | Overflow => rw [WP.spec_ok]; exact hov_base
                        | _ => exact False.elim hr4
                      | Ok v4 =>
                        rcases hr4 with ⟨_, hv4_d, hv4_x, hv4_c⟩
                        apply wsf_bind_wp (wsf_reduce_u128_over_u128_wp
                          cumulative_sinking_fund_retirement period_count_u128)
                        intro r5 hr5
                        cases r5 with
                        | Err err =>
                          cases err with
                          | Overflow => rw [WP.spec_ok]; exact hov_base
                          | _ => exact False.elim hr5
                        | Ok v5 =>
                          rcases hr5 with ⟨_, hv5_d, hv5_x, hv5_c⟩
                          rw [hpc_val] at hv5_x
                          exact hpace_branch (some v2) (some v3) v4 v5
                            ⟨hesp_pos, hv2_d, hv2_c, hv2_x⟩
                            ⟨hesp_pos, hv3_d, hv3_c, hv3_x⟩
                            ⟨hv4_d, hv4_c, hv4_x⟩ ⟨hv5_d, hv5_c, hv5_x⟩

/-- Theorem 2: Exact asset-decay, senior-principal, and salvage-exposure conservation. -/
theorem wasting_asset_sinking_fund_conservation_and_bounds
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit)
    (hspec : WastingSinkingFundAuditSpec input periods out) :
    out.ending_asset_value.val + out.cumulative_decay.val = input.asset_opening_value.val ∧
    out.ending_senior_principal.val + out.cumulative_sinking_fund_retirement.val =
      input.senior_principal_opening.val ∧
    input.terminal_salvage_value.val ≤ out.ending_asset_value.val ∧
    out.ending_principal_deficiency_vs_asset.val ≤ out.ending_principal_deficiency_vs_salvage.val ∧
    out.divertible_common_dividends_for_retirement.val ≤ out.cumulative_common_dividends.val ∧
    out.divertible_common_dividends_for_retirement.val ≤ out.ending_principal_deficiency_vs_salvage.val ∧
    out.pro_forma_ending_principal_if_dividends_redirected.val +
        min out.cumulative_common_dividends.val out.ending_senior_principal.val =
      out.ending_senior_principal.val := by
  have hlen_pos := hspec.len_pos
  have hlast := hspec.prefix_bounds (periods.val.length - 1) (by omega)
  have hlen_eq : periods.val.length - 1 + 1 = periods.val.length := by omega
  rw [hlen_eq] at hlast
  have hdec_le : out.cumulative_decay.val ≤
      input.asset_opening_value.val - input.terminal_salvage_value.val := by
    rw [hspec.cum_decay_eq]; exact hlast.1
  have hret_le : out.cumulative_sinking_fund_retirement.val ≤ input.senior_principal_opening.val := by
    rw [hspec.cum_ret_eq]; exact hlast.2
  have h1 := hspec.salvage_le
  have h2 := hspec.ending_asset_eq
  have h3 := hspec.ending_principal_eq
  have h4 := hspec.def_salvage_eq
  have h5 := hspec.def_asset_eq
  have h6 := hspec.divertible_eq
  have h7 := hspec.pro_forma_eq
  clear * - hdec_le hret_le h1 h2 h3 h4 h5 h6 h7
  omega

/-- Theorem 3: Iron Steamboat (1902-1932) forgone full-retirement law. -/
theorem wasting_asset_iron_steamboat_forgone_retirement_law
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit)
    (hspec : WastingSinkingFundAuditSpec input periods out) :
    (out.iron_steamboat_full_retirement_forgone = true ↔
      0 < out.ending_senior_principal.val ∧
      out.pro_forma_ending_principal_if_dividends_redirected.val = 0) ∧
    (out.cumulative_sinking_fund_retirement.val = 0 →
      input.senior_principal_opening.val ≤ out.cumulative_common_dividends.val →
      out.iron_steamboat_full_retirement_forgone = true ∧
      out.pro_forma_ending_principal_if_dividends_redirected.val = 0 ∧
      out.divertible_common_dividends_for_retirement.val =
        out.ending_principal_deficiency_vs_salvage.val) ∧
    (out.ending_principal_deficiency_vs_salvage.val ≤ out.cumulative_common_dividends.val →
      out.cumulative_common_dividends.val < out.ending_senior_principal.val →
      out.iron_steamboat_full_retirement_forgone = false ∧
      out.pro_forma_ending_principal_if_dividends_redirected.val ≤ input.terminal_salvage_value.val ∧
      0 < out.pro_forma_ending_principal_if_dividends_redirected.val) := by
  have hop := hspec.opening_pos
  have hesp := hspec.ending_principal_eq
  have hdefs := hspec.def_salvage_eq
  have hdiv := hspec.divertible_eq
  have hpf := hspec.pro_forma_eq
  have hiron := hspec.iron_iff
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro ht; rcases hiron.mp ht with ⟨hpos, hge⟩; exact ⟨hpos, by clear * - hpf hge; omega⟩
    · rintro ⟨hpos, hpf0⟩; exact hiron.mpr ⟨hpos, by clear * - hpf hpf0; omega⟩
  · intro hret0 hcom_ge
    refine ⟨hiron.mpr ⟨by clear * - hop hesp hret0; omega, by clear * - hesp hret0 hcom_ge; omega⟩,
      by clear * - hesp hret0 hcom_ge hpf; omega,
      by clear * - hesp hret0 hcom_ge hdefs hdiv; omega⟩
  · intro hge_def hlt_esp
    have hiron_f : out.iron_steamboat_full_retirement_forgone = false := by
      cases h : out.iron_steamboat_full_retirement_forgone
      · rfl
      · have := (hiron.mp h).2; clear * - this hlt_esp; omega
    exact ⟨hiron_f, by clear * - hdefs hge_def hpf; omega, by clear * - hlt_esp hpf; omega⟩

/-- Theorem 4: Expiration-horizon solvency law. -/
theorem wasting_asset_expiration_horizon_solvency_law
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit)
    (hspec : WastingSinkingFundAuditSpec input periods out)
    (hexp : out.cumulative_decay.val = out.total_wasting_decay.val) :
    out.ending_asset_value.val = input.terminal_salvage_value.val ∧
    out.ending_principal_deficiency_vs_asset.val = out.ending_principal_deficiency_vs_salvage.val ∧
    (out.senior_undercollateralized_at_end = false ↔
      out.unprotected_principal_at_salvage.val ≤ out.cumulative_sinking_fund_retirement.val) := by
  have hcons := wasting_asset_sinking_fund_conservation_and_bounds input periods out hspec
  have hsalv := hspec.salvage_le
  have htwd := hspec.total_decay_eq
  have heav := hspec.ending_asset_eq
  have hesp := hspec.ending_principal_eq
  have hunp := hspec.unprotected_eq
  have hdefs := hspec.def_salvage_eq
  have hdefa := hspec.def_asset_eq
  have hunder := hspec.undercoll_iff
  have heav_eq : out.ending_asset_value.val = input.terminal_salvage_value.val := by
    clear * - hsalv htwd heav hexp; omega
  have hdef_eq : out.ending_principal_deficiency_vs_asset.val =
      out.ending_principal_deficiency_vs_salvage.val := by
    clear * - heav_eq hdefs hdefa; omega
  have hret_le : out.cumulative_sinking_fund_retirement.val ≤ input.senior_principal_opening.val := by
    have := hcons.2.1; clear * - this; omega
  refine ⟨heav_eq, hdef_eq, ?_⟩
  constructor
  · intro hf
    by_contra hlt
    have h1 : out.ending_asset_value.val < out.ending_senior_principal.val := by
      clear * - heav_eq hesp hunp hret_le hlt; omega
    have ht := hunder.mpr h1
    rw [hf] at ht; cases ht
  · intro hge
    cases h : out.senior_undercollateralized_at_end
    · rfl
    · have := hunder.mp h; clear * - this heav_eq hesp hunp hge; omega

/-- Theorem 5: Sinking-fund pace sufficiency and maturity sharpness law. -/
theorem wasting_asset_sinking_fund_pace_sufficiency_and_sharpness
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit)
    (hspec : WastingSinkingFundAuditSpec input periods out) :
    (out.sinking_fund_behind_expiration_pace = false ↔
      out.unprotected_principal_at_salvage.val * periods.val.length ≤
        out.cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val) ∧
    (periods.val.length = input.total_useful_life_periods.val →
      (out.sinking_fund_behind_expiration_pace = false ↔
        out.ending_principal_deficiency_vs_salvage.val = 0)) := by
  have hcons := wasting_asset_sinking_fund_conservation_and_bounds input periods out hspec
  have hlen_pos := hspec.len_pos
  have hesp := hspec.ending_principal_eq
  have hunp := hspec.unprotected_eq
  have hdefs := hspec.def_salvage_eq
  have hbehind := hspec.behind_iff
  have hret_le : out.cumulative_sinking_fund_retirement.val ≤ input.senior_principal_opening.val := by
    have := hcons.2.1; clear * - this; omega
  have hiff1 : out.sinking_fund_behind_expiration_pace = false ↔
      out.unprotected_principal_at_salvage.val * periods.val.length ≤
        out.cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val := by
    constructor
    · intro hf
      by_cases hunp0 : out.unprotected_principal_at_salvage.val = 0
      · rw [hunp0, Nat.zero_mul]; exact Nat.zero_le _
      · by_contra hlt
        have ht := hbehind.mpr ⟨by clear * - hunp0; omega, by clear * - hlt; omega⟩
        rw [hf] at ht; cases ht
    · intro hle
      cases h : out.sinking_fund_behind_expiration_pace
      · rfl
      · have := (hbehind.mp h).2; clear * - this hle; omega
  refine ⟨hiff1, ?_⟩
  intro hmat
  rw [hiff1, hmat]
  constructor
  · intro hmul
    have hle : out.unprotected_principal_at_salvage.val ≤ out.cumulative_sinking_fund_retirement.val :=
      Nat.le_of_mul_le_mul_right hmul (by clear * - hlen_pos hmat; omega)
    clear * - hesp hunp hdefs hret_le hle; omega
  · intro hdef0
    have hle : out.unprotected_principal_at_salvage.val ≤ out.cumulative_sinking_fund_retirement.val := by
      clear * - hesp hunp hdefs hret_le hdef0; omega
    exact Nat.mul_le_mul_right _ hle

/-- Theorem 6: Federal Mining & Smelting (1926-1939) common-dividend redirect
    and premature-distribution persistence law. -/
theorem wasting_asset_federal_mining_dividend_redirect_law :
    (∀ (input : KernelWastingSinkingFundInput)
       (p1 p2 : Slice KernelWastingSinkingFundPeriod)
       (o1 o2 : KernelWastingSinkingFundAudit)
       (delta : ℕ),
      WastingSinkingFundAuditSpec input p1 o1 →
      WastingSinkingFundAuditSpec input p2 o2 →
      wsfDecaySum p2.val = wsfDecaySum p1.val →
      wsfCashSum p2.val = wsfCashSum p1.val →
      wsfRetSum p2.val = wsfRetSum p1.val + delta →
      wsfCommonSum p2.val + delta = wsfCommonSum p1.val →
      o2.cumulative_cash_shortfall = o1.cumulative_cash_shortfall ∧
      o2.ending_senior_principal.val + delta = o1.ending_senior_principal.val ∧
      o2.ending_principal_deficiency_vs_salvage.val +
          min delta o1.ending_principal_deficiency_vs_salvage.val =
        o1.ending_principal_deficiency_vs_salvage.val ∧
      (∀ r1 r2,
        o1.ending_asset_coverage = some r1 →
        o2.ending_asset_coverage = some r2 →
        r1.num.val * r2.den.val ≤ r2.num.val * r1.den.val)) ∧
    (∀ (input : KernelWastingSinkingFundInput)
       (periods : Slice KernelWastingSinkingFundPeriod)
       (out : KernelWastingSinkingFundAudit)
       (t : ℕ) (ht : t < periods.val.length),
      WastingSinkingFundAuditSpec input periods out →
      input.terminal_salvage_value.val <
        input.senior_principal_opening.val - wsfRetPrefix periods.val (t + 1) →
      0 < (periods.val[t]'ht).common_dividends_paid.val →
      out.federal_mining_premature_common_dividend_detected = true) := by
  constructor
  · intro input p1 p2 o1 o2 delta h1 h2 hdec hcash hret hcom
    have hc1 := wasting_asset_sinking_fund_conservation_and_bounds input p1 o1 h1
    have hc2 := wasting_asset_sinking_fund_conservation_and_bounds input p2 o2 h2
    have hsf_eq : o2.cumulative_cash_shortfall.val = o1.cumulative_cash_shortfall.val := by
      have a1 := h1.cash_shortfall_eq; have a2 := h2.cash_shortfall_eq
      have b1 := h1.cum_ret_eq; have b2 := h2.cum_ret_eq
      have c1 := h1.cum_common_eq; have c2 := h2.cum_common_eq
      have d1 := h1.cum_cash_eq; have d2 := h2.cum_cash_eq
      clear * - a1 a2 b1 b2 c1 c2 d1 d2 hcash hret hcom; omega
    have hesp_eq : o2.ending_senior_principal.val + delta = o1.ending_senior_principal.val := by
      have e1 := hc1.2.1; have e2 := hc2.2.1
      have b1 := h1.cum_ret_eq; have b2 := h2.cum_ret_eq
      clear * - e1 e2 b1 b2 hret; omega
    have hdef_eq :
        o2.ending_principal_deficiency_vs_salvage.val +
            min delta o1.ending_principal_deficiency_vs_salvage.val =
          o1.ending_principal_deficiency_vs_salvage.val := by
      have f1 := h1.def_salvage_eq; have f2 := h2.def_salvage_eq
      clear * - f1 f2 hesp_eq; omega
    refine ⟨by clear * - hsf_eq; scalar_tac, hesp_eq, hdef_eq, ?_⟩
    intro r1 r2 hr1 hr2
    have hac1 := h1.asset_cov_spec; rw [hr1] at hac1
    have hac2 := h2.asset_cov_spec; rw [hr2] at hac2
    rcases hac1 with ⟨hesp1_pos, hr1_d, _, hr1_x⟩
    rcases hac2 with ⟨hesp2_pos, hr2_d, _, hr2_x⟩
    have heav_eq : o2.ending_asset_value.val = o1.ending_asset_value.val := by
      have g1 := h1.ending_asset_eq; have g2 := h2.ending_asset_eq
      have k1 := h1.cum_decay_eq; have k2 := h2.cum_decay_eq
      clear * - g1 g2 k1 k2 hdec; omega
    have hprod_pos : 0 < o1.ending_senior_principal.val * o2.ending_senior_principal.val :=
      Nat.mul_pos hesp1_pos hesp2_pos
    have hle : o2.ending_senior_principal.val ≤ o1.ending_senior_principal.val := by
      clear * - hesp_eq; omega
    have hmul_le := Nat.mul_le_mul_left (o1.ending_asset_value.val * (r1.den.val * r2.den.val)) hle
    have hmul :
        (r1.num.val * r2.den.val) * (o1.ending_senior_principal.val * o2.ending_senior_principal.val) ≤
        (r2.num.val * r1.den.val) * (o1.ending_senior_principal.val * o2.ending_senior_principal.val) := by
      calc
        r1.num.val * r2.den.val * (o1.ending_senior_principal.val * o2.ending_senior_principal.val)
          = (r1.num.val * o1.ending_senior_principal.val) * (r2.den.val * o2.ending_senior_principal.val) := by ring
        _ = (o1.ending_asset_value.val * (r1.den.val * r2.den.val)) * o2.ending_senior_principal.val := by
            rw [hr1_x]; ring
        _ ≤ (o1.ending_asset_value.val * (r1.den.val * r2.den.val)) * o1.ending_senior_principal.val := hmul_le
        _ = (r2.num.val * o2.ending_senior_principal.val) * (r1.den.val * o1.ending_senior_principal.val) := by
            rw [hr2_x, heav_eq]; ring
        _ = r2.num.val * r1.den.val * (o1.ending_senior_principal.val * o2.ending_senior_principal.val) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hprod_pos
  · intro input periods out t ht hspec hexp hdiv
    exact hspec.premature_iff.mpr ⟨t, ht, ht, hexp, hdiv⟩

/-- Theorem 7: Fully salvage-backed and full-retirement boundary identities. -/
theorem wasting_asset_salvage_backed_and_full_retirement_identities
    (input : KernelWastingSinkingFundInput)
    (periods : Slice KernelWastingSinkingFundPeriod)
    (out : KernelWastingSinkingFundAudit)
    (hspec : WastingSinkingFundAuditSpec input periods out) :
    (input.senior_principal_opening.val ≤ input.terminal_salvage_value.val →
      out.unprotected_principal_at_salvage.val = 0 ∧
      out.ending_principal_deficiency_vs_salvage.val = 0 ∧
      out.ending_principal_deficiency_vs_asset.val = 0 ∧
      out.sinking_fund_pace_ratio = none ∧
      out.senior_undercollateralized_at_end = false ∧
      out.sinking_fund_behind_expiration_pace = false ∧
      out.federal_mining_premature_common_dividend_detected = false) ∧
    (out.cumulative_sinking_fund_retirement.val = input.senior_principal_opening.val →
      out.ending_senior_principal.val = 0 ∧
      out.ending_asset_coverage = none ∧
      out.terminal_salvage_coverage = none ∧
      out.ending_principal_deficiency_vs_salvage.val = 0 ∧
      out.ending_principal_deficiency_vs_asset.val = 0 ∧
      out.senior_undercollateralized_at_end = false ∧
      out.sinking_fund_behind_expiration_pace = false ∧
      out.iron_steamboat_full_retirement_forgone = false) := by
  have hcons := wasting_asset_sinking_fund_conservation_and_bounds input periods out hspec
  have hsalv_le_asset := hcons.2.2.1
  have hesp_eq := hspec.ending_principal_eq
  have hunp_eq := hspec.unprotected_eq
  have hdefs_eq := hspec.def_salvage_eq
  have hdefa_eq := hspec.def_asset_eq
  constructor
  · intro hback
    have hunp0 : out.unprotected_principal_at_salvage.val = 0 := by
      clear * - hunp_eq hback; omega
    have hpace_none : out.sinking_fund_pace_ratio = none := by
      have hp := hspec.pace_ratio_spec
      cases h : out.sinking_fund_pace_ratio with
      | none => rfl
      | some r => rw [h] at hp; clear * - hp hunp0; omega
    have hunder_f : out.senior_undercollateralized_at_end = false := by
      cases h : out.senior_undercollateralized_at_end
      · rfl
      · have hlt := hspec.undercoll_iff.mp h
        clear * - hlt hsalv_le_asset hesp_eq hback; omega
    have hbeh_f : out.sinking_fund_behind_expiration_pace = false := by
      cases h : out.sinking_fund_behind_expiration_pace
      · rfl
      · have := (hspec.behind_iff.mp h).1; clear * - this hunp0; omega
    have hprem_f : out.federal_mining_premature_common_dividend_detected = false := by
      cases h : out.federal_mining_premature_common_dividend_detected
      · rfl
      · rcases hspec.premature_iff.mp h with ⟨t, ht, _, hexp, _⟩
        clear * - hexp hback; omega
    exact ⟨hunp0, by clear * - hesp_eq hdefs_eq hback; omega,
      by clear * - hesp_eq hdefa_eq hsalv_le_asset hback; omega,
      hpace_none, hunder_f, hbeh_f, hprem_f⟩
  · intro hfull
    have hesp0 : out.ending_senior_principal.val = 0 := by
      clear * - hesp_eq hfull; omega
    have hacov_none : out.ending_asset_coverage = none := by
      have ha := hspec.asset_cov_spec
      cases h : out.ending_asset_coverage with
      | none => rfl
      | some r => rw [h] at ha; clear * - ha hesp0; omega
    have hscov_none : out.terminal_salvage_coverage = none := by
      have hs := hspec.salvage_cov_spec
      cases h : out.terminal_salvage_coverage with
      | none => rfl
      | some r => rw [h] at hs; clear * - hs hesp0; omega
    have hunder_f : out.senior_undercollateralized_at_end = false := by
      cases h : out.senior_undercollateralized_at_end
      · rfl
      · have := hspec.undercoll_iff.mp h; clear * - this hesp0; omega
    have hbeh_f : out.sinking_fund_behind_expiration_pace = false := by
      cases h : out.sinking_fund_behind_expiration_pace
      · rfl
      · rcases hspec.behind_iff.mp h with ⟨_, hlt⟩
        have h1 : out.unprotected_principal_at_salvage.val ≤ out.cumulative_sinking_fund_retirement.val := by
          clear * - hunp_eq hfull; omega
        have h2 : out.unprotected_principal_at_salvage.val * periods.val.length ≤
            out.cumulative_sinking_fund_retirement.val * input.total_useful_life_periods.val :=
          Nat.mul_le_mul h1 hspec.life_ge
        clear * - hlt h2; omega
    have hiron_f : out.iron_steamboat_full_retirement_forgone = false := by
      cases h : out.iron_steamboat_full_retirement_forgone
      · rfl
      · have := (hspec.iron_iff.mp h).1; clear * - this hesp0; omega
    exact ⟨hesp0, hacov_none, hscov_none, by clear * - hdefs_eq hesp0; omega,
      by clear * - hdefa_eq hesp0; omega, hunder_f, hbeh_f, hiron_f⟩

/-- Theorem 8: Retirement, decay, and common-dividend monotonicity. -/
theorem wasting_asset_retirement_decay_and_dividend_monotonicity :
    (∀ (input : KernelWastingSinkingFundInput)
       (p1 p2 : Slice KernelWastingSinkingFundPeriod)
       (o1 o2 : KernelWastingSinkingFundAudit),
      WastingSinkingFundAuditSpec input p1 o1 →
      WastingSinkingFundAuditSpec input p2 o2 →
      p2.val.length = p1.val.length →
      wsfDecaySum p2.val = wsfDecaySum p1.val →
      wsfRetSum p1.val ≤ wsfRetSum p2.val →
      o2.ending_senior_principal.val ≤ o1.ending_senior_principal.val ∧
      o2.ending_principal_deficiency_vs_salvage.val ≤ o1.ending_principal_deficiency_vs_salvage.val ∧
      o2.ending_principal_deficiency_vs_asset.val ≤ o1.ending_principal_deficiency_vs_asset.val ∧
      o1.actual_average_sinking_fund.num.val * o2.actual_average_sinking_fund.den.val ≤
        o2.actual_average_sinking_fund.num.val * o1.actual_average_sinking_fund.den.val ∧
      (∀ r1 r2,
        o1.sinking_fund_pace_ratio = some r1 →
        o2.sinking_fund_pace_ratio = some r2 →
        r1.num.val * r2.den.val ≤ r2.num.val * r1.den.val)) ∧
    (∀ (input : KernelWastingSinkingFundInput)
       (p1 p2 : Slice KernelWastingSinkingFundPeriod)
       (o1 o2 : KernelWastingSinkingFundAudit),
      WastingSinkingFundAuditSpec input p1 o1 →
      WastingSinkingFundAuditSpec input p2 o2 →
      wsfRetSum p2.val = wsfRetSum p1.val →
      wsfDecaySum p1.val ≤ wsfDecaySum p2.val →
      o2.ending_asset_value.val ≤ o1.ending_asset_value.val ∧
      o1.ending_principal_deficiency_vs_asset.val ≤ o2.ending_principal_deficiency_vs_asset.val ∧
      (∀ r1 r2,
        o1.ending_asset_coverage = some r1 →
        o2.ending_asset_coverage = some r2 →
        r2.num.val * r1.den.val ≤ r1.num.val * r2.den.val)) ∧
    (∀ (input : KernelWastingSinkingFundInput)
       (p1 p2 : Slice KernelWastingSinkingFundPeriod)
       (o1 o2 : KernelWastingSinkingFundAudit),
      WastingSinkingFundAuditSpec input p1 o1 →
      WastingSinkingFundAuditSpec input p2 o2 →
      wsfRetSum p2.val = wsfRetSum p1.val →
      wsfCommonSum p1.val ≤ wsfCommonSum p2.val →
      o2.ending_senior_principal = o1.ending_senior_principal ∧
      o1.divertible_common_dividends_for_retirement.val ≤
        o2.divertible_common_dividends_for_retirement.val ∧
      o2.pro_forma_ending_principal_if_dividends_redirected.val ≤
        o1.pro_forma_ending_principal_if_dividends_redirected.val ∧
      (o1.iron_steamboat_full_retirement_forgone = true →
        o2.iron_steamboat_full_retirement_forgone = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro input p1 p2 o1 o2 h1 h2 hlen hdec hret
    have hact1 := h1.act_avg_spec
    have hact2 := h2.act_avg_spec
    have hact2_x := hact2.2.2; rw [hlen] at hact2_x
    have hret_le : o1.cumulative_sinking_fund_retirement.val ≤ o2.cumulative_sinking_fund_retirement.val := by
      rw [h1.cum_ret_eq, h2.cum_ret_eq]; exact hret
    have hact_mono :
        o1.actual_average_sinking_fund.num.val * o2.actual_average_sinking_fund.den.val ≤
          o2.actual_average_sinking_fund.num.val * o1.actual_average_sinking_fund.den.val := by
      have hmul_le := Nat.mul_le_mul_right
        (o1.actual_average_sinking_fund.den.val * o2.actual_average_sinking_fund.den.val) hret_le
      have hmul :
          (o1.actual_average_sinking_fund.num.val * o2.actual_average_sinking_fund.den.val) *
            p1.val.length ≤
          (o2.actual_average_sinking_fund.num.val * o1.actual_average_sinking_fund.den.val) *
            p1.val.length := by
        calc
          o1.actual_average_sinking_fund.num.val * o2.actual_average_sinking_fund.den.val * p1.val.length
            = (o1.actual_average_sinking_fund.num.val * p1.val.length) * o2.actual_average_sinking_fund.den.val := by ring
          _ = o1.cumulative_sinking_fund_retirement.val *
                (o1.actual_average_sinking_fund.den.val * o2.actual_average_sinking_fund.den.val) := by
              rw [hact1.2.2]; ring
          _ ≤ o2.cumulative_sinking_fund_retirement.val *
                (o1.actual_average_sinking_fund.den.val * o2.actual_average_sinking_fund.den.val) := hmul_le
          _ = (o2.actual_average_sinking_fund.num.val * p1.val.length) * o1.actual_average_sinking_fund.den.val := by
              rw [hact2_x]; ring
          _ = o2.actual_average_sinking_fund.num.val * o1.actual_average_sinking_fund.den.val * p1.val.length := by ring
      exact Nat.le_of_mul_le_mul_right hmul h1.len_pos
    have hesp_le : o2.ending_senior_principal.val ≤ o1.ending_senior_principal.val := by
      have e1 := h1.ending_principal_eq; have e2 := h2.ending_principal_eq
      clear * - e1 e2 hret_le; omega
    have heav_eq : o2.ending_asset_value.val = o1.ending_asset_value.val := by
      have a1 := h1.ending_asset_eq; have a2 := h2.ending_asset_eq
      have d1 := h1.cum_decay_eq; have d2 := h2.cum_decay_eq
      clear * - a1 a2 d1 d2 hdec; omega
    refine ⟨hesp_le,
      by have s1 := h1.def_salvage_eq; have s2 := h2.def_salvage_eq; clear * - s1 s2 hesp_le; omega,
      by have f1 := h1.def_asset_eq; have f2 := h2.def_asset_eq; clear * - f1 f2 hesp_le heav_eq; omega,
      hact_mono, ?_⟩
    intro r1 r2 hr1 hr2
    have hp1 := h1.pace_ratio_spec; rw [hr1] at hp1
    have hp2 := h2.pace_ratio_spec; rw [hr2] at hp2
    rcases hp1 with ⟨hunp1_pos, hr1_d, _, hr1_x⟩
    rcases hp2 with ⟨_, hr2_d, _, hr2_x⟩
    have hunp_eq : o2.unprotected_principal_at_salvage.val = o1.unprotected_principal_at_salvage.val := by
      have u1 := h1.unprotected_eq; have u2 := h2.unprotected_eq; clear * - u1 u2; omega
    rw [hlen, hunp_eq] at hr2_x
    have hden_pos : 0 < o1.unprotected_principal_at_salvage.val * p1.val.length :=
      Nat.mul_pos hunp1_pos h1.len_pos
    have hmul_le := Nat.mul_le_mul_right
      (input.total_useful_life_periods.val * (r1.den.val * r2.den.val)) hret_le
    have hmul :
        (r1.num.val * r2.den.val) * (o1.unprotected_principal_at_salvage.val * p1.val.length) ≤
        (r2.num.val * r1.den.val) * (o1.unprotected_principal_at_salvage.val * p1.val.length) := by
      calc
        r1.num.val * r2.den.val * (o1.unprotected_principal_at_salvage.val * p1.val.length)
          = (r1.num.val * (o1.unprotected_principal_at_salvage.val * p1.val.length)) * r2.den.val := by ring
        _ = o1.cumulative_sinking_fund_retirement.val *
              (input.total_useful_life_periods.val * (r1.den.val * r2.den.val)) := by
            rw [hr1_x]; ring
        _ ≤ o2.cumulative_sinking_fund_retirement.val *
              (input.total_useful_life_periods.val * (r1.den.val * r2.den.val)) := hmul_le
        _ = (r2.num.val * (o1.unprotected_principal_at_salvage.val * p1.val.length)) * r1.den.val := by
            rw [hr2_x]; ring
        _ = r2.num.val * r1.den.val * (o1.unprotected_principal_at_salvage.val * p1.val.length) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_pos
  · intro input p1 p2 o1 o2 h1 h2 hret hdec
    have hesp_eq : o2.ending_senior_principal.val = o1.ending_senior_principal.val := by
      have e1 := h1.ending_principal_eq; have e2 := h2.ending_principal_eq
      have r1 := h1.cum_ret_eq; have r2 := h2.cum_ret_eq
      clear * - e1 e2 r1 r2 hret; omega
    have heav_le : o2.ending_asset_value.val ≤ o1.ending_asset_value.val := by
      have a1 := h1.ending_asset_eq; have a2 := h2.ending_asset_eq
      have d1 := h1.cum_decay_eq; have d2 := h2.cum_decay_eq
      clear * - a1 a2 d1 d2 hdec; omega
    refine ⟨heav_le,
      by have f1 := h1.def_asset_eq; have f2 := h2.def_asset_eq; clear * - f1 f2 hesp_eq heav_le; omega,
      ?_⟩
    intro r1 r2 hr1 hr2
    have hac1 := h1.asset_cov_spec; rw [hr1] at hac1
    have hac2 := h2.asset_cov_spec; rw [hr2] at hac2
    rcases hac1 with ⟨hesp1_pos, hr1_d, _, hr1_x⟩
    rcases hac2 with ⟨_, hr2_d, _, hr2_x⟩
    rw [hesp_eq] at hr2_x
    have hmul_le := Nat.mul_le_mul_right (r1.den.val * r2.den.val) heav_le
    have hmul :
        (r2.num.val * r1.den.val) * o1.ending_senior_principal.val ≤
        (r1.num.val * r2.den.val) * o1.ending_senior_principal.val := by
      calc
        r2.num.val * r1.den.val * o1.ending_senior_principal.val
          = (r2.num.val * o1.ending_senior_principal.val) * r1.den.val := by ring
        _ = o2.ending_asset_value.val * (r1.den.val * r2.den.val) := by rw [hr2_x]; ring
        _ ≤ o1.ending_asset_value.val * (r1.den.val * r2.den.val) := hmul_le
        _ = (r1.num.val * o1.ending_senior_principal.val) * r2.den.val := by rw [hr1_x]; ring
        _ = r1.num.val * r2.den.val * o1.ending_senior_principal.val := by ring
    exact Nat.le_of_mul_le_mul_right hmul hesp1_pos
  · intro input p1 p2 o1 o2 h1 h2 hret hcom
    have hesp_eq : o2.ending_senior_principal.val = o1.ending_senior_principal.val := by
      have e1 := h1.ending_principal_eq; have e2 := h2.ending_principal_eq
      have r1 := h1.cum_ret_eq; have r2 := h2.cum_ret_eq
      clear * - e1 e2 r1 r2 hret; omega
    have hcom_le : o1.cumulative_common_dividends.val ≤ o2.cumulative_common_dividends.val := by
      rw [h1.cum_common_eq, h2.cum_common_eq]; exact hcom
    have hdef_eq : o2.ending_principal_deficiency_vs_salvage.val =
        o1.ending_principal_deficiency_vs_salvage.val := by
      have s1 := h1.def_salvage_eq; have s2 := h2.def_salvage_eq
      clear * - s1 s2 hesp_eq; omega
    refine ⟨by clear * - hesp_eq; scalar_tac,
      by have d1 := h1.divertible_eq; have d2 := h2.divertible_eq; clear * - d1 d2 hcom_le hdef_eq; omega,
      by have pf1 := h1.pro_forma_eq; have pf2 := h2.pro_forma_eq; clear * - pf1 pf2 hesp_eq hcom_le; omega,
      ?_⟩
    intro ht
    rcases h1.iron_iff.mp ht with ⟨hpos, hge⟩
    exact h2.iron_iff.mpr ⟨by clear * - hpos hesp_eq; omega, by clear * - hge hesp_eq hcom_le; omega⟩

end SecurityAnalysis
