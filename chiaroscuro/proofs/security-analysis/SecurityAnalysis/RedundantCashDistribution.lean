/-
  Machine-checked proofs of Ch. 44 redundant cash hoarding, return-of-capital
  capacity, dividend-suspension vs. open-market repurchase asymmetry, and
  cash-hoard ROE drag (Graham and Dodd, Security Analysis, Ch. 44, pp. 580-590:
  White Motor Co., Westmoreland Coal Co., and Northern Pipe Line).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.redundant_cash_distribution

namespace SecurityAnalysis

private theorem rcd_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem rcd_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem rcd_u256_zero_wp :
    redundant_cash_distribution.u256_zero ⦃ out => u256Val out = 0 ⦄ := by
  unfold redundant_cash_distribution.u256_zero
  rw [WP.spec_ok]; unfold u256Val; scalar_tac

private theorem rcd_u256_of_u128_wp (v : Std.U128) :
    redundant_cash_distribution.u256_of_u128 v ⦃ out =>
      out.hi = 0#u128 ∧ out.lo = v ∧ u256Val out = v.val ⦄ := by
  unfold redundant_cash_distribution.u256_of_u128
  rw [WP.spec_ok]; refine ⟨rfl, rfl, ?_⟩; unfold u256Val; scalar_tac

private theorem rcd_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem rcd_add_u256_u128_wp (a : U256) (b : Std.U128) :
    wide.add_u256_u128 a b ⦃ out =>
      match out with
      | none => 2 ^ 256 ≤ u256Val a + b.val
      | some s => u256Val s = u256Val a + b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (add_u256_u128_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => exact hout_prop
  | some s => exact hout_prop

private theorem rcd_cmp_u256_wp (a b : U256) :
    wide.cmp_u256 a b ⦃ ro =>
      match ro with
      | RatioOrdering.Less => u256Val a < u256Val b
      | RatioOrdering.Equal => u256Val a = u256Val b
      | RatioOrdering.Greater => u256Val b < u256Val a ⦄ := by
  obtain ⟨ro, hro_eq, hlt, heq, hgt⟩ := WP.spec_imp_exists (cmp_u256_spec a b)
  rw [hro_eq, WP.spec_ok]
  cases ro with
  | Less => unfold u256Val; exact hlt.mp rfl
  | Equal => unfold u256Val; exact heq.mp rfl
  | Greater => unfold u256Val; exact hgt.mp rfl

private theorem rcd_abs_i128_wp (v : Std.I128) :
    wide.abs_i128_to_u128 v ⦃ mag => (mag.val : ℤ) = |v.val| ⦄ := by
  obtain ⟨mag, hmag_eq, hmag_prop⟩ := WP.spec_imp_exists (abs_i128_to_u128_spec v)
  rw [hmag_eq, WP.spec_ok, hmag_prop, Int.natCast_natAbs]

private theorem rcd_acc_add_i128_wp (acc : SignedAcc256) (v : Std.I128) :
    wide.acc_add_i128 acc v ⦃ out =>
      match out with
      | none => True
      | some s => accVal s = accVal acc + v.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (acc_add_i128_spec acc v)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some s => exact hout_prop

private theorem rcd_acc_to_i128_wp (acc : SignedAcc256) :
    wide.acc_to_i128 acc ⦃ out =>
      match out with
      | none => True
      | some r => r.val = accVal acc ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (acc_to_i128_spec acc)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some r => exact hout_prop

private theorem rcd_checked_sub_u128_to_i128_wp (a b : Std.U128) :
    wide.checked_sub_u128_to_i128 a b ⦃ out =>
      match out with
      | none => True
      | some r => r.val = (a.val : ℤ) - (b.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_u128_to_i128_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some r => exact hout_prop

private theorem rcd_checked_sub_i128_u128_wp (a : Std.I128) (b : Std.U128) :
    wide.checked_sub_i128_u128 a b ⦃ out =>
      match out with
      | none => True
      | some r => r.val = a.val - (b.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_i128_u128_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some r => exact hout_prop

private theorem rcd_reduce_u256_wp (x : U256) (d : Std.U128) :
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

private theorem rcd_reduce_signed_wp (pos neg : U256) (d : Std.U128) :
    wide.reduce_signed_u256_over_u128 pos neg d ⦃ out =>
      match out with
      | none => True
      | some p =>
        0 < d.val ∧ 0 < p.2.val ∧
        p.1.val * (d.val : ℤ) = ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (p.2.val : ℤ) ∧
        Nat.Coprime p.1.val.natAbs p.2.val ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ :=
    WP.spec_imp_exists (reduce_signed_u256_over_u128_spec pos neg d)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some p =>
    rcases hout_prop with ⟨hd, hrden, hcop, hcr⟩
    exact ⟨hd, hrden, hcr, hcop⟩

private theorem rcd_checked_add_u128_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ out =>
      match out with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  rw [lift, WP.spec_ok]
  cases h : U128.checked_add a b with
  | none => trivial
  | some s =>
    have hs := core.num.checked_add_UScalar_bv_spec a b
    change core.num.checked_add_UScalar a b = some s at h
    rw [h] at hs
    exact hs.2.1

private theorem rcd_sub_u128_wp (a b : Std.U128) (hle : b.val ≤ a.val) :
    (a - b) ⦃ d => d.val = a.val - b.val ⦄ := by
  have h := UScalar.sub_bv_spec (x := a) (y := b) (by scalar_tac)
  exact WP.spec_mono h fun d hd => by exact hd.1

private theorem rcd_reduce_i128_wp (v : Std.I128) (d : Std.U128) :
    redundant_cash_distribution.reduce_i128_over_u128 v d ⦃ res =>
      match res with
      | core.result.Result.Err e => e = RedundantCashKernelError.Overflow
      | core.result.Result.Ok r =>
        0 < d.val ∧ 0 < r.den.val ∧
        r.num.val * (d.val : ℤ) = v.val * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val ⦄ := by
  unfold redundant_cash_distribution.reduce_i128_over_u128
  refine rcd_bind_wp (rcd_abs_i128_wp v) fun mag hmag => ?_
  have hpn :
      (if v < 0#i128
       then do
         let u ← redundant_cash_distribution.u256_zero
         let u1 ← redundant_cash_distribution.u256_of_u128 mag
         ok (u, u1)
       else do
         let u ← redundant_cash_distribution.u256_of_u128 mag
         let u1 ← redundant_cash_distribution.u256_zero
         ok (u, u1)) ⦃ p => (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) = v.val ⦄ := by
    by_cases hneg : v < 0#i128
    · simp only [hneg, ↓reduceIte]
      refine rcd_bind_wp rcd_u256_zero_wp fun u hu => ?_
      refine rcd_bind_wp (rcd_u256_of_u128_wp mag) fun u1 hu1 => ?_
      rw [WP.spec_ok, hu, hu1.2.2]
      have hv : v.val < 0 := by scalar_tac
      rw [abs_of_neg hv] at hmag; push_cast; linarith
    · simp only [hneg, ↓reduceIte]
      refine rcd_bind_wp (rcd_u256_of_u128_wp mag) fun u hu => ?_
      refine rcd_bind_wp rcd_u256_zero_wp fun u1 hu1 => ?_
      rw [WP.spec_ok, hu.2.2, hu1]
      have hv : 0 ≤ v.val := by scalar_tac
      rw [abs_of_nonneg hv] at hmag; push_cast; linarith
  refine rcd_bind_wp hpn fun pn hpn_val => ?_
  rcases pn with ⟨pos, neg⟩
  refine rcd_bind_wp (rcd_reduce_signed_wp pos neg d) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]
  | some p =>
    rcases p with ⟨num, rden⟩
    rcases ho with ⟨hd, hrden, hcr, hcop⟩
    exact (WP.spec_ok _).mpr ⟨hd, hrden, by rw [hpn_val] at hcr; exact hcr, hcop⟩

private theorem rcd_total_earnings_wp (op : Std.I128) (yld : Std.U128) :
    redundant_cash_distribution.compute_total_reported_earnings op yld ⦃ res =>
      match res with
      | core.result.Result.Err e => e = RedundantCashKernelError.Overflow
      | core.result.Result.Ok tot => tot.val = op.val + (yld.val : ℤ) ⦄ := by
  unfold redundant_cash_distribution.compute_total_reported_earnings
  refine rcd_bind_wp (rcd_acc_add_i128_wp SignedAcc256.ZERO op) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]
  | some a0 =>
    have ha0 : accVal a0 = op.val := by
      have hz : accVal SignedAcc256.ZERO = 0 := by
        unfold accVal SignedAcc256.ZERO u256Val; scalar_tac
      linarith
    refine rcd_bind_wp (rcd_add_u256_u128_wp a0.pos yld) fun o1 ho1 => ?_
    cases o1 with
    | none => rw [WP.spec_ok]
    | some pos =>
      refine rcd_bind_wp (rcd_acc_to_i128_wp { a0 with pos }) fun o2 ho2 => ?_
      cases o2 with
      | none => rw [WP.spec_ok]
      | some tot =>
        rw [WP.spec_ok]
        have hp : (u256Val pos : ℤ) = (u256Val a0.pos : ℤ) + (yld.val : ℤ) := by
          exact_mod_cast ho1
        have hval : accVal { a0 with pos } = op.val + (yld.val : ℤ) := by
          unfold accVal at ha0 ⊢; linarith
        linarith

/-- Exact specification of optional ROE outputs and Northern Pipe Line ROE-drag
    flag from `compute_roe_outputs`. -/
structure RoeOutputsSpec (tot op : ℤ) (yld : ℕ) (tce postTce : ℤ) (redCash : ℕ)
    (out : Option RationalI128 × Option RationalI128 × Bool) : Prop where
  rep_roe_spec :
    if 0 < tce then
      ∃ r, out.1 = some r ∧ 0 < r.den.val ∧
        r.num.val * tce = tot * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val
    else out.1 = none
  op_roe_spec :
    if 0 < postTce then
      ∃ r, out.2.1 = some r ∧ 0 < r.den.val ∧
        r.num.val * postTce = op * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val
    else out.2.1 = none
  dilutes_iff :
    out.2.2 = true ↔
      (0 < tce ∧ 0 < postTce ∧ 0 < redCash ∧ 0 < op ∧
        (yld : ℤ) * postTce < op * (redCash : ℤ))

private theorem rcd_compute_roe_wp
    (tot op : Std.I128) (yld : Std.U128) (tce postTce : Std.I128) (redCash : Std.U128) :
    redundant_cash_distribution.compute_roe_outputs tot op yld tce postTce redCash ⦃ res =>
      match res with
      | core.result.Result.Err e => e = RedundantCashKernelError.Overflow
      | core.result.Result.Ok out =>
        RoeOutputsSpec tot.val op.val yld.val tce.val postTce.val redCash.val out ⦄ := by
  unfold redundant_cash_distribution.compute_roe_outputs
  by_cases htce : tce > 0#i128
  · simp only [htce, ↓reduceIte]
    have htce_pos : 0 < tce.val := by scalar_tac
    refine rcd_bind_wp (rcd_abs_i128_wp tce) fun eq_u heq_u => ?_
    have heq_eq : (eq_u.val : ℤ) = tce.val := by rw [abs_of_pos htce_pos] at heq_u; exact heq_u
    refine rcd_bind_wp (rcd_reduce_i128_wp tot eq_u) fun r hr => ?_
    cases r with
    | Err e => rw [WP.spec_ok]; exact hr
    | Ok r_rep =>
      rcases hr with ⟨_, hr_den, hr_cr, hr_cop⟩
      by_cases hptce : postTce > 0#i128
      · simp only [hptce, ↓reduceIte]
        have hptce_pos : 0 < postTce.val := by scalar_tac
        refine rcd_bind_wp (rcd_abs_i128_wp postTce) fun peq_u hpeq_u => ?_
        have hpeq_eq : (peq_u.val : ℤ) = postTce.val := by
          rw [abs_of_pos hptce_pos] at hpeq_u; exact hpeq_u
        refine rcd_bind_wp (rcd_reduce_i128_wp op peq_u) fun r1 hr1 => ?_
        cases r1 with
        | Err e => rw [WP.spec_ok]; exact hr1
        | Ok r_op =>
          rcases hr1 with ⟨_, hro_den, hro_cr, hro_cop⟩
          by_cases hrc : redCash > 0#u128
          · simp only [hrc, ↓reduceIte]
            have hrc_pos : 0 < redCash.val := by scalar_tac
            by_cases hop : op > 0#i128
            · simp only [hop, ↓reduceIte]
              have hop_pos : 0 < op.val := by scalar_tac
              refine rcd_bind_wp (rcd_abs_i128_wp op) fun op_u hop_u => ?_
              have hop_eq : (op_u.val : ℤ) = op.val := by
                rw [abs_of_pos hop_pos] at hop_u; exact hop_u
              refine rcd_bind_wp (rcd_mul_u128_wide_wp yld peq_u) fun yc hyc => ?_
              refine rcd_bind_wp (rcd_mul_u128_wide_wp op_u redCash) fun oc hoc => ?_
              refine rcd_bind_wp (rcd_cmp_u256_wp yc oc) fun ro hro => ?_
              have hyc_z : (u256Val yc : ℤ) = (yld.val : ℤ) * postTce.val := by
                have : (u256Val yc : ℤ) = (yld.val : ℤ) * (peq_u.val : ℤ) := by exact_mod_cast hyc
                rw [hpeq_eq] at this; exact this
              have hoc_z : (u256Val oc : ℤ) = op.val * (redCash.val : ℤ) := by
                have : (u256Val oc : ℤ) = (op_u.val : ℤ) * (redCash.val : ℤ) := by
                  exact_mod_cast hoc
                rw [hop_eq] at this; exact this
              cases ro with
              | Less =>
                rw [WP.spec_ok]
                have hlt : (yld.val : ℤ) * postTce.val < op.val * (redCash.val : ℤ) := by
                  have : (u256Val yc : ℤ) < (u256Val oc : ℤ) := by exact_mod_cast hro
                  linarith
                exact {
                  rep_roe_spec := by
                    simp only [htce_pos, ↓reduceIte]
                    exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
                  op_roe_spec := by
                    simp only [hptce_pos, ↓reduceIte]
                    exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
                  dilutes_iff := by simp [htce_pos, hptce_pos, hrc_pos, hop_pos, hlt]
                }
              | Equal =>
                rw [WP.spec_ok]
                have hnot : ¬((yld.val : ℤ) * postTce.val < op.val * (redCash.val : ℤ)) := by
                  have : (u256Val yc : ℤ) = (u256Val oc : ℤ) := by exact_mod_cast hro
                  linarith
                exact {
                  rep_roe_spec := by
                    simp only [htce_pos, ↓reduceIte]
                    exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
                  op_roe_spec := by
                    simp only [hptce_pos, ↓reduceIte]
                    exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
                  dilutes_iff := by simp [hnot]
                }
              | Greater =>
                rw [WP.spec_ok]
                have hnot : ¬((yld.val : ℤ) * postTce.val < op.val * (redCash.val : ℤ)) := by
                  have : (u256Val oc : ℤ) < (u256Val yc : ℤ) := by exact_mod_cast hro
                  linarith
                exact {
                  rep_roe_spec := by
                    simp only [htce_pos, ↓reduceIte]
                    exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
                  op_roe_spec := by
                    simp only [hptce_pos, ↓reduceIte]
                    exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
                  dilutes_iff := by simp [hnot]
                }
            · simp only [hop, ↓reduceIte]; rw [WP.spec_ok]
              have hop_np : ¬(0 < op.val) := by scalar_tac
              exact {
                rep_roe_spec := by
                  simp only [htce_pos, ↓reduceIte]
                  exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
                op_roe_spec := by
                  simp only [hptce_pos, ↓reduceIte]
                  exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
                dilutes_iff := by simp [hop_np]
              }
          · simp only [hrc, ↓reduceIte]; rw [WP.spec_ok]
            have hrc0 : ¬(0 < redCash.val) := by scalar_tac
            exact {
              rep_roe_spec := by
                simp only [htce_pos, ↓reduceIte]
                exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
              op_roe_spec := by
                simp only [hptce_pos, ↓reduceIte]
                exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
              dilutes_iff := by simp [hrc0]
            }
      · simp only [hptce, ↓reduceIte]; rw [WP.spec_ok]
        have hptce_np : ¬(0 < postTce.val) := by scalar_tac
        exact {
          rep_roe_spec := by
            simp only [htce_pos, ↓reduceIte]
            exact ⟨r_rep, rfl, hr_den, by rw [heq_eq] at hr_cr; exact hr_cr, hr_cop⟩
          op_roe_spec := by simp [hptce_np]
          dilutes_iff := by simp [hptce_np]
        }
  · simp only [htce, ↓reduceIte]
    have htce_np : ¬(0 < tce.val) := by scalar_tac
    by_cases hptce : postTce > 0#i128
    · simp only [hptce, ↓reduceIte]
      have hptce_pos : 0 < postTce.val := by scalar_tac
      refine rcd_bind_wp (rcd_abs_i128_wp postTce) fun peq_u hpeq_u => ?_
      have hpeq_eq : (peq_u.val : ℤ) = postTce.val := by
        rw [abs_of_pos hptce_pos] at hpeq_u; exact hpeq_u
      refine rcd_bind_wp (rcd_reduce_i128_wp op peq_u) fun r hr => ?_
      cases r with
      | Err e => rw [WP.spec_ok]; exact hr
      | Ok r_op =>
        rcases hr with ⟨_, hro_den, hro_cr, hro_cop⟩
        rw [WP.spec_ok]
        exact {
          rep_roe_spec := by simp [htce_np]
          op_roe_spec := by
            simp only [hptce_pos, ↓reduceIte]
            exact ⟨r_op, rfl, hro_den, by rw [hpeq_eq] at hro_cr; exact hro_cr, hro_cop⟩
          dilutes_iff := by simp [htce_np]
        }
    · simp only [hptce, ↓reduceIte]; rw [WP.spec_ok]
      have hptce_np : ¬(0 < postTce.val) := by scalar_tac
      exact {
        rep_roe_spec := by simp [htce_np]
        op_roe_spec := by simp [hptce_np]
        dilutes_iff := by simp [htce_np]
      }

/-- Exact specification of a successful Ch. 44 redundant-cash distribution audit. -/
structure RedundantCashAuditSpec (input : KernelRedundantCashInput)
    (out : KernelRedundantCashAudit) : Prop where
  com_sh_pos : 0 < input.common_shares.val
  outflows_le_cash :
    input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val ≤
      input.cash_and_marketable_securities.val
  tot_earn_eq : out.total_reported_earnings.val =
    input.operating_earnings_before_cash_yield.val + (input.redundant_cash_yield.val : ℤ)
  tce_eq : out.tangible_common_equity.val =
    (input.cash_and_marketable_securities.val : ℤ) + (input.other_current_assets.val : ℤ) +
      (input.fixed_and_other_tangible_assets.val : ℤ) -
      ((input.current_liabilities.val : ℤ) + (input.senior_debt_and_preferred.val : ℤ))
  nca_eq : out.net_current_assets.val =
    (input.cash_and_marketable_securities.val : ℤ) + (input.other_current_assets.val : ℤ) -
      (input.current_liabilities.val : ℤ)
  net_cash_eq : out.net_cash_over_all_claims.val =
    (input.cash_and_marketable_securities.val : ℤ) -
      ((input.current_liabilities.val : ℤ) + (input.senior_debt_and_preferred.val : ℤ))
  floor_eq : out.cash_reserve_floor.val =
    max input.operating_cash_requirement.val
      (input.current_liabilities.val + input.senior_debt_and_preferred.val)
  redundant_eq : out.distributable_redundant_cash.val =
    input.cash_and_marketable_securities.val - out.cash_reserve_floor.val
  post_cash_eq : out.post_return_cash.val =
    input.cash_and_marketable_securities.val - out.distributable_redundant_cash.val
  post_tce_eq : out.post_return_tangible_common_equity.val =
    out.tangible_common_equity.val - (out.distributable_redundant_cash.val : ℤ)
  rem_cash_eq : out.remaining_cash_after_outflows.val =
    input.cash_and_marketable_securities.val -
      (input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val)
  shortfall_eq : out.pro_rata_dividend_shortfall.val =
    input.historical_annual_common_dividend.val - input.current_common_dividend_paid.val
  hoarded_eq : out.hoarded_redundant_cash.val =
    out.distributable_redundant_cash.val - input.current_common_dividend_paid.val
  rcps_den_pos : 0 < out.redundant_cash_per_share.den.val
  rcps_coprime : Nat.Coprime out.redundant_cash_per_share.num.val
    out.redundant_cash_per_share.den.val
  rcps_eq : out.redundant_cash_per_share.num.val * input.common_shares.val =
    out.distributable_redundant_cash.val * out.redundant_cash_per_share.den.val
  cavps_den_pos : 0 < out.cash_asset_value_per_share.den.val
  cavps_coprime : Nat.Coprime out.cash_asset_value_per_share.num.val.natAbs
    out.cash_asset_value_per_share.den.val
  cavps_eq : out.cash_asset_value_per_share.num.val * (input.common_shares.val : ℤ) =
    out.net_cash_over_all_claims.val * (out.cash_asset_value_per_share.den.val : ℤ)
  div_cov_spec :
    if input.historical_annual_common_dividend.val = 0 then
      out.dividend_coverage_years_from_redundant_cash = none
    else
      ∃ r, out.dividend_coverage_years_from_redundant_cash = some r ∧
        0 < r.den.val ∧
        r.num.val * input.historical_annual_common_dividend.val =
          out.distributable_redundant_cash.val * r.den.val ∧
        Nat.Coprime r.num.val r.den.val
  roe_spec : RoeOutputsSpec out.total_reported_earnings.val
    input.operating_earnings_before_cash_yield.val input.redundant_cash_yield.val
    out.tangible_common_equity.val out.post_return_tangible_common_equity.val
    out.distributable_redundant_cash.val
    (out.reported_return_on_tangible_equity, out.operating_return_on_operating_equity,
      out.redundant_cash_dilutes_operating_roe)
  has_redundant_iff : out.has_redundant_cash = true ↔ 0 < out.distributable_redundant_cash.val
  white_motor_iff : out.white_motor_repurchase_over_dividend_asymmetry = true ↔
    (0 < out.pro_rata_dividend_shortfall.val ∧
      0 < input.open_market_repurchase_cash_spent.val ∧
      out.pro_rata_dividend_shortfall.val ≤ out.hoarded_redundant_cash.val)
  westmoreland_iff : out.westmoreland_buyback_exceeds_dividend = true ↔
    (0 < out.distributable_redundant_cash.val ∧
      input.current_common_dividend_paid.val < input.open_market_repurchase_cash_spent.val)
  masks_loss_iff : out.redundant_cash_masks_operating_loss = true ↔
    (0 ≤ out.total_reported_earnings.val ∧ input.operating_earnings_before_cash_yield.val < 0)

/-- Full weakest-precondition specification and strict validation precedence
    (including exact U256 cash-outflow check) for
    `evaluate_redundant_cash_distribution`. -/
theorem evaluate_redundant_cash_distribution_spec (input : KernelRedundantCashInput) :
    redundant_cash_distribution.evaluate_redundant_cash_distribution input ⦃ res =>
      match res with
      | core.result.Result.Err RedundantCashKernelError.ZeroCommonShares =>
        input.common_shares.val = 0
      | core.result.Result.Err RedundantCashKernelError.CashOutflowsExceedLiquidCash =>
        0 < input.common_shares.val ∧
        input.cash_and_marketable_securities.val <
          input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val
      | core.result.Result.Err RedundantCashKernelError.Overflow =>
        0 < input.common_shares.val ∧
        input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val ≤
          input.cash_and_marketable_securities.val
      | core.result.Result.Ok out =>
        RedundantCashAuditSpec input out ⦄ := by
  unfold redundant_cash_distribution.evaluate_redundant_cash_distribution
  by_cases hcsh : input.common_shares = 0#u128
  · simp only [hcsh, ↓reduceIte]; rw [WP.spec_ok]; scalar_tac
  · simp only [hcsh, ↓reduceIte]
    have hcsh_pos : 0 < input.common_shares.val := rcd_u128_pos hcsh
    refine rcd_bind_wp (rcd_u256_of_u128_wp input.current_common_dividend_paid) fun u hu => ?_
    refine rcd_bind_wp (rcd_add_u256_u128_wp u input.open_market_repurchase_cash_spent)
      fun o ho => ?_
    cases o with
    | none =>
      exfalso
      have hb1 : input.current_common_dividend_paid.val < 2 ^ 128 := by scalar_tac
      have hb2 : input.open_market_repurchase_cash_spent.val < 2 ^ 128 := by scalar_tac
      rw [hu.2.2] at ho
      have : (2 : ℕ) ^ 128 + 2 ^ 128 ≤ 2 ^ 256 := by norm_num
      omega
    | some outflows =>
      have hout_val : u256Val outflows =
          input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val := by
        rw [hu.2.2] at ho; exact ho
      refine rcd_bind_wp (rcd_u256_of_u128_wp input.cash_and_marketable_securities)
        fun cash_u hcash_u => ?_
      refine rcd_bind_wp (rcd_cmp_u256_wp outflows cash_u) fun ro hro => ?_
      cases ro with
      | Greater =>
        rw [WP.spec_ok]
        rw [hout_val, hcash_u.2.2] at hro
        exact ⟨hcsh_pos, hro⟩
      | Less | Equal =>
        rw [hout_val, hcash_u.2.2] at hro
        have hhi0 : outflows.hi.val = 0 := by
          unfold u256Val at hout_val
          have hcash_lt : input.cash_and_marketable_securities.val < 2 ^ 128 := by scalar_tac
          by_contra hne
          have h1 : 1 ≤ outflows.hi.val := Nat.pos_of_ne_zero hne
          have h2 : 2 ^ 128 ≤ outflows.hi.val * 2 ^ 128 := by nlinarith
          omega
        have hout_lo : outflows.lo.val =
            input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val := by
          unfold u256Val at hout_val; rw [hhi0] at hout_val; omega
        have hout_le : outflows.lo.val ≤ input.cash_and_marketable_securities.val := by omega
        have hout_le_cash :
            input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val ≤
              input.cash_and_marketable_securities.val := by omega
        have hvalid : 0 < input.common_shares.val ∧
            input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val ≤
              input.cash_and_marketable_securities.val := ⟨hcsh_pos, hout_le_cash⟩
        refine rcd_bind_wp (rcd_sub_u128_wp input.cash_and_marketable_securities outflows.lo hout_le)
          fun rem_cash hrem_cash => ?_
        have hrem_eq : rem_cash.val = input.cash_and_marketable_securities.val -
            (input.current_common_dividend_paid.val + input.open_market_repurchase_cash_spent.val) := by
          omega
        refine rcd_bind_wp
          (rcd_total_earnings_wp input.operating_earnings_before_cash_yield input.redundant_cash_yield)
          fun r hr => ?_
        cases r with
        | Err e => rw [WP.spec_ok]; rw [hr]; exact hvalid
        | Ok tot_earn =>
          refine rcd_bind_wp
            (rcd_checked_add_u128_wp input.current_liabilities input.senior_debt_and_preferred)
            fun o1 ho1 => ?_
          cases o1 with
          | none => rw [WP.spec_ok]; exact hvalid
          | some total_prior =>
            refine rcd_bind_wp
              (rcd_checked_add_u128_wp input.cash_and_marketable_securities input.other_current_assets)
              fun o2 ho2 => ?_
            cases o2 with
            | none => rw [WP.spec_ok]; exact hvalid
            | some total_ca =>
              refine rcd_bind_wp
                (rcd_checked_add_u128_wp total_ca input.fixed_and_other_tangible_assets)
                fun o3 ho3 => ?_
              cases o3 with
              | none => rw [WP.spec_ok]; exact hvalid
              | some total_ta =>
                refine rcd_bind_wp (rcd_checked_sub_u128_to_i128_wp total_ta total_prior)
                  fun o4 ho4 => ?_
                cases o4 with
                | none => rw [WP.spec_ok]; exact hvalid
                | some tce =>
                  refine rcd_bind_wp
                    (rcd_checked_sub_u128_to_i128_wp total_ca input.current_liabilities)
                    fun o5 ho5 => ?_
                  cases o5 with
                  | none => rw [WP.spec_ok]; exact hvalid
                  | some nca =>
                    refine rcd_bind_wp
                      (rcd_checked_sub_u128_to_i128_wp input.cash_and_marketable_securities total_prior)
                      fun o6 ho6 => ?_
                    cases o6 with
                    | none => rw [WP.spec_ok]; exact hvalid
                    | some net_cash =>
                      have hfl_step :
                          (if input.operating_cash_requirement ≥ total_prior
                           then ok input.operating_cash_requirement
                           else ok total_prior) ⦃ fl =>
                            fl.val = max input.operating_cash_requirement.val
                              (input.current_liabilities.val + input.senior_debt_and_preferred.val) ⦄ := by
                        by_cases hge : input.operating_cash_requirement ≥ total_prior
                        · simp only [hge, ↓reduceIte]; rw [WP.spec_ok]
                          have : total_prior.val ≤ input.operating_cash_requirement.val := by
                            clear * - hge; scalar_tac
                          omega
                        · simp only [hge, ↓reduceIte]; rw [WP.spec_ok]
                          have : input.operating_cash_requirement.val < total_prior.val := by
                            clear * - hge; scalar_tac
                          omega
                      refine rcd_bind_wp hfl_step fun floor hfloor => ?_
                      have hred_step :
                          (if input.cash_and_marketable_securities > floor
                           then input.cash_and_marketable_securities - floor
                           else ok 0#u128) ⦃ rc =>
                            rc.val = input.cash_and_marketable_securities.val - floor.val ∧
                            rc.val ≤ input.cash_and_marketable_securities.val ⦄ := by
                        by_cases hgt : input.cash_and_marketable_securities > floor
                        · simp only [hgt, ↓reduceIte]
                          have hle : floor.val ≤ input.cash_and_marketable_securities.val := by
                            clear * - hgt; scalar_tac
                          refine WP.spec_mono
                            (rcd_sub_u128_wp input.cash_and_marketable_securities floor hle)
                            fun rc hrc => ⟨hrc, by omega⟩
                        · simp only [hgt, ↓reduceIte]; rw [WP.spec_ok]
                          have hle : input.cash_and_marketable_securities.val ≤ floor.val := by
                            clear * - hgt; scalar_tac
                          exact ⟨by clear * - hle; scalar_tac, by clear * - hle; scalar_tac⟩
                      refine rcd_bind_wp hred_step fun red_cash hred_cash => ?_
                      refine rcd_bind_wp
                        (rcd_sub_u128_wp input.cash_and_marketable_securities red_cash hred_cash.2)
                        fun post_cash hpost_cash => ?_
                      refine rcd_bind_wp (rcd_checked_sub_i128_u128_wp tce red_cash) fun o7 ho7 => ?_
                      cases o7 with
                      | none => rw [WP.spec_ok]; exact hvalid
                      | some post_tce =>
                        have hsf_step :
                            (if input.historical_annual_common_dividend >
                              input.current_common_dividend_paid
                             then input.historical_annual_common_dividend -
                              input.current_common_dividend_paid
                             else ok 0#u128) ⦃ sf =>
                              sf.val = input.historical_annual_common_dividend.val -
                                input.current_common_dividend_paid.val ⦄ := by
                          by_cases hgt : input.historical_annual_common_dividend >
                              input.current_common_dividend_paid
                          · simp only [hgt, ↓reduceIte]
                            have hle : input.current_common_dividend_paid.val ≤
                                input.historical_annual_common_dividend.val := by
                              clear * - hgt; scalar_tac
                            exact rcd_sub_u128_wp input.historical_annual_common_dividend
                              input.current_common_dividend_paid hle
                          · simp only [hgt, ↓reduceIte]; rw [WP.spec_ok]
                            have hle : input.historical_annual_common_dividend.val ≤
                                input.current_common_dividend_paid.val := by
                              clear * - hgt; scalar_tac
                            clear * - hle; scalar_tac
                        refine rcd_bind_wp hsf_step fun sf hsf => ?_
                        have hho_step :
                            (if red_cash > input.current_common_dividend_paid
                             then red_cash - input.current_common_dividend_paid
                             else ok 0#u128) ⦃ ho =>
                              ho.val = red_cash.val - input.current_common_dividend_paid.val ⦄ := by
                          by_cases hgt : red_cash > input.current_common_dividend_paid
                          · simp only [hgt, ↓reduceIte]
                            have hle : input.current_common_dividend_paid.val ≤ red_cash.val := by
                              clear * - hgt; scalar_tac
                            exact rcd_sub_u128_wp red_cash input.current_common_dividend_paid hle
                          · simp only [hgt, ↓reduceIte]; rw [WP.spec_ok]
                            have hle : red_cash.val ≤ input.current_common_dividend_paid.val := by
                              clear * - hgt; scalar_tac
                            clear * - hle; scalar_tac
                        refine rcd_bind_wp hho_step fun hoarded hhoarded => ?_
                        refine rcd_bind_wp (rcd_u256_of_u128_wp red_cash) fun u1 hu1 => ?_
                        refine rcd_bind_wp (rcd_reduce_u256_wp u1 input.common_shares) fun o8 ho8 => ?_
                        cases o8 with
                        | none => rw [WP.spec_ok]; exact hvalid
                        | some p =>
                          rcases p with ⟨rcps_num, rcps_den⟩
                          rcases ho8 with ⟨_, hrcps_den, hrcps_cr, hrcps_cop⟩
                          refine rcd_bind_wp (rcd_reduce_i128_wp net_cash input.common_shares)
                            fun r1 hr1 => ?_
                          cases r1 with
                          | Err e => rw [WP.spec_ok]; rw [hr1]; exact hvalid
                          | Ok cavps =>
                            rcases hr1 with ⟨_, hcav_den, hcav_cr, hcav_cop⟩
                            have htce_eq : tce.val =
                                (input.cash_and_marketable_securities.val : ℤ) +
                                  (input.other_current_assets.val : ℤ) +
                                  (input.fixed_and_other_tangible_assets.val : ℤ) -
                                  ((input.current_liabilities.val : ℤ) +
                                    (input.senior_debt_and_preferred.val : ℤ)) := by omega
                            have hnca_eq : nca.val =
                                (input.cash_and_marketable_securities.val : ℤ) +
                                  (input.other_current_assets.val : ℤ) -
                                  (input.current_liabilities.val : ℤ) := by omega
                            have hnc_eq : net_cash.val =
                                (input.cash_and_marketable_securities.val : ℤ) -
                                  ((input.current_liabilities.val : ℤ) +
                                    (input.senior_debt_and_preferred.val : ℤ)) := by omega
                            have hwm_step :
                                (if sf > 0#u128
                                 then
                                   if input.open_market_repurchase_cash_spent > 0#u128
                                   then ok (decide (hoarded ≥ sf))
                                   else ok false
                                 else ok false) ⦃ wm =>
                                  wm = true ↔
                                    0 < sf.val ∧ 0 < input.open_market_repurchase_cash_spent.val ∧
                                    sf.val ≤ hoarded.val ⦄ := by
                              by_cases h1 : sf > 0#u128
                              · simp only [h1, ↓reduceIte]
                                have h1' : 0 < sf.val := by clear * - h1; scalar_tac
                                by_cases h2 : input.open_market_repurchase_cash_spent > 0#u128
                                · simp only [h2, ↓reduceIte]; rw [WP.spec_ok]
                                  have h2' : 0 < input.open_market_repurchase_cash_spent.val := by
                                    clear * - h2; scalar_tac
                                  simp only [decide_eq_true_eq, h1', h2', true_and]
                                  constructor <;> intro h <;> (clear * - h; scalar_tac)
                                · simp only [h2, ↓reduceIte]; rw [WP.spec_ok]
                                  have h2' : ¬(0 < input.open_market_repurchase_cash_spent.val) := by
                                    clear * - h2; scalar_tac
                                  simp [h2']
                              · simp only [h1, ↓reduceIte]; rw [WP.spec_ok]
                                have h1' : ¬(0 < sf.val) := by clear * - h1; scalar_tac
                                simp [h1']
                            have hwest_step :
                                (if red_cash > 0#u128
                                 then ok (true, decide (input.open_market_repurchase_cash_spent >
                                   input.current_common_dividend_paid))
                                 else ok (false, false)) ⦃ p =>
                                  (p.1 = true ↔ 0 < red_cash.val) ∧
                                  (p.2 = true ↔
                                    0 < red_cash.val ∧
                                    input.current_common_dividend_paid.val <
                                      input.open_market_repurchase_cash_spent.val) ⦄ := by
                              by_cases h1 : red_cash > 0#u128
                              · simp only [h1, ↓reduceIte]; rw [WP.spec_ok]
                                have h1' : 0 < red_cash.val := by clear * - h1; scalar_tac
                                refine ⟨by simp [h1'], ?_⟩
                                simp only [decide_eq_true_eq, h1', true_and]
                                constructor <;> intro h <;> (clear * - h; scalar_tac)
                              · simp only [h1, ↓reduceIte]; rw [WP.spec_ok]
                                have h1' : ¬(0 < red_cash.val) := by clear * - h1; scalar_tac
                                exact ⟨by simp [h1'], by simp [h1']⟩
                            by_cases hhd : input.historical_annual_common_dividend = 0#u128
                            · simp only [hhd, ↓reduceIte]
                              have hhd0 : input.historical_annual_common_dividend.val = 0 := by
                                clear * - hhd; scalar_tac
                              refine rcd_bind_wp
                                (rcd_compute_roe_wp tot_earn
                                  input.operating_earnings_before_cash_yield
                                  input.redundant_cash_yield tce post_tce red_cash) fun r2 hr2 => ?_
                              cases r2 with
                              | Err e => rw [WP.spec_ok]; rw [hr2]; exact hvalid
                              | Ok v2 =>
                                rcases v2 with ⟨rep_roe, op_roe, dil_roe⟩
                                refine rcd_bind_wp hwm_step fun wm hwm => ?_
                                refine rcd_bind_wp hwest_step fun pw hpw => ?_
                                rcases pw with ⟨has_red, west⟩
                                by_cases hv_nn : tot_earn ≥ 0#i128
                                · simp only [hv_nn, ↓reduceIte]
                                  have hv_nn' : 0 ≤ tot_earn.val := by clear * - hv_nn; scalar_tac
                                  exact (WP.spec_ok _).mpr {
                                    com_sh_pos := hcsh_pos, outflows_le_cash := hout_le_cash
                                    tot_earn_eq := hr, tce_eq := htce_eq, nca_eq := hnca_eq
                                    net_cash_eq := hnc_eq, floor_eq := hfloor
                                    redundant_eq := hred_cash.1, post_cash_eq := hpost_cash
                                    post_tce_eq := ho7, rem_cash_eq := hrem_eq
                                    shortfall_eq := hsf, hoarded_eq := hhoarded
                                    rcps_den_pos := hrcps_den, rcps_coprime := hrcps_cop
                                    rcps_eq := by rw [hu1.2.2] at hrcps_cr; exact hrcps_cr
                                    cavps_den_pos := hcav_den, cavps_coprime := hcav_cop
                                    cavps_eq := hcav_cr
                                    div_cov_spec := by rw [if_pos hhd0]
                                    roe_spec := hr2, has_redundant_iff := hpw.1
                                    white_motor_iff := hwm, westmoreland_iff := hpw.2
                                    masks_loss_iff := by
                                      simp only [decide_eq_true_eq, hv_nn', true_and]
                                      constructor <;> intro h <;> (clear * - h; scalar_tac)
                                  }
                                · simp only [hv_nn, ↓reduceIte]
                                  have hv_lt : ¬(0 ≤ tot_earn.val) := by clear * - hv_nn; scalar_tac
                                  exact (WP.spec_ok _).mpr {
                                    com_sh_pos := hcsh_pos, outflows_le_cash := hout_le_cash
                                    tot_earn_eq := hr, tce_eq := htce_eq, nca_eq := hnca_eq
                                    net_cash_eq := hnc_eq, floor_eq := hfloor
                                    redundant_eq := hred_cash.1, post_cash_eq := hpost_cash
                                    post_tce_eq := ho7, rem_cash_eq := hrem_eq
                                    shortfall_eq := hsf, hoarded_eq := hhoarded
                                    rcps_den_pos := hrcps_den, rcps_coprime := hrcps_cop
                                    rcps_eq := by rw [hu1.2.2] at hrcps_cr; exact hrcps_cr
                                    cavps_den_pos := hcav_den, cavps_coprime := hcav_cop
                                    cavps_eq := hcav_cr
                                    div_cov_spec := by rw [if_pos hhd0]
                                    roe_spec := hr2, has_redundant_iff := hpw.1
                                    white_motor_iff := hwm, westmoreland_iff := hpw.2
                                    masks_loss_iff := by simp [hv_lt]
                                  }
                            · simp only [hhd, ↓reduceIte]
                              have hhd_pos : 0 < input.historical_annual_common_dividend.val :=
                                rcd_u128_pos hhd
                              have hhd_ne : input.historical_annual_common_dividend.val ≠ 0 :=
                                Nat.ne_of_gt hhd_pos
                              refine rcd_bind_wp
                                (rcd_reduce_u256_wp u1 input.historical_annual_common_dividend)
                                fun o9 ho9 => ?_
                              cases o9 with
                              | none => rw [WP.spec_ok]; exact hvalid
                              | some p1 =>
                                rcases p1 with ⟨dy_num, dy_den⟩
                                rcases ho9 with ⟨_, hdy_den, hdy_cr, hdy_cop⟩
                                refine rcd_bind_wp
                                  (rcd_compute_roe_wp tot_earn
                                    input.operating_earnings_before_cash_yield
                                    input.redundant_cash_yield tce post_tce red_cash)
                                  fun r2 hr2 => ?_
                                cases r2 with
                                | Err e => rw [WP.spec_ok]; rw [hr2]; exact hvalid
                                | Ok v2 =>
                                  rcases v2 with ⟨rep_roe, op_roe, dil_roe⟩
                                  refine rcd_bind_wp hwm_step fun wm hwm => ?_
                                  refine rcd_bind_wp hwest_step fun pw hpw => ?_
                                  rcases pw with ⟨has_red, west⟩
                                  by_cases hv_nn : tot_earn ≥ 0#i128
                                  · simp only [hv_nn, ↓reduceIte]
                                    have hv_nn' : 0 ≤ tot_earn.val := by clear * - hv_nn; scalar_tac
                                    exact (WP.spec_ok _).mpr {
                                      com_sh_pos := hcsh_pos, outflows_le_cash := hout_le_cash
                                      tot_earn_eq := hr, tce_eq := htce_eq, nca_eq := hnca_eq
                                      net_cash_eq := hnc_eq, floor_eq := hfloor
                                      redundant_eq := hred_cash.1, post_cash_eq := hpost_cash
                                      post_tce_eq := ho7, rem_cash_eq := hrem_eq
                                      shortfall_eq := hsf, hoarded_eq := hhoarded
                                      rcps_den_pos := hrcps_den, rcps_coprime := hrcps_cop
                                      rcps_eq := by rw [hu1.2.2] at hrcps_cr; exact hrcps_cr
                                      cavps_den_pos := hcav_den, cavps_coprime := hcav_cop
                                      cavps_eq := hcav_cr
                                      div_cov_spec := by
                                        simp only [hhd_ne, ↓reduceIte]
                                        exact ⟨{ num := dy_num, den := dy_den }, rfl, hdy_den,
                                          by rw [hu1.2.2] at hdy_cr; exact hdy_cr, hdy_cop⟩
                                      roe_spec := hr2, has_redundant_iff := hpw.1
                                      white_motor_iff := hwm, westmoreland_iff := hpw.2
                                      masks_loss_iff := by
                                        simp only [decide_eq_true_eq, hv_nn', true_and]
                                        constructor <;> intro h <;> (clear * - h; scalar_tac)
                                    }
                                  · simp only [hv_nn, ↓reduceIte]
                                    have hv_lt : ¬(0 ≤ tot_earn.val) := by
                                      clear * - hv_nn; scalar_tac
                                    exact (WP.spec_ok _).mpr {
                                      com_sh_pos := hcsh_pos, outflows_le_cash := hout_le_cash
                                      tot_earn_eq := hr, tce_eq := htce_eq, nca_eq := hnca_eq
                                      net_cash_eq := hnc_eq, floor_eq := hfloor
                                      redundant_eq := hred_cash.1, post_cash_eq := hpost_cash
                                      post_tce_eq := ho7, rem_cash_eq := hrem_eq
                                      shortfall_eq := hsf, hoarded_eq := hhoarded
                                      rcps_den_pos := hrcps_den, rcps_coprime := hrcps_cop
                                      rcps_eq := by rw [hu1.2.2] at hrcps_cr; exact hrcps_cr
                                      cavps_den_pos := hcav_den, cavps_coprime := hcav_cop
                                      cavps_eq := hcav_cr
                                      div_cov_spec := by
                                        simp only [hhd_ne, ↓reduceIte]
                                        exact ⟨{ num := dy_num, den := dy_den }, rfl, hdy_den,
                                          by rw [hu1.2.2] at hdy_cr; exact hdy_cr, hdy_cop⟩
                                      roe_spec := hr2, has_redundant_iff := hpw.1
                                      white_motor_iff := hwm, westmoreland_iff := hpw.2
                                      masks_loss_iff := by simp [hv_lt]
                                    }

private def rcdRatU (r : RationalU128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)
private def rcdRatI (r : RationalI128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)

private theorem rcdRatU_eq {r : RationalU128} {num den : ℕ}
    (hr : 0 < r.den.val) (hd : 0 < den) (hcr : r.num.val * den = num * r.den.val) :
    rcdRatU r = (num : ℚ) / (den : ℚ) := by
  unfold rcdRatU
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have h2 : (den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]; exact_mod_cast hcr

private theorem rcdRatI_eq {r : RationalI128} {num den : ℤ}
    (hr : 0 < r.den.val) (hd : (0 : ℤ) < den) (hcr : r.num.val * den = num * (r.den.val : ℤ)) :
    rcdRatI r = (num : ℚ) / (den : ℚ) := by
  unfold rcdRatI
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have h2 : (den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]; exact_mod_cast hcr

/-- Exact balance-sheet, earnings, cash, and per-share conservation identities
    for Ch. 44 redundant-cash distribution audits. -/
theorem redundant_cash_conservation_identities
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out) :
    out.total_reported_earnings.val =
      input.operating_earnings_before_cash_yield.val + (input.redundant_cash_yield.val : ℤ) ∧
    out.post_return_cash.val + out.distributable_redundant_cash.val =
      input.cash_and_marketable_securities.val ∧
    out.post_return_tangible_common_equity.val + (out.distributable_redundant_cash.val : ℤ) =
      out.tangible_common_equity.val ∧
    out.remaining_cash_after_outflows.val + input.current_common_dividend_paid.val +
      input.open_market_repurchase_cash_spent.val = input.cash_and_marketable_securities.val ∧
    out.net_cash_over_all_claims.val ≤ out.net_current_assets.val ∧
    out.net_cash_over_all_claims.val ≤ out.tangible_common_equity.val ∧
    rcdRatU out.redundant_cash_per_share * (input.common_shares.val : ℚ) =
      (out.distributable_redundant_cash.val : ℚ) ∧
    rcdRatI out.cash_asset_value_per_share * (input.common_shares.val : ℚ) =
      (out.net_cash_over_all_claims.val : ℚ) := by
  have hcs_q : (input.common_shares.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs.com_sh_pos)
  refine ⟨hs.tot_earn_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hs.redundant_eq; have := hs.post_cash_eq; omega
  · linarith [hs.post_tce_eq]
  · have := hs.outflows_le_cash; have := hs.rem_cash_eq; omega
  · have := hs.net_cash_eq; have := hs.nca_eq; omega
  · have := hs.net_cash_eq; have := hs.tce_eq; omega
  · rw [rcdRatU_eq hs.rcps_den_pos hs.com_sh_pos hs.rcps_eq]; field_simp [hcs_q]
  · rw [rcdRatI_eq hs.cavps_den_pos (by exact_mod_cast hs.com_sh_pos) hs.cavps_eq]
    push_cast; field_simp [hcs_q]

/-- Post-return creditor and operating-cash safety law: returning all
    `distributable_redundant_cash` preserves both the operating cash requirement
    and full cash coverage of all current and senior claims whenever redundant
    cash is positive, and leaves post-return tangible equity at least equal to
    non-cash operating tangible assets. -/
theorem redundant_cash_post_return_creditor_safety_law
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out)
    (hred : out.has_redundant_cash = true) :
    (out.distributable_redundant_cash.val : ℤ) ≤ out.net_cash_over_all_claims.val ∧
    input.operating_cash_requirement.val ≤ out.post_return_cash.val ∧
    input.current_liabilities.val + input.senior_debt_and_preferred.val ≤
      out.post_return_cash.val ∧
    (input.other_current_assets.val : ℤ) + (input.fixed_and_other_tangible_assets.val : ℤ) ≤
      out.post_return_tangible_common_equity.val := by
  have hpos := hs.has_redundant_iff.mp hred
  have hfl := hs.floor_eq
  have hrc := hs.redundant_eq
  have hpc := hs.post_cash_eq
  have hnc := hs.net_cash_eq
  have htce := hs.tce_eq
  have hptce := hs.post_tce_eq
  have hfl_lt : out.cash_reserve_floor.val < input.cash_and_marketable_securities.val := by omega
  have hpc_eq_fl : out.post_return_cash.val = out.cash_reserve_floor.val := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega

/-- Northern Pipe Line ROE-drag equity-weighted mediant and crossover law:
    reported ROE is the exact equity-weighted convex combination of operating
    ROE and passive cash yield rate; for positive operating earnings, cash-hoard
    ROE dilution holds iff reported ROE is strictly below operating ROE iff the
    passive cash yield rate is strictly below operating ROE. -/
theorem redundant_cash_northern_pipeline_roe_drag_law
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out)
    (htce : 0 < out.tangible_common_equity.val)
    (hptce : 0 < out.post_return_tangible_common_equity.val)
    (hrc : 0 < out.distributable_redundant_cash.val)
    (r_rep r_op : RationalI128)
    (hrep_some : out.reported_return_on_tangible_equity = some r_rep)
    (hop_some : out.operating_return_on_operating_equity = some r_op) :
    rcdRatI r_rep =
      ((out.post_return_tangible_common_equity.val : ℚ) / (out.tangible_common_equity.val : ℚ)) *
        rcdRatI r_op +
      ((out.distributable_redundant_cash.val : ℚ) / (out.tangible_common_equity.val : ℚ)) *
        ((input.redundant_cash_yield.val : ℚ) / (out.distributable_redundant_cash.val : ℚ)) ∧
    (0 < input.operating_earnings_before_cash_yield.val →
      (out.redundant_cash_dilutes_operating_roe = true ↔ rcdRatI r_rep < rcdRatI r_op) ∧
      (rcdRatI r_rep < rcdRatI r_op ↔
        (input.redundant_cash_yield.val : ℚ) / (out.distributable_redundant_cash.val : ℚ) <
          rcdRatI r_op)) := by
  have hrr := hs.roe_spec.rep_roe_spec
  have hor := hs.roe_spec.op_roe_spec
  simp only [htce, ↓reduceIte] at hrr
  simp only [hptce, ↓reduceIte] at hor
  rcases hrr with ⟨r1, h1_eq, h1_den, h1_cr, _⟩
  rcases hor with ⟨r2, h2_eq, h2_den, h2_cr, _⟩
  rw [h1_eq] at hrep_some; injection hrep_some with e1; cases e1
  rw [h2_eq] at hop_some; injection hop_some with e2; cases e2
  have hr1_q : rcdRatI r_rep =
      (out.total_reported_earnings.val : ℚ) / (out.tangible_common_equity.val : ℚ) :=
    rcdRatI_eq h1_den htce h1_cr
  have hr2_q : rcdRatI r_op =
      (input.operating_earnings_before_cash_yield.val : ℚ) /
        (out.post_return_tangible_common_equity.val : ℚ) :=
    rcdRatI_eq h2_den hptce h2_cr
  have htce_q : (0 : ℚ) < (out.tangible_common_equity.val : ℚ) := by exact_mod_cast htce
  have hptce_q : (0 : ℚ) < (out.post_return_tangible_common_equity.val : ℚ) := by
    exact_mod_cast hptce
  have hrc_q : (0 : ℚ) < (out.distributable_redundant_cash.val : ℚ) := by exact_mod_cast hrc
  have htot_q : (out.total_reported_earnings.val : ℚ) =
      (input.operating_earnings_before_cash_yield.val : ℚ) + (input.redundant_cash_yield.val : ℚ) :=
    by exact_mod_cast hs.tot_earn_eq
  have hsum_q : (out.tangible_common_equity.val : ℚ) =
      (out.post_return_tangible_common_equity.val : ℚ) + (out.distributable_redundant_cash.val : ℚ) :=
    by have := hs.post_tce_eq; exact_mod_cast (by omega : out.tangible_common_equity.val =
      out.post_return_tangible_common_equity.val + (out.distributable_redundant_cash.val : ℤ))
  have hmediant : rcdRatI r_rep =
      ((out.post_return_tangible_common_equity.val : ℚ) / (out.tangible_common_equity.val : ℚ)) *
        rcdRatI r_op +
      ((out.distributable_redundant_cash.val : ℚ) / (out.tangible_common_equity.val : ℚ)) *
        ((input.redundant_cash_yield.val : ℚ) / (out.distributable_redundant_cash.val : ℚ)) := by
    rw [hr1_q, hr2_q, htot_q]
    have h1 : (out.tangible_common_equity.val : ℚ) ≠ 0 := ne_of_gt htce_q
    have h2 : (out.post_return_tangible_common_equity.val : ℚ) ≠ 0 := ne_of_gt hptce_q
    have h3 : (out.distributable_redundant_cash.val : ℚ) ≠ 0 := ne_of_gt hrc_q
    field_simp [h1, h2, h3]
  refine ⟨hmediant, ?_⟩
  intro hop_pos
  have hdiff : rcdRatI r_op - rcdRatI r_rep =
      ((input.operating_earnings_before_cash_yield.val : ℚ) *
        (out.distributable_redundant_cash.val : ℚ) -
        (input.redundant_cash_yield.val : ℚ) * (out.post_return_tangible_common_equity.val : ℚ)) /
      ((out.tangible_common_equity.val : ℚ) * (out.post_return_tangible_common_equity.val : ℚ)) := by
    rw [hr1_q, hr2_q, htot_q, hsum_q]
    have h1 : (out.post_return_tangible_common_equity.val : ℚ) +
        (out.distributable_redundant_cash.val : ℚ) ≠ 0 := by linarith
    have h2 : (out.post_return_tangible_common_equity.val : ℚ) ≠ 0 := ne_of_gt hptce_q
    field_simp [h1, h2]; ring
  have hden_pos : (0 : ℚ) < (out.tangible_common_equity.val : ℚ) *
      (out.post_return_tangible_common_equity.val : ℚ) := mul_pos htce_q hptce_q
  have hcross_iff : rcdRatI r_rep < rcdRatI r_op ↔
      (input.redundant_cash_yield.val : ℤ) * out.post_return_tangible_common_equity.val <
        input.operating_earnings_before_cash_yield.val *
          (out.distributable_redundant_cash.val : ℤ) := by
    constructor
    · intro hlt
      have hpos : 0 < rcdRatI r_op - rcdRatI r_rep := by linarith
      rw [hdiff, lt_div_iff₀ hden_pos] at hpos
      have hq : (input.redundant_cash_yield.val : ℚ) *
          (out.post_return_tangible_common_equity.val : ℚ) <
          (input.operating_earnings_before_cash_yield.val : ℚ) *
          (out.distributable_redundant_cash.val : ℚ) := by linarith
      exact_mod_cast hq
    · intro hlt
      have hq : (input.redundant_cash_yield.val : ℚ) *
          (out.post_return_tangible_common_equity.val : ℚ) <
          (input.operating_earnings_before_cash_yield.val : ℚ) *
          (out.distributable_redundant_cash.val : ℚ) := by exact_mod_cast hlt
      have hpos : 0 < rcdRatI r_op - rcdRatI r_rep := by
        rw [hdiff, lt_div_iff₀ hden_pos]; linarith
      linarith
  have hyield_iff :
      (input.redundant_cash_yield.val : ℚ) / (out.distributable_redundant_cash.val : ℚ) <
        rcdRatI r_op ↔
      (input.redundant_cash_yield.val : ℤ) * out.post_return_tangible_common_equity.val <
        input.operating_earnings_before_cash_yield.val *
          (out.distributable_redundant_cash.val : ℤ) := by
    rw [hr2_q, div_lt_div_iff₀ hrc_q hptce_q]
    constructor <;> intro h <;> exact_mod_cast h
  refine ⟨?_, ?_⟩
  · rw [hs.roe_spec.dilutes_iff, hcross_iff]
    simp [htce, hptce, hrc, hop_pos]
  · rw [hcross_iff, hyield_iff]

/-- White Motor (1931) dividend-suspension vs. open-market repurchase
    asymmetry and Westmoreland Coal (1929-1938) buyback-dominance laws:
    White Motor asymmetry holds iff the dividend was cut while repurchases were
    positive and pre-distribution redundant cash covers the entire historical
    dividend without breaching the reserve floor (avoiding double-counting cash
    already paid as dividends). -/
theorem redundant_cash_white_motor_and_westmoreland_asymmetry_law
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out) :
    (out.white_motor_repurchase_over_dividend_asymmetry = true ↔
      (input.current_common_dividend_paid.val < input.historical_annual_common_dividend.val ∧
        0 < input.open_market_repurchase_cash_spent.val ∧
        input.historical_annual_common_dividend.val ≤ out.distributable_redundant_cash.val)) ∧
    (out.white_motor_repurchase_over_dividend_asymmetry = true →
      out.has_redundant_cash = true ∧
      ∀ cov, out.dividend_coverage_years_from_redundant_cash = some cov → 1 ≤ rcdRatU cov) ∧
    (out.westmoreland_buyback_exceeds_dividend = true →
      out.has_redundant_cash = true ∧
      input.current_common_dividend_paid.val < input.open_market_repurchase_cash_spent.val) := by
  have hwm_char : out.white_motor_repurchase_over_dividend_asymmetry = true ↔
      (input.current_common_dividend_paid.val < input.historical_annual_common_dividend.val ∧
        0 < input.open_market_repurchase_cash_spent.val ∧
        input.historical_annual_common_dividend.val ≤ out.distributable_redundant_cash.val) := by
    rw [hs.white_motor_iff, hs.shortfall_eq, hs.hoarded_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, by omega⟩
  refine ⟨hwm_char, ?_, ?_⟩
  · intro hwm
    rcases hwm_char.mp hwm with ⟨hcut, _, hcov_ge⟩
    have hhd_pos : 0 < input.historical_annual_common_dividend.val := by omega
    have hrc_pos : 0 < out.distributable_redundant_cash.val := by omega
    refine ⟨hs.has_redundant_iff.mpr hrc_pos, ?_⟩
    intro cov hcov
    have hds := hs.div_cov_spec
    have hhd_ne : input.historical_annual_common_dividend.val ≠ 0 := Nat.ne_of_gt hhd_pos
    simp only [hhd_ne, ↓reduceIte] at hds
    rcases hds with ⟨r, hr_eq, hr_den, hr_cr, _⟩
    rw [hr_eq] at hcov; injection hcov with e; cases e
    rw [rcdRatU_eq hr_den hhd_pos hr_cr]
    exact (le_div_iff₀ (by exact_mod_cast hhd_pos)).mpr (by
      have h : (input.historical_annual_common_dividend.val : ℚ) ≤
          (out.distributable_redundant_cash.val : ℚ) := by exact_mod_cast hcov_ge
      linarith)
  · intro hwest
    rcases hs.westmoreland_iff.mp hwest with ⟨hrc_pos, hgt⟩
    exact ⟨hs.has_redundant_iff.mpr hrc_pos, hgt⟩

/-- Passive-yield masked operating-loss law: when passive cash yield masks a
    negative operating earnings line, passive yield is strictly positive, ROE
    dilution is false, and (when pre- and post-return tangible equity are
    positive) operating ROE is strictly negative while reported ROE is
    non-negative. -/
theorem redundant_cash_masks_operating_loss_law
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out)
    (hmask : out.redundant_cash_masks_operating_loss = true) :
    0 < input.redundant_cash_yield.val ∧
    out.redundant_cash_dilutes_operating_roe = false ∧
    (∀ r_rep r_op,
      out.reported_return_on_tangible_equity = some r_rep →
      out.operating_return_on_operating_equity = some r_op →
      rcdRatI r_op < 0 ∧ 0 ≤ rcdRatI r_rep) := by
  rcases hs.masks_loss_iff.mp hmask with ⟨htot_nn, hop_neg⟩
  have hyld_pos : 0 < input.redundant_cash_yield.val := by
    have := hs.tot_earn_eq; omega
  have hndil : out.redundant_cash_dilutes_operating_roe = false := by
    cases h : out.redundant_cash_dilutes_operating_roe
    · rfl
    · exfalso; rcases hs.roe_spec.dilutes_iff.mp h with ⟨_, _, _, hop_pos, _⟩; omega
  refine ⟨hyld_pos, hndil, ?_⟩
  intro r_rep r_op hrep hop
  have hrr := hs.roe_spec.rep_roe_spec
  have hor := hs.roe_spec.op_roe_spec
  by_cases htce : 0 < out.tangible_common_equity.val
  · simp only [htce, ↓reduceIte] at hrr
    by_cases hptce : 0 < out.post_return_tangible_common_equity.val
    · simp only [hptce, ↓reduceIte] at hor
      rcases hrr with ⟨r1, h1_eq, h1_den, h1_cr, _⟩
      rcases hor with ⟨r2, h2_eq, h2_den, h2_cr, _⟩
      rw [h1_eq] at hrep; injection hrep with e1; subst e1
      rw [h2_eq] at hop; injection hop with e2; subst e2
      rw [rcdRatI_eq h2_den hptce h2_cr, rcdRatI_eq h1_den htce h1_cr]
      have hptce_q : (0 : ℚ) < (out.post_return_tangible_common_equity.val : ℚ) := by
        exact_mod_cast hptce
      have hop_q : (input.operating_earnings_before_cash_yield.val : ℚ) < 0 := by
        exact_mod_cast hop_neg
      exact ⟨(div_lt_iff₀ hptce_q).mpr (by linarith),
        div_nonneg (by exact_mod_cast htot_nn) (by exact_mod_cast (le_of_lt htce))⟩
    · simp only [hptce, ↓reduceIte] at hor; rw [hor] at hop; cases hop
  · simp only [htce, ↓reduceIte] at hrr; rw [hrr] at hrep; cases hrep

/-- Zero-redundant-cash collapse identity: when liquid cash does not exceed the
    protective reserve floor, distributable redundant cash and hoarded cash are
    zero, post-return cash and equity equal their pre-return values, all
    redundant-cash asymmetry and ROE-dilution flags are false, and redundant
    cash per share is zero. -/
theorem redundant_cash_zero_hoard_collapse
    (input : KernelRedundantCashInput) (out : KernelRedundantCashAudit)
    (hs : RedundantCashAuditSpec input out)
    (hno : input.cash_and_marketable_securities.val ≤
      max input.operating_cash_requirement.val
        (input.current_liabilities.val + input.senior_debt_and_preferred.val)) :
    out.distributable_redundant_cash.val = 0 ∧
    out.has_redundant_cash = false ∧
    out.hoarded_redundant_cash.val = 0 ∧
    out.post_return_cash.val = input.cash_and_marketable_securities.val ∧
    out.post_return_tangible_common_equity.val = out.tangible_common_equity.val ∧
    out.white_motor_repurchase_over_dividend_asymmetry = false ∧
    out.westmoreland_buyback_exceeds_dividend = false ∧
    out.redundant_cash_dilutes_operating_roe = false ∧
    rcdRatU out.redundant_cash_per_share = 0 := by
  have hred0 : out.distributable_redundant_cash.val = 0 := by
    have := hs.floor_eq; have := hs.redundant_eq; omega
  have hhas : out.has_redundant_cash = false := by
    cases h : out.has_redundant_cash
    · rfl
    · exfalso; have := hs.has_redundant_iff.mp h; omega
  have hho0 : out.hoarded_redundant_cash.val = 0 := by
    have := hs.hoarded_eq; omega
  have hpc : out.post_return_cash.val = input.cash_and_marketable_securities.val := by
    have := hs.post_cash_eq; omega
  have hptce : out.post_return_tangible_common_equity.val = out.tangible_common_equity.val := by
    have := hs.post_tce_eq; omega
  have hwm : out.white_motor_repurchase_over_dividend_asymmetry = false := by
    cases h : out.white_motor_repurchase_over_dividend_asymmetry
    · rfl
    · exfalso; rcases hs.white_motor_iff.mp h with ⟨h1, _, h3⟩; omega
  have hwest : out.westmoreland_buyback_exceeds_dividend = false := by
    cases h : out.westmoreland_buyback_exceeds_dividend
    · rfl
    · exfalso; rcases hs.westmoreland_iff.mp h with ⟨h1, _⟩; omega
  have hdil : out.redundant_cash_dilutes_operating_roe = false := by
    cases h : out.redundant_cash_dilutes_operating_roe
    · rfl
    · exfalso; rcases hs.roe_spec.dilutes_iff.mp h with ⟨_, _, h1, _, _⟩; omega
  have hrcps0 : rcdRatU out.redundant_cash_per_share = 0 := by
    rw [rcdRatU_eq hs.rcps_den_pos hs.com_sh_pos hs.rcps_eq, hred0]; simp
  exact ⟨hred0, hhas, hho0, hpc, hptce, hwm, hwest, hdil, hrcps0⟩

/-- Comparative statics monotonicity: higher liquid cash or lower operating cash
    requirement weakly raises distributable redundant cash, hoarded redundant
    cash, and redundant cash per share; higher current common dividend weakly
    lowers both pro-rata dividend shortfall and hoarded redundant cash. -/
theorem redundant_cash_comparative_statics_monotonicity
    (i1 i2 : KernelRedundantCashInput)
    (o1 o2 : KernelRedundantCashAudit)
    (h1 : RedundantCashAuditSpec i1 o1)
    (h2 : RedundantCashAuditSpec i2 o2)
    (hcl : i1.current_liabilities = i2.current_liabilities)
    (hsdp : i1.senior_debt_and_preferred = i2.senior_debt_and_preferred)
    (hcs : i1.common_shares = i2.common_shares)
    (hhdiv : i1.historical_annual_common_dividend = i2.historical_annual_common_dividend)
    (hcash_le : i1.cash_and_marketable_securities.val ≤ i2.cash_and_marketable_securities.val)
    (hocr_ge : i2.operating_cash_requirement.val ≤ i1.operating_cash_requirement.val) :
    o1.distributable_redundant_cash.val ≤ o2.distributable_redundant_cash.val ∧
    rcdRatU o1.redundant_cash_per_share ≤ rcdRatU o2.redundant_cash_per_share ∧
    (i1.current_common_dividend_paid = i2.current_common_dividend_paid →
      o1.hoarded_redundant_cash.val ≤ o2.hoarded_redundant_cash.val) ∧
    (i1.cash_and_marketable_securities = i2.cash_and_marketable_securities →
      i1.operating_cash_requirement = i2.operating_cash_requirement →
      i1.current_common_dividend_paid.val ≤ i2.current_common_dividend_paid.val →
      o2.pro_rata_dividend_shortfall.val ≤ o1.pro_rata_dividend_shortfall.val ∧
      o2.hoarded_redundant_cash.val ≤ o1.hoarded_redundant_cash.val) := by
  have hfl_ge : o2.cash_reserve_floor.val ≤ o1.cash_reserve_floor.val := by
    rw [h1.floor_eq, h2.floor_eq, hcl, hsdp]; omega
  have hrc_le : o1.distributable_redundant_cash.val ≤ o2.distributable_redundant_cash.val := by
    rw [h1.redundant_eq, h2.redundant_eq]; omega
  have hrcps_le : rcdRatU o1.redundant_cash_per_share ≤ rcdRatU o2.redundant_cash_per_share := by
    rw [rcdRatU_eq h1.rcps_den_pos h1.com_sh_pos h1.rcps_eq,
        rcdRatU_eq h2.rcps_den_pos h2.com_sh_pos h2.rcps_eq, hcs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrc_le) (by positivity)
  refine ⟨hrc_le, hrcps_le, ?_, ?_⟩
  · intro hcdiv
    rw [h1.hoarded_eq, h2.hoarded_eq, hcdiv]; omega
  · intro hcash_eq hocr_eq hcdiv_le
    have hrc_eq : o1.distributable_redundant_cash.val = o2.distributable_redundant_cash.val := by
      rw [h1.redundant_eq, h2.redundant_eq, h1.floor_eq, h2.floor_eq,
          hcash_eq, hocr_eq, hcl, hsdp]
    refine ⟨?_, ?_⟩
    · rw [h1.shortfall_eq, h2.shortfall_eq, hhdiv]; omega
    · rw [h1.hoarded_eq, h2.hoarded_eq, hrc_eq]; omega

end SecurityAnalysis
