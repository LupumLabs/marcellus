/-
  Machine-checked proofs of Ch. 49 Form I (Railroad) and Form II
  (Public-Utility) maintenance and depreciation adequacy normalization
  against a caller-supplied gross-revenue standard (Graham and Dodd,
  Security Analysis, Ch. 49, pp. 654-661).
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
open SecurityAnalysis.Generated.maintenance_adequacy

namespace SecurityAnalysis

private theorem ma_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ma_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ma_u256_zero_wp :
    maintenance_adequacy.u256_zero ⦃ out => u256Val out = 0 ⦄ := by
  unfold maintenance_adequacy.u256_zero
  rw [WP.spec_ok]; unfold u256Val; scalar_tac

private theorem ma_u256_of_u128_wp (v : Std.U128) :
    maintenance_adequacy.u256_of_u128 v ⦃ out => u256Val out = v.val ⦄ := by
  unfold maintenance_adequacy.u256_of_u128
  rw [WP.spec_ok]; unfold u256Val; scalar_tac

private theorem ma_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem ma_add_u256_wp (a b : U256) :
    wide.add_u256 a b ⦃ out =>
      match out with
      | none => True
      | some s => u256Val s = u256Val a + u256Val b ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (add_u256_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some s => exact hout_prop

private theorem ma_cmp_u256_wp (a b : U256) :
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

private theorem ma_abs_i128_wp (v : Std.I128) :
    wide.abs_i128_to_u128 v ⦃ mag => (mag.val : ℤ) = |v.val| ⦄ := by
  obtain ⟨mag, hmag_eq, hmag_prop⟩ := WP.spec_imp_exists (abs_i128_to_u128_spec v)
  rw [hmag_eq, WP.spec_ok, hmag_prop, Int.natCast_natAbs]

private theorem ma_checked_sub_i128_u128_wp (a : Std.I128) (b : Std.U128) :
    wide.checked_sub_i128_u128 a b ⦃ out =>
      match out with
      | none => True
      | some r => r.val = a.val - (b.val : ℤ) ⦄ := by
  obtain ⟨out, hout_eq, hout_prop⟩ := WP.spec_imp_exists (checked_sub_i128_u128_spec a b)
  rw [hout_eq, WP.spec_ok]
  cases out with
  | none => trivial
  | some r => exact hout_prop

private theorem ma_reduce_u256_wp (x : U256) (d : Std.U128) :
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

private theorem ma_reduce_signed_wp (pos neg : U256) (d : Std.U128) :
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

private theorem ma_checked_add_u128_wp (a b : Std.U128) :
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

private theorem ma_checked_mul_u128_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ out =>
      match out with
      | none => True
      | some p => p.val = a.val * b.val ⦄ := by
  rw [lift, WP.spec_ok]
  cases h : U128.checked_mul a b with
  | none => trivial
  | some p =>
    have hs := core.num.checked_mul_UScalar_bv_spec a b
    change core.num.checked_mul_UScalar a b = some p at h
    rw [h] at hs
    exact hs.2.1

private theorem ma_reduce_i128_wp (v : Std.I128) (d : Std.U128) :
    maintenance_adequacy.reduce_i128_over_u128 v d ⦃ res =>
      match res with
      | core.result.Result.Err e => e = MaintenanceAdequacyKernelError.Overflow
      | core.result.Result.Ok r =>
        0 < d.val ∧ 0 < r.den.val ∧
        r.num.val * (d.val : ℤ) = v.val * (r.den.val : ℤ) ∧
        Nat.Coprime r.num.val.natAbs r.den.val ⦄ := by
  unfold maintenance_adequacy.reduce_i128_over_u128
  refine ma_bind_wp (ma_abs_i128_wp v) fun mag hmag => ?_
  have hpn :
      (if v < 0#i128
       then do
         let u ← maintenance_adequacy.u256_zero
         let u1 ← maintenance_adequacy.u256_of_u128 mag
         ok (u, u1)
       else do
         let u ← maintenance_adequacy.u256_of_u128 mag
         let u1 ← maintenance_adequacy.u256_zero
         ok (u, u1)) ⦃ p => (u256Val p.1 : ℤ) - (u256Val p.2 : ℤ) = v.val ⦄ := by
    by_cases hneg : v < 0#i128
    · simp only [hneg, ↓reduceIte]
      refine ma_bind_wp ma_u256_zero_wp fun u hu => ?_
      refine ma_bind_wp (ma_u256_of_u128_wp mag) fun u1 hu1 => ?_
      rw [WP.spec_ok, hu, hu1]
      have hv : v.val < 0 := by scalar_tac
      rw [abs_of_neg hv] at hmag; push_cast; linarith
    · simp only [hneg, ↓reduceIte]
      refine ma_bind_wp (ma_u256_of_u128_wp mag) fun u hu => ?_
      refine ma_bind_wp ma_u256_zero_wp fun u1 hu1 => ?_
      rw [WP.spec_ok, hu, hu1]
      have hv : 0 ≤ v.val := by scalar_tac
      rw [abs_of_nonneg hv] at hmag; push_cast; linarith
  refine ma_bind_wp hpn fun pn hpn_val => ?_
  rcases pn with ⟨pos, neg⟩
  refine ma_bind_wp (ma_reduce_signed_wp pos neg d) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]
  | some p =>
    rcases p with ⟨num, rden⟩
    rcases ho with ⟨hd, hrden, hcr, hcop⟩
    exact (WP.spec_ok _).mpr ⟨hd, hrden, by rw [hpn_val] at hcr; exact hcr, hcop⟩

private theorem ma_scale_i128_acc_wp (v : Std.I128) (f : Std.U128) :
    maintenance_adequacy.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold maintenance_adequacy.scale_i128_acc
  refine ma_bind_wp (ma_abs_i128_wp v) fun mag hmag => ?_
  refine ma_bind_wp (ma_mul_u128_wide_wp mag f) fun prod hprod => ?_
  by_cases hneg : v < 0#i128
  · simp only [hneg, ↓reduceIte]
    refine ma_bind_wp ma_u256_zero_wp fun u hu => ?_
    rw [WP.spec_ok]
    have hv : v.val < 0 := by scalar_tac
    have hm : (mag.val : ℤ) = -v.val := by rw [abs_of_neg hv] at hmag; exact hmag
    have hp : (u256Val prod : ℤ) = (mag.val : ℤ) * (f.val : ℤ) := by exact_mod_cast hprod
    rw [hu]; push_cast; nlinarith
  · simp only [hneg, ↓reduceIte]
    refine ma_bind_wp ma_u256_zero_wp fun u hu => ?_
    rw [WP.spec_ok]
    have hv : 0 ≤ v.val := by scalar_tac
    have hm : (mag.val : ℤ) = v.val := by rw [abs_of_nonneg hv] at hmag; exact hmag
    have hp : (u256Val prod : ℤ) = (mag.val : ℤ) * (f.val : ℤ) := by exact_mod_cast hprod
    rw [hu]; push_cast; nlinarith

private theorem ma_acc_add_pos_sub_neg_wp (base : SignedAcc256) (ap an : U256) :
    maintenance_adequacy.acc_add_pos_sub_neg base ap an ⦃ out =>
      match out with
      | none => True
      | some s =>
        (u256Val s.pos : ℤ) - (u256Val s.neg : ℤ) =
          ((u256Val base.pos : ℤ) - (u256Val base.neg : ℤ)) +
            (u256Val ap : ℤ) - (u256Val an : ℤ) ⦄ := by
  unfold maintenance_adequacy.acc_add_pos_sub_neg
  refine ma_bind_wp (ma_add_u256_wp base.pos ap) fun o ho => ?_
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    refine ma_bind_wp (ma_add_u256_wp base.neg an) fun o1 ho1 => ?_
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      rw [WP.spec_ok]
      have hp : (u256Val pos : ℤ) = (u256Val base.pos : ℤ) + (u256Val ap : ℤ) := by
        exact_mod_cast ho
      have hn : (u256Val neg : ℤ) = (u256Val base.neg : ℤ) + (u256Val an : ℤ) := by
        exact_mod_cast ho1
      linarith

/-- Exact specification of optional coverage ratios and manufactured-coverage
    detection from `compute_coverage_outputs`. -/
structure CoverageOutputsSpec (repOp normOpNum : ℤ) (stdDen fixed totalPrior : ℕ)
    (cov : CoverageOutputs) : Prop where
  fixed_spec :
    if fixed = 0 then
      cov.reported_fixed = none ∧ cov.normalized_fixed = none ∧
      cov.manufactures_fixed_coverage = false
    else
      ∃ rf nf, cov.reported_fixed = some rf ∧ cov.normalized_fixed = some nf ∧
        0 < rf.den.val ∧ rf.num.val * (fixed : ℤ) = repOp * (rf.den.val : ℤ) ∧
        Nat.Coprime rf.num.val.natAbs rf.den.val ∧
        0 < nf.den.val ∧ nf.num.val * ((fixed : ℤ) * (stdDen : ℤ)) =
          normOpNum * (nf.den.val : ℤ) ∧
        Nat.Coprime nf.num.val.natAbs nf.den.val ∧
        (cov.manufactures_fixed_coverage = true ↔
          (fixed : ℤ) ≤ repOp ∧ normOpNum < (fixed : ℤ) * (stdDen : ℤ))
  overall_spec :
    if totalPrior = 0 then
      cov.reported_overall = none ∧ cov.normalized_overall = none
    else
      ∃ ro no, cov.reported_overall = some ro ∧ cov.normalized_overall = some no ∧
        0 < ro.den.val ∧ ro.num.val * (totalPrior : ℤ) = repOp * (ro.den.val : ℤ) ∧
        Nat.Coprime ro.num.val.natAbs ro.den.val ∧
        0 < no.den.val ∧ no.num.val * ((totalPrior : ℤ) * (stdDen : ℤ)) =
          normOpNum * (no.den.val : ℤ) ∧
        Nat.Coprime no.num.val.natAbs no.den.val

private theorem ma_compute_coverage_wp
    (repOp : Std.I128) (normAcc : SignedAcc256) (normOpNum : ℤ)
    (hnorm : (u256Val normAcc.pos : ℤ) - (u256Val normAcc.neg : ℤ) = normOpNum)
    (stdDen fixed totalPrior : Std.U128) :
    maintenance_adequacy.compute_coverage_outputs repOp normAcc stdDen fixed totalPrior ⦃ res =>
      match res with
      | core.result.Result.Err e => e = MaintenanceAdequacyKernelError.Overflow
      | core.result.Result.Ok cov =>
        CoverageOutputsSpec repOp.val normOpNum stdDen.val fixed.val totalPrior.val cov ⦄ := by
  unfold maintenance_adequacy.compute_coverage_outputs
  by_cases hf : fixed = 0#u128
  · simp only [hf, ↓reduceIte]
    have hf0 : fixed.val = 0 := by scalar_tac
    by_cases ht : totalPrior = 0#u128
    · simp only [ht, ↓reduceIte]; rw [WP.spec_ok]
      exact {
        fixed_spec := by simp
        overall_spec := by simp
      }
    · simp only [ht, ↓reduceIte]
      have ht_pos : 0 < totalPrior.val := ma_u128_pos ht
      refine ma_bind_wp (ma_reduce_i128_wp repOp totalPrior) fun r hr => ?_
      cases r with
      | Err e => rw [WP.spec_ok]; exact hr
      | Ok ro =>
        rcases hr with ⟨_, hro_den, hro_cr, hro_cop⟩
        refine ma_bind_wp (ma_checked_mul_u128_wp totalPrior stdDen) fun o ho => ?_
        cases o with
        | none => rw [WP.spec_ok]
        | some oden =>
          refine ma_bind_wp (ma_reduce_signed_wp normAcc.pos normAcc.neg oden) fun o1 ho1 => ?_
          cases o1 with
          | none => rw [WP.spec_ok]
          | some p =>
            rcases p with ⟨no_num, no_den⟩
            rcases ho1 with ⟨_, hno_den, hno_cr, hno_cop⟩
            have hoden_z : (oden.val : ℤ) = (totalPrior.val : ℤ) * (stdDen.val : ℤ) := by
              exact_mod_cast ho
            exact (WP.spec_ok _).mpr {
              fixed_spec := by simp
              overall_spec := by
                have ht_ne : totalPrior.val ≠ 0 := Nat.ne_of_gt ht_pos
                simp only [ht_ne, ↓reduceIte]
                exact ⟨ro, { num := no_num, den := no_den }, rfl, rfl,
                  hro_den, hro_cr, hro_cop, hno_den,
                  by rw [hnorm, hoden_z] at hno_cr; exact hno_cr, hno_cop⟩
            }
  · simp only [hf, ↓reduceIte]
    have hf_pos : 0 < fixed.val := ma_u128_pos hf
    have hf_ne : fixed.val ≠ 0 := Nat.ne_of_gt hf_pos
    refine ma_bind_wp (ma_reduce_i128_wp repOp fixed) fun r hr => ?_
    cases r with
    | Err e => rw [WP.spec_ok]; exact hr
    | Ok rf =>
      rcases hr with ⟨_, hrf_den, hrf_cr, hrf_cop⟩
      refine ma_bind_wp (ma_checked_mul_u128_wp fixed stdDen) fun o ho => ?_
      cases o with
      | none => rw [WP.spec_ok]
      | some fden =>
        refine ma_bind_wp (ma_reduce_signed_wp normAcc.pos normAcc.neg fden) fun o1 ho1 => ?_
        cases o1 with
        | none => rw [WP.spec_ok]
        | some p =>
          rcases p with ⟨nf_num, nf_den⟩
          rcases ho1 with ⟨_, hnf_den, hnf_cr, hnf_cop⟩
          have hfden_z : (fden.val : ℤ) = (fixed.val : ℤ) * (stdDen.val : ℤ) := by
            exact_mod_cast ho
          have hrep_step :
              (if repOp ≥ 0#i128
               then do
                 let i ← wide.abs_i128_to_u128 repOp
                 ok (decide (i ≥ fixed))
               else ok false) ⦃ b => b = true ↔ (fixed.val : ℤ) ≤ repOp.val ⦄ := by
            by_cases hnn : repOp ≥ 0#i128
            · simp only [hnn, ↓reduceIte]
              refine ma_bind_wp (ma_abs_i128_wp repOp) fun i hi => ?_
              rw [WP.spec_ok]
              have hnn' : 0 ≤ repOp.val := by scalar_tac
              rw [abs_of_nonneg hnn'] at hi
              simp only [decide_eq_true_eq]
              constructor
              · intro hge; have : fixed.val ≤ i.val := by scalar_tac
                omega
              · intro hle
                have : fixed.val ≤ i.val := by omega
                scalar_tac
            · simp only [hnn, ↓reduceIte]; rw [WP.spec_ok]
              have hlt : repOp.val < 0 := by scalar_tac
              have hnot : ¬((fixed.val : ℤ) ≤ repOp.val) := by omega
              simp [hnot]
          refine ma_bind_wp hrep_step fun rep_cov hrep_cov => ?_
          refine ma_bind_wp (ma_mul_u128_wide_wp fixed stdDen) fun fix_sc hfix_sc => ?_
          refine ma_bind_wp (ma_add_u256_wp normAcc.neg fix_sc) fun o2 ho2 => ?_
          cases o2 with
          | none => rw [WP.spec_ok]
          | some neg_plus_fixed =>
            refine ma_bind_wp (ma_cmp_u256_wp normAcc.pos neg_plus_fixed) fun ro hro => ?_
            have hnb_step :
                (match ro with
                 | RatioOrdering.Less => ok true
                 | RatioOrdering.Equal => ok false
                 | RatioOrdering.Greater => ok false) ⦃ nb =>
                  nb = true ↔ normOpNum < (fixed.val : ℤ) * (stdDen.val : ℤ) ⦄ := by
              have hnpf_z : (u256Val neg_plus_fixed : ℤ) =
                  (u256Val normAcc.neg : ℤ) + (fixed.val : ℤ) * (stdDen.val : ℤ) := by
                have hfs : (u256Val fix_sc : ℤ) = (fixed.val : ℤ) * (stdDen.val : ℤ) := by
                  exact_mod_cast hfix_sc
                have hadd : (u256Val neg_plus_fixed : ℤ) =
                    (u256Val normAcc.neg : ℤ) + (u256Val fix_sc : ℤ) := by exact_mod_cast ho2
                linarith
              cases ro with
              | Less =>
                rw [WP.spec_ok]
                have hlt : (u256Val normAcc.pos : ℤ) < (u256Val neg_plus_fixed : ℤ) := by
                  exact_mod_cast hro
                simp; linarith
              | Equal =>
                rw [WP.spec_ok]
                have heq : (u256Val normAcc.pos : ℤ) = (u256Val neg_plus_fixed : ℤ) := by
                  exact_mod_cast hro
                simp; linarith
              | Greater =>
                rw [WP.spec_ok]
                have hgt : (u256Val neg_plus_fixed : ℤ) < (u256Val normAcc.pos : ℤ) := by
                  exact_mod_cast hro
                simp; linarith
            refine ma_bind_wp hnb_step fun norm_below hnorm_below => ?_
            have hmfc_step :
                (if rep_cov then ok norm_below else ok false) ⦃ mfc =>
                  mfc = true ↔
                    (fixed.val : ℤ) ≤ repOp.val ∧
                    normOpNum < (fixed.val : ℤ) * (stdDen.val : ℤ) ⦄ := by
              cases rep_cov with
              | true =>
                simp only [↓reduceIte]; rw [WP.spec_ok]
                have hrc := hrep_cov.mp rfl
                rw [hnorm_below]; simp [hrc]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]; rw [WP.spec_ok]
                have hnrc : ¬((fixed.val : ℤ) ≤ repOp.val) := fun h => by
                  have := hrep_cov.mpr h; cases this
                simp [hnrc]
            refine ma_bind_wp hmfc_step fun mfc hmfc => ?_
            by_cases ht : totalPrior = 0#u128
            · simp only [ht, ↓reduceIte]; rw [WP.spec_ok]
              exact {
                fixed_spec := by
                  simp only [hf_ne, ↓reduceIte]
                  exact ⟨rf, { num := nf_num, den := nf_den }, rfl, rfl,
                    hrf_den, hrf_cr, hrf_cop, hnf_den,
                    by rw [hnorm, hfden_z] at hnf_cr; exact hnf_cr, hnf_cop, hmfc⟩
                overall_spec := by simp
              }
            · simp only [ht, ↓reduceIte]
              have ht_pos : 0 < totalPrior.val := ma_u128_pos ht
              have ht_ne : totalPrior.val ≠ 0 := Nat.ne_of_gt ht_pos
              refine ma_bind_wp (ma_reduce_i128_wp repOp totalPrior) fun r1 hr1 => ?_
              cases r1 with
              | Err e => rw [WP.spec_ok]; exact hr1
              | Ok ro_val =>
                rcases hr1 with ⟨_, hro_den, hro_cr, hro_cop⟩
                refine ma_bind_wp (ma_checked_mul_u128_wp totalPrior stdDen) fun o3 ho3 => ?_
                cases o3 with
                | none => rw [WP.spec_ok]
                | some oden =>
                  refine ma_bind_wp (ma_reduce_signed_wp normAcc.pos normAcc.neg oden)
                    fun o4 ho4 => ?_
                  cases o4 with
                  | none => rw [WP.spec_ok]
                  | some p1 =>
                    rcases p1 with ⟨no_num, no_den⟩
                    rcases ho4 with ⟨_, hno_den, hno_cr, hno_cop⟩
                    have hoden_z : (oden.val : ℤ) =
                        (totalPrior.val : ℤ) * (stdDen.val : ℤ) := by exact_mod_cast ho3
                    exact (WP.spec_ok _).mpr {
                      fixed_spec := by
                        simp only [hf_ne, ↓reduceIte]
                        exact ⟨rf, { num := nf_num, den := nf_den }, rfl, rfl,
                          hrf_den, hrf_cr, hrf_cop, hnf_den,
                          by rw [hnorm, hfden_z] at hnf_cr; exact hnf_cr, hnf_cop, hmfc⟩
                      overall_spec := by
                        simp only [ht_ne, ↓reduceIte]
                        exact ⟨ro_val, { num := no_num, den := no_den }, rfl, rfl,
                          hro_den, hro_cr, hro_cop, hno_den,
                          by rw [hnorm, hoden_z] at hno_cr; exact hno_cr, hno_cop⟩
                    }

/-- Exact specification of a successful Ch. 49 Form I / Form II maintenance and
    depreciation adequacy audit. -/
structure MaintenanceAdequacyAuditSpec (input : KernelMaintenanceAdequacyInput)
    (out : KernelMaintenanceAdequacyAudit) : Prop where
  gross_pos : 0 < input.gross_revenues.val
  std_den_pos : 0 < input.standard_ratio_den.val
  std_le_one : input.standard_ratio_num.val ≤ input.standard_ratio_den.val
  com_sh_pos : 0 < input.common_shares.val
  upkeep_eq : out.actual_total_upkeep.val =
    input.maintenance_primary.val + input.maintenance_secondary.val +
      input.depreciation_charge.val
  aug_den_pos : 0 < out.actual_upkeep_to_gross.den.val
  aug_coprime : Nat.Coprime out.actual_upkeep_to_gross.num.val out.actual_upkeep_to_gross.den.val
  aug_eq : out.actual_upkeep_to_gross.num.val * input.gross_revenues.val =
    out.actual_total_upkeep.val * out.actual_upkeep_to_gross.den.val
  aom_den_pos : 0 < out.actual_operating_margin.den.val
  aom_coprime : Nat.Coprime out.actual_operating_margin.num.val.natAbs
    out.actual_operating_margin.den.val
  aom_eq : out.actual_operating_margin.num.val * (input.gross_revenues.val : ℤ) =
    input.reported_operating_income.val * (out.actual_operating_margin.den.val : ℤ)
  su_den_pos : 0 < out.standard_upkeep_required.den.val
  su_coprime : Nat.Coprime out.standard_upkeep_required.num.val
    out.standard_upkeep_required.den.val
  su_eq : out.standard_upkeep_required.num.val * input.standard_ratio_den.val =
    (input.gross_revenues.val * input.standard_ratio_num.val) *
      out.standard_upkeep_required.den.val
  mv_den_pos : 0 < out.maintenance_variance.den.val
  mv_coprime : Nat.Coprime out.maintenance_variance.num.val.natAbs out.maintenance_variance.den.val
  mv_eq : out.maintenance_variance.num.val * (input.standard_ratio_den.val : ℤ) =
    ((out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ)) *
      (out.maintenance_variance.den.val : ℤ)
  nop_den_pos : 0 < out.normalized_operating_income.den.val
  nop_coprime : Nat.Coprime out.normalized_operating_income.num.val.natAbs
    out.normalized_operating_income.den.val
  nop_eq : out.normalized_operating_income.num.val * (input.standard_ratio_den.val : ℤ) =
    (input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
      (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ)) *
      (out.normalized_operating_income.den.val : ℤ)
  nm_den_pos : 0 < out.normalized_operating_margin.den.val
  nm_coprime : Nat.Coprime out.normalized_operating_margin.num.val.natAbs
    out.normalized_operating_margin.den.val
  nm_eq : out.normalized_operating_margin.num.val *
      ((input.gross_revenues.val : ℤ) * (input.standard_ratio_den.val : ℤ)) =
    (input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
      (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ)) *
      (out.normalized_operating_margin.den.val : ℤ)
  rep_com_eq : out.reported_balance_for_common.val =
    input.reported_operating_income.val -
      ((input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ))
  ncom_den_pos : 0 < out.normalized_balance_for_common.den.val
  ncom_coprime : Nat.Coprime out.normalized_balance_for_common.num.val.natAbs
    out.normalized_balance_for_common.den.val
  ncom_eq : out.normalized_balance_for_common.num.val * (input.standard_ratio_den.val : ℤ) =
    (input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
      (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) -
      ((input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ)) *
        (input.standard_ratio_den.val : ℤ)) *
      (out.normalized_balance_for_common.den.val : ℤ)
  reps_den_pos : 0 < out.reported_common_eps.den.val
  reps_coprime : Nat.Coprime out.reported_common_eps.num.val.natAbs out.reported_common_eps.den.val
  reps_eq : out.reported_common_eps.num.val * (input.common_shares.val : ℤ) =
    out.reported_balance_for_common.val * (out.reported_common_eps.den.val : ℤ)
  neps_den_pos : 0 < out.normalized_common_eps.den.val
  neps_coprime : Nat.Coprime out.normalized_common_eps.num.val.natAbs
    out.normalized_common_eps.den.val
  neps_eq : out.normalized_common_eps.num.val *
      ((input.common_shares.val : ℤ) * (input.standard_ratio_den.val : ℤ)) =
    (input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
      (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) -
      ((input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ)) *
        (input.standard_ratio_den.val : ℤ)) *
      (out.normalized_common_eps.den.val : ℤ)
  cov_spec : CoverageOutputsSpec input.reported_operating_income.val
    (input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
      (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
      (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ))
    input.standard_ratio_den.val input.fixed_charges.val
    (input.fixed_charges.val + input.preferred_dividends.val)
    { reported_fixed := out.reported_fixed_charge_coverage
      normalized_fixed := out.normalized_fixed_charge_coverage
      reported_overall := out.reported_overall_coverage
      normalized_overall := out.normalized_overall_coverage
      manufactures_fixed_coverage := out.deferred_maintenance_manufactures_fixed_coverage }
  under_iff : out.under_maintained = true ↔ out.maintenance_variance.num.val < 0
  over_iff : out.over_maintained = true ↔ 0 < out.maintenance_variance.num.val
  masks_op_iff : out.deferred_maintenance_masks_operating_deficit = true ↔
    (0 ≤ input.reported_operating_income.val ∧ out.normalized_operating_income.num.val < 0)
  masks_com_iff : out.deferred_maintenance_masks_common_deficit = true ↔
    (0 ≤ out.reported_balance_for_common.val ∧ out.normalized_balance_for_common.num.val < 0)

/-- Full weakest-precondition specification and strict validation precedence
    for `evaluate_maintenance_adequacy`. -/
theorem evaluate_maintenance_adequacy_spec (input : KernelMaintenanceAdequacyInput) :
    maintenance_adequacy.evaluate_maintenance_adequacy input ⦃ res =>
      match res with
      | core.result.Result.Err MaintenanceAdequacyKernelError.ZeroGrossRevenues =>
        input.gross_revenues.val = 0
      | core.result.Result.Err MaintenanceAdequacyKernelError.ZeroStandardRatioDen =>
        0 < input.gross_revenues.val ∧ input.standard_ratio_den.val = 0
      | core.result.Result.Err MaintenanceAdequacyKernelError.StandardRatioExceedsOne =>
        0 < input.gross_revenues.val ∧ 0 < input.standard_ratio_den.val ∧
        input.standard_ratio_den.val < input.standard_ratio_num.val
      | core.result.Result.Err MaintenanceAdequacyKernelError.ZeroCommonShares =>
        0 < input.gross_revenues.val ∧ 0 < input.standard_ratio_den.val ∧
        input.standard_ratio_num.val ≤ input.standard_ratio_den.val ∧
        input.common_shares.val = 0
      | core.result.Result.Err MaintenanceAdequacyKernelError.Overflow =>
        0 < input.gross_revenues.val ∧ 0 < input.standard_ratio_den.val ∧
        input.standard_ratio_num.val ≤ input.standard_ratio_den.val ∧
        0 < input.common_shares.val
      | core.result.Result.Ok out =>
        MaintenanceAdequacyAuditSpec input out ⦄ := by
  unfold maintenance_adequacy.evaluate_maintenance_adequacy
  by_cases hg : input.gross_revenues = 0#u128
  · simp only [hg, ↓reduceIte]; rw [WP.spec_ok]; scalar_tac
  · simp only [hg, ↓reduceIte]
    have hg_pos : 0 < input.gross_revenues.val := ma_u128_pos hg
    by_cases hsd : input.standard_ratio_den = 0#u128
    · simp only [hsd, ↓reduceIte]; rw [WP.spec_ok]; exact ⟨hg_pos, by scalar_tac⟩
    · simp only [hsd, ↓reduceIte]
      have hsd_pos : 0 < input.standard_ratio_den.val := ma_u128_pos hsd
      by_cases hgt : input.standard_ratio_num > input.standard_ratio_den
      · simp only [hgt, ↓reduceIte]; rw [WP.spec_ok]
        exact ⟨hg_pos, hsd_pos, by scalar_tac⟩
      · simp only [hgt, ↓reduceIte]
        have hstd_le : input.standard_ratio_num.val ≤ input.standard_ratio_den.val := by scalar_tac
        by_cases hcsh : input.common_shares = 0#u128
        · simp only [hcsh, ↓reduceIte]; rw [WP.spec_ok]
          exact ⟨hg_pos, hsd_pos, hstd_le, by scalar_tac⟩
        · simp only [hcsh, ↓reduceIte]
          have hcsh_pos : 0 < input.common_shares.val := ma_u128_pos hcsh
          have hvalid : 0 < input.gross_revenues.val ∧ 0 < input.standard_ratio_den.val ∧
              input.standard_ratio_num.val ≤ input.standard_ratio_den.val ∧
              0 < input.common_shares.val := ⟨hg_pos, hsd_pos, hstd_le, hcsh_pos⟩
          refine ma_bind_wp
            (ma_checked_add_u128_wp input.maintenance_primary input.maintenance_secondary)
            fun o ho => ?_
          cases o with
          | none => rw [WP.spec_ok]; exact hvalid
          | some maint_sum =>
            refine ma_bind_wp (ma_checked_add_u128_wp maint_sum input.depreciation_charge)
              fun o1 ho1 => ?_
            cases o1 with
            | none => rw [WP.spec_ok]; exact hvalid
            | some actual_total =>
              have hupkeep : actual_total.val =
                  input.maintenance_primary.val + input.maintenance_secondary.val +
                    input.depreciation_charge.val := by omega
              refine ma_bind_wp (ma_u256_of_u128_wp actual_total) fun u hu => ?_
              refine ma_bind_wp (ma_reduce_u256_wp u input.gross_revenues) fun o2 ho2 => ?_
              cases o2 with
              | none => rw [WP.spec_ok]; exact hvalid
              | some p =>
                rcases p with ⟨aug_num, aug_den⟩
                rcases ho2 with ⟨_, haug_den, haug_cr, haug_cop⟩
                refine ma_bind_wp
                  (ma_reduce_i128_wp input.reported_operating_income input.gross_revenues)
                  fun r hr => ?_
                cases r with
                | Err e => rw [WP.spec_ok]; rw [hr]; exact hvalid
                | Ok aom =>
                  rcases hr with ⟨_, haom_den, haom_cr, haom_cop⟩
                  refine ma_bind_wp
                    (ma_mul_u128_wide_wp input.gross_revenues input.standard_ratio_num)
                    fun std_wide hstd_wide => ?_
                  refine ma_bind_wp (ma_reduce_u256_wp std_wide input.standard_ratio_den)
                    fun o3 ho3 => ?_
                  cases o3 with
                  | none => rw [WP.spec_ok]; exact hvalid
                  | some p1 =>
                    rcases p1 with ⟨su_num, su_den⟩
                    rcases ho3 with ⟨_, hsu_den, hsu_cr, hsu_cop⟩
                    refine ma_bind_wp
                      (ma_mul_u128_wide_wp actual_total input.standard_ratio_den)
                      fun act_sc hact_sc => ?_
                    refine ma_bind_wp
                      (ma_reduce_signed_wp act_sc std_wide input.standard_ratio_den)
                      fun o4 ho4 => ?_
                    cases o4 with
                    | none => rw [WP.spec_ok]; exact hvalid
                    | some p2 =>
                      rcases p2 with ⟨mv_num, mv_den⟩
                      rcases ho4 with ⟨_, hmv_den, hmv_cr, hmv_cop⟩
                      refine ma_bind_wp
                        (ma_scale_i128_acc_wp input.reported_operating_income
                          input.standard_ratio_den)
                        fun rep_sc hrep_sc => ?_
                      refine ma_bind_wp
                        (ma_acc_add_pos_sub_neg_wp rep_sc act_sc std_wide)
                        fun o5 ho5 => ?_
                      cases o5 with
                      | none => rw [WP.spec_ok]; exact hvalid
                      | some norm_op_acc =>
                        have hnorm_val :
                            (u256Val norm_op_acc.pos : ℤ) - (u256Val norm_op_acc.neg : ℤ) =
                              input.reported_operating_income.val *
                                (input.standard_ratio_den.val : ℤ) +
                              (actual_total.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
                              (input.gross_revenues.val : ℤ) *
                                (input.standard_ratio_num.val : ℤ) := by
                          have h1 : (u256Val act_sc : ℤ) =
                              (actual_total.val : ℤ) * (input.standard_ratio_den.val : ℤ) := by
                            exact_mod_cast hact_sc
                          have h2 : (u256Val std_wide : ℤ) =
                              (input.gross_revenues.val : ℤ) *
                                (input.standard_ratio_num.val : ℤ) := by
                            exact_mod_cast hstd_wide
                          linarith
                        refine ma_bind_wp
                          (ma_reduce_signed_wp norm_op_acc.pos norm_op_acc.neg
                            input.standard_ratio_den) fun o6 ho6 => ?_
                        cases o6 with
                        | none => rw [WP.spec_ok]; exact hvalid
                        | some p3 =>
                          rcases p3 with ⟨nop_num, nop_den⟩
                          rcases ho6 with ⟨_, hnop_den, hnop_cr, hnop_cop⟩
                          refine ma_bind_wp
                            (ma_checked_mul_u128_wp input.gross_revenues input.standard_ratio_den)
                            fun o7 ho7 => ?_
                          cases o7 with
                          | none => rw [WP.spec_ok]; exact hvalid
                          | some margin_den =>
                            refine ma_bind_wp
                              (ma_reduce_signed_wp norm_op_acc.pos norm_op_acc.neg margin_den)
                              fun o8 ho8 => ?_
                            cases o8 with
                            | none => rw [WP.spec_ok]; exact hvalid
                            | some p4 =>
                              rcases p4 with ⟨nm_num, nm_den⟩
                              rcases ho8 with ⟨_, hnm_den, hnm_cr, hnm_cop⟩
                              refine ma_bind_wp
                                (ma_checked_add_u128_wp input.fixed_charges
                                  input.preferred_dividends) fun o9 ho9 => ?_
                              cases o9 with
                              | none => rw [WP.spec_ok]; exact hvalid
                              | some total_prior =>
                                refine ma_bind_wp
                                  (ma_checked_sub_i128_u128_wp input.reported_operating_income
                                    total_prior) fun o10 ho10 => ?_
                                cases o10 with
                                | none => rw [WP.spec_ok]; exact hvalid
                                | some rep_com =>
                                  refine ma_bind_wp
                                    (ma_mul_u128_wide_wp total_prior input.standard_ratio_den)
                                    fun prior_sc hprior_sc => ?_
                                  refine ma_bind_wp
                                    (ma_add_u256_wp norm_op_acc.neg prior_sc)
                                    fun o11 ho11 => ?_
                                  cases o11 with
                                  | none => rw [WP.spec_ok]; exact hvalid
                                  | some norm_com_neg =>
                                    have hnc_val :
                                        (u256Val norm_op_acc.pos : ℤ) -
                                          (u256Val norm_com_neg : ℤ) =
                                        input.reported_operating_income.val *
                                          (input.standard_ratio_den.val : ℤ) +
                                        (actual_total.val : ℤ) *
                                          (input.standard_ratio_den.val : ℤ) -
                                        (input.gross_revenues.val : ℤ) *
                                          (input.standard_ratio_num.val : ℤ) -
                                        ((input.fixed_charges.val : ℤ) +
                                          (input.preferred_dividends.val : ℤ)) *
                                          (input.standard_ratio_den.val : ℤ) := by
                                      have hadd : (u256Val norm_com_neg : ℤ) =
                                          (u256Val norm_op_acc.neg : ℤ) + (u256Val prior_sc : ℤ) :=
                                        by exact_mod_cast ho11
                                      have hps : (u256Val prior_sc : ℤ) =
                                          (total_prior.val : ℤ) *
                                            (input.standard_ratio_den.val : ℤ) := by
                                        exact_mod_cast hprior_sc
                                      have htp : (total_prior.val : ℤ) =
                                          (input.fixed_charges.val : ℤ) +
                                            (input.preferred_dividends.val : ℤ) := by
                                        exact_mod_cast ho9
                                      rw [htp] at hps; linarith
                                    refine ma_bind_wp
                                      (ma_reduce_signed_wp norm_op_acc.pos norm_com_neg
                                        input.standard_ratio_den) fun o12 ho12 => ?_
                                    cases o12 with
                                    | none => rw [WP.spec_ok]; exact hvalid
                                    | some p5 =>
                                      rcases p5 with ⟨nc_num, nc_den⟩
                                      rcases ho12 with ⟨_, hnc_den, hnc_cr, hnc_cop⟩
                                      refine ma_bind_wp
                                        (ma_reduce_i128_wp rep_com input.common_shares)
                                        fun r1 hr1 => ?_
                                      cases r1 with
                                      | Err e => rw [WP.spec_ok]; rw [hr1]; exact hvalid
                                      | Ok reps =>
                                        rcases hr1 with ⟨_, hreps_den, hreps_cr, hreps_cop⟩
                                        refine ma_bind_wp
                                          (ma_checked_mul_u128_wp input.common_shares
                                            input.standard_ratio_den) fun o13 ho13 => ?_
                                        cases o13 with
                                        | none => rw [WP.spec_ok]; exact hvalid
                                        | some eps_den =>
                                          refine ma_bind_wp
                                            (ma_reduce_signed_wp norm_op_acc.pos norm_com_neg
                                              eps_den) fun o14 ho14 => ?_
                                          cases o14 with
                                          | none => rw [WP.spec_ok]; exact hvalid
                                          | some p6 =>
                                            rcases p6 with ⟨neps_num, neps_den⟩
                                            rcases ho14 with ⟨_, hneps_den, hneps_cr, hneps_cop⟩
                                            refine ma_bind_wp
                                              (ma_compute_coverage_wp
                                                input.reported_operating_income norm_op_acc _
                                                hnorm_val input.standard_ratio_den
                                                input.fixed_charges total_prior) fun r2 hr2 => ?_
                                            cases r2 with
                                            | Err e => rw [WP.spec_ok]; rw [hr2]; exact hvalid
                                            | Ok cov =>
                                              have hmd_step :
                                                  (if input.reported_operating_income ≥ 0#i128
                                                   then ok (decide (nop_num < 0#i128))
                                                   else ok false) ⦃ b =>
                                                    b = true ↔
                                                      0 ≤ input.reported_operating_income.val ∧
                                                      nop_num.val < 0 ⦄ := by
                                                by_cases hnn :
                                                    input.reported_operating_income ≥ 0#i128
                                                · simp only [hnn, ↓reduceIte]; rw [WP.spec_ok]
                                                  have hnn' :
                                                      0 ≤ input.reported_operating_income.val := by
                                                    scalar_tac
                                                  simp only [decide_eq_true_eq, hnn', true_and]
                                                  constructor <;> intro h <;> scalar_tac
                                                · simp only [hnn, ↓reduceIte]; rw [WP.spec_ok]
                                                  have hlt :
                                                      ¬(0 ≤ input.reported_operating_income.val) :=
                                                    by scalar_tac
                                                  simp [hlt]
                                              refine ma_bind_wp hmd_step fun mop hmop => ?_
                                              have hmv_eq : mv_num.val *
                                                  (input.standard_ratio_den.val : ℤ) =
                                                  ((actual_total.val : ℤ) *
                                                    (input.standard_ratio_den.val : ℤ) -
                                                    (input.gross_revenues.val : ℤ) *
                                                      (input.standard_ratio_num.val : ℤ)) *
                                                    (mv_den.val : ℤ) := by
                                                have h1 : (u256Val act_sc : ℤ) =
                                                    (actual_total.val : ℤ) *
                                                      (input.standard_ratio_den.val : ℤ) := by
                                                  exact_mod_cast hact_sc
                                                have h2 : (u256Val std_wide : ℤ) =
                                                    (input.gross_revenues.val : ℤ) *
                                                      (input.standard_ratio_num.val : ℤ) := by
                                                  exact_mod_cast hstd_wide
                                                rw [h1, h2] at hmv_cr; exact hmv_cr
                                              have hmd_z : (margin_den.val : ℤ) =
                                                  (input.gross_revenues.val : ℤ) *
                                                    (input.standard_ratio_den.val : ℤ) := by
                                                exact_mod_cast ho7
                                              have hed_z : (eps_den.val : ℤ) =
                                                  (input.common_shares.val : ℤ) *
                                                    (input.standard_ratio_den.val : ℤ) := by
                                                exact_mod_cast ho13
                                              have hrc_eq : rep_com.val =
                                                  input.reported_operating_income.val -
                                                    ((input.fixed_charges.val : ℤ) +
                                                      (input.preferred_dividends.val : ℤ)) := by
                                                have htp : (total_prior.val : ℤ) =
                                                    (input.fixed_charges.val : ℤ) +
                                                      (input.preferred_dividends.val : ℤ) := by
                                                  exact_mod_cast ho9
                                                omega
                                              by_cases hrc_nn : rep_com ≥ 0#i128
                                              · simp only [hrc_nn, ↓reduceIte]; rw [WP.spec_ok]
                                                have hrc_nn' : 0 ≤ rep_com.val := by scalar_tac
                                                exact {
                                                  gross_pos := hg_pos
                                                  std_den_pos := hsd_pos
                                                  std_le_one := hstd_le
                                                  com_sh_pos := hcsh_pos
                                                  upkeep_eq := hupkeep
                                                  aug_den_pos := haug_den
                                                  aug_coprime := haug_cop
                                                  aug_eq := by rw [hu] at haug_cr; exact haug_cr
                                                  aom_den_pos := haom_den
                                                  aom_coprime := haom_cop
                                                  aom_eq := haom_cr
                                                  su_den_pos := hsu_den
                                                  su_coprime := hsu_cop
                                                  su_eq := by
                                                    rw [hstd_wide] at hsu_cr; exact hsu_cr
                                                  mv_den_pos := hmv_den
                                                  mv_coprime := hmv_cop
                                                  mv_eq := hmv_eq
                                                  nop_den_pos := hnop_den
                                                  nop_coprime := hnop_cop
                                                  nop_eq := by
                                                    rw [hnorm_val] at hnop_cr; exact hnop_cr
                                                  nm_den_pos := hnm_den
                                                  nm_coprime := hnm_cop
                                                  nm_eq := by
                                                    rw [hnorm_val, hmd_z] at hnm_cr; exact hnm_cr
                                                  rep_com_eq := hrc_eq
                                                  ncom_den_pos := hnc_den
                                                  ncom_coprime := hnc_cop
                                                  ncom_eq := by
                                                    rw [hnc_val] at hnc_cr; exact hnc_cr
                                                  reps_den_pos := hreps_den
                                                  reps_coprime := hreps_cop
                                                  reps_eq := hreps_cr
                                                  neps_den_pos := hneps_den
                                                  neps_coprime := hneps_cop
                                                  neps_eq := by
                                                    rw [hnc_val, hed_z] at hneps_cr; exact hneps_cr
                                                  cov_spec := by rw [← ho9]; exact hr2
                                                  under_iff := by
                                                    simp only [decide_eq_true_eq]
                                                    constructor <;> intro h <;> scalar_tac
                                                  over_iff := by
                                                    simp only [decide_eq_true_eq]
                                                    constructor <;> intro h <;> scalar_tac
                                                  masks_op_iff := hmop
                                                  masks_com_iff := by
                                                    simp only [decide_eq_true_eq, hrc_nn', true_and]
                                                    constructor <;> intro h <;> scalar_tac
                                                }
                                              · simp only [hrc_nn, ↓reduceIte]; rw [WP.spec_ok]
                                                have hrc_lt : ¬(0 ≤ rep_com.val) := by scalar_tac
                                                exact {
                                                  gross_pos := hg_pos
                                                  std_den_pos := hsd_pos
                                                  std_le_one := hstd_le
                                                  com_sh_pos := hcsh_pos
                                                  upkeep_eq := hupkeep
                                                  aug_den_pos := haug_den
                                                  aug_coprime := haug_cop
                                                  aug_eq := by rw [hu] at haug_cr; exact haug_cr
                                                  aom_den_pos := haom_den
                                                  aom_coprime := haom_cop
                                                  aom_eq := haom_cr
                                                  su_den_pos := hsu_den
                                                  su_coprime := hsu_cop
                                                  su_eq := by
                                                    rw [hstd_wide] at hsu_cr; exact hsu_cr
                                                  mv_den_pos := hmv_den
                                                  mv_coprime := hmv_cop
                                                  mv_eq := hmv_eq
                                                  nop_den_pos := hnop_den
                                                  nop_coprime := hnop_cop
                                                  nop_eq := by
                                                    rw [hnorm_val] at hnop_cr; exact hnop_cr
                                                  nm_den_pos := hnm_den
                                                  nm_coprime := hnm_cop
                                                  nm_eq := by
                                                    rw [hnorm_val, hmd_z] at hnm_cr; exact hnm_cr
                                                  rep_com_eq := hrc_eq
                                                  ncom_den_pos := hnc_den
                                                  ncom_coprime := hnc_cop
                                                  ncom_eq := by
                                                    rw [hnc_val] at hnc_cr; exact hnc_cr
                                                  reps_den_pos := hreps_den
                                                  reps_coprime := hreps_cop
                                                  reps_eq := hreps_cr
                                                  neps_den_pos := hneps_den
                                                  neps_coprime := hneps_cop
                                                  neps_eq := by
                                                    rw [hnc_val, hed_z] at hneps_cr; exact hneps_cr
                                                  cov_spec := by rw [← ho9]; exact hr2
                                                  under_iff := by
                                                    simp only [decide_eq_true_eq]
                                                    constructor <;> intro h <;> scalar_tac
                                                  over_iff := by
                                                    simp only [decide_eq_true_eq]
                                                    constructor <;> intro h <;> scalar_tac
                                                  masks_op_iff := hmop
                                                  masks_com_iff := by simp [hrc_lt]
                                                }

private def maRatU (r : RationalU128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)
private def maRatI (r : RationalI128) : ℚ := (r.num.val : ℚ) / (r.den.val : ℚ)

private theorem maRatU_eq {r : RationalU128} {num den : ℕ}
    (hr : 0 < r.den.val) (hd : 0 < den) (hcr : r.num.val * den = num * r.den.val) :
    maRatU r = (num : ℚ) / (den : ℚ) := by
  unfold maRatU
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have h2 : (den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcr

private theorem maRatI_eq {r : RationalI128} {num den : ℤ}
    (hr : 0 < r.den.val) (hd : (0 : ℤ) < den) (hcr : r.num.val * den = num * (r.den.val : ℤ)) :
    maRatI r = (num : ℚ) / (den : ℚ) := by
  unfold maRatI
  have h1 : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have h2 : (den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast hcr

private theorem ma_rat_formulas {input : KernelMaintenanceAdequacyInput}
    {out : KernelMaintenanceAdequacyAudit}
    (hs : MaintenanceAdequacyAuditSpec input out) :
    maRatU out.actual_upkeep_to_gross =
      (out.actual_total_upkeep.val : ℚ) / (input.gross_revenues.val : ℚ) ∧
    maRatI out.actual_operating_margin =
      (input.reported_operating_income.val : ℚ) / (input.gross_revenues.val : ℚ) ∧
    maRatU out.standard_upkeep_required =
      (input.gross_revenues.val : ℚ) * (input.standard_ratio_num.val : ℚ) /
        (input.standard_ratio_den.val : ℚ) ∧
    maRatI out.maintenance_variance =
      (out.actual_total_upkeep.val : ℚ) - maRatU out.standard_upkeep_required ∧
    maRatI out.normalized_operating_income =
      (input.reported_operating_income.val : ℚ) + maRatI out.maintenance_variance ∧
    maRatI out.normalized_operating_margin =
      maRatI out.normalized_operating_income / (input.gross_revenues.val : ℚ) ∧
    maRatI out.normalized_balance_for_common =
      maRatI out.normalized_operating_income -
        ((input.fixed_charges.val : ℚ) + (input.preferred_dividends.val : ℚ)) ∧
    maRatI out.reported_common_eps =
      (out.reported_balance_for_common.val : ℚ) / (input.common_shares.val : ℚ) ∧
    maRatI out.normalized_common_eps =
      maRatI out.normalized_balance_for_common / (input.common_shares.val : ℚ) := by
  have hg_z : (0 : ℤ) < (input.gross_revenues.val : ℤ) := by exact_mod_cast hs.gross_pos
  have hsd_z : (0 : ℤ) < (input.standard_ratio_den.val : ℤ) := by exact_mod_cast hs.std_den_pos
  have hcs_z : (0 : ℤ) < (input.common_shares.val : ℤ) := by exact_mod_cast hs.com_sh_pos
  have hmd_z : (0 : ℤ) < (input.gross_revenues.val : ℤ) * (input.standard_ratio_den.val : ℤ) := by
    positivity
  have hed_z : (0 : ℤ) < (input.common_shares.val : ℤ) * (input.standard_ratio_den.val : ℤ) := by
    positivity
  have haug : maRatU out.actual_upkeep_to_gross =
      (out.actual_total_upkeep.val : ℚ) / (input.gross_revenues.val : ℚ) :=
    maRatU_eq hs.aug_den_pos hs.gross_pos hs.aug_eq
  have haom : maRatI out.actual_operating_margin =
      (input.reported_operating_income.val : ℚ) / (input.gross_revenues.val : ℚ) :=
    maRatI_eq hs.aom_den_pos hg_z hs.aom_eq
  have hsu : maRatU out.standard_upkeep_required =
      (input.gross_revenues.val : ℚ) * (input.standard_ratio_num.val : ℚ) /
        (input.standard_ratio_den.val : ℚ) := by
    have h := maRatU_eq hs.su_den_pos hs.std_den_pos hs.su_eq
    rw [h]; push_cast; ring
  have hmv := maRatI_eq hs.mv_den_pos hsd_z hs.mv_eq
  have hnop := maRatI_eq hs.nop_den_pos hsd_z hs.nop_eq
  have hnm := maRatI_eq hs.nm_den_pos hmd_z hs.nm_eq
  have hncom := maRatI_eq hs.ncom_den_pos hsd_z hs.ncom_eq
  have hreps := maRatI_eq hs.reps_den_pos hcs_z hs.reps_eq
  have hneps := maRatI_eq hs.neps_den_pos hed_z hs.neps_eq
  have hg_q : (input.gross_revenues.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs.gross_pos)
  have hsd_q : (input.standard_ratio_den.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hs.std_den_pos)
  have hcs_q : (input.common_shares.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs.com_sh_pos)
  refine ⟨haug, haom, hsu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmv, hsu]; push_cast; field_simp [hsd_q]
  · rw [hnop, hmv]; push_cast; field_simp [hsd_q]; ring
  · rw [hnm, hnop]; push_cast; field_simp [hg_q, hsd_q]
  · rw [hncom, hnop]; push_cast; field_simp [hsd_q]
  · rw [hreps]; push_cast; rfl
  · rw [hneps, hncom]; push_cast; field_simp [hcs_q, hsd_q]

/-- Fundamental Form I / Form II conservation and margin identity:
    `normalized_operating_margin + standard_ratio = actual_operating_margin + actual_upkeep_to_gross`,
    together with exact operating, common-balance, and per-share bridges. -/
theorem maintenance_adequacy_conservation_and_margin_identity
    (input : KernelMaintenanceAdequacyInput) (out : KernelMaintenanceAdequacyAudit)
    (hs : MaintenanceAdequacyAuditSpec input out) :
    maRatI out.normalized_operating_margin +
      (input.standard_ratio_num.val : ℚ) / (input.standard_ratio_den.val : ℚ) =
      maRatI out.actual_operating_margin + maRatU out.actual_upkeep_to_gross ∧
    maRatI out.normalized_operating_income - (input.reported_operating_income.val : ℚ) =
      maRatI out.maintenance_variance ∧
    maRatI out.normalized_balance_for_common - (out.reported_balance_for_common.val : ℚ) =
      maRatI out.maintenance_variance ∧
    (maRatI out.normalized_common_eps - maRatI out.reported_common_eps) *
      (input.common_shares.val : ℚ) = maRatI out.maintenance_variance := by
  have hf := ma_rat_formulas hs
  have hg_q : (input.gross_revenues.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs.gross_pos)
  have hsd_q : (input.standard_ratio_den.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hs.std_den_pos)
  have hcs_q : (input.common_shares.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs.com_sh_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf.2.2.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.1, hf.2.2.1, hf.2.1, hf.1]
    field_simp [hg_q, hsd_q]; ring
  · linarith [hf.2.2.2.2.1]
  · have hrc : (out.reported_balance_for_common.val : ℚ) =
        (input.reported_operating_income.val : ℚ) -
          ((input.fixed_charges.val : ℚ) + (input.preferred_dividends.val : ℚ)) := by
      exact_mod_cast hs.rep_com_eq
    linarith [hf.2.2.2.2.2.2.1, hf.2.2.2.2.1]
  · rw [hf.2.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.2.1]
    have hrc : (out.reported_balance_for_common.val : ℚ) =
        (input.reported_operating_income.val : ℚ) -
          ((input.fixed_charges.val : ℚ) + (input.preferred_dividends.val : ℚ)) := by
      exact_mod_cast hs.rep_com_eq
    rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.1, hrc]
    field_simp [hcs_q]; ring

/-- Under-maintenance vs. over-maintenance trichotomy and direction law. -/
theorem maintenance_adequacy_under_over_trichotomy
    (input : KernelMaintenanceAdequacyInput) (out : KernelMaintenanceAdequacyAudit)
    (hs : MaintenanceAdequacyAuditSpec input out) :
    ¬(out.under_maintained = true ∧ out.over_maintained = true) ∧
    (out.under_maintained = true ↔
      maRatU out.actual_upkeep_to_gross <
        (input.standard_ratio_num.val : ℚ) / (input.standard_ratio_den.val : ℚ)) ∧
    (out.under_maintained = true ↔
      maRatI out.normalized_operating_income < (input.reported_operating_income.val : ℚ)) ∧
    (out.over_maintained = true ↔
      (input.standard_ratio_num.val : ℚ) / (input.standard_ratio_den.val : ℚ) <
        maRatU out.actual_upkeep_to_gross) ∧
    (out.over_maintained = true ↔
      (input.reported_operating_income.val : ℚ) < maRatI out.normalized_operating_income) := by
  have hf := ma_rat_formulas hs
  have hmv_lt : out.maintenance_variance.num.val < 0 ↔ maRatI out.maintenance_variance < 0 := by
    unfold maRatI
    have hd : (0 : ℚ) < (out.maintenance_variance.den.val : ℚ) := by
      exact_mod_cast hs.mv_den_pos
    constructor
    · intro h
      have hn : (out.maintenance_variance.num.val : ℚ) < 0 := by exact_mod_cast h
      exact (div_lt_iff₀ hd).mpr (by linarith)
    · intro h
      have hq : (out.maintenance_variance.num.val : ℚ) < 0 := by
        by_contra hge; push Not at hge; linarith [div_nonneg hge (le_of_lt hd)]
      exact_mod_cast hq
  have hmv_gt : 0 < out.maintenance_variance.num.val ↔ 0 < maRatI out.maintenance_variance := by
    unfold maRatI
    have hd : (0 : ℚ) < (out.maintenance_variance.den.val : ℚ) := by
      exact_mod_cast hs.mv_den_pos
    constructor
    · intro h; exact div_pos (by exact_mod_cast h) hd
    · intro h
      have hq : 0 < (out.maintenance_variance.num.val : ℚ) := by
        by_contra hle; push Not at hle; linarith [div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hd)]
      exact_mod_cast hq
  have hg_pos_q : (0 : ℚ) < (input.gross_revenues.val : ℚ) := by exact_mod_cast hs.gross_pos
  have hmv_ratio : maRatI out.maintenance_variance =
      (maRatU out.actual_upkeep_to_gross -
        (input.standard_ratio_num.val : ℚ) / (input.standard_ratio_den.val : ℚ)) *
      (input.gross_revenues.val : ℚ) := by
    rw [hf.2.2.2.1, hf.2.2.1, hf.1]
    have hg_ne : (input.gross_revenues.val : ℚ) ≠ 0 := ne_of_gt hg_pos_q
    field_simp [hg_ne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hu, ho⟩
    rw [hs.under_iff] at hu; rw [hs.over_iff] at ho; omega
  · rw [hs.under_iff, hmv_lt, hmv_ratio]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hs.under_iff, hmv_lt, hf.2.2.2.2.1]; constructor <;> intro h <;> linarith
  · rw [hs.over_iff, hmv_gt, hmv_ratio]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hs.over_iff, hmv_gt, hf.2.2.2.2.1]; constructor <;> intro h <;> linarith

/-- Maintenance-gaming invariance law (Ch. 49): cutting maintenance or
    depreciation by any delta while raising reported operating income by the
    same delta leaves normalized operating income, normalized margin,
    normalized common balance, normalized common EPS, and normalized fixed and
    overall coverage ratios identically invariant. -/
theorem maintenance_adequacy_gaming_invariance_law
    (i1 i2 : KernelMaintenanceAdequacyInput)
    (o1 o2 : KernelMaintenanceAdequacyAudit)
    (h1 : MaintenanceAdequacyAuditSpec i1 o1)
    (h2 : MaintenanceAdequacyAuditSpec i2 o2)
    (hg : i1.gross_revenues = i2.gross_revenues)
    (hf_eq : i1.fixed_charges = i2.fixed_charges)
    (hp_eq : i1.preferred_dividends = i2.preferred_dividends)
    (hcs : i1.common_shares = i2.common_shares)
    (hsn : i1.standard_ratio_num = i2.standard_ratio_num)
    (hsd : i1.standard_ratio_den = i2.standard_ratio_den)
    (hshift : i1.reported_operating_income.val + (o1.actual_total_upkeep.val : ℤ) =
      i2.reported_operating_income.val + (o2.actual_total_upkeep.val : ℤ)) :
    maRatI o1.normalized_operating_income = maRatI o2.normalized_operating_income ∧
    maRatI o1.normalized_operating_margin = maRatI o2.normalized_operating_margin ∧
    maRatI o1.normalized_balance_for_common = maRatI o2.normalized_balance_for_common ∧
    maRatI o1.normalized_common_eps = maRatI o2.normalized_common_eps ∧
    (∀ nf1 nf2, o1.normalized_fixed_charge_coverage = some nf1 →
      o2.normalized_fixed_charge_coverage = some nf2 → maRatI nf1 = maRatI nf2) ∧
    (∀ no1 no2, o1.normalized_overall_coverage = some no1 →
      o2.normalized_overall_coverage = some no2 → maRatI no1 = maRatI no2) := by
  rcases ma_rat_formulas h1 with ⟨_, _, hsu1, hmv1, hnop1, hnm1, hnc1, _, hneps1⟩
  rcases ma_rat_formulas h2 with ⟨_, _, hsu2, hmv2, hnop2, hnm2, hnc2, _, hneps2⟩
  have hshift_q : (i1.reported_operating_income.val : ℚ) + (o1.actual_total_upkeep.val : ℚ) =
      (i2.reported_operating_income.val : ℚ) + (o2.actual_total_upkeep.val : ℚ) := by
    exact_mod_cast hshift
  have hnop_eq : maRatI o1.normalized_operating_income = maRatI o2.normalized_operating_income := by
    rw [hnop1, hmv1, hsu1, hnop2, hmv2, hsu2, hg, hsn, hsd]
    linarith
  have hnm_eq : maRatI o1.normalized_operating_margin = maRatI o2.normalized_operating_margin := by
    rw [hnm1, hnm2, hnop_eq, hg]
  have hnc_eq : maRatI o1.normalized_balance_for_common =
      maRatI o2.normalized_balance_for_common := by
    rw [hnc1, hnc2, hnop_eq, hf_eq, hp_eq]
  have hneps_eq : maRatI o1.normalized_common_eps = maRatI o2.normalized_common_eps := by
    rw [hneps1, hneps2, hnc_eq, hcs]
  have hnorm_num_eq :
      i1.reported_operating_income.val * (i1.standard_ratio_den.val : ℤ) +
        (o1.actual_total_upkeep.val : ℤ) * (i1.standard_ratio_den.val : ℤ) -
        (i1.gross_revenues.val : ℤ) * (i1.standard_ratio_num.val : ℤ) =
      i2.reported_operating_income.val * (i2.standard_ratio_den.val : ℤ) +
        (o2.actual_total_upkeep.val : ℤ) * (i2.standard_ratio_den.val : ℤ) -
        (i2.gross_revenues.val : ℤ) * (i2.standard_ratio_num.val : ℤ) := by
    rw [hg, hsn, hsd]; nlinarith
  refine ⟨hnop_eq, hnm_eq, hnc_eq, hneps_eq, ?_, ?_⟩
  · intro nf1 nf2 hnf1 hnf2
    have hcs1 := h1.cov_spec.fixed_spec
    have hcs2 := h2.cov_spec.fixed_spec
    by_cases hfz : i1.fixed_charges.val = 0
    · simp only [hfz, ↓reduceIte] at hcs1; rw [hcs1.2.1] at hnf1; cases hnf1
    · have hfz2 : i2.fixed_charges.val ≠ 0 := by rw [← hf_eq]; exact hfz
      simp only [hfz, ↓reduceIte] at hcs1
      simp only [hfz2, ↓reduceIte] at hcs2
      rcases hcs1 with ⟨_, nf1', _, hnf1', _, _, _, hden1, hcr1, _, _⟩
      rcases hcs2 with ⟨_, nf2', _, hnf2', _, _, _, hden2, hcr2, _, _⟩
      rw [hnf1'] at hnf1; injection hnf1 with heq1; subst heq1
      rw [hnf2'] at hnf2; injection hnf2 with heq2; subst heq2
      have hfd1 : (0 : ℤ) < (i1.fixed_charges.val : ℤ) * (i1.standard_ratio_den.val : ℤ) := by
        have : 0 < i1.fixed_charges.val := Nat.pos_of_ne_zero hfz
        have := h1.std_den_pos; positivity
      have hfd2 : (0 : ℤ) < (i2.fixed_charges.val : ℤ) * (i2.standard_ratio_den.val : ℤ) := by
        rw [← hf_eq, ← hsd]; exact hfd1
      rw [maRatI_eq hden1 hfd1 hcr1, maRatI_eq hden2 hfd2 hcr2, hnorm_num_eq, hf_eq, hsd]
  · intro no1 no2 hno1 hno2
    have hcs1 := h1.cov_spec.overall_spec
    have hcs2 := h2.cov_spec.overall_spec
    by_cases htz : i1.fixed_charges.val + i1.preferred_dividends.val = 0
    · simp only [htz, ↓reduceIte] at hcs1; rw [hcs1.2] at hno1; cases hno1
    · have htz2 : i2.fixed_charges.val + i2.preferred_dividends.val ≠ 0 := by
        rw [← hf_eq, ← hp_eq]; exact htz
      simp only [htz, ↓reduceIte] at hcs1
      simp only [htz2, ↓reduceIte] at hcs2
      rcases hcs1 with ⟨_, no1', _, hno1', _, _, _, hden1, hcr1, _⟩
      rcases hcs2 with ⟨_, no2', _, hno2', _, _, _, hden2, hcr2, _⟩
      rw [hno1'] at hno1; injection hno1 with heq1; subst heq1
      rw [hno2'] at hno2; injection hno2 with heq2; subst heq2
      have hod1 : (0 : ℤ) <
          ((i1.fixed_charges.val + i1.preferred_dividends.val : ℕ) : ℤ) *
            (i1.standard_ratio_den.val : ℤ) := by
        have : 0 < i1.fixed_charges.val + i1.preferred_dividends.val := Nat.pos_of_ne_zero htz
        have := h1.std_den_pos; positivity
      have hod2 : (0 : ℤ) <
          ((i2.fixed_charges.val + i2.preferred_dividends.val : ℕ) : ℤ) *
            (i2.standard_ratio_den.val : ℤ) := by
        rw [← hf_eq, ← hp_eq, ← hsd]; exact hod1
      rw [maRatI_eq hden1 hod1 hcr1, maRatI_eq hden2 hod2 hcr2, hnorm_num_eq, hf_eq, hp_eq, hsd]

/-- Coverage compression under deferred maintenance and Form I / Form II
    overall-basis dominance (`normalized_overall_coverage ≤ normalized_fixed_charge_coverage`
    for non-negative normalized operating income). -/
theorem maintenance_adequacy_coverage_compression_and_overall_waterfall
    (input : KernelMaintenanceAdequacyInput) (out : KernelMaintenanceAdequacyAudit)
    (hs : MaintenanceAdequacyAuditSpec input out) :
    (out.under_maintained = true →
      (∀ rf nf, out.reported_fixed_charge_coverage = some rf →
        out.normalized_fixed_charge_coverage = some nf → maRatI nf < maRatI rf) ∧
      (∀ ro no, out.reported_overall_coverage = some ro →
        out.normalized_overall_coverage = some no → maRatI no < maRatI ro)) ∧
    (0 ≤ maRatI out.normalized_operating_income →
      ∀ nf no, out.normalized_fixed_charge_coverage = some nf →
        out.normalized_overall_coverage = some no → maRatI no ≤ maRatI nf) := by
  have hsd_q : (0 : ℚ) < (input.standard_ratio_den.val : ℚ) := by exact_mod_cast hs.std_den_pos
  have hsd_ne : (input.standard_ratio_den.val : ℚ) ≠ 0 := ne_of_gt hsd_q
  have hf := ma_rat_formulas hs
  have hnop_raw : maRatI out.normalized_operating_income =
      ((input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
        (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
        (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) : ℤ) : ℚ) /
        (input.standard_ratio_den.val : ℚ) :=
    maRatI_eq hs.nop_den_pos (by exact_mod_cast hs.std_den_pos) hs.nop_eq
  refine ⟨?_, ?_⟩
  · intro hunder
    have hnop_lt : maRatI out.normalized_operating_income <
        (input.reported_operating_income.val : ℚ) :=
      (maintenance_adequacy_under_over_trichotomy input out hs).2.2.1.mp hunder
    refine ⟨?_, ?_⟩
    · intro rf nf hrf hnf
      have hcs := hs.cov_spec.fixed_spec
      by_cases hfz : input.fixed_charges.val = 0
      · simp only [hfz, ↓reduceIte] at hcs; rw [hcs.1] at hrf; cases hrf
      · simp only [hfz, ↓reduceIte] at hcs
        rcases hcs with ⟨rf', nf', hrf', hnf', hrf_d, hrf_cr, _, hnf_d, hnf_cr, _, _⟩
        rw [hrf'] at hrf; injection hrf with e1; cases e1
        rw [hnf'] at hnf; injection hnf with e2; cases e2
        have hfp : 0 < input.fixed_charges.val := Nat.pos_of_ne_zero hfz
        have hf_z : (0 : ℤ) < (input.fixed_charges.val : ℤ) := by exact_mod_cast hfp
        have hfd_z : (0 : ℤ) < (input.fixed_charges.val : ℤ) *
            (input.standard_ratio_den.val : ℤ) := by
          have := hs.std_den_pos; positivity
        have hrf_q := maRatI_eq hrf_d hf_z hrf_cr
        have hnf_q := maRatI_eq hnf_d hfd_z hnf_cr
        have hnf_div : maRatI nf = maRatI out.normalized_operating_income /
            (input.fixed_charges.val : ℚ) := by
          rw [hnf_q, hnop_raw]; push_cast
          have hf_ne : (input.fixed_charges.val : ℚ) ≠ 0 := by exact_mod_cast hfz
          field_simp [hf_ne, hsd_ne]
        rw [hnf_div, hrf_q]
        exact div_lt_div_of_pos_right hnop_lt (by exact_mod_cast hfp)
    · intro ro no hro hno
      have hcs := hs.cov_spec.overall_spec
      by_cases htz : input.fixed_charges.val + input.preferred_dividends.val = 0
      · simp only [htz, ↓reduceIte] at hcs; rw [hcs.1] at hro; cases hro
      · simp only [htz, ↓reduceIte] at hcs
        rcases hcs with ⟨ro', no', hro', hno', hro_d, hro_cr, _, hno_d, hno_cr, _⟩
        rw [hro'] at hro; injection hro with e1; cases e1
        rw [hno'] at hno; injection hno with e2; cases e2
        have htp : 0 < input.fixed_charges.val + input.preferred_dividends.val :=
          Nat.pos_of_ne_zero htz
        have ht_z : (0 : ℤ) <
            ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℤ) := by
          exact_mod_cast htp
        have hod_z : (0 : ℤ) <
            ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℤ) *
              (input.standard_ratio_den.val : ℤ) := by
          have := hs.std_den_pos; positivity
        have hro_q := maRatI_eq hro_d ht_z hro_cr
        have hno_q := maRatI_eq hno_d hod_z hno_cr
        have hno_div : maRatI no = maRatI out.normalized_operating_income /
            ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℚ) := by
          rw [hno_q, hnop_raw]; push_cast
          have ht_ne : ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℚ) ≠ 0 :=
            by exact_mod_cast htz
          have ht_ne' : (input.fixed_charges.val : ℚ) + (input.preferred_dividends.val : ℚ) ≠ 0 :=
            by exact_mod_cast ht_ne
          field_simp [ht_ne', hsd_ne]
        rw [hno_div, hro_q]
        exact div_lt_div_of_pos_right hnop_lt (by exact_mod_cast htp)
  · intro hnn nf no hnf hno
    have hcf := hs.cov_spec.fixed_spec
    have hco := hs.cov_spec.overall_spec
    by_cases hfz : input.fixed_charges.val = 0
    · simp only [hfz, ↓reduceIte] at hcf; rw [hcf.2.1] at hnf; cases hnf
    · have hfp : 0 < input.fixed_charges.val := Nat.pos_of_ne_zero hfz
      have htp : 0 < input.fixed_charges.val + input.preferred_dividends.val := by omega
      have htz : input.fixed_charges.val + input.preferred_dividends.val ≠ 0 := Nat.ne_of_gt htp
      simp only [hfz, ↓reduceIte] at hcf
      simp only [htz, ↓reduceIte] at hco
      rcases hcf with ⟨_, nf', _, hnf', _, _, _, hnf_d, hnf_cr, _, _⟩
      rcases hco with ⟨_, no', _, hno', _, _, _, hno_d, hno_cr, _⟩
      rw [hnf'] at hnf; injection hnf with e1; cases e1
      rw [hno'] at hno; injection hno with e2; cases e2
      have hfd_z : (0 : ℤ) < (input.fixed_charges.val : ℤ) *
          (input.standard_ratio_den.val : ℤ) := by have := hs.std_den_pos; positivity
      have hod_z : (0 : ℤ) <
          ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℤ) *
            (input.standard_ratio_den.val : ℤ) := by have := hs.std_den_pos; positivity
      have hnf_div : maRatI nf = maRatI out.normalized_operating_income /
          (input.fixed_charges.val : ℚ) := by
        rw [maRatI_eq hnf_d hfd_z hnf_cr, hnop_raw]; push_cast
        have hf_ne : (input.fixed_charges.val : ℚ) ≠ 0 := by exact_mod_cast hfz
        field_simp [hf_ne, hsd_ne]
      have hno_div : maRatI no = maRatI out.normalized_operating_income /
          ((input.fixed_charges.val + input.preferred_dividends.val : ℕ) : ℚ) := by
        rw [maRatI_eq hno_d hod_z hno_cr, hnop_raw]; push_cast
        have ht_ne : (input.fixed_charges.val : ℚ) + (input.preferred_dividends.val : ℚ) ≠ 0 := by
          exact_mod_cast htz
        field_simp [ht_ne, hsd_ne]
      rw [hnf_div, hno_div]
      exact div_le_div_of_nonneg_left hnn (by exact_mod_cast hfp) (by exact_mod_cast (by omega :
        input.fixed_charges.val ≤ input.fixed_charges.val + input.preferred_dividends.val))

/-- Masked-deficit and manufactured-coverage ladder law: every deferred
    maintenance warning flag strictly requires `under_maintained = true`, and
    whenever positive fixed charges are covered on a reported basis, masking an
    operating deficit implies manufacturing fixed-charge coverage. -/
theorem maintenance_adequacy_masked_deficit_and_manufactured_coverage_ladder
    (input : KernelMaintenanceAdequacyInput) (out : KernelMaintenanceAdequacyAudit)
    (hs : MaintenanceAdequacyAuditSpec input out) :
    (out.deferred_maintenance_masks_operating_deficit = true → out.under_maintained = true) ∧
    (out.deferred_maintenance_masks_common_deficit = true → out.under_maintained = true) ∧
    (out.deferred_maintenance_manufactures_fixed_coverage = true → out.under_maintained = true) ∧
    (0 < input.fixed_charges.val →
      (input.fixed_charges.val : ℤ) ≤ input.reported_operating_income.val →
      out.deferred_maintenance_masks_operating_deficit = true →
      out.deferred_maintenance_manufactures_fixed_coverage = true) := by
  have hf := ma_rat_formulas hs
  have htri := maintenance_adequacy_under_over_trichotomy input out hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmop
    rw [hs.masks_op_iff] at hmop
    have hnop_neg : maRatI out.normalized_operating_income < 0 := by
      unfold maRatI
      have hd : (0 : ℚ) < (out.normalized_operating_income.den.val : ℚ) := by
        exact_mod_cast hs.nop_den_pos
      have hn : (out.normalized_operating_income.num.val : ℚ) < 0 := by exact_mod_cast hmop.2
      exact (div_lt_iff₀ hd).mpr (by linarith)
    have hrep_nn : (0 : ℚ) ≤ (input.reported_operating_income.val : ℚ) := by
      exact_mod_cast hmop.1
    exact htri.2.2.1.mpr (by linarith)
  · intro hmcom
    rw [hs.masks_com_iff] at hmcom
    have hncom_neg : maRatI out.normalized_balance_for_common < 0 := by
      unfold maRatI
      have hd : (0 : ℚ) < (out.normalized_balance_for_common.den.val : ℚ) := by
        exact_mod_cast hs.ncom_den_pos
      have hn : (out.normalized_balance_for_common.num.val : ℚ) < 0 := by exact_mod_cast hmcom.2
      exact (div_lt_iff₀ hd).mpr (by linarith)
    have hrc_nn : (0 : ℚ) ≤ (out.reported_balance_for_common.val : ℚ) := by
      exact_mod_cast hmcom.1
    have hcon := maintenance_adequacy_conservation_and_margin_identity input out hs
    have hmv_neg : maRatI out.maintenance_variance < 0 := by linarith [hcon.2.2.1]
    exact htri.2.2.1.mpr (by linarith [hf.2.2.2.2.1])
  · intro hmfc
    have hcf := hs.cov_spec.fixed_spec
    by_cases hfz : input.fixed_charges.val = 0
    · simp only [hfz, ↓reduceIte] at hcf; rw [hcf.2.2] at hmfc; cases hmfc
    · simp only [hfz, ↓reduceIte] at hcf
      rcases hcf with ⟨_, _, _, _, _, _, _, _, _, _, hiff⟩
      have ⟨hrep_ge, hnorm_lt⟩ := hiff.mp hmfc
      have hsd_pos : (0 : ℤ) < (input.standard_ratio_den.val : ℤ) := by
        exact_mod_cast hs.std_den_pos
      have hnop_lt_rep : maRatI out.normalized_operating_income <
          (input.reported_operating_income.val : ℚ) := by
        have h1 : maRatI out.normalized_operating_income =
            ((input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
              (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
              (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) : ℤ) : ℚ) /
              (input.standard_ratio_den.val : ℚ) :=
          maRatI_eq hs.nop_den_pos hsd_pos hs.nop_eq
        rw [h1]
        have hnum_lt :
            ((input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
              (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
              (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) : ℤ) : ℚ) <
            (input.reported_operating_income.val : ℚ) * (input.standard_ratio_den.val : ℚ) := by
          have hmul : (input.fixed_charges.val : ℤ) * (input.standard_ratio_den.val : ℤ) ≤
              input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) :=
            mul_le_mul_of_nonneg_right hrep_ge (le_of_lt hsd_pos)
          have hlt_z : input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
              (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
              (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) <
              input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) := by omega
          exact_mod_cast hlt_z
        have hsd_q : (0 : ℚ) < (input.standard_ratio_den.val : ℚ) := by exact_mod_cast hsd_pos
        exact (div_lt_iff₀ hsd_q).mpr hnum_lt
      exact htri.2.2.1.mpr hnop_lt_rep
  · intro hfp hrep_ge hmop
    rw [hs.masks_op_iff] at hmop
    have hfz : input.fixed_charges.val ≠ 0 := Nat.ne_of_gt hfp
    have hcf := hs.cov_spec.fixed_spec
    simp only [hfz, ↓reduceIte] at hcf
    rcases hcf with ⟨_, _, _, _, _, _, _, _, _, _, hiff⟩
    apply hiff.mpr
    refine ⟨hrep_ge, ?_⟩
    have hsd_pos : (0 : ℤ) < (input.standard_ratio_den.val : ℤ) := by
      exact_mod_cast hs.std_den_pos
    have hnop_neg_num :
        input.reported_operating_income.val * (input.standard_ratio_den.val : ℤ) +
          (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) -
          (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) < 0 := by
      have hcr := hs.nop_eq
      have hden_pos : (0 : ℤ) < (out.normalized_operating_income.den.val : ℤ) := by
        exact_mod_cast hs.nop_den_pos
      have hlhs_neg : out.normalized_operating_income.num.val *
          (input.standard_ratio_den.val : ℤ) < 0 :=
        mul_neg_of_neg_of_pos hmop.2 hsd_pos
      nlinarith
    have hf_prod_pos : (0 : ℤ) < (input.fixed_charges.val : ℤ) *
        (input.standard_ratio_den.val : ℤ) := by positivity
    omega

/-- Exact-standard parity identity: when actual upkeep matches the standard
    gross-revenue ratio exactly, maintenance variance is zero, all warning flags
    are false, and every normalized metric equals its reported counterpart. -/
theorem maintenance_adequacy_exact_standard_parity
    (input : KernelMaintenanceAdequacyInput) (out : KernelMaintenanceAdequacyAudit)
    (hs : MaintenanceAdequacyAuditSpec input out)
    (hexact : out.actual_total_upkeep.val * input.standard_ratio_den.val =
      input.gross_revenues.val * input.standard_ratio_num.val) :
    maRatI out.maintenance_variance = 0 ∧
    out.under_maintained = false ∧
    out.over_maintained = false ∧
    out.deferred_maintenance_masks_operating_deficit = false ∧
    out.deferred_maintenance_masks_common_deficit = false ∧
    out.deferred_maintenance_manufactures_fixed_coverage = false ∧
    maRatI out.normalized_operating_income = (input.reported_operating_income.val : ℚ) ∧
    maRatI out.normalized_operating_margin = maRatI out.actual_operating_margin ∧
    maRatI out.normalized_common_eps = maRatI out.reported_common_eps := by
  have hf := ma_rat_formulas hs
  have hsd_ne : (input.standard_ratio_den.val : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hs.std_den_pos)
  have hex_q : (out.actual_total_upkeep.val : ℚ) * (input.standard_ratio_den.val : ℚ) =
      (input.gross_revenues.val : ℚ) * (input.standard_ratio_num.val : ℚ) := by
    exact_mod_cast hexact
  have hmv0 : maRatI out.maintenance_variance = 0 := by
    rw [hf.2.2.2.1, hf.2.2.1]; field_simp [hsd_ne]; linarith
  have hmv_num0 : out.maintenance_variance.num.val = 0 := by
    have hcr := hs.mv_eq
    have hex_z : (out.actual_total_upkeep.val : ℤ) * (input.standard_ratio_den.val : ℤ) =
        (input.gross_revenues.val : ℤ) * (input.standard_ratio_num.val : ℤ) := by
      exact_mod_cast hexact
    have hsd_ne_z : (input.standard_ratio_den.val : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hs.std_den_pos)
    rw [hex_z, sub_self, zero_mul] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right hsd_ne_z
  have hunder : out.under_maintained = false := by
    cases h : out.under_maintained
    · rfl
    · exfalso; have := hs.under_iff.mp h; omega
  have hover : out.over_maintained = false := by
    cases h : out.over_maintained
    · rfl
    · exfalso; have := hs.over_iff.mp h; omega
  have hlad := maintenance_adequacy_masked_deficit_and_manufactured_coverage_ladder input out hs
  have hmop : out.deferred_maintenance_masks_operating_deficit = false := by
    cases h : out.deferred_maintenance_masks_operating_deficit
    · rfl
    · exfalso; have := hlad.1 h; rw [hunder] at this; cases this
  have hmcom : out.deferred_maintenance_masks_common_deficit = false := by
    cases h : out.deferred_maintenance_masks_common_deficit
    · rfl
    · exfalso; have := hlad.2.1 h; rw [hunder] at this; cases this
  have hmfc : out.deferred_maintenance_manufactures_fixed_coverage = false := by
    cases h : out.deferred_maintenance_manufactures_fixed_coverage
    · rfl
    · exfalso; have := hlad.2.2.1 h; rw [hunder] at this; cases this
  have hnop_eq : maRatI out.normalized_operating_income =
      (input.reported_operating_income.val : ℚ) := by linarith [hf.2.2.2.2.1]
  have hnm_eq : maRatI out.normalized_operating_margin = maRatI out.actual_operating_margin := by
    rw [hf.2.2.2.2.2.1, hnop_eq, hf.2.1]
  have hneps_eq : maRatI out.normalized_common_eps = maRatI out.reported_common_eps := by
    have hcon := maintenance_adequacy_conservation_and_margin_identity input out hs
    have hcs_ne : (input.common_shares.val : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hs.com_sh_pos)
    have h0 : (maRatI out.normalized_common_eps - maRatI out.reported_common_eps) *
        (input.common_shares.val : ℚ) = 0 := by linarith [hcon.2.2.2]
    have hsub := (mul_eq_zero.mp h0).resolve_right hcs_ne
    linarith
  exact ⟨hmv0, hunder, hover, hmop, hmcom, hmfc, hnop_eq, hnm_eq, hneps_eq⟩

/-- Comparative statics monotonicity: raising the standard upkeep ratio weakly
    lowers normalized operating income, margin, common balance, and EPS; while
    raising actual upkeep at fixed reported operating income weakly raises all
    four. -/
theorem maintenance_adequacy_standard_and_upkeep_monotonicity
    (i1 i2 : KernelMaintenanceAdequacyInput)
    (o1 o2 : KernelMaintenanceAdequacyAudit)
    (h1 : MaintenanceAdequacyAuditSpec i1 o1)
    (h2 : MaintenanceAdequacyAuditSpec i2 o2)
    (hg : i1.gross_revenues = i2.gross_revenues)
    (hrep : i1.reported_operating_income = i2.reported_operating_income)
    (hf_eq : i1.fixed_charges = i2.fixed_charges)
    (hp_eq : i1.preferred_dividends = i2.preferred_dividends)
    (hcs : i1.common_shares = i2.common_shares)
    (hupkeep_le : o1.actual_total_upkeep.val ≤ o2.actual_total_upkeep.val)
    (hstd_ge : (i2.standard_ratio_num.val : ℚ) / (i2.standard_ratio_den.val : ℚ) ≤
      (i1.standard_ratio_num.val : ℚ) / (i1.standard_ratio_den.val : ℚ)) :
    maRatI o1.maintenance_variance ≤ maRatI o2.maintenance_variance ∧
    maRatI o1.normalized_operating_income ≤ maRatI o2.normalized_operating_income ∧
    maRatI o1.normalized_operating_margin ≤ maRatI o2.normalized_operating_margin ∧
    maRatI o1.normalized_balance_for_common ≤ maRatI o2.normalized_balance_for_common ∧
    maRatI o1.normalized_common_eps ≤ maRatI o2.normalized_common_eps := by
  rcases ma_rat_formulas h1 with ⟨_, _, hsu1, hmv1, hnop1, hnm1, hnc1, _, hneps1⟩
  rcases ma_rat_formulas h2 with ⟨_, _, hsu2, hmv2, hnop2, hnm2, hnc2, _, hneps2⟩
  have hsu_ge : maRatU o2.standard_upkeep_required ≤ maRatU o1.standard_upkeep_required := by
    rw [hsu1, hsu2, hg]
    have hgn : (0 : ℚ) ≤ (i2.gross_revenues.val : ℚ) := by positivity
    have hmul : (i2.gross_revenues.val : ℚ) *
        ((i2.standard_ratio_num.val : ℚ) / (i2.standard_ratio_den.val : ℚ)) ≤
        (i2.gross_revenues.val : ℚ) *
        ((i1.standard_ratio_num.val : ℚ) / (i1.standard_ratio_den.val : ℚ)) :=
      mul_le_mul_of_nonneg_left hstd_ge hgn
    have heq1 : (i2.gross_revenues.val : ℚ) * (i2.standard_ratio_num.val : ℚ) /
        (i2.standard_ratio_den.val : ℚ) = (i2.gross_revenues.val : ℚ) *
        ((i2.standard_ratio_num.val : ℚ) / (i2.standard_ratio_den.val : ℚ)) := by ring
    have heq2 : (i2.gross_revenues.val : ℚ) * (i1.standard_ratio_num.val : ℚ) /
        (i1.standard_ratio_den.val : ℚ) = (i2.gross_revenues.val : ℚ) *
        ((i1.standard_ratio_num.val : ℚ) / (i1.standard_ratio_den.val : ℚ)) := by ring
    linarith
  have hup_q : (o1.actual_total_upkeep.val : ℚ) ≤ (o2.actual_total_upkeep.val : ℚ) := by
    exact_mod_cast hupkeep_le
  have hmv : maRatI o1.maintenance_variance ≤ maRatI o2.maintenance_variance := by
    linarith [hmv1, hmv2]
  have hnop : maRatI o1.normalized_operating_income ≤ maRatI o2.normalized_operating_income := by
    rw [hnop1, hnop2, hrep]; linarith
  have hnm : maRatI o1.normalized_operating_margin ≤ maRatI o2.normalized_operating_margin := by
    rw [hnm1, hnm2, hg]
    exact div_le_div_of_nonneg_right hnop (by positivity)
  have hnc : maRatI o1.normalized_balance_for_common ≤ maRatI o2.normalized_balance_for_common := by
    rw [hnc1, hnc2, hf_eq, hp_eq]; linarith
  have hneps : maRatI o1.normalized_common_eps ≤ maRatI o2.normalized_common_eps := by
    rw [hneps1, hneps2, hcs]
    exact div_le_div_of_nonneg_right hnc (by positivity)
  exact ⟨hmv, hnop, hnm, hnc, hneps⟩

end SecurityAnalysis
