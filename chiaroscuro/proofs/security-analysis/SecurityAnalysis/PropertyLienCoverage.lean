/-
  Machine-checked proofs of Ch. 10 real-estate and railroad equipment-trust
  property lien coverage and Ch. 49 Form II combined maintenance-and-depreciation
  upkeep normalization (Graham and Dodd, Security Analysis, Ch. 10, pp. 180-189,
  and Ch. 49 Form II, p. 660: New York statutory 60% loan-to-value ceiling,
  Trinity Buildings, and railroad equipment-trust obligations).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.property_lien_coverage

namespace SecurityAnalysis

private theorem plc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem plc_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem plc_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem plc_u128_gt_zero_iff (x : Std.U128) :
    decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem plc_u128_lt_iff (a b : Std.U128) :
    decide (a < b) = true ↔ a.val < b.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem plc_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem plc_i128_ge_zero_iff (x : Std.I128) :
    (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

private theorem plc_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem plc_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem plc_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem plc_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem plc_cmp_u256_spec (a b : U256) :
    wide.cmp_u256 a b ⦃ ord =>
      match ord with
      | RatioOrdering.Less => u256Val a < u256Val b
      | RatioOrdering.Equal => u256Val a = u256Val b
      | RatioOrdering.Greater => u256Val b < u256Val a ⦄ := by
  obtain ⟨ord, hord_eq, h1, h2, h3⟩ := WP.spec_imp_exists (cmp_u256_spec a b)
  rw [hord_eq, WP.spec_ok]
  cases ord with
  | Less => exact h1.mp rfl
  | Equal => exact h2.mp rfl
  | Greater => exact h3.mp rfl

private theorem plc_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem plc_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val
  rw [hhi, zero_mul, zero_add]

private theorem plc_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem plc_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    property_lien_coverage.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold property_lien_coverage.scale_i128_acc
  apply plc_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte]
    apply plc_bind_wp (plc_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_nonneg : 0 ≤ v.val := (plc_i128_ge_zero_iff v).mp hge
    have hmag_eq : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nonneg]
    rw [hu, plc_zero_u256_val]
    push_cast
    rw [hmag_eq, sub_zero]
  · simp only [hge, ↓reduceIte]
    apply plc_bind_wp (plc_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have hnot : ¬ (0 ≤ v.val) := fun h => hge ((plc_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_eq : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, plc_zero_u256_val]
    push_cast
    rw [hmag_eq]
    ring

private theorem plc_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    property_lien_coverage.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold property_lien_coverage.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := plc_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := plc_u128_pos hd2
      apply plc_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_mag : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply plc_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩
          dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_eq : u256Val m1 * g1.val = u256Val mag :=
            plc_nat_div_exact_mul hg1_dvd_mag hr1_lt hdiv1
          apply plc_bind_wp (plc_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red_val
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red_val]; exact Nat.div_mul_cancel hg1_dvd_d1
          apply plc_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply plc_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩
              dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 :=
                plc_nat_div_exact_mul hg2_dvd_m1 hr2_lt hdiv2
              apply plc_bind_wp (plc_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red_val
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red_val]; exact Nat.div_mul_cancel hg2_dvd_d2
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_lo : u256Val m2 = m2.lo.val := plc_u256_hi_eq_zero m2 hhi
                apply plc_bind_wp (plc_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  dsimp only at ho4
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hm2_lo, ← hd1_mul, ← hd2_mul, ← hm1_eq, ← hm2_eq]
                    ring

private theorem plc_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    property_lien_coverage.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold property_lien_coverage.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := plc_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := plc_u128_pos hd2
      apply plc_bind_wp (plc_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord
        apply plc_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply plc_bind_wp (plc_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply plc_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val m : ℤ) * (red.den.val : ℤ) := by
                have hz := congrArg (fun k : ℕ => (k : ℤ)) hcross
                simpa only [Nat.cast_mul] using hz
              have hm_z : (u256Val m : ℤ) = (u256Val neg : ℤ) - (u256Val pos : ℤ) := by
                have hz := congrArg (fun k : ℕ => (k : ℤ)) ho
                have hz' : (u256Val m : ℤ) + (u256Val pos : ℤ) = (u256Val neg : ℤ) := by
                  simpa only [Nat.cast_add] using hz
                rw [← hz']; ring
              rw [ho2, neg_mul, hcross_z, hm_z]
              ring
      | Equal =>
        dsimp only at hord
        simp only [WP.spec_ok]
        refine ⟨hd1_pos, hd2_pos, by decide, ?_⟩
        have h0 : (0#i128 : Std.I128).val = 0 := by decide
        rw [h0, hord, zero_mul, sub_self, zero_mul]
      | Greater =>
        dsimp only at hord
        apply plc_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply plc_bind_wp (plc_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply plc_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val m : ℤ) * (red.den.val : ℤ) := by
                have hz := congrArg (fun k : ℕ => (k : ℤ)) hcross
                simpa only [Nat.cast_mul] using hz
              have hm_z : (u256Val m : ℤ) = (u256Val pos : ℤ) - (u256Val neg : ℤ) := by
                have hz := congrArg (fun k : ℕ => (k : ℤ)) ho
                have hz' : (u256Val m : ℤ) + (u256Val neg : ℤ) = (u256Val pos : ℤ) := by
                  simpa only [Nat.cast_add] using hz
                rw [← hz']; ring
              rw [ho2.1, hcross_z, hm_z]

private theorem plc_ratU128_eq_div {r : RationalU128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem plc_ratI128_eq_div {r : RationalI128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem plc_adjusted_ebit_rat
    {ebit_val sf_num ae_num : ℤ} {sf_den ae_den : ℕ}
    (hsf_den : 0 < sf_den) (hae_den : 0 < ae_den)
    (hcross : ae_num * (sf_den : ℤ) = (ebit_val * (sf_den : ℤ) - sf_num) * (ae_den : ℤ)) :
    (ae_num : ℚ) / (ae_den : ℚ) = (ebit_val : ℚ) - (sf_num : ℚ) / (sf_den : ℚ) := by
  have hsf_q : (sf_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsf_den)
  have hae_q : (ae_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hae_den)
  have hq : (ae_num : ℚ) * (sf_den : ℚ) =
      ((ebit_val : ℚ) * (sf_den : ℚ) - (sf_num : ℚ)) * (ae_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hz
  field_simp [hsf_q, hae_q]
  linarith

private theorem plc_adjusted_cov_rat
    {ebit_val sf_num cov_num : ℤ} {sf_den fc_val cov_den : ℕ}
    (hsf_den : 0 < sf_den) (hfc : 0 < fc_val) (hcov_den : 0 < cov_den)
    (hcross : cov_num * ((sf_den : ℤ) * (fc_val : ℤ)) =
      (ebit_val * (sf_den : ℤ) - sf_num) * (cov_den : ℤ)) :
    (cov_num : ℚ) / (cov_den : ℚ) =
      ((ebit_val : ℚ) - (sf_num : ℚ) / (sf_den : ℚ)) / (fc_val : ℚ) := by
  have hsf_q : (sf_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsf_den)
  have hfc_q : (fc_val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfc)
  have hcov_q : (cov_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcov_den)
  have hq : (cov_num : ℚ) * ((sf_den : ℚ) * (fc_val : ℚ)) =
      ((ebit_val : ℚ) * (sf_den : ℚ) - (sf_num : ℚ)) * (cov_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hz
  field_simp [hsf_q, hfc_q, hcov_q]
  linarith

private theorem plc_shortfall_rat
    {rev_val rate_num upkeep_val rate_den sf_den : ℕ} {sf_num : ℤ}
    (hden : 0 < rate_den) (hsf_den : 0 < sf_den)
    (hcross : sf_num * (rate_den : ℤ) =
      (((rev_val * rate_num : ℕ) : ℤ) - ((upkeep_val * rate_den : ℕ) : ℤ)) * (sf_den : ℤ)) :
    (sf_num : ℚ) / (sf_den : ℚ) =
      ((rev_val : ℚ) * (rate_num : ℚ) / (rate_den : ℚ)) - (upkeep_val : ℚ) := by
  have hden_q : (rate_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hsf_q : (sf_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsf_den)
  have hq : (sf_num : ℚ) * (rate_den : ℚ) =
      ((rev_val : ℚ) * (rate_num : ℚ) - (upkeep_val : ℚ) * (rate_den : ℚ)) * (sf_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hden_q, hsf_q]
  linarith

private theorem plc_compute_upkeep_outputs_spec
    (input : KernelPropertyLienInput)
    (hrev : 0 < input.gross_revenues.val)
    (hden : 0 < input.standard_upkeep_rate_den.val)
    (hfc : 0 < input.annual_fixed_charges.val) :
    property_lien_coverage.compute_upkeep_outputs input ⦃ opt =>
      match opt with
      | none => True
      | some u =>
          u.combined_upkeep.val =
            input.reported_maintenance.val + input.reported_depreciation.val ∧
          0 < u.combined_upkeep_ratio.den.val ∧
          (u.combined_upkeep_ratio.num.val : ℚ) / (u.combined_upkeep_ratio.den.val : ℚ) =
            (u.combined_upkeep.val : ℚ) / (input.gross_revenues.val : ℚ) ∧
          0 < u.standard_upkeep_required.den.val ∧
          (u.standard_upkeep_required.num.val : ℚ) / (u.standard_upkeep_required.den.val : ℚ) =
            (input.gross_revenues.val : ℚ) *
              ((input.standard_upkeep_rate_num.val : ℚ) / (input.standard_upkeep_rate_den.val : ℚ)) ∧
          0 < u.upkeep_shortfall.den.val ∧
          (u.upkeep_shortfall.num.val : ℚ) / (u.upkeep_shortfall.den.val : ℚ) =
            (u.standard_upkeep_required.num.val : ℚ) / (u.standard_upkeep_required.den.val : ℚ) -
              (u.combined_upkeep.val : ℚ) ∧
          0 < u.upkeep_adjusted_ebit.den.val ∧
          (u.upkeep_adjusted_ebit.num.val : ℚ) / (u.upkeep_adjusted_ebit.den.val : ℚ) =
            (input.reported_ebit.val : ℚ) -
              (u.upkeep_shortfall.num.val : ℚ) / (u.upkeep_shortfall.den.val : ℚ) ∧
          0 < u.reported_interest_coverage.den.val ∧
          (u.reported_interest_coverage.num.val : ℚ) / (u.reported_interest_coverage.den.val : ℚ) =
            (input.reported_ebit.val : ℚ) / (input.annual_fixed_charges.val : ℚ) ∧
          0 < u.upkeep_adjusted_interest_coverage.den.val ∧
          (u.upkeep_adjusted_interest_coverage.num.val : ℚ) /
            (u.upkeep_adjusted_interest_coverage.den.val : ℚ) =
            ((input.reported_ebit.val : ℚ) -
              (u.upkeep_shortfall.num.val : ℚ) / (u.upkeep_shortfall.den.val : ℚ)) /
              (input.annual_fixed_charges.val : ℚ) ∧
          (u.under_maintained = true ↔ 0 < u.upkeep_shortfall.num.val) ⦄ := by
  unfold property_lien_coverage.compute_upkeep_outputs
  have hrev_q : (input.gross_revenues.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrev)
  have hden_q : (input.standard_upkeep_rate_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hfc_q : (input.annual_fixed_charges.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfc)
  apply plc_bind_wp (plc_checked_add_wp input.reported_maintenance input.reported_depreciation)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some combined_upkeep =>
    dsimp only at ho
    apply plc_bind_wp (reduce_rational_u128_spec combined_upkeep input.gross_revenues)
    intro r hr
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok combined_upkeep_ratio =>
      dsimp only at hr
      obtain ⟨_, hcur_den, hcur_cross, _⟩ := hr
      have hcur_rat :
          (combined_upkeep_ratio.num.val : ℚ) / (combined_upkeep_ratio.den.val : ℚ) =
            (combined_upkeep.val : ℚ) / (input.gross_revenues.val : ℚ) := by
        apply plc_ratU128_eq_div hcur_den hrev_q
        have hz := congrArg (fun k : ℕ => (k : ℚ)) hcur_cross
        simpa only [Nat.cast_mul] using hz
      apply plc_bind_wp (plc_mul_u128_wide_spec input.gross_revenues input.standard_upkeep_rate_num)
      intro std_req_wide hstd_req_wide
      apply plc_bind_wp (reduce_u256_over_u128_spec std_req_wide input.standard_upkeep_rate_den)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨req_num, req_den⟩
        dsimp only at ho1
        obtain ⟨_, hreq_den, _, hreq_cross⟩ := ho1
        have hreq_rat :
            (req_num.val : ℚ) / (req_den.val : ℚ) =
              (input.gross_revenues.val : ℚ) *
                ((input.standard_upkeep_rate_num.val : ℚ) / (input.standard_upkeep_rate_den.val : ℚ)) := by
          rw [← mul_div_assoc]
          have hreq_cross' : req_num.val * input.standard_upkeep_rate_den.val =
              (input.gross_revenues.val * input.standard_upkeep_rate_num.val) * req_den.val := by
            rw [← hstd_req_wide]; exact hreq_cross
          have hq : (req_num.val : ℚ) * (input.standard_upkeep_rate_den.val : ℚ) =
              ((input.gross_revenues.val : ℚ) * (input.standard_upkeep_rate_num.val : ℚ)) *
                (req_den.val : ℚ) := by
            have hz := congrArg (fun k : ℕ => (k : ℚ)) hreq_cross'
            simpa only [Nat.cast_mul] using hz
          exact (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hreq_den)) hden_q).mpr hq
        apply plc_bind_wp (plc_mul_u128_wide_spec combined_upkeep input.standard_upkeep_rate_den)
        intro upkeep_scaled hupkeep_scaled
        apply plc_bind_wp
          (reduce_signed_u256_over_u128_spec std_req_wide upkeep_scaled input.standard_upkeep_rate_den)
        intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨shortfall_num, shortfall_den⟩
          dsimp only at ho2
          obtain ⟨_, hsf_den, _, hsf_cross⟩ := ho2
          have hsf_cross' :
              shortfall_num.val * (input.standard_upkeep_rate_den.val : ℤ) =
                (((input.gross_revenues.val * input.standard_upkeep_rate_num.val : ℕ) : ℤ) -
                  ((combined_upkeep.val * input.standard_upkeep_rate_den.val : ℕ) : ℤ)) *
                  (shortfall_den.val : ℤ) := by
            rw [← hstd_req_wide, ← hupkeep_scaled]; exact hsf_cross
          have hsf_rat :
              (shortfall_num.val : ℚ) / (shortfall_den.val : ℚ) =
                (req_num.val : ℚ) / (req_den.val : ℚ) - (combined_upkeep.val : ℚ) := by
            rw [hreq_rat, ← mul_div_assoc]
            exact plc_shortfall_rat hden hsf_den hsf_cross'
          apply plc_bind_wp (plc_scale_i128_acc_spec input.reported_ebit shortfall_den)
          intro ebit_scaled hebit_scaled
          apply plc_bind_wp (abs_i128_to_u128_spec shortfall_num)
          intro sf_mag hsf_mag
          by_cases hsf_ge : shortfall_num >= 0#i128
          · simp only [hsf_ge, ↓reduceIte]
            have hsf_nonneg : 0 ≤ shortfall_num.val := (plc_i128_ge_zero_iff shortfall_num).mp hsf_ge
            have hsf_mag_z : (sf_mag.val : ℤ) = shortfall_num.val := by
              rw [hsf_mag, Int.natCast_natAbs, abs_of_nonneg hsf_nonneg]
            apply plc_bind_wp (add_u256_u128_spec ebit_scaled.neg sf_mag)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some neg =>
              dsimp only at ho3
              have hdiff_z : (u256Val ebit_scaled.pos : ℤ) - (u256Val neg : ℤ) =
                  input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val := by
                have hneg_z : (u256Val neg : ℤ) = (u256Val ebit_scaled.neg : ℤ) + (sf_mag.val : ℤ) := by
                  have hz := congrArg (fun k : ℕ => (k : ℤ)) ho3
                  simpa only [Nat.cast_add] using hz
                rw [hneg_z, hsf_mag_z, ← hebit_scaled]; ring
              apply plc_bind_wp (reduce_signed_u256_over_u128_spec ebit_scaled.pos neg shortfall_den)
              intro o4 ho4
              cases o4 with
              | none => simp only [WP.spec_ok]
              | some p2 =>
                rcases p2 with ⟨ae_num, ae_den⟩
                dsimp only at ho4
                obtain ⟨_, hae_den, _, hae_cross⟩ := ho4
                have hae_cross' : ae_num.val * (shortfall_den.val : ℤ) =
                    (input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val) *
                      (ae_den.val : ℤ) := by
                  rw [← hdiff_z]; exact hae_cross
                have hae_rat := plc_adjusted_ebit_rat hsf_den hae_den hae_cross'
                apply plc_bind_wp
                  (reduce_rational_i128_spec input.reported_ebit input.annual_fixed_charges)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok reported_interest_coverage =>
                  dsimp only at hr1
                  obtain ⟨_, hric_den, hric_cross, _, _⟩ := hr1
                  have hric_rat :
                      (reported_interest_coverage.num.val : ℚ) /
                        (reported_interest_coverage.den.val : ℚ) =
                        (input.reported_ebit.val : ℚ) / (input.annual_fixed_charges.val : ℚ) := by
                    apply plc_ratI128_eq_div hric_den hfc_q
                    have hz := congrArg (fun z : ℤ => (z : ℚ)) hric_cross
                    simpa only [Int.cast_mul, Int.cast_natCast] using hz
                  apply plc_bind_wp
                    (plc_reduce_signed_u256_over_product_spec ebit_scaled.pos neg shortfall_den
                      input.annual_fixed_charges)
                  intro o5 ho5
                  cases o5 with
                  | none => simp only [WP.spec_ok]
                  | some upkeep_adjusted_interest_coverage =>
                    dsimp only at ho5
                    obtain ⟨_, _, hac_den, hac_cross⟩ := ho5
                    have hac_cross' :
                        upkeep_adjusted_interest_coverage.num.val *
                          ((shortfall_den.val : ℤ) * (input.annual_fixed_charges.val : ℤ)) =
                          (input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val) *
                            (upkeep_adjusted_interest_coverage.den.val : ℤ) := by
                      rw [← hdiff_z]; exact hac_cross
                    have hac_rat := plc_adjusted_cov_rat hsf_den hfc hac_den hac_cross'
                    simp only [WP.spec_ok]
                    exact ⟨ho, hcur_den, hcur_rat, hreq_den, hreq_rat, hsf_den, hsf_rat,
                      hae_den, hae_rat, hric_den, hric_rat, hac_den, hac_rat,
                      plc_i128_gt_zero_iff shortfall_num⟩
          · simp only [hsf_ge, ↓reduceIte]
            have hsf_neg : shortfall_num.val < 0 := by
              have hnot : ¬ (0 ≤ shortfall_num.val) :=
                fun h => hsf_ge ((plc_i128_ge_zero_iff shortfall_num).mpr h)
              omega
            have hsf_mag_z : (sf_mag.val : ℤ) = -shortfall_num.val := by
              rw [hsf_mag, Int.natCast_natAbs, abs_of_neg hsf_neg]
            apply plc_bind_wp (add_u256_u128_spec ebit_scaled.pos sf_mag)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some pos =>
              dsimp only at ho3
              have hdiff_z : (u256Val pos : ℤ) - (u256Val ebit_scaled.neg : ℤ) =
                  input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val := by
                have hpos_z : (u256Val pos : ℤ) = (u256Val ebit_scaled.pos : ℤ) + (sf_mag.val : ℤ) := by
                  have hz := congrArg (fun k : ℕ => (k : ℤ)) ho3
                  simpa only [Nat.cast_add] using hz
                rw [hpos_z, hsf_mag_z, ← hebit_scaled]; ring
              apply plc_bind_wp (reduce_signed_u256_over_u128_spec pos ebit_scaled.neg shortfall_den)
              intro o4 ho4
              cases o4 with
              | none => simp only [WP.spec_ok]
              | some p2 =>
                rcases p2 with ⟨ae_num, ae_den⟩
                dsimp only at ho4
                obtain ⟨_, hae_den, _, hae_cross⟩ := ho4
                have hae_cross' : ae_num.val * (shortfall_den.val : ℤ) =
                    (input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val) *
                      (ae_den.val : ℤ) := by
                  rw [← hdiff_z]; exact hae_cross
                have hae_rat := plc_adjusted_ebit_rat hsf_den hae_den hae_cross'
                apply plc_bind_wp
                  (reduce_rational_i128_spec input.reported_ebit input.annual_fixed_charges)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok reported_interest_coverage =>
                  dsimp only at hr1
                  obtain ⟨_, hric_den, hric_cross, _, _⟩ := hr1
                  have hric_rat :
                      (reported_interest_coverage.num.val : ℚ) /
                        (reported_interest_coverage.den.val : ℚ) =
                        (input.reported_ebit.val : ℚ) / (input.annual_fixed_charges.val : ℚ) := by
                    apply plc_ratI128_eq_div hric_den hfc_q
                    have hz := congrArg (fun z : ℤ => (z : ℚ)) hric_cross
                    simpa only [Int.cast_mul, Int.cast_natCast] using hz
                  apply plc_bind_wp
                    (plc_reduce_signed_u256_over_product_spec pos ebit_scaled.neg shortfall_den
                      input.annual_fixed_charges)
                  intro o5 ho5
                  cases o5 with
                  | none => simp only [WP.spec_ok]
                  | some upkeep_adjusted_interest_coverage =>
                    dsimp only at ho5
                    obtain ⟨_, _, hac_den, hac_cross⟩ := ho5
                    have hac_cross' :
                        upkeep_adjusted_interest_coverage.num.val *
                          ((shortfall_den.val : ℤ) * (input.annual_fixed_charges.val : ℤ)) =
                          (input.reported_ebit.val * (shortfall_den.val : ℤ) - shortfall_num.val) *
                            (upkeep_adjusted_interest_coverage.den.val : ℤ) := by
                      rw [← hdiff_z]; exact hac_cross
                    have hac_rat := plc_adjusted_cov_rat hsf_den hfc hac_den hac_cross'
                    simp only [WP.spec_ok]
                    exact ⟨ho, hcur_den, hcur_rat, hreq_den, hreq_rat, hsf_den, hsf_rat,
                      hae_den, hae_rat, hric_den, hric_rat, hac_den, hac_rat,
                      plc_i128_gt_zero_iff shortfall_num⟩

/-- Postcondition specifying exact semantics of `evaluate_property_lien_coverage`. -/
def PropertyLienAuditSpec (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit) : Prop :=
  0 < input.gross_revenues.val ∧
  0 < input.standard_upkeep_rate_den.val ∧
  input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val ∧
  0 < input.annual_fixed_charges.val ∧
  0 < input.funded_debt_principal.val ∧
  a.combined_upkeep.val = input.reported_maintenance.val + input.reported_depreciation.val ∧
  0 < a.combined_upkeep_ratio.den.val ∧
  (a.combined_upkeep_ratio.num.val : ℚ) / (a.combined_upkeep_ratio.den.val : ℚ) =
    (a.combined_upkeep.val : ℚ) / (input.gross_revenues.val : ℚ) ∧
  0 < a.standard_upkeep_required.den.val ∧
  (a.standard_upkeep_required.num.val : ℚ) / (a.standard_upkeep_required.den.val : ℚ) =
    (input.gross_revenues.val : ℚ) *
      ((input.standard_upkeep_rate_num.val : ℚ) / (input.standard_upkeep_rate_den.val : ℚ)) ∧
  0 < a.upkeep_shortfall.den.val ∧
  (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) =
    (a.standard_upkeep_required.num.val : ℚ) / (a.standard_upkeep_required.den.val : ℚ) -
      (a.combined_upkeep.val : ℚ) ∧
  0 < a.upkeep_adjusted_ebit.den.val ∧
  (a.upkeep_adjusted_ebit.num.val : ℚ) / (a.upkeep_adjusted_ebit.den.val : ℚ) =
    (input.reported_ebit.val : ℚ) -
      (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) ∧
  0 < a.reported_interest_coverage.den.val ∧
  (a.reported_interest_coverage.num.val : ℚ) / (a.reported_interest_coverage.den.val : ℚ) =
    (input.reported_ebit.val : ℚ) / (input.annual_fixed_charges.val : ℚ) ∧
  0 < a.upkeep_adjusted_interest_coverage.den.val ∧
  (a.upkeep_adjusted_interest_coverage.num.val : ℚ) /
    (a.upkeep_adjusted_interest_coverage.den.val : ℚ) =
    ((input.reported_ebit.val : ℚ) -
      (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ)) /
      (input.annual_fixed_charges.val : ℚ) ∧
  (match a.debt_to_property_ratio with
    | none => input.net_mortgaged_property_cost.val = 0
    | some ltv =>
        0 < input.net_mortgaged_property_cost.val ∧
        0 < ltv.den.val ∧
        (ltv.num.val : ℚ) / (ltv.den.val : ℚ) =
          (input.funded_debt_principal.val : ℚ) / (input.net_mortgaged_property_cost.val : ℚ)) ∧
  0 < a.property_to_debt_coverage.den.val ∧
  (a.property_to_debt_coverage.num.val : ℚ) / (a.property_to_debt_coverage.den.val : ℚ) =
    (input.net_mortgaged_property_cost.val : ℚ) / (input.funded_debt_principal.val : ℚ) ∧
  a.property_excess_cushion.val =
    (input.net_mortgaged_property_cost.val : ℤ) - (input.funded_debt_principal.val : ℤ) ∧
  a.amortization_minus_depreciation.val =
    (input.annual_principal_amortization.val : ℤ) - (input.reported_depreciation.val : ℤ) ∧
  0 < a.amortization_rate.den.val ∧
  (a.amortization_rate.num.val : ℚ) / (a.amortization_rate.den.val : ℚ) =
    (input.annual_principal_amortization.val : ℚ) / (input.funded_debt_principal.val : ℚ) ∧
  (match a.depreciation_rate_on_property with
    | none => input.net_mortgaged_property_cost.val = 0
    | some dep_rate =>
        0 < input.net_mortgaged_property_cost.val ∧
        0 < dep_rate.den.val ∧
        (dep_rate.num.val : ℚ) / (dep_rate.den.val : ℚ) =
          (input.reported_depreciation.val : ℚ) / (input.net_mortgaged_property_cost.val : ℚ)) ∧
  (a.under_maintained = true ↔ 0 < a.upkeep_shortfall.num.val) ∧
  (a.debt_retires_faster_than_depreciation = true ↔
    input.reported_depreciation.val < input.annual_principal_amortization.val)

/-- Full functional specification of `evaluate_property_lien_coverage`: error
    precedence and exact rational/integer semantics for all 15 audit outputs. -/
theorem evaluate_property_lien_coverage_spec (input : KernelPropertyLienInput) :
    property_lien_coverage.evaluate_property_lien_coverage input ⦃ res =>
      match res with
      | core.result.Result.Err PropertyLienKernelError.ZeroGrossRevenues =>
          input.gross_revenues.val = 0
      | core.result.Result.Err PropertyLienKernelError.InvalidUpkeepRate =>
          0 < input.gross_revenues.val ∧
          (input.standard_upkeep_rate_den.val = 0 ∨
            input.standard_upkeep_rate_den.val < input.standard_upkeep_rate_num.val)
      | core.result.Result.Err PropertyLienKernelError.ZeroFixedCharges =>
          0 < input.gross_revenues.val ∧
          0 < input.standard_upkeep_rate_den.val ∧
          input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val ∧
          input.annual_fixed_charges.val = 0
      | core.result.Result.Err PropertyLienKernelError.ZeroFundedDebt =>
          0 < input.gross_revenues.val ∧
          0 < input.standard_upkeep_rate_den.val ∧
          input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val ∧
          0 < input.annual_fixed_charges.val ∧
          input.funded_debt_principal.val = 0
      | core.result.Result.Err PropertyLienKernelError.Overflow =>
          0 < input.gross_revenues.val ∧
          0 < input.standard_upkeep_rate_den.val ∧
          input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val ∧
          0 < input.annual_fixed_charges.val ∧
          0 < input.funded_debt_principal.val
      | core.result.Result.Ok a => PropertyLienAuditSpec input a ⦄ := by
  unfold property_lien_coverage.evaluate_property_lien_coverage
  by_cases hrev : input.gross_revenues = 0#u128
  · simp only [hrev, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hrev, ↓reduceIte]
    have hrev_pos : 0 < input.gross_revenues.val := plc_u128_pos hrev
    by_cases hden : input.standard_upkeep_rate_den = 0#u128
    · simp only [hden, ↓reduceIte, WP.spec_ok]
      exact ⟨hrev_pos, Or.inl (by decide)⟩
    · simp only [hden, ↓reduceIte]
      have hden_pos : 0 < input.standard_upkeep_rate_den.val := plc_u128_pos hden
      by_cases hrate : input.standard_upkeep_rate_num > input.standard_upkeep_rate_den
      · simp only [hrate, ↓reduceIte, WP.spec_ok]
        have hgt : input.standard_upkeep_rate_den.val < input.standard_upkeep_rate_num.val := by
          scalar_tac
        exact ⟨hrev_pos, Or.inr hgt⟩
      · simp only [hrate, ↓reduceIte]
        have hrate_le : input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val := by
          scalar_tac
        by_cases hfc : input.annual_fixed_charges = 0#u128
        · simp only [hfc, ↓reduceIte, WP.spec_ok]
          exact ⟨hrev_pos, hden_pos, hrate_le, by decide⟩
        · simp only [hfc, ↓reduceIte]
          have hfc_pos : 0 < input.annual_fixed_charges.val := plc_u128_pos hfc
          by_cases hdebt : input.funded_debt_principal = 0#u128
          · simp only [hdebt, ↓reduceIte, WP.spec_ok]
            exact ⟨hrev_pos, hden_pos, hrate_le, hfc_pos, by decide⟩
          · simp only [hdebt, ↓reduceIte]
            have hdebt_pos : 0 < input.funded_debt_principal.val := plc_u128_pos hdebt
            have hov :
                0 < input.gross_revenues.val ∧
                0 < input.standard_upkeep_rate_den.val ∧
                input.standard_upkeep_rate_num.val ≤ input.standard_upkeep_rate_den.val ∧
                0 < input.annual_fixed_charges.val ∧
                0 < input.funded_debt_principal.val :=
              ⟨hrev_pos, hden_pos, hrate_le, hfc_pos, hdebt_pos⟩
            have hdebt_q : (input.funded_debt_principal.val : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdebt_pos)
            apply plc_bind_wp (plc_compute_upkeep_outputs_spec input hrev_pos hden_pos hfc_pos)
            intro o ho
            cases o with
            | none => simp only [WP.spec_ok]; exact hov
            | some upkeep =>
              dsimp only at ho
              obtain ⟨hcu, hcur_den, hcur_rat, hreq_den, hreq_rat, hsf_den, hsf_rat,
                hae_den, hae_rat, hric_den, hric_rat, hac_den, hac_rat, hunder⟩ := ho
              by_cases hprop : input.net_mortgaged_property_cost > 0#u128
              · simp only [hprop, ↓reduceIte]
                have hprop_pos : 0 < input.net_mortgaged_property_cost.val :=
                  (plc_u128_gt_zero_iff _).mp (decide_eq_true hprop)
                have hprop_q : (input.net_mortgaged_property_cost.val : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.ne_of_gt hprop_pos)
                apply plc_bind_wp
                  (reduce_rational_u128_spec input.funded_debt_principal input.net_mortgaged_property_cost)
                intro r hr
                cases r with
                | Err _ => simp only [WP.spec_ok]; exact hov
                | Ok ltv =>
                  dsimp only at hr
                  obtain ⟨_, hltv_den, hltv_cross, _⟩ := hr
                  have hltv_rat :
                      (ltv.num.val : ℚ) / (ltv.den.val : ℚ) =
                        (input.funded_debt_principal.val : ℚ) /
                          (input.net_mortgaged_property_cost.val : ℚ) := by
                    apply plc_ratU128_eq_div hltv_den hprop_q
                    have hz := congrArg (fun k : ℕ => (k : ℚ)) hltv_cross
                    simpa only [Nat.cast_mul] using hz
                  apply plc_bind_wp
                    (reduce_rational_u128_spec input.net_mortgaged_property_cost
                      input.funded_debt_principal)
                  intro r2 hr2
                  cases r2 with
                  | Err _ => simp only [WP.spec_ok]; exact hov
                  | Ok ptd =>
                    dsimp only at hr2
                    obtain ⟨_, hptd_den, hptd_cross, _⟩ := hr2
                    have hptd_rat :
                        (ptd.num.val : ℚ) / (ptd.den.val : ℚ) =
                          (input.net_mortgaged_property_cost.val : ℚ) /
                            (input.funded_debt_principal.val : ℚ) := by
                      apply plc_ratU128_eq_div hptd_den hdebt_q
                      have hz := congrArg (fun k : ℕ => (k : ℚ)) hptd_cross
                      simpa only [Nat.cast_mul] using hz
                    apply plc_bind_wp
                      (checked_sub_u128_to_i128_spec input.net_mortgaged_property_cost
                        input.funded_debt_principal)
                    intro o1 ho1
                    cases o1 with
                    | none => simp only [WP.spec_ok]; exact hov
                    | some pec =>
                      dsimp only at ho1
                      apply plc_bind_wp
                        (checked_sub_u128_to_i128_spec input.annual_principal_amortization
                          input.reported_depreciation)
                      intro o2 ho2
                      cases o2 with
                      | none => simp only [WP.spec_ok]; exact hov
                      | some amd =>
                        dsimp only at ho2
                        apply plc_bind_wp
                          (reduce_rational_u128_spec input.annual_principal_amortization
                            input.funded_debt_principal)
                        intro r3 hr3
                        cases r3 with
                        | Err _ => simp only [WP.spec_ok]; exact hov
                        | Ok amr =>
                          dsimp only at hr3
                          obtain ⟨_, hamr_den, hamr_cross, _⟩ := hr3
                          have hamr_rat :
                              (amr.num.val : ℚ) / (amr.den.val : ℚ) =
                                (input.annual_principal_amortization.val : ℚ) /
                                  (input.funded_debt_principal.val : ℚ) := by
                            apply plc_ratU128_eq_div hamr_den hdebt_q
                            have hz := congrArg (fun k : ℕ => (k : ℚ)) hamr_cross
                            simpa only [Nat.cast_mul] using hz
                          apply plc_bind_wp
                            (reduce_rational_u128_spec input.reported_depreciation
                              input.net_mortgaged_property_cost)
                          intro r4 hr4
                          cases r4 with
                          | Err _ => simp only [WP.spec_ok]; exact hov
                          | Ok dr =>
                            dsimp only at hr4
                            obtain ⟨_, hdr_den, hdr_cross, _⟩ := hr4
                            have hdr_rat :
                                (dr.num.val : ℚ) / (dr.den.val : ℚ) =
                                  (input.reported_depreciation.val : ℚ) /
                                    (input.net_mortgaged_property_cost.val : ℚ) := by
                              apply plc_ratU128_eq_div hdr_den hprop_q
                              have hz := congrArg (fun k : ℕ => (k : ℚ)) hdr_cross
                              simpa only [Nat.cast_mul] using hz
                            simp only [WP.spec_ok]
                            exact ⟨hrev_pos, hden_pos, hrate_le, hfc_pos, hdebt_pos,
                              hcu, hcur_den, hcur_rat, hreq_den, hreq_rat, hsf_den, hsf_rat,
                              hae_den, hae_rat, hric_den, hric_rat, hac_den, hac_rat,
                              ⟨hprop_pos, hltv_den, hltv_rat⟩,
                              hptd_den, hptd_rat, ho1, ho2, hamr_den, hamr_rat,
                              ⟨hprop_pos, hdr_den, hdr_rat⟩,
                              hunder, plc_u128_lt_iff _ _⟩
              · simp only [hprop, ↓reduceIte]
                have hprop_zero : input.net_mortgaged_property_cost.val = 0 := by
                  have hnot : ¬ (0 < input.net_mortgaged_property_cost.val) :=
                    fun h => hprop (by scalar_tac)
                  omega
                apply plc_bind_wp
                  (reduce_rational_u128_spec input.net_mortgaged_property_cost
                    input.funded_debt_principal)
                intro r hr
                cases r with
                | Err _ => simp only [WP.spec_ok]; exact hov
                | Ok ptd =>
                  dsimp only at hr
                  obtain ⟨_, hptd_den, hptd_cross, _⟩ := hr
                  have hptd_rat :
                      (ptd.num.val : ℚ) / (ptd.den.val : ℚ) =
                        (input.net_mortgaged_property_cost.val : ℚ) /
                          (input.funded_debt_principal.val : ℚ) := by
                    apply plc_ratU128_eq_div hptd_den hdebt_q
                    have hz := congrArg (fun k : ℕ => (k : ℚ)) hptd_cross
                    simpa only [Nat.cast_mul] using hz
                  apply plc_bind_wp
                    (checked_sub_u128_to_i128_spec input.net_mortgaged_property_cost
                      input.funded_debt_principal)
                  intro o1 ho1
                  cases o1 with
                  | none => simp only [WP.spec_ok]; exact hov
                  | some pec =>
                    dsimp only at ho1
                    apply plc_bind_wp
                      (checked_sub_u128_to_i128_spec input.annual_principal_amortization
                        input.reported_depreciation)
                    intro o2 ho2
                    cases o2 with
                    | none => simp only [WP.spec_ok]; exact hov
                    | some amd =>
                      dsimp only at ho2
                      apply plc_bind_wp
                        (reduce_rational_u128_spec input.annual_principal_amortization
                          input.funded_debt_principal)
                      intro r1 hr1
                      cases r1 with
                      | Err _ => simp only [WP.spec_ok]; exact hov
                      | Ok amr =>
                        dsimp only at hr1
                        obtain ⟨_, hamr_den, hamr_cross, _⟩ := hr1
                        have hamr_rat :
                            (amr.num.val : ℚ) / (amr.den.val : ℚ) =
                              (input.annual_principal_amortization.val : ℚ) /
                                (input.funded_debt_principal.val : ℚ) := by
                          apply plc_ratU128_eq_div hamr_den hdebt_q
                          have hz := congrArg (fun k : ℕ => (k : ℚ)) hamr_cross
                          simpa only [Nat.cast_mul] using hz
                        simp only [WP.spec_ok]
                        exact ⟨hrev_pos, hden_pos, hrate_le, hfc_pos, hdebt_pos,
                          hcu, hcur_den, hcur_rat, hreq_den, hreq_rat, hsf_den, hsf_rat,
                          hae_den, hae_rat, hric_den, hric_rat, hac_den, hac_rat,
                          hprop_zero, hptd_den, hptd_rat, ho1, ho2, hamr_den, hamr_rat,
                          hprop_zero, hunder, plc_u128_lt_iff _ _⟩

/-- Exact upkeep and fixed-charge coverage conservation laws:
    1. `upkeep_adjusted_ebit + upkeep_shortfall = reported_ebit`,
    2. `upkeep_shortfall + combined_upkeep = standard_upkeep_required`,
    3. `upkeep_adjusted_interest_coverage * annual_fixed_charges = upkeep_adjusted_ebit`,
    4. `reported_interest_coverage - upkeep_adjusted_interest_coverage =
        upkeep_shortfall / annual_fixed_charges`. -/
theorem property_lien_upkeep_conservation
    (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit)
    (hok : property_lien_coverage.evaluate_property_lien_coverage input =
      ok (core.result.Result.Ok a)) :
    (a.upkeep_adjusted_ebit.num.val : ℚ) / (a.upkeep_adjusted_ebit.den.val : ℚ) +
      (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) =
      (input.reported_ebit.val : ℚ) ∧
    (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) +
      (a.combined_upkeep.val : ℚ) =
      (a.standard_upkeep_required.num.val : ℚ) / (a.standard_upkeep_required.den.val : ℚ) ∧
    ((a.upkeep_adjusted_interest_coverage.num.val : ℚ) /
      (a.upkeep_adjusted_interest_coverage.den.val : ℚ)) *
      (input.annual_fixed_charges.val : ℚ) =
      (a.upkeep_adjusted_ebit.num.val : ℚ) / (a.upkeep_adjusted_ebit.den.val : ℚ) ∧
    (a.reported_interest_coverage.num.val : ℚ) / (a.reported_interest_coverage.den.val : ℚ) -
      (a.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a.upkeep_adjusted_interest_coverage.den.val : ℚ) =
      ((a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ)) /
        (input.annual_fixed_charges.val : ℚ) := by
  have hspec := evaluate_property_lien_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, _, hfc_pos, _, _, _, _, _, _, _, hsf, _, hae, _, hric, _, hac, _⟩ := hspec
  have hfc_q : (input.annual_fixed_charges.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hfc_pos)
  refine ⟨by rw [hae]; ring, by rw [hsf]; ring, ?_, ?_⟩
  · rw [hac, hae]; exact div_mul_cancel₀ _ hfc_q
  · rw [hric, hac, sub_div]; ring

/-- Graham and Dodd Ch. 49 Form II (p. 660) combined maintenance-and-depreciation
    substitution invariance: shifting dollars between maintenance expense and
    depreciation charge while holding their sum constant leaves all upkeep-side
    ratios, shortfalls, adjusted EBIT, adjusted fixed-charge coverage, and the
    under-maintenance flag completely invariant. -/
theorem property_lien_maintenance_depreciation_substitution_invariance
    (i1 i2 : KernelPropertyLienInput) (a1 a2 : KernelPropertyLienAudit)
    (hok1 : property_lien_coverage.evaluate_property_lien_coverage i1 =
      ok (core.result.Result.Ok a1))
    (hok2 : property_lien_coverage.evaluate_property_lien_coverage i2 =
      ok (core.result.Result.Ok a2))
    (hrev : i1.gross_revenues = i2.gross_revenues)
    (hnum : i1.standard_upkeep_rate_num = i2.standard_upkeep_rate_num)
    (hden : i1.standard_upkeep_rate_den = i2.standard_upkeep_rate_den)
    (hebit : i1.reported_ebit = i2.reported_ebit)
    (hfc : i1.annual_fixed_charges = i2.annual_fixed_charges)
    (hsum : i1.reported_maintenance.val + i1.reported_depreciation.val =
      i2.reported_maintenance.val + i2.reported_depreciation.val) :
    a1.combined_upkeep.val = a2.combined_upkeep.val ∧
    (a1.combined_upkeep_ratio.num.val : ℚ) / (a1.combined_upkeep_ratio.den.val : ℚ) =
      (a2.combined_upkeep_ratio.num.val : ℚ) / (a2.combined_upkeep_ratio.den.val : ℚ) ∧
    (a1.standard_upkeep_required.num.val : ℚ) / (a1.standard_upkeep_required.den.val : ℚ) =
      (a2.standard_upkeep_required.num.val : ℚ) / (a2.standard_upkeep_required.den.val : ℚ) ∧
    (a1.upkeep_shortfall.num.val : ℚ) / (a1.upkeep_shortfall.den.val : ℚ) =
      (a2.upkeep_shortfall.num.val : ℚ) / (a2.upkeep_shortfall.den.val : ℚ) ∧
    (a1.upkeep_adjusted_ebit.num.val : ℚ) / (a1.upkeep_adjusted_ebit.den.val : ℚ) =
      (a2.upkeep_adjusted_ebit.num.val : ℚ) / (a2.upkeep_adjusted_ebit.den.val : ℚ) ∧
    (a1.upkeep_adjusted_interest_coverage.num.val : ℚ) /
      (a1.upkeep_adjusted_interest_coverage.den.val : ℚ) =
      (a2.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a2.upkeep_adjusted_interest_coverage.den.val : ℚ) ∧
    a1.under_maintained = a2.under_maintained := by
  have hs1 := evaluate_property_lien_coverage_spec i1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_property_lien_coverage_spec i2
  rw [hok2, WP.spec_ok] at hs2
  obtain ⟨_, _, _, _, _, hcu1, _, hcur1, _, hreq1, hsf1_den, hsf1, _, hae1, _, _, _, hac1,
    _, _, _, _, _, _, _, _, hunder1, _⟩ := hs1
  obtain ⟨_, _, _, _, _, hcu2, _, hcur2, _, hreq2, hsf2_den, hsf2, _, hae2, _, _, _, hac2,
    _, _, _, _, _, _, _, _, hunder2, _⟩ := hs2
  have hcu_eq : a1.combined_upkeep.val = a2.combined_upkeep.val := by rw [hcu1, hcu2, hsum]
  have hcur_eq :
      (a1.combined_upkeep_ratio.num.val : ℚ) / (a1.combined_upkeep_ratio.den.val : ℚ) =
      (a2.combined_upkeep_ratio.num.val : ℚ) / (a2.combined_upkeep_ratio.den.val : ℚ) := by
    rw [hcur1, hcur2, hcu_eq, hrev]
  have hreq_eq :
      (a1.standard_upkeep_required.num.val : ℚ) / (a1.standard_upkeep_required.den.val : ℚ) =
      (a2.standard_upkeep_required.num.val : ℚ) / (a2.standard_upkeep_required.den.val : ℚ) := by
    rw [hreq1, hreq2, hrev, hnum, hden]
  have hsf_eq :
      (a1.upkeep_shortfall.num.val : ℚ) / (a1.upkeep_shortfall.den.val : ℚ) =
      (a2.upkeep_shortfall.num.val : ℚ) / (a2.upkeep_shortfall.den.val : ℚ) := by
    rw [hsf1, hsf2, hreq_eq, hcu_eq]
  have hae_eq :
      (a1.upkeep_adjusted_ebit.num.val : ℚ) / (a1.upkeep_adjusted_ebit.den.val : ℚ) =
      (a2.upkeep_adjusted_ebit.num.val : ℚ) / (a2.upkeep_adjusted_ebit.den.val : ℚ) := by
    rw [hae1, hae2, hebit, hsf_eq]
  have hac_eq :
      (a1.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a1.upkeep_adjusted_interest_coverage.den.val : ℚ) =
      (a2.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a2.upkeep_adjusted_interest_coverage.den.val : ℚ) := by
    rw [hac1, hac2, hebit, hfc, hsf_eq]
  have hunder_eq : a1.under_maintained = a2.under_maintained := by
    apply Bool.eq_iff_iff.mpr
    rw [hunder1, hunder2]
    have hd1 : (0 : ℚ) < (a1.upkeep_shortfall.den.val : ℚ) := by exact_mod_cast hsf1_den
    have hd2 : (0 : ℚ) < (a2.upkeep_shortfall.den.val : ℚ) := by exact_mod_cast hsf2_den
    have h1 : 0 < a1.upkeep_shortfall.num.val ↔
        0 < (a1.upkeep_shortfall.num.val : ℚ) / (a1.upkeep_shortfall.den.val : ℚ) := by
      rw [lt_div_iff₀ hd1, zero_mul]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    have h2 : 0 < a2.upkeep_shortfall.num.val ↔
        0 < (a2.upkeep_shortfall.num.val : ℚ) / (a2.upkeep_shortfall.den.val : ℚ) := by
      rw [lt_div_iff₀ hd2, zero_mul]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    rw [h1, h2, hsf_eq]
  exact ⟨hcu_eq, hcur_eq, hreq_eq, hsf_eq, hae_eq, hac_eq, hunder_eq⟩

/-- Under-maintenance overstatement law: a company is flagged under-maintained if
    and only if its combined upkeep ratio falls strictly below the benchmark rate,
    which holds if and only if upkeep-adjusted EBIT is strictly below reported EBIT,
    and if and only if upkeep-adjusted fixed-charge coverage is strictly below
    reported fixed-charge coverage. -/
theorem property_lien_under_maintenance_overstatement_law
    (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit)
    (hok : property_lien_coverage.evaluate_property_lien_coverage input =
      ok (core.result.Result.Ok a)) :
    (a.under_maintained = true ↔
      (a.combined_upkeep_ratio.num.val : ℚ) / (a.combined_upkeep_ratio.den.val : ℚ) <
        (input.standard_upkeep_rate_num.val : ℚ) / (input.standard_upkeep_rate_den.val : ℚ)) ∧
    (a.under_maintained = true ↔
      (a.upkeep_adjusted_ebit.num.val : ℚ) / (a.upkeep_adjusted_ebit.den.val : ℚ) <
        (input.reported_ebit.val : ℚ)) ∧
    (a.under_maintained = true ↔
      (a.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a.upkeep_adjusted_interest_coverage.den.val : ℚ) <
        (a.reported_interest_coverage.num.val : ℚ) /
          (a.reported_interest_coverage.den.val : ℚ)) := by
  have hspec := evaluate_property_lien_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hrev_pos, _, _, hfc_pos, _, _, _, hcur, _, hreq, hsf_den, hsf,
    _, hae, _, hric, _, hac, _, _, _, _, _, _, _, _, hunder, _⟩ := hspec
  have hrev_q : (0 : ℚ) < (input.gross_revenues.val : ℚ) := by exact_mod_cast hrev_pos
  have hfc_q : (0 : ℚ) < (input.annual_fixed_charges.val : ℚ) := by exact_mod_cast hfc_pos
  have hsf_den_q : (0 : ℚ) < (a.upkeep_shortfall.den.val : ℚ) := by exact_mod_cast hsf_den
  have hsf_pos_iff : a.under_maintained = true ↔
      0 < (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) := by
    rw [hunder, lt_div_iff₀ hsf_den_q, zero_mul]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hsf_pos_iff, hsf, hreq, hcur, sub_pos, div_lt_iff₀ hrev_q]
    constructor
    · intro h; linarith
    · intro h; linarith
  · rw [hsf_pos_iff, hae]
    constructor <;> intro h <;> linarith
  · rw [hsf_pos_iff, hac, hric, div_lt_div_iff_of_pos_right hfc_q]
    constructor <;> intro h <;> linarith

/-- Ch. 10 real-estate and mortgage lien reciprocity law (New York statutory 60%
    LTV / 1.667x property-coverage test): whenever net mortgaged property cost is
    positive, `debt_to_property_ratio` is present and is the exact reciprocal of
    `property_to_debt_coverage`, full coverage (`≥ 1`) is equivalent to non-negative
    `property_excess_cushion`, and `LTV ≤ 3/5` holds if and only if property
    coverage is at least `5/3`. -/
theorem property_lien_ltv_property_coverage_reciprocity
    (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit)
    (hok : property_lien_coverage.evaluate_property_lien_coverage input =
      ok (core.result.Result.Ok a))
    (hprop : 0 < input.net_mortgaged_property_cost.val) :
    ∃ ltv, a.debt_to_property_ratio = some ltv ∧
      ((ltv.num.val : ℚ) / (ltv.den.val : ℚ)) *
        ((a.property_to_debt_coverage.num.val : ℚ) /
          (a.property_to_debt_coverage.den.val : ℚ)) = 1 ∧
      ((ltv.num.val : ℚ) / (ltv.den.val : ℚ) ≤ 1 ↔
        1 ≤ (a.property_to_debt_coverage.num.val : ℚ) /
          (a.property_to_debt_coverage.den.val : ℚ)) ∧
      (0 ≤ a.property_excess_cushion.val ↔
        1 ≤ (a.property_to_debt_coverage.num.val : ℚ) /
          (a.property_to_debt_coverage.den.val : ℚ)) ∧
      ((ltv.num.val : ℚ) / (ltv.den.val : ℚ) ≤ 3 / 5 ↔
        5 / 3 ≤ (a.property_to_debt_coverage.num.val : ℚ) /
          (a.property_to_debt_coverage.den.val : ℚ)) := by
  have hspec := evaluate_property_lien_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, _, _, hdebt_pos, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hltv_opt, _, hptd, hpec, _⟩ := hspec
  cases hopt : a.debt_to_property_ratio with
  | none =>
    rw [hopt] at hltv_opt
    omega
  | some ltv =>
    rw [hopt] at hltv_opt
    obtain ⟨_, _, hltv⟩ := hltv_opt
    have hprop_q : (0 : ℚ) < (input.net_mortgaged_property_cost.val : ℚ) := by
      exact_mod_cast hprop
    have hdebt_q : (0 : ℚ) < (input.funded_debt_principal.val : ℚ) := by
      exact_mod_cast hdebt_pos
    have hprop_ne : (input.net_mortgaged_property_cost.val : ℚ) ≠ 0 := ne_of_gt hprop_q
    have hdebt_ne : (input.funded_debt_principal.val : ℚ) ≠ 0 := ne_of_gt hdebt_q
    refine ⟨ltv, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hltv, hptd]; field_simp [hprop_ne, hdebt_ne]
    · rw [hltv, hptd, div_le_iff₀ hprop_q, le_div_iff₀ hdebt_q, one_mul, one_mul]
    · rw [hptd, le_div_iff₀ hdebt_q, one_mul, hpec]
      constructor
      · intro h
        have hq : (0 : ℚ) ≤ (input.net_mortgaged_property_cost.val : ℚ) -
            (input.funded_debt_principal.val : ℚ) := by
          have hz : (0 : ℚ) ≤ ((input.net_mortgaged_property_cost.val : ℤ) -
              (input.funded_debt_principal.val : ℤ) : ℚ) := by exact_mod_cast h
          simpa only [Int.cast_sub, Int.cast_natCast] using hz
        linarith
      · intro h
        have hq : (input.funded_debt_principal.val : ℚ) ≤
            (input.net_mortgaged_property_cost.val : ℚ) := h
        have hn : input.funded_debt_principal.val ≤ input.net_mortgaged_property_cost.val := by
          exact_mod_cast hq
        omega
    · rw [hltv, hptd, div_le_iff₀ hprop_q, le_div_iff₀ hdebt_q]
      constructor <;> intro h <;> linarith

/-- Ch. 10 railroad equipment-trust cushion law (pp. 187-189):
    1. `debt_retires_faster_than_depreciation = true` iff `0 < amortization_minus_depreciation`.
    2. Whenever pledged property is positive, `depreciation_rate_on_property` is
       present and `amortization_rate * debt - depreciation_rate * property =
       amortization_minus_depreciation`.
    3. Moreover, if the debt does not exceed the pledged property (`debt ≤ property`)
       and debt retires faster in dollars than depreciation, then the annual
       percentage debt retirement rate strictly exceeds the annual percentage
       depreciation rate on the pledged equipment. -/
theorem property_lien_equipment_trust_cushion_law
    (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit)
    (hok : property_lien_coverage.evaluate_property_lien_coverage input =
      ok (core.result.Result.Ok a))
    (hprop : 0 < input.net_mortgaged_property_cost.val) :
    (a.debt_retires_faster_than_depreciation = true ↔
      0 < a.amortization_minus_depreciation.val) ∧
    ∃ dep_rate, a.depreciation_rate_on_property = some dep_rate ∧
      ((a.amortization_rate.num.val : ℚ) / (a.amortization_rate.den.val : ℚ)) *
        (input.funded_debt_principal.val : ℚ) -
      ((dep_rate.num.val : ℚ) / (dep_rate.den.val : ℚ)) *
        (input.net_mortgaged_property_cost.val : ℚ) =
        (a.amortization_minus_depreciation.val : ℚ) ∧
      (input.funded_debt_principal.val ≤ input.net_mortgaged_property_cost.val →
        a.debt_retires_faster_than_depreciation = true →
        (dep_rate.num.val : ℚ) / (dep_rate.den.val : ℚ) <
          (a.amortization_rate.num.val : ℚ) / (a.amortization_rate.den.val : ℚ)) := by
  have hspec := evaluate_property_lien_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, _, _, hdebt_pos, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hamd, _, hamr, hdr_opt, _, hfast⟩ := hspec
  have hfast_iff : a.debt_retires_faster_than_depreciation = true ↔
      0 < a.amortization_minus_depreciation.val := by
    rw [hfast, hamd]; omega
  cases hopt : a.depreciation_rate_on_property with
  | none =>
    rw [hopt] at hdr_opt
    omega
  | some dep_rate =>
    rw [hopt] at hdr_opt
    obtain ⟨_, _, hdr⟩ := hdr_opt
    have hprop_q : (0 : ℚ) < (input.net_mortgaged_property_cost.val : ℚ) := by
      exact_mod_cast hprop
    have hdebt_q : (0 : ℚ) < (input.funded_debt_principal.val : ℚ) := by
      exact_mod_cast hdebt_pos
    refine ⟨hfast_iff, dep_rate, rfl, ?_, ?_⟩
    · rw [hamr, hdr, div_mul_cancel₀ _ (ne_of_gt hdebt_q), div_mul_cancel₀ _ (ne_of_gt hprop_q),
        hamd]
      simp only [Int.cast_sub, Int.cast_natCast]
    · intro hle hflag
      have hlt_nat : input.reported_depreciation.val < input.annual_principal_amortization.val :=
        hfast.mp hflag
      have hlt_q : (input.reported_depreciation.val : ℚ) <
          (input.annual_principal_amortization.val : ℚ) := by exact_mod_cast hlt_nat
      have hle_q : (input.funded_debt_principal.val : ℚ) ≤
          (input.net_mortgaged_property_cost.val : ℚ) := by exact_mod_cast hle
      have hdep_nonneg : (0 : ℚ) ≤ (input.reported_depreciation.val : ℚ) := Nat.cast_nonneg _
      rw [hdr, hamr, div_lt_div_iff₀ hprop_q hdebt_q]
      have h1 : (input.reported_depreciation.val : ℚ) * (input.funded_debt_principal.val : ℚ) ≤
          (input.reported_depreciation.val : ℚ) * (input.net_mortgaged_property_cost.val : ℚ) :=
        mul_le_mul_of_nonneg_left hle_q hdep_nonneg
      have h2 : (input.reported_depreciation.val : ℚ) *
            (input.net_mortgaged_property_cost.val : ℚ) <
          (input.annual_principal_amortization.val : ℚ) *
            (input.net_mortgaged_property_cost.val : ℚ) :=
        mul_lt_mul_of_pos_right hlt_q hprop_q
      exact lt_of_le_of_lt h1 h2

/-- Standard upkeep exact-match identity: when combined maintenance plus depreciation
    exactly equals the benchmark percentage of gross revenues, `under_maintained` is
    `false`, `upkeep_shortfall = 0`, `upkeep_adjusted_ebit = reported_ebit`, and
    `upkeep_adjusted_interest_coverage = reported_interest_coverage`. -/
theorem property_lien_standard_upkeep_exact_match_identity
    (input : KernelPropertyLienInput) (a : KernelPropertyLienAudit)
    (hok : property_lien_coverage.evaluate_property_lien_coverage input =
      ok (core.result.Result.Ok a))
    (hmatch :
      (a.combined_upkeep_ratio.num.val : ℚ) / (a.combined_upkeep_ratio.den.val : ℚ) =
        (input.standard_upkeep_rate_num.val : ℚ) / (input.standard_upkeep_rate_den.val : ℚ)) :
    a.under_maintained = false ∧
    (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) = 0 ∧
    (a.upkeep_adjusted_ebit.num.val : ℚ) / (a.upkeep_adjusted_ebit.den.val : ℚ) =
      (input.reported_ebit.val : ℚ) ∧
    (a.upkeep_adjusted_interest_coverage.num.val : ℚ) /
      (a.upkeep_adjusted_interest_coverage.den.val : ℚ) =
      (a.reported_interest_coverage.num.val : ℚ) /
        (a.reported_interest_coverage.den.val : ℚ) := by
  have hspec := evaluate_property_lien_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hrev_pos, _, _, _, _, _, _, hcur, _, hreq, hsf_den, hsf,
    _, hae, _, hric, _, hac, _, _, _, _, _, _, _, _, hunder, _⟩ := hspec
  have hrev_ne : (input.gross_revenues.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hrev_pos)
  have hsf_zero : (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) = 0 := by
    rw [hsf, hreq, ← hmatch, hcur, mul_div_cancel₀ _ hrev_ne, sub_self]
  have hunder_false : a.under_maintained = false := by
    cases hb : a.under_maintained
    · rfl
    · have hpos : 0 < a.upkeep_shortfall.num.val := hunder.mp hb
      have hpos_q : (0 : ℚ) < (a.upkeep_shortfall.num.val : ℚ) := by exact_mod_cast hpos
      have hden_q : (0 : ℚ) < (a.upkeep_shortfall.den.val : ℚ) := by exact_mod_cast hsf_den
      have hdiv_pos : (0 : ℚ) <
          (a.upkeep_shortfall.num.val : ℚ) / (a.upkeep_shortfall.den.val : ℚ) :=
        div_pos hpos_q hden_q
      linarith
  refine ⟨hunder_false, hsf_zero, ?_, ?_⟩
  · rw [hae, hsf_zero, sub_zero]
  · rw [hac, hric, hsf_zero, sub_zero]

/-- Monotonicity with respect to the standard upkeep norm and funded debt burden:
    1. Raising the standard upkeep benchmark rate (holding revenues, upkeep, EBIT,
       and fixed charges fixed) raises `standard_upkeep_required` and `upkeep_shortfall`
       and lowers `upkeep_adjusted_ebit` and `upkeep_adjusted_interest_coverage`.
    2. Raising `funded_debt_principal` (holding `net_mortgaged_property_cost` fixed)
       lowers `property_to_debt_coverage` and `property_excess_cushion`, and when
       mortgaged property is positive, raises `debt_to_property_ratio` (LTV). -/
theorem property_lien_norm_and_debt_monotonicity
    (i1 i2 : KernelPropertyLienInput) (a1 a2 : KernelPropertyLienAudit)
    (hok1 : property_lien_coverage.evaluate_property_lien_coverage i1 =
      ok (core.result.Result.Ok a1))
    (hok2 : property_lien_coverage.evaluate_property_lien_coverage i2 =
      ok (core.result.Result.Ok a2))
    (hrev : i1.gross_revenues = i2.gross_revenues)
    (hupkeep : i1.reported_maintenance.val + i1.reported_depreciation.val =
      i2.reported_maintenance.val + i2.reported_depreciation.val)
    (hebit : i1.reported_ebit = i2.reported_ebit)
    (hfc : i1.annual_fixed_charges = i2.annual_fixed_charges)
    (hprop_eq : i1.net_mortgaged_property_cost = i2.net_mortgaged_property_cost)
    (hrate_le :
      (i1.standard_upkeep_rate_num.val : ℚ) / (i1.standard_upkeep_rate_den.val : ℚ) ≤
        (i2.standard_upkeep_rate_num.val : ℚ) / (i2.standard_upkeep_rate_den.val : ℚ))
    (hdebt_le : i1.funded_debt_principal.val ≤ i2.funded_debt_principal.val) :
    (a1.standard_upkeep_required.num.val : ℚ) / (a1.standard_upkeep_required.den.val : ℚ) ≤
      (a2.standard_upkeep_required.num.val : ℚ) / (a2.standard_upkeep_required.den.val : ℚ) ∧
    (a1.upkeep_shortfall.num.val : ℚ) / (a1.upkeep_shortfall.den.val : ℚ) ≤
      (a2.upkeep_shortfall.num.val : ℚ) / (a2.upkeep_shortfall.den.val : ℚ) ∧
    (a2.upkeep_adjusted_ebit.num.val : ℚ) / (a2.upkeep_adjusted_ebit.den.val : ℚ) ≤
      (a1.upkeep_adjusted_ebit.num.val : ℚ) / (a1.upkeep_adjusted_ebit.den.val : ℚ) ∧
    (a2.upkeep_adjusted_interest_coverage.num.val : ℚ) /
      (a2.upkeep_adjusted_interest_coverage.den.val : ℚ) ≤
      (a1.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a1.upkeep_adjusted_interest_coverage.den.val : ℚ) ∧
    (a2.property_to_debt_coverage.num.val : ℚ) / (a2.property_to_debt_coverage.den.val : ℚ) ≤
      (a1.property_to_debt_coverage.num.val : ℚ) / (a1.property_to_debt_coverage.den.val : ℚ) ∧
    a2.property_excess_cushion.val ≤ a1.property_excess_cushion.val ∧
    (∀ ltv1 ltv2,
      a1.debt_to_property_ratio = some ltv1 →
      a2.debt_to_property_ratio = some ltv2 →
      (ltv1.num.val : ℚ) / (ltv1.den.val : ℚ) ≤ (ltv2.num.val : ℚ) / (ltv2.den.val : ℚ)) := by
  have hs1 := evaluate_property_lien_coverage_spec i1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_property_lien_coverage_spec i2
  rw [hok2, WP.spec_ok] at hs2
  obtain ⟨hrev1_pos, _, _, hfc1_pos, hdebt1_pos, hcu1, _, _, _, hreq1, _, hsf1, _, hae1,
    _, _, _, hac1, hltv1_opt, _, hptd1, hpec1, _⟩ := hs1
  obtain ⟨_, _, _, _, hdebt2_pos, hcu2, _, _, _, hreq2, _, hsf2, _, hae2,
    _, _, _, hac2, hltv2_opt, _, hptd2, hpec2, _⟩ := hs2
  have hrev_q : (0 : ℚ) ≤ (i1.gross_revenues.val : ℚ) := Nat.cast_nonneg _
  have hfc_q : (0 : ℚ) < (i1.annual_fixed_charges.val : ℚ) := by exact_mod_cast hfc1_pos
  have hreq_le :
      (a1.standard_upkeep_required.num.val : ℚ) / (a1.standard_upkeep_required.den.val : ℚ) ≤
        (a2.standard_upkeep_required.num.val : ℚ) / (a2.standard_upkeep_required.den.val : ℚ) := by
    rw [hreq1, hreq2, ← hrev]
    exact mul_le_mul_of_nonneg_left hrate_le hrev_q
  have hcu_eq : a1.combined_upkeep.val = a2.combined_upkeep.val := by rw [hcu1, hcu2, hupkeep]
  have hsf_le :
      (a1.upkeep_shortfall.num.val : ℚ) / (a1.upkeep_shortfall.den.val : ℚ) ≤
        (a2.upkeep_shortfall.num.val : ℚ) / (a2.upkeep_shortfall.den.val : ℚ) := by
    rw [hsf1, hsf2, hcu_eq]; linarith
  have hae_le :
      (a2.upkeep_adjusted_ebit.num.val : ℚ) / (a2.upkeep_adjusted_ebit.den.val : ℚ) ≤
        (a1.upkeep_adjusted_ebit.num.val : ℚ) / (a1.upkeep_adjusted_ebit.den.val : ℚ) := by
    rw [hae1, hae2, ← hebit]; linarith
  have hac_le :
      (a2.upkeep_adjusted_interest_coverage.num.val : ℚ) /
        (a2.upkeep_adjusted_interest_coverage.den.val : ℚ) ≤
        (a1.upkeep_adjusted_interest_coverage.num.val : ℚ) /
          (a1.upkeep_adjusted_interest_coverage.den.val : ℚ) := by
    rw [hac1, hac2, ← hebit, ← hfc]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hfc_q)
  have hptd_le :
      (a2.property_to_debt_coverage.num.val : ℚ) / (a2.property_to_debt_coverage.den.val : ℚ) ≤
        (a1.property_to_debt_coverage.num.val : ℚ) / (a1.property_to_debt_coverage.den.val : ℚ) := by
    rw [hptd1, hptd2, ← hprop_eq]
    have hd1 : (0 : ℚ) < (i1.funded_debt_principal.val : ℚ) := by exact_mod_cast hdebt1_pos
    have hd2 : (0 : ℚ) < (i2.funded_debt_principal.val : ℚ) := by exact_mod_cast hdebt2_pos
    rw [div_le_div_iff₀ hd2 hd1]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdebt_le) (Nat.cast_nonneg _)
  have hpec_le : a2.property_excess_cushion.val ≤ a1.property_excess_cushion.val := by
    rw [hpec1, hpec2, ← hprop_eq]; omega
  refine ⟨hreq_le, hsf_le, hae_le, hac_le, hptd_le, hpec_le, ?_⟩
  intro ltv1 ltv2 h1 h2
  rw [h1] at hltv1_opt; rw [h2] at hltv2_opt
  obtain ⟨hprop1_pos, _, hltv1⟩ := hltv1_opt
  obtain ⟨_, _, hltv2⟩ := hltv2_opt
  rw [hltv1, hltv2, ← hprop_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdebt_le) (Nat.cast_nonneg _)

end SecurityAnalysis
