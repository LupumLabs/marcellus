/-
  Machine-checked proofs of Ch. 44 and Ch. 29 capital-allocation mechanics:
  share repurchases vs. pro-rata cash dividends, zero-sum continuing-vs-selling
  book-value wealth transfer conservation, the White Motor Co. below-book
  repurchase transfer law, Westmoreland Coal pro-rata dividend neutrality, and
  the EPS vs. cash-yield crossover (Graham and Dodd, Security Analysis, Ch. 44,
  pp. 575-590, and Ch. 29).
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
open SecurityAnalysis.Generated.repurchase_allocation

namespace SecurityAnalysis

private theorem ra_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ra_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ra_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem ra_u128_gt_zero_iff (x : Std.U128) :
    decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem ra_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem ra_i128_ge_zero_iff (x : Std.I128) :
    (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

private theorem ra_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem ra_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem ra_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ra_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ra_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem ra_cmp_u256_spec (a b : U256) :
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

private theorem ra_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem ra_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val
  rw [hhi, zero_mul, zero_add]

private theorem ra_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem ra_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    repurchase_allocation.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold repurchase_allocation.scale_i128_acc
  apply ra_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte]
    apply ra_bind_wp (ra_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_nonneg : 0 ≤ v.val := (ra_i128_ge_zero_iff v).mp hge
    have hmag_eq : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nonneg]
    rw [hu, ra_zero_u256_val]
    push_cast
    rw [hmag_eq, sub_zero]
  · simp only [hge, ↓reduceIte]
    apply ra_bind_wp (ra_mul_u128_wide_spec mag f); intro u hu
    simp only [WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have hnot : ¬ (0 ≤ v.val) := fun h => hge ((ra_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_eq : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, ra_zero_u256_val]
    push_cast
    rw [hmag_eq]
    ring

private theorem ra_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    repurchase_allocation.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold repurchase_allocation.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ra_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ra_u128_pos hd2
      apply ra_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_mag : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply ra_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩
          dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_eq : u256Val m1 * g1.val = u256Val mag :=
            ra_nat_div_exact_mul hg1_dvd_mag hr1_lt hdiv1
          apply ra_bind_wp (ra_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red_val
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red_val]; exact Nat.div_mul_cancel hg1_dvd_d1
          apply ra_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply ra_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩
              dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 :=
                ra_nat_div_exact_mul hg2_dvd_m1 hr2_lt hdiv2
              apply ra_bind_wp (ra_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red_val
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red_val]; exact Nat.div_mul_cancel hg2_dvd_d2
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_lo : u256Val m2 = m2.lo.val := ra_u256_hi_eq_zero m2 hhi
                apply ra_bind_wp (ra_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  dsimp only at ho4
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hm2_lo, ← hd1_mul, ← hd2_mul, ← hm1_eq, ← hm2_eq]
                    ring

private theorem ra_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    repurchase_allocation.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold repurchase_allocation.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ra_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ra_u128_pos hd2
      apply ra_bind_wp (ra_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord
        apply ra_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply ra_bind_wp (ra_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply ra_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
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
        apply ra_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply ra_bind_wp (ra_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply ra_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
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

private theorem ra_ratU128_eq_div {r : RationalU128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem ra_ratI128_eq_div {r : RationalI128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) (h : (r.num.val : ℚ) * d = n * (r.den.val : ℚ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = n / d :=
  (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdq).mpr h

private theorem ra_cont_value_rat
    {e1 num : ℤ} {n0 n1 d den : ℕ}
    (hn0 : 0 < n0) (hn1 : 0 < n1) (hden : 0 < den)
    (hcross : num * ((n0 : ℤ) * (n1 : ℤ)) =
      (e1 * (n0 : ℤ) + ((n1 * d : ℕ) : ℤ)) * (den : ℤ)) :
    (num : ℚ) / (den : ℚ) = (e1 : ℚ) / (n1 : ℚ) + (d : ℚ) / (n0 : ℚ) := by
  have hn0_q : (n0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
  have hn1_q : (n1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (num : ℚ) * ((n0 : ℚ) * (n1 : ℚ)) =
      ((e1 : ℚ) * (n0 : ℚ) + (n1 : ℚ) * (d : ℚ)) * (den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hn0_q, hn1_q, hden_q]
  linarith

private theorem ra_transfer_rat
    {e0 wt_num : ℤ} {k n0 d r wt_den : ℕ}
    (hn0 : 0 < n0) (hden : 0 < wt_den)
    (hcross : wt_num * (n0 : ℤ) =
      (e0 * (k : ℤ) - ((k * d : ℕ) : ℤ) - ((n0 * r : ℕ) : ℤ)) * (wt_den : ℤ)) :
    (wt_num : ℚ) / (wt_den : ℚ) =
      ((k : ℚ) * ((e0 : ℚ) - (d : ℚ)) - (n0 : ℚ) * (r : ℚ)) / (n0 : ℚ) := by
  have hn0_q : (n0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
  have hden_q : (wt_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (wt_num : ℚ) * (n0 : ℚ) =
      ((e0 : ℚ) * (k : ℚ) - (k : ℚ) * (d : ℚ) - (n0 : ℚ) * (r : ℚ)) * (wt_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hn0_q, hden_q]
  linarith

private theorem ra_accretion_rat
    {e0 acc_num : ℤ} {k n0 n1 d r acc_den : ℕ}
    (hn0 : 0 < n0) (hn1 : 0 < n1) (hden : 0 < acc_den)
    (hcross : acc_num * ((n0 : ℤ) * (n1 : ℤ)) =
      (e0 * (k : ℤ) - ((k * d : ℕ) : ℤ) - ((n0 * r : ℕ) : ℤ)) * (acc_den : ℤ)) :
    (acc_num : ℚ) / (acc_den : ℚ) =
      ((k : ℚ) * ((e0 : ℚ) - (d : ℚ)) - (n0 : ℚ) * (r : ℚ)) / ((n0 : ℚ) * (n1 : ℚ)) := by
  have hn0_q : (n0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
  have hn1_q : (n1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
  have hden_q : (acc_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (acc_num : ℚ) * ((n0 : ℚ) * (n1 : ℚ)) =
      ((e0 : ℚ) * (k : ℚ) - (k : ℚ) * (d : ℚ) - (n0 : ℚ) * (r : ℚ)) * (acc_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hn0_q, hn1_q, hden_q]
  linarith

private theorem ra_ending_ep_rat
    {earn ep_num : ℤ} {c yn yd ep_den : ℕ}
    (hyd : 0 < yd) (hden : 0 < ep_den)
    (hcross : ep_num * (yd : ℤ) =
      (earn * (yd : ℤ) - ((c * yn : ℕ) : ℤ)) * (ep_den : ℤ)) :
    (ep_num : ℚ) / (ep_den : ℚ) =
      (earn : ℚ) - (c : ℚ) * ((yn : ℚ) / (yd : ℚ)) := by
  have hyd_q : (yd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hyd)
  have hden_q : (ep_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (ep_num : ℚ) * (yd : ℚ) =
      ((earn : ℚ) * (yd : ℚ) - (c : ℚ) * (yn : ℚ)) * (ep_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hyd_q, hden_q]
  linarith

private theorem ra_ending_eps_rat
    {earn eps_num : ℤ} {c yn yd n1 eps_den : ℕ}
    (hyd : 0 < yd) (hn1 : 0 < n1) (hden : 0 < eps_den)
    (hcross : eps_num * ((yd : ℤ) * (n1 : ℤ)) =
      (earn * (yd : ℤ) - ((c * yn : ℕ) : ℤ)) * (eps_den : ℤ)) :
    (eps_num : ℚ) / (eps_den : ℚ) =
      ((earn : ℚ) - (c : ℚ) * ((yn : ℚ) / (yd : ℚ))) / (n1 : ℚ) := by
  have hyd_q : (yd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hyd)
  have hn1_q : (n1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
  have hden_q : (eps_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hq : (eps_num : ℚ) * ((yd : ℚ) * (n1 : ℚ)) =
      ((earn : ℚ) * (yd : ℚ) - (c : ℚ) * (yn : ℚ)) * (eps_den : ℚ) := by
    have hz := congrArg (fun z : ℤ => (z : ℚ)) hcross
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul] using hz
  field_simp [hyd_q, hn1_q, hden_q]
  linarith

private theorem ra_compute_transfer_outputs_spec
    (input : KernelRepurchaseAllocationInput)
    (ending_common_shares : Std.U128) (ending_common_tangible_equity : Std.I128)
    (hn0 : 0 < input.opening_common_shares.val)
    (hn1 : 0 < ending_common_shares.val) :
    repurchase_allocation.compute_transfer_outputs input ending_common_shares
      ending_common_tangible_equity ⦃ opt =>
      match opt with
      | none => True
      | some t =>
          0 < t.continuing_holder_total_value_per_share.den.val ∧
          (t.continuing_holder_total_value_per_share.num.val : ℚ) /
            (t.continuing_holder_total_value_per_share.den.val : ℚ) =
            (ending_common_tangible_equity.val : ℚ) / (ending_common_shares.val : ℚ) +
              (input.cash_dividend_total.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
          0 < t.bvps_accretion_to_continuing.den.val ∧
          (t.bvps_accretion_to_continuing.num.val : ℚ) /
            (t.bvps_accretion_to_continuing.den.val : ℚ) =
            ((input.shares_repurchased.val : ℚ) *
              ((input.opening_common_tangible_equity.val : ℚ) -
                (input.cash_dividend_total.val : ℚ)) -
              (input.opening_common_shares.val : ℚ) * (input.repurchase_cash_spent.val : ℚ)) /
              ((input.opening_common_shares.val : ℚ) * (ending_common_shares.val : ℚ)) ∧
          0 < t.aggregate_wealth_transfer_from_sellers.den.val ∧
          (t.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
            (t.aggregate_wealth_transfer_from_sellers.den.val : ℚ) =
            ((input.shares_repurchased.val : ℚ) *
              ((input.opening_common_tangible_equity.val : ℚ) -
                (input.cash_dividend_total.val : ℚ)) -
              (input.opening_common_shares.val : ℚ) * (input.repurchase_cash_spent.val : ℚ)) /
              (input.opening_common_shares.val : ℚ) ⦄ := by
  unfold repurchase_allocation.compute_transfer_outputs
  apply ra_bind_wp
    (ra_scale_i128_acc_spec ending_common_tangible_equity input.opening_common_shares)
  intro n0_e1 hn0_e1
  apply ra_bind_wp (ra_mul_u128_wide_spec ending_common_shares input.cash_dividend_total)
  intro n1_d hn1_d
  apply ra_bind_wp (add_u256_spec n0_e1.pos n1_d)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some cont_pos =>
    dsimp only at ho
    have hcont_z : (u256Val cont_pos : ℤ) - (u256Val n0_e1.neg : ℤ) =
        ending_common_tangible_equity.val * (input.opening_common_shares.val : ℤ) +
          ((ending_common_shares.val * input.cash_dividend_total.val : ℕ) : ℤ) := by
      have hpos_z : (u256Val cont_pos : ℤ) = (u256Val n0_e1.pos : ℤ) + (u256Val n1_d : ℤ) := by
        have hz := congrArg (fun k : ℕ => (k : ℤ)) ho
        simpa only [Nat.cast_add] using hz
      rw [hpos_z, hn1_d, ← hn0_e1]; ring
    apply ra_bind_wp
      (ra_reduce_signed_u256_over_product_spec cont_pos n0_e1.neg
        input.opening_common_shares ending_common_shares)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some cont_val =>
      dsimp only at ho1
      obtain ⟨_, _, hcont_den, hcont_cross⟩ := ho1
      have hcont_cross' :
          cont_val.num.val *
            ((input.opening_common_shares.val : ℤ) * (ending_common_shares.val : ℤ)) =
            (ending_common_tangible_equity.val * (input.opening_common_shares.val : ℤ) +
              ((ending_common_shares.val * input.cash_dividend_total.val : ℕ) : ℤ)) *
              (cont_val.den.val : ℤ) := by
        rw [← hcont_z]; exact hcont_cross
      have hcont_rat := ra_cont_value_rat hn0 hn1 hcont_den hcont_cross'
      apply ra_bind_wp
        (ra_scale_i128_acc_spec input.opening_common_tangible_equity input.shares_repurchased)
      intro k_e0 hk_e0
      apply ra_bind_wp (ra_mul_u128_wide_spec input.shares_repurchased input.cash_dividend_total)
      intro k_d hk_d
      apply ra_bind_wp
        (ra_mul_u128_wide_spec input.opening_common_shares input.repurchase_cash_spent)
      intro n0_r hn0_r
      apply ra_bind_wp (add_u256_spec k_e0.neg k_d)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some neg_a =>
        dsimp only at ho2
        apply ra_bind_wp (add_u256_spec neg_a n0_r)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some transfer_neg =>
          dsimp only at ho3
          have htr_z : (u256Val k_e0.pos : ℤ) - (u256Val transfer_neg : ℤ) =
              input.opening_common_tangible_equity.val * (input.shares_repurchased.val : ℤ) -
                ((input.shares_repurchased.val * input.cash_dividend_total.val : ℕ) : ℤ) -
                ((input.opening_common_shares.val * input.repurchase_cash_spent.val : ℕ) : ℤ) := by
            have hna_z : (u256Val neg_a : ℤ) = (u256Val k_e0.neg : ℤ) + (u256Val k_d : ℤ) := by
              have hz := congrArg (fun k : ℕ => (k : ℤ)) ho2
              simpa only [Nat.cast_add] using hz
            have htn_z : (u256Val transfer_neg : ℤ) = (u256Val neg_a : ℤ) + (u256Val n0_r : ℤ) := by
              have hz := congrArg (fun k : ℕ => (k : ℤ)) ho3
              simpa only [Nat.cast_add] using hz
            rw [htn_z, hna_z, hk_d, hn0_r, ← hk_e0]; ring
          apply ra_bind_wp
            (reduce_signed_u256_over_u128_spec k_e0.pos transfer_neg input.opening_common_shares)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some p =>
            rcases p with ⟨wt_num, wt_den⟩
            dsimp only at ho4
            obtain ⟨_, hwt_den, _, hwt_cross⟩ := ho4
            have hwt_cross' :
                wt_num.val * (input.opening_common_shares.val : ℤ) =
                  (input.opening_common_tangible_equity.val * (input.shares_repurchased.val : ℤ) -
                    ((input.shares_repurchased.val * input.cash_dividend_total.val : ℕ) : ℤ) -
                    ((input.opening_common_shares.val * input.repurchase_cash_spent.val : ℕ) : ℤ)) *
                    (wt_den.val : ℤ) := by
              rw [← htr_z]; exact hwt_cross
            have hwt_rat := ra_transfer_rat hn0 hwt_den hwt_cross'
            apply ra_bind_wp
              (ra_reduce_signed_u256_over_product_spec k_e0.pos transfer_neg
                input.opening_common_shares ending_common_shares)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some acc =>
              dsimp only at ho5
              obtain ⟨_, _, hacc_den, hacc_cross⟩ := ho5
              have hacc_cross' :
                  acc.num.val *
                    ((input.opening_common_shares.val : ℤ) * (ending_common_shares.val : ℤ)) =
                    (input.opening_common_tangible_equity.val * (input.shares_repurchased.val : ℤ) -
                      ((input.shares_repurchased.val * input.cash_dividend_total.val : ℕ) : ℤ) -
                      ((input.opening_common_shares.val * input.repurchase_cash_spent.val : ℕ) : ℤ)) *
                      (acc.den.val : ℤ) := by
                rw [← htr_z]; exact hacc_cross
              have hacc_rat := ra_accretion_rat hn0 hn1 hacc_den hacc_cross'
              simp only [WP.spec_ok]
              exact ⟨hcont_den, hcont_rat, hacc_den, hacc_rat, hwt_den, hwt_rat⟩

private theorem ra_compute_earnings_outputs_spec
    (input : KernelRepurchaseAllocationInput)
    (total_cash_distributed ending_common_shares : Std.U128)
    (hn0 : 0 < input.opening_common_shares.val)
    (hn1 : 0 < ending_common_shares.val)
    (hyd : 0 < input.cash_yield_den.val) :
    repurchase_allocation.compute_earnings_outputs input total_cash_distributed
      ending_common_shares ⦃ opt =>
      match opt with
      | none => True
      | some e =>
          0 < e.opening_eps.den.val ∧
          (e.opening_eps.num.val : ℚ) / (e.opening_eps.den.val : ℚ) =
            (input.normalized_earning_power.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
          0 < e.ending_normalized_earning_power.den.val ∧
          (e.ending_normalized_earning_power.num.val : ℚ) /
            (e.ending_normalized_earning_power.den.val : ℚ) =
            (input.normalized_earning_power.val : ℚ) -
              (total_cash_distributed.val : ℚ) *
                ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ)) ∧
          0 < e.ending_eps.den.val ∧
          (e.ending_eps.num.val : ℚ) / (e.ending_eps.den.val : ℚ) =
            ((input.normalized_earning_power.val : ℚ) -
              (total_cash_distributed.val : ℚ) *
                ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ))) /
              (ending_common_shares.val : ℚ) ⦄ := by
  unfold repurchase_allocation.compute_earnings_outputs
  have hn0_q : (input.opening_common_shares.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0)
  apply ra_bind_wp
    (reduce_rational_i128_spec input.normalized_earning_power input.opening_common_shares)
  intro r hr
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok opening_eps =>
    dsimp only at hr
    obtain ⟨_, hoeps_den, hoeps_cross, _, _⟩ := hr
    have hoeps_rat :
        (opening_eps.num.val : ℚ) / (opening_eps.den.val : ℚ) =
          (input.normalized_earning_power.val : ℚ) / (input.opening_common_shares.val : ℚ) := by
      apply ra_ratI128_eq_div hoeps_den hn0_q
      have hz := congrArg (fun z : ℤ => (z : ℚ)) hoeps_cross
      simpa only [Int.cast_mul, Int.cast_natCast] using hz
    apply ra_bind_wp (ra_scale_i128_acc_spec input.normalized_earning_power input.cash_yield_den)
    intro earn_scaled hearn_scaled
    apply ra_bind_wp (ra_mul_u128_wide_spec total_cash_distributed input.cash_yield_num)
    intro foregone hforegone
    apply ra_bind_wp (add_u256_spec earn_scaled.neg foregone)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some earn_neg =>
      dsimp only at ho
      have hearn_z : (u256Val earn_scaled.pos : ℤ) - (u256Val earn_neg : ℤ) =
          input.normalized_earning_power.val * (input.cash_yield_den.val : ℤ) -
            ((total_cash_distributed.val * input.cash_yield_num.val : ℕ) : ℤ) := by
        have hneg_z : (u256Val earn_neg : ℤ) = (u256Val earn_scaled.neg : ℤ) + (u256Val foregone : ℤ) := by
          have hz := congrArg (fun k : ℕ => (k : ℤ)) ho
          simpa only [Nat.cast_add] using hz
        rw [hneg_z, hforegone, ← hearn_scaled]; ring
      apply ra_bind_wp
        (reduce_signed_u256_over_u128_spec earn_scaled.pos earn_neg input.cash_yield_den)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨ep_num, ep_den⟩
        dsimp only at ho1
        obtain ⟨_, hep_den, _, hep_cross⟩ := ho1
        have hep_cross' :
            ep_num.val * (input.cash_yield_den.val : ℤ) =
              (input.normalized_earning_power.val * (input.cash_yield_den.val : ℤ) -
                ((total_cash_distributed.val * input.cash_yield_num.val : ℕ) : ℤ)) *
                (ep_den.val : ℤ) := by
          rw [← hearn_z]; exact hep_cross
        have hep_rat := ra_ending_ep_rat hyd hep_den hep_cross'
        apply ra_bind_wp
          (ra_reduce_signed_u256_over_product_spec earn_scaled.pos earn_neg
            input.cash_yield_den ending_common_shares)
        intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some ending_eps =>
          dsimp only at ho2
          obtain ⟨_, _, heeps_den, heeps_cross⟩ := ho2
          have heeps_cross' :
              ending_eps.num.val *
                ((input.cash_yield_den.val : ℤ) * (ending_common_shares.val : ℤ)) =
                (input.normalized_earning_power.val * (input.cash_yield_den.val : ℤ) -
                  ((total_cash_distributed.val * input.cash_yield_num.val : ℕ) : ℤ)) *
                  (ending_eps.den.val : ℤ) := by
            rw [← hearn_z]; exact heeps_cross
          have heeps_rat := ra_ending_eps_rat hyd hn1 heeps_den heeps_cross'
          simp only [WP.spec_ok]
          exact ⟨hoeps_den, hoeps_rat, hep_den, hep_rat, heeps_den, heeps_rat⟩

/-- Postcondition specifying exact semantics of `evaluate_repurchase_allocation`. -/
def RepurchaseAllocationAuditSpec
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit) : Prop :=
  0 < input.opening_common_shares.val ∧
  input.shares_repurchased.val < input.opening_common_shares.val ∧
  (input.shares_repurchased.val = 0 → input.repurchase_cash_spent.val = 0) ∧
  0 < input.cash_yield_den.val ∧
  input.cash_yield_num.val ≤ input.cash_yield_den.val ∧
  a.total_cash_distributed.val = input.cash_dividend_total.val + input.repurchase_cash_spent.val ∧
  a.ending_common_shares.val = input.opening_common_shares.val - input.shares_repurchased.val ∧
  0 < a.ending_common_shares.val ∧
  a.ending_common_tangible_equity.val =
    input.opening_common_tangible_equity.val - (a.total_cash_distributed.val : ℤ) ∧
  a.ending_cash_position.val =
    (input.opening_cash_assets.val : ℤ) - (a.total_cash_distributed.val : ℤ) ∧
  0 < a.opening_bvps.den.val ∧
  (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) =
    (input.opening_common_tangible_equity.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
  0 < a.ending_bvps.den.val ∧
  (a.ending_bvps.num.val : ℚ) / (a.ending_bvps.den.val : ℚ) =
    (a.ending_common_tangible_equity.val : ℚ) / (a.ending_common_shares.val : ℚ) ∧
  0 < a.pure_dividend_ending_bvps.den.val ∧
  (a.pure_dividend_ending_bvps.num.val : ℚ) / (a.pure_dividend_ending_bvps.den.val : ℚ) =
    (a.ending_common_tangible_equity.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
  0 < a.cash_dividend_per_share.den.val ∧
  (a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ) =
    (input.cash_dividend_total.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
  (match a.implied_repurchase_price_per_share with
    | none => input.shares_repurchased.val = 0
    | some p =>
        0 < input.shares_repurchased.val ∧
        0 < p.den.val ∧
        (p.num.val : ℚ) / (p.den.val : ℚ) =
          (input.repurchase_cash_spent.val : ℚ) / (input.shares_repurchased.val : ℚ)) ∧
  0 < a.continuing_holder_total_value_per_share.den.val ∧
  (a.continuing_holder_total_value_per_share.num.val : ℚ) /
    (a.continuing_holder_total_value_per_share.den.val : ℚ) =
    (a.ending_common_tangible_equity.val : ℚ) / (a.ending_common_shares.val : ℚ) +
      (input.cash_dividend_total.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
  0 < a.bvps_accretion_to_continuing.den.val ∧
  (a.bvps_accretion_to_continuing.num.val : ℚ) /
    (a.bvps_accretion_to_continuing.den.val : ℚ) =
    ((input.shares_repurchased.val : ℚ) *
      ((input.opening_common_tangible_equity.val : ℚ) - (input.cash_dividend_total.val : ℚ)) -
      (input.opening_common_shares.val : ℚ) * (input.repurchase_cash_spent.val : ℚ)) /
      ((input.opening_common_shares.val : ℚ) * (a.ending_common_shares.val : ℚ)) ∧
  0 < a.aggregate_wealth_transfer_from_sellers.den.val ∧
  (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
    (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) =
    ((input.shares_repurchased.val : ℚ) *
      ((input.opening_common_tangible_equity.val : ℚ) - (input.cash_dividend_total.val : ℚ)) -
      (input.opening_common_shares.val : ℚ) * (input.repurchase_cash_spent.val : ℚ)) /
      (input.opening_common_shares.val : ℚ) ∧
  0 < a.opening_eps.den.val ∧
  (a.opening_eps.num.val : ℚ) / (a.opening_eps.den.val : ℚ) =
    (input.normalized_earning_power.val : ℚ) / (input.opening_common_shares.val : ℚ) ∧
  0 < a.ending_normalized_earning_power.den.val ∧
  (a.ending_normalized_earning_power.num.val : ℚ) /
    (a.ending_normalized_earning_power.den.val : ℚ) =
    (input.normalized_earning_power.val : ℚ) -
      (a.total_cash_distributed.val : ℚ) *
        ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ)) ∧
  0 < a.ending_eps.den.val ∧
  (a.ending_eps.num.val : ℚ) / (a.ending_eps.den.val : ℚ) =
    ((input.normalized_earning_power.val : ℚ) -
      (a.total_cash_distributed.val : ℚ) *
        ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ))) /
      (a.ending_common_shares.val : ℚ) ∧
  (a.white_motor_asymmetric_transfer = true ↔
    0 < input.shares_repurchased.val ∧ 0 < a.aggregate_wealth_transfer_from_sellers.num.val)

/-- Full functional specification of `evaluate_repurchase_allocation`: error
    precedence and exact rational/integer semantics for all 16 audit outputs. -/
theorem evaluate_repurchase_allocation_spec (input : KernelRepurchaseAllocationInput) :
    repurchase_allocation.evaluate_repurchase_allocation input ⦃ res =>
      match res with
      | core.result.Result.Err RepurchaseAllocationKernelError.ZeroOpeningShares =>
          input.opening_common_shares.val = 0
      | core.result.Result.Err RepurchaseAllocationKernelError.RepurchaseExhaustsShares =>
          0 < input.opening_common_shares.val ∧
          input.opening_common_shares.val ≤ input.shares_repurchased.val
      | core.result.Result.Err RepurchaseAllocationKernelError.CashSpentWithoutShares =>
          0 < input.opening_common_shares.val ∧
          input.shares_repurchased.val = 0 ∧
          0 < input.repurchase_cash_spent.val
      | core.result.Result.Err RepurchaseAllocationKernelError.InvalidCashYield =>
          0 < input.opening_common_shares.val ∧
          input.shares_repurchased.val < input.opening_common_shares.val ∧
          (input.shares_repurchased.val = 0 → input.repurchase_cash_spent.val = 0) ∧
          (input.cash_yield_den.val = 0 ∨ input.cash_yield_den.val < input.cash_yield_num.val)
      | core.result.Result.Err RepurchaseAllocationKernelError.Overflow =>
          0 < input.opening_common_shares.val ∧
          input.shares_repurchased.val < input.opening_common_shares.val ∧
          (input.shares_repurchased.val = 0 → input.repurchase_cash_spent.val = 0) ∧
          0 < input.cash_yield_den.val ∧
          input.cash_yield_num.val ≤ input.cash_yield_den.val
      | core.result.Result.Ok a => RepurchaseAllocationAuditSpec input a ⦄ := by
  unfold repurchase_allocation.evaluate_repurchase_allocation
  by_cases hn0 : input.opening_common_shares = 0#u128
  · simp only [hn0, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hn0, ↓reduceIte]
    have hn0_pos : 0 < input.opening_common_shares.val := ra_u128_pos hn0
    have hn0_q : (input.opening_common_shares.val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0_pos)
    by_cases hexh : input.shares_repurchased >= input.opening_common_shares
    · simp only [hexh, ↓reduceIte, WP.spec_ok]
      have hge : input.opening_common_shares.val ≤ input.shares_repurchased.val := by scalar_tac
      exact ⟨hn0_pos, hge⟩
    · simp only [hexh, ↓reduceIte]
      have hk_lt : input.shares_repurchased.val < input.opening_common_shares.val := by scalar_tac
      by_cases hk0 : input.shares_repurchased = 0#u128
      · simp only [hk0, ↓reduceIte]
        have hk_zero : input.shares_repurchased.val = 0 := ra_u128_val_zero hk0
        by_cases hrc : input.repurchase_cash_spent > 0#u128
        · simp only [hrc, ↓reduceIte, WP.spec_ok]
          exact ⟨hn0_pos, by decide, (ra_u128_gt_zero_iff _).mp (decide_eq_true hrc)⟩
        · simp only [hrc, ↓reduceIte]
          have hrc_zero : input.repurchase_cash_spent.val = 0 := by
            have hnot : ¬ (0 < input.repurchase_cash_spent.val) := fun h => hrc (by scalar_tac)
            omega
          by_cases hyd : input.cash_yield_den = 0#u128
          · simp only [hyd, ↓reduceIte, WP.spec_ok]
            exact ⟨hn0_pos, by rw [← hk0]; exact hk_lt, fun _ => hrc_zero, Or.inl (by decide)⟩
          · simp only [hyd, ↓reduceIte]
            have hyd_pos : 0 < input.cash_yield_den.val := ra_u128_pos hyd
            by_cases hygt : input.cash_yield_num > input.cash_yield_den
            · simp only [hygt, ↓reduceIte, WP.spec_ok]
              have hgt : input.cash_yield_den.val < input.cash_yield_num.val := by scalar_tac
              exact ⟨hn0_pos, by rw [← hk0]; exact hk_lt, fun _ => hrc_zero, Or.inr hgt⟩
            · simp only [hygt, ↓reduceIte]
              have hy_le : input.cash_yield_num.val ≤ input.cash_yield_den.val := by scalar_tac
              have hov :
                  0 < input.opening_common_shares.val ∧
                  (0#u128 : Std.U128).val < input.opening_common_shares.val ∧
                  ((0#u128 : Std.U128).val = 0 → input.repurchase_cash_spent.val = 0) ∧
                  0 < input.cash_yield_den.val ∧
                  input.cash_yield_num.val ≤ input.cash_yield_den.val :=
                ⟨hn0_pos, by rw [← hk0]; exact hk_lt, fun _ => hrc_zero, hyd_pos, hy_le⟩
              apply ra_bind_wp
                (ra_checked_add_wp input.cash_dividend_total input.repurchase_cash_spent)
              intro o ho
              cases o with
              | none => simp only [WP.spec_ok]; exact hov
              | some total_cash_distributed =>
                dsimp only at ho
                apply ra_bind_wp
                  (ra_u128_sub_wp input.opening_common_shares 0#u128
                    (by rw [← hk0]; exact Nat.le_of_lt hk_lt))
                intro ending_common_shares hn1_val
                have hn1_val' : ending_common_shares.val =
                    input.opening_common_shares.val - input.shares_repurchased.val := by
                  rw [hk0]; exact hn1_val
                have hn1_pos : 0 < ending_common_shares.val := by omega
                have hn1_q : (ending_common_shares.val : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1_pos)
                apply ra_bind_wp
                  (checked_sub_i128_u128_spec input.opening_common_tangible_equity
                    total_cash_distributed)
                intro o1 ho1
                cases o1 with
                | none => simp only [WP.spec_ok]; exact hov
                | some ending_equity =>
                  dsimp only at ho1
                  apply ra_bind_wp
                    (checked_sub_u128_to_i128_spec input.opening_cash_assets total_cash_distributed)
                  intro o2 ho2
                  cases o2 with
                  | none => simp only [WP.spec_ok]; exact hov
                  | some ending_cash =>
                    dsimp only at ho2
                    apply ra_bind_wp
                      (reduce_rational_i128_spec input.opening_common_tangible_equity
                        input.opening_common_shares)
                    intro r hr
                    cases r with
                    | Err _ => simp only [WP.spec_ok]; exact hov
                    | Ok opening_bvps =>
                      dsimp only at hr
                      obtain ⟨_, hob_den, hob_cross, _, _⟩ := hr
                      have hob_rat :
                          (opening_bvps.num.val : ℚ) / (opening_bvps.den.val : ℚ) =
                            (input.opening_common_tangible_equity.val : ℚ) /
                              (input.opening_common_shares.val : ℚ) := by
                        apply ra_ratI128_eq_div hob_den hn0_q
                        have hz := congrArg (fun z : ℤ => (z : ℚ)) hob_cross
                        simpa only [Int.cast_mul, Int.cast_natCast] using hz
                      apply ra_bind_wp
                        (reduce_rational_i128_spec ending_equity ending_common_shares)
                      intro r1 hr1
                      cases r1 with
                      | Err _ => simp only [WP.spec_ok]; exact hov
                      | Ok ending_bvps =>
                        dsimp only at hr1
                        obtain ⟨_, heb_den, heb_cross, _, _⟩ := hr1
                        have heb_rat :
                            (ending_bvps.num.val : ℚ) / (ending_bvps.den.val : ℚ) =
                              (ending_equity.val : ℚ) / (ending_common_shares.val : ℚ) := by
                          apply ra_ratI128_eq_div heb_den hn1_q
                          have hz := congrArg (fun z : ℤ => (z : ℚ)) heb_cross
                          simpa only [Int.cast_mul, Int.cast_natCast] using hz
                        apply ra_bind_wp
                          (reduce_rational_i128_spec ending_equity input.opening_common_shares)
                        intro r2 hr2
                        cases r2 with
                        | Err _ => simp only [WP.spec_ok]; exact hov
                        | Ok pure_div_bvps =>
                          dsimp only at hr2
                          obtain ⟨_, hpd_den, hpd_cross, _, _⟩ := hr2
                          have hpd_rat :
                              (pure_div_bvps.num.val : ℚ) / (pure_div_bvps.den.val : ℚ) =
                                (ending_equity.val : ℚ) / (input.opening_common_shares.val : ℚ) := by
                            apply ra_ratI128_eq_div hpd_den hn0_q
                            have hz := congrArg (fun z : ℤ => (z : ℚ)) hpd_cross
                            simpa only [Int.cast_mul, Int.cast_natCast] using hz
                          apply ra_bind_wp
                            (reduce_rational_u128_spec input.cash_dividend_total
                              input.opening_common_shares)
                          intro r3 hr3
                          cases r3 with
                          | Err _ => simp only [WP.spec_ok]; exact hov
                          | Ok div_ps =>
                            dsimp only at hr3
                            obtain ⟨_, hdps_den, hdps_cross, _⟩ := hr3
                            have hdps_rat :
                                (div_ps.num.val : ℚ) / (div_ps.den.val : ℚ) =
                                  (input.cash_dividend_total.val : ℚ) /
                                    (input.opening_common_shares.val : ℚ) := by
                              apply ra_ratU128_eq_div hdps_den hn0_q
                              have hz := congrArg (fun k : ℕ => (k : ℚ)) hdps_cross
                              simpa only [Nat.cast_mul] using hz
                            have hnot_kpos : ¬ (0#u128 > 0#u128) := by decide
                            simp only [hnot_kpos, ↓reduceIte]
                            apply ra_bind_wp
                              (ra_compute_transfer_outputs_spec input ending_common_shares
                                ending_equity hn0_pos hn1_pos)
                            intro o3 ho3
                            cases o3 with
                            | none => simp only [WP.spec_ok]; exact hov
                            | some transfers =>
                              dsimp only at ho3
                              obtain ⟨hct_den, hct_rat, hacc_den, hacc_rat, hwt_den, hwt_rat⟩ := ho3
                              apply ra_bind_wp
                                (ra_compute_earnings_outputs_spec input total_cash_distributed
                                  ending_common_shares hn0_pos hn1_pos hyd_pos)
                              intro o4 ho4
                              cases o4 with
                              | none => simp only [WP.spec_ok]; exact hov
                              | some earnings =>
                                dsimp only at ho4
                                obtain ⟨hoeps_den, hoeps_rat, hep_den, hep_rat, heeps_den, heeps_rat⟩ :=
                                  ho4
                                simp only [WP.spec_ok]
                                refine ⟨hn0_pos, hk_lt, fun _ => hrc_zero, hyd_pos, hy_le,
                                  ho, hn1_val', hn1_pos, ho1, ho2, hob_den, hob_rat,
                                  heb_den, heb_rat, hpd_den, hpd_rat, hdps_den, hdps_rat,
                                  hk_zero, hct_den, hct_rat, hacc_den, hacc_rat, hwt_den, hwt_rat,
                                  hoeps_den, hoeps_rat, hep_den, hep_rat, heeps_den, heeps_rat, ?_⟩
                                constructor
                                · intro h; cases h
                                · intro h; omega
      · simp only [hk0, ↓reduceIte]
        have hk_pos : 0 < input.shares_repurchased.val := ra_u128_pos hk0
        have hk_q : (input.shares_repurchased.val : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
        have hk_gt : input.shares_repurchased > 0#u128 := by scalar_tac
        by_cases hyd : input.cash_yield_den = 0#u128
        · simp only [hyd, ↓reduceIte, WP.spec_ok]
          exact ⟨hn0_pos, hk_lt, fun h => absurd h (Nat.ne_of_gt hk_pos),
            Or.inl (by decide)⟩
        · simp only [hyd, ↓reduceIte]
          have hyd_pos : 0 < input.cash_yield_den.val := ra_u128_pos hyd
          by_cases hygt : input.cash_yield_num > input.cash_yield_den
          · simp only [hygt, ↓reduceIte, WP.spec_ok]
            have hgt : input.cash_yield_den.val < input.cash_yield_num.val := by scalar_tac
            exact ⟨hn0_pos, hk_lt, fun h => absurd h (Nat.ne_of_gt hk_pos), Or.inr hgt⟩
          · simp only [hygt, ↓reduceIte]
            have hy_le : input.cash_yield_num.val ≤ input.cash_yield_den.val := by scalar_tac
            have hov :
                0 < input.opening_common_shares.val ∧
                input.shares_repurchased.val < input.opening_common_shares.val ∧
                (input.shares_repurchased.val = 0 → input.repurchase_cash_spent.val = 0) ∧
                0 < input.cash_yield_den.val ∧
                input.cash_yield_num.val ≤ input.cash_yield_den.val :=
              ⟨hn0_pos, hk_lt, fun h => absurd h (Nat.ne_of_gt hk_pos), hyd_pos, hy_le⟩
            apply ra_bind_wp
              (ra_checked_add_wp input.cash_dividend_total input.repurchase_cash_spent)
            intro o ho
            cases o with
            | none => simp only [WP.spec_ok]; exact hov
            | some total_cash_distributed =>
              dsimp only at ho
              apply ra_bind_wp
                (ra_u128_sub_wp input.opening_common_shares input.shares_repurchased
                  (Nat.le_of_lt hk_lt))
              intro ending_common_shares hn1_val
              have hn1_pos : 0 < ending_common_shares.val := by omega
              have hn1_q : (ending_common_shares.val : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1_pos)
              apply ra_bind_wp
                (checked_sub_i128_u128_spec input.opening_common_tangible_equity
                  total_cash_distributed)
              intro o1 ho1
              cases o1 with
              | none => simp only [WP.spec_ok]; exact hov
              | some ending_equity =>
                dsimp only at ho1
                apply ra_bind_wp
                  (checked_sub_u128_to_i128_spec input.opening_cash_assets total_cash_distributed)
                intro o2 ho2
                cases o2 with
                | none => simp only [WP.spec_ok]; exact hov
                | some ending_cash =>
                  dsimp only at ho2
                  apply ra_bind_wp
                    (reduce_rational_i128_spec input.opening_common_tangible_equity
                      input.opening_common_shares)
                  intro r hr
                  cases r with
                  | Err _ => simp only [WP.spec_ok]; exact hov
                  | Ok opening_bvps =>
                    dsimp only at hr
                    obtain ⟨_, hob_den, hob_cross, _, _⟩ := hr
                    have hob_rat :
                        (opening_bvps.num.val : ℚ) / (opening_bvps.den.val : ℚ) =
                          (input.opening_common_tangible_equity.val : ℚ) /
                            (input.opening_common_shares.val : ℚ) := by
                      apply ra_ratI128_eq_div hob_den hn0_q
                      have hz := congrArg (fun z : ℤ => (z : ℚ)) hob_cross
                      simpa only [Int.cast_mul, Int.cast_natCast] using hz
                    apply ra_bind_wp
                      (reduce_rational_i128_spec ending_equity ending_common_shares)
                    intro r1 hr1
                    cases r1 with
                    | Err _ => simp only [WP.spec_ok]; exact hov
                    | Ok ending_bvps =>
                      dsimp only at hr1
                      obtain ⟨_, heb_den, heb_cross, _, _⟩ := hr1
                      have heb_rat :
                          (ending_bvps.num.val : ℚ) / (ending_bvps.den.val : ℚ) =
                            (ending_equity.val : ℚ) / (ending_common_shares.val : ℚ) := by
                        apply ra_ratI128_eq_div heb_den hn1_q
                        have hz := congrArg (fun z : ℤ => (z : ℚ)) heb_cross
                        simpa only [Int.cast_mul, Int.cast_natCast] using hz
                      apply ra_bind_wp
                        (reduce_rational_i128_spec ending_equity input.opening_common_shares)
                      intro r2 hr2
                      cases r2 with
                      | Err _ => simp only [WP.spec_ok]; exact hov
                      | Ok pure_div_bvps =>
                        dsimp only at hr2
                        obtain ⟨_, hpd_den, hpd_cross, _, _⟩ := hr2
                        have hpd_rat :
                            (pure_div_bvps.num.val : ℚ) / (pure_div_bvps.den.val : ℚ) =
                              (ending_equity.val : ℚ) / (input.opening_common_shares.val : ℚ) := by
                          apply ra_ratI128_eq_div hpd_den hn0_q
                          have hz := congrArg (fun z : ℤ => (z : ℚ)) hpd_cross
                          simpa only [Int.cast_mul, Int.cast_natCast] using hz
                        apply ra_bind_wp
                          (reduce_rational_u128_spec input.cash_dividend_total
                            input.opening_common_shares)
                        intro r3 hr3
                        cases r3 with
                        | Err _ => simp only [WP.spec_ok]; exact hov
                        | Ok div_ps =>
                          dsimp only at hr3
                          obtain ⟨_, hdps_den, hdps_cross, _⟩ := hr3
                          have hdps_rat :
                              (div_ps.num.val : ℚ) / (div_ps.den.val : ℚ) =
                                (input.cash_dividend_total.val : ℚ) /
                                  (input.opening_common_shares.val : ℚ) := by
                            apply ra_ratU128_eq_div hdps_den hn0_q
                            have hz := congrArg (fun k : ℕ => (k : ℚ)) hdps_cross
                            simpa only [Nat.cast_mul] using hz
                          simp only [hk_gt, ↓reduceIte]
                          apply ra_bind_wp
                            (reduce_rational_u128_spec input.repurchase_cash_spent
                              input.shares_repurchased)
                          intro r4 hr4
                          cases r4 with
                          | Err _ => simp only [WP.spec_ok]; exact hov
                          | Ok price =>
                            dsimp only at hr4
                            obtain ⟨_, hp_den, hp_cross, _⟩ := hr4
                            have hp_rat :
                                (price.num.val : ℚ) / (price.den.val : ℚ) =
                                  (input.repurchase_cash_spent.val : ℚ) /
                                    (input.shares_repurchased.val : ℚ) := by
                              apply ra_ratU128_eq_div hp_den hk_q
                              have hz := congrArg (fun k : ℕ => (k : ℚ)) hp_cross
                              simpa only [Nat.cast_mul] using hz
                            apply ra_bind_wp
                              (ra_compute_transfer_outputs_spec input ending_common_shares
                                ending_equity hn0_pos hn1_pos)
                            intro o3 ho3
                            cases o3 with
                            | none => simp only [WP.spec_ok]; exact hov
                            | some transfers =>
                              dsimp only at ho3
                              obtain ⟨hct_den, hct_rat, hacc_den, hacc_rat, hwt_den, hwt_rat⟩ := ho3
                              apply ra_bind_wp
                                (ra_compute_earnings_outputs_spec input total_cash_distributed
                                  ending_common_shares hn0_pos hn1_pos hyd_pos)
                              intro o4 ho4
                              cases o4 with
                              | none => simp only [WP.spec_ok]; exact hov
                              | some earnings =>
                                dsimp only at ho4
                                obtain ⟨hoeps_den, hoeps_rat, hep_den, hep_rat, heeps_den, heeps_rat⟩ :=
                                  ho4
                                simp only [WP.spec_ok]
                                refine ⟨hn0_pos, hk_lt, fun h => absurd h (Nat.ne_of_gt hk_pos),
                                  hyd_pos, hy_le, ho, hn1_val, hn1_pos, ho1, ho2,
                                  hob_den, hob_rat, heb_den, heb_rat, hpd_den, hpd_rat,
                                  hdps_den, hdps_rat, ⟨hk_pos, hp_den, hp_rat⟩,
                                  hct_den, hct_rat, hacc_den, hacc_rat, hwt_den, hwt_rat,
                                  hoeps_den, hoeps_rat, hep_den, hep_rat, heeps_den, heeps_rat, ?_⟩
                                rw [ra_i128_gt_zero_iff]
                                exact ⟨fun h => ⟨hk_pos, h⟩, fun h => h.2⟩

/-- Zero-sum book-value transfer conservation between continuing and selling
    shareholders:
    1. `continuing_holder_total_value_per_share = opening_bvps + bvps_accretion_to_continuing`,
    2. `continuing_holder_total_value_per_share = ending_bvps + cash_dividend_per_share`,
    3. `ending_common_shares * bvps_accretion_to_continuing = aggregate_wealth_transfer_from_sellers`,
    4. `ending_common_shares * continuing_holder_total_value_per_share +
        (shares_repurchased * cash_dividend_per_share + repurchase_cash_spent) =
        opening_common_tangible_equity`. -/
theorem repurchase_allocation_zero_sum_transfer_conservation
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit)
    (hok : repurchase_allocation.evaluate_repurchase_allocation input =
      ok (core.result.Result.Ok a)) :
    (a.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a.continuing_holder_total_value_per_share.den.val : ℚ) =
      (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) +
        (a.bvps_accretion_to_continuing.num.val : ℚ) /
          (a.bvps_accretion_to_continuing.den.val : ℚ) ∧
    (a.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a.continuing_holder_total_value_per_share.den.val : ℚ) =
      (a.ending_bvps.num.val : ℚ) / (a.ending_bvps.den.val : ℚ) +
        (a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ) ∧
    (a.ending_common_shares.val : ℚ) *
      ((a.bvps_accretion_to_continuing.num.val : ℚ) /
        (a.bvps_accretion_to_continuing.den.val : ℚ)) =
      (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) ∧
    (a.ending_common_shares.val : ℚ) *
      ((a.continuing_holder_total_value_per_share.num.val : ℚ) /
        (a.continuing_holder_total_value_per_share.den.val : ℚ)) +
      ((input.shares_repurchased.val : ℚ) *
        ((a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ)) +
        (input.repurchase_cash_spent.val : ℚ)) =
      (input.opening_common_tangible_equity.val : ℚ) := by
  have hspec := evaluate_repurchase_allocation_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hn0_pos, hk_lt, _, _, _, htot, hn1_val, hn1_pos, he1, _, _, hob, _, heb, _, _,
    _, hdps, _, _, hct, _, hacc, _, hwt, _⟩ := hspec
  have hn0_q : (input.opening_common_shares.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0_pos)
  have hn1_q : (a.ending_common_shares.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1_pos)
  have hn1_sub_q : (a.ending_common_shares.val : ℚ) =
      (input.opening_common_shares.val : ℚ) - (input.shares_repurchased.val : ℚ) := by
    rw [hn1_val, Nat.cast_sub (Nat.le_of_lt hk_lt)]
  have he1_q : (a.ending_common_tangible_equity.val : ℚ) =
      (input.opening_common_tangible_equity.val : ℚ) -
        ((input.cash_dividend_total.val : ℚ) + (input.repurchase_cash_spent.val : ℚ)) := by
    rw [he1, htot]
    push_cast
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hct, hob, hacc, he1_q]
    field_simp [hn0_q, hn1_q]
    rw [hn1_sub_q]
    ring
  · rw [hct, heb, hdps]
  · rw [hacc, hwt]
    field_simp [hn0_q, hn1_q]
  · rw [hct, hdps, he1_q]
    field_simp [hn0_q, hn1_q]
    rw [hn1_sub_q]
    ring

/-- Graham and Dodd Ch. 44 White Motor Co. below-book discount transfer law:
    whenever `shares_repurchased > 0`, `implied_repurchase_price_per_share = some p`
    and:
    1. `aggregate_wealth_transfer_from_sellers =
        shares_repurchased * ((opening_bvps - cash_dividend_per_share) - p)`,
    2. `white_motor_asymmetric_transfer = true ↔ p < opening_bvps - cash_dividend_per_share`,
    3. `white_motor_asymmetric_transfer = true ↔ opening_bvps < continuing_holder_total_value_per_share`,
    4. `white_motor_asymmetric_transfer = true ↔ 0 < bvps_accretion_to_continuing`. -/
theorem repurchase_allocation_white_motor_discount_law
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit)
    (hok : repurchase_allocation.evaluate_repurchase_allocation input =
      ok (core.result.Result.Ok a))
    (hk : 0 < input.shares_repurchased.val) :
    ∃ p, a.implied_repurchase_price_per_share = some p ∧
      (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) =
        (input.shares_repurchased.val : ℚ) *
          (((a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) -
            (a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ)) -
            (p.num.val : ℚ) / (p.den.val : ℚ)) ∧
      (a.white_motor_asymmetric_transfer = true ↔
        (p.num.val : ℚ) / (p.den.val : ℚ) <
          (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) -
            (a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ)) ∧
      (a.white_motor_asymmetric_transfer = true ↔
        (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) <
          (a.continuing_holder_total_value_per_share.num.val : ℚ) /
            (a.continuing_holder_total_value_per_share.den.val : ℚ)) ∧
      (a.white_motor_asymmetric_transfer = true ↔
        0 < (a.bvps_accretion_to_continuing.num.val : ℚ) /
          (a.bvps_accretion_to_continuing.den.val : ℚ)) := by
  have hspec := evaluate_repurchase_allocation_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hn0_pos, _, _, _, _, _, _, hn1_pos, _, _, _, hob, _, _, _, _, _, hdps,
    hp_opt, _, _, _, _, hwt_den, hwt, _, _, _, _, _, _, hwm⟩ := hspec
  have ⟨hcons1, _, hcons3, _⟩ := repurchase_allocation_zero_sum_transfer_conservation input a hok
  cases hopt : a.implied_repurchase_price_per_share with
  | none =>
    rw [hopt] at hp_opt
    omega
  | some p =>
    rw [hopt] at hp_opt
    obtain ⟨_, _, hp⟩ := hp_opt
    have hn0_q : (input.opening_common_shares.val : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn0_pos)
    have hk_q : (0 : ℚ) < (input.shares_repurchased.val : ℚ) := by exact_mod_cast hk
    have hn1_q : (0 : ℚ) < (a.ending_common_shares.val : ℚ) := by exact_mod_cast hn1_pos
    have hwt_den_q : (0 : ℚ) < (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) := by
      exact_mod_cast hwt_den
    have hwt_eq :
        (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
          (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) =
          (input.shares_repurchased.val : ℚ) *
            (((a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) -
              (a.cash_dividend_per_share.num.val : ℚ) / (a.cash_dividend_per_share.den.val : ℚ)) -
              (p.num.val : ℚ) / (p.den.val : ℚ)) := by
      rw [hwt, hob, hdps, hp]
      have hk_ne : (input.shares_repurchased.val : ℚ) ≠ 0 := ne_of_gt hk_q
      field_simp [hn0_q, hk_ne]
    have hwm_pos : a.white_motor_asymmetric_transfer = true ↔
        0 < (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
          (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) := by
      rw [hwm, lt_div_iff₀ hwt_den_q, zero_mul]
      exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨hk, by exact_mod_cast h⟩⟩
    have hwm_acc : a.white_motor_asymmetric_transfer = true ↔
        0 < (a.bvps_accretion_to_continuing.num.val : ℚ) /
          (a.bvps_accretion_to_continuing.den.val : ℚ) := by
      rw [hwm_pos, ← hcons3]
      exact mul_pos_iff_of_pos_left hn1_q
    refine ⟨p, rfl, hwt_eq, ?_, ?_, hwm_acc⟩
    · rw [hwm_pos, hwt_eq, mul_pos_iff_of_pos_left hk_q, sub_pos]
    · rw [hwm_acc, hcons1]
      constructor <;> intro h <;> linarith

/-- Graham and Dodd Ch. 44 Westmoreland Coal pro-rata cash dividend neutrality:
    when `shares_repurchased = 0` (which forces `repurchase_cash_spent = 0`),
    every shareholder receives the same cash per share and retains the same
    fractional equity claim, so `ending_bvps = pure_dividend_ending_bvps`,
    `continuing_holder_total_value_per_share = opening_bvps`,
    `bvps_accretion_to_continuing = 0`, `aggregate_wealth_transfer_from_sellers = 0`,
    and `white_motor_asymmetric_transfer = false`. -/
theorem repurchase_allocation_pro_rata_dividend_neutrality
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit)
    (hok : repurchase_allocation.evaluate_repurchase_allocation input =
      ok (core.result.Result.Ok a))
    (hk0 : input.shares_repurchased.val = 0) :
    a.ending_common_shares.val = input.opening_common_shares.val ∧
    a.implied_repurchase_price_per_share = none ∧
    a.white_motor_asymmetric_transfer = false ∧
    (a.ending_bvps.num.val : ℚ) / (a.ending_bvps.den.val : ℚ) =
      (a.pure_dividend_ending_bvps.num.val : ℚ) / (a.pure_dividend_ending_bvps.den.val : ℚ) ∧
    (a.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a.continuing_holder_total_value_per_share.den.val : ℚ) =
      (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) ∧
    (a.bvps_accretion_to_continuing.num.val : ℚ) /
      (a.bvps_accretion_to_continuing.den.val : ℚ) = 0 ∧
    (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
      (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) = 0 := by
  have hspec := evaluate_repurchase_allocation_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hrc0_imp, _, _, _, hn1_val, _, _, _, _, hob, _, heb, _, hpd, _, _,
    hp_opt, _, _, _, hacc, _, hwt, _, _, _, _, _, _, hwm⟩ := hspec
  have hrc0 : input.repurchase_cash_spent.val = 0 := hrc0_imp hk0
  have hn1_eq : a.ending_common_shares.val = input.opening_common_shares.val := by
    rw [hn1_val, hk0, Nat.sub_zero]
  have hp_none : a.implied_repurchase_price_per_share = none := by
    cases hopt : a.implied_repurchase_price_per_share with
    | none => rfl
    | some p => rw [hopt] at hp_opt; omega
  have hwm_false : a.white_motor_asymmetric_transfer = false := by
    cases hb : a.white_motor_asymmetric_transfer with
    | false => rfl
    | true => have := (hwm.mp hb).1; omega
  have hacc_zero :
      (a.bvps_accretion_to_continuing.num.val : ℚ) /
        (a.bvps_accretion_to_continuing.den.val : ℚ) = 0 := by
    rw [hacc, hk0, hrc0]; simp
  have hwt_zero :
      (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) = 0 := by
    rw [hwt, hk0, hrc0]; simp
  have ⟨hcons1, _, _, _⟩ := repurchase_allocation_zero_sum_transfer_conservation input a hok
  refine ⟨hn1_eq, hp_none, hwm_false, ?_, ?_, hacc_zero, hwt_zero⟩
  · rw [heb, hpd, hn1_eq]
  · rw [hcons1, hacc_zero, add_zero]

/-- EPS vs. cash-yield crossover law: for a pure share repurchase
    (`cash_dividend_total = 0`, `shares_repurchased > 0`) with implied repurchase
    price `p = R / K`, post-repurchase normalized EPS strictly exceeds opening EPS
    if and only if the foregone return per repurchased share `(cash_yield) * p` is
    strictly below `opening_eps`. -/
theorem repurchase_allocation_eps_yield_crossover_law
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit)
    (hok : repurchase_allocation.evaluate_repurchase_allocation input =
      ok (core.result.Result.Ok a))
    (hd0 : input.cash_dividend_total.val = 0)
    (hk : 0 < input.shares_repurchased.val) :
    ∃ p, a.implied_repurchase_price_per_share = some p ∧
      ((a.opening_eps.num.val : ℚ) / (a.opening_eps.den.val : ℚ) <
        (a.ending_eps.num.val : ℚ) / (a.ending_eps.den.val : ℚ) ↔
      ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ)) *
        ((p.num.val : ℚ) / (p.den.val : ℚ)) <
        (a.opening_eps.num.val : ℚ) / (a.opening_eps.den.val : ℚ)) := by
  have hspec := evaluate_repurchase_allocation_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hn0_pos, hk_lt, _, _, _, htot, hn1_val, hn1_pos, _, _, _, _, _, _, _, _, _, _,
    hp_opt, _, _, _, _, _, _, _, hoeps, _, _, _, heeps, _⟩ := hspec
  cases hopt : a.implied_repurchase_price_per_share with
  | none =>
    rw [hopt] at hp_opt
    omega
  | some p =>
    rw [hopt] at hp_opt
    obtain ⟨_, _, hp⟩ := hp_opt
    have hn0_q : (0 : ℚ) < (input.opening_common_shares.val : ℚ) := by exact_mod_cast hn0_pos
    have hn1_q : (0 : ℚ) < (a.ending_common_shares.val : ℚ) := by exact_mod_cast hn1_pos
    have hk_q : (0 : ℚ) < (input.shares_repurchased.val : ℚ) := by exact_mod_cast hk
    have hn1_sub_q : (a.ending_common_shares.val : ℚ) =
        (input.opening_common_shares.val : ℚ) - (input.shares_repurchased.val : ℚ) := by
      rw [hn1_val, Nat.cast_sub (Nat.le_of_lt hk_lt)]
    have htot_q : (a.total_cash_distributed.val : ℚ) = (input.repurchase_cash_spent.val : ℚ) := by
      rw [htot, hd0, Nat.zero_add]
    refine ⟨p, rfl, ?_⟩
    rw [hoeps, heeps, hp, htot_q, div_lt_div_iff₀ hn0_q hn1_q, hn1_sub_q]
    have hmul_iff :
        (input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ) *
          ((input.repurchase_cash_spent.val : ℚ) / (input.shares_repurchased.val : ℚ)) <
          (input.normalized_earning_power.val : ℚ) / (input.opening_common_shares.val : ℚ) ↔
        (input.repurchase_cash_spent.val : ℚ) *
          ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ)) *
          (input.opening_common_shares.val : ℚ) <
          (input.normalized_earning_power.val : ℚ) * (input.shares_repurchased.val : ℚ) := by
      have hk_ne : (input.shares_repurchased.val : ℚ) ≠ 0 := ne_of_gt hk_q
      have hn0_ne : (input.opening_common_shares.val : ℚ) ≠ 0 := ne_of_gt hn0_q
      have hkn0_pos : (0 : ℚ) <
          (input.shares_repurchased.val : ℚ) * (input.opening_common_shares.val : ℚ) :=
        mul_pos hk_q hn0_q
      rw [← mul_lt_mul_iff_left₀ hkn0_pos]
      have hlhs :
          ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ) *
              ((input.repurchase_cash_spent.val : ℚ) / (input.shares_repurchased.val : ℚ))) *
            ((input.shares_repurchased.val : ℚ) * (input.opening_common_shares.val : ℚ)) =
            (input.repurchase_cash_spent.val : ℚ) *
              ((input.cash_yield_num.val : ℚ) / (input.cash_yield_den.val : ℚ)) *
              (input.opening_common_shares.val : ℚ) := by
        field_simp [hk_ne]
      have hrhs :
          ((input.normalized_earning_power.val : ℚ) / (input.opening_common_shares.val : ℚ)) *
            ((input.shares_repurchased.val : ℚ) * (input.opening_common_shares.val : ℚ)) =
            (input.normalized_earning_power.val : ℚ) * (input.shares_repurchased.val : ℚ) := by
        field_simp [hn0_ne]
      rw [hlhs, hrhs]
    rw [hmul_iff]
    constructor <;> intro h <;> linarith

/-- Equal-cash repurchase vs. pro-rata dividend dominance: comparing a pure
    pro-rata dividend (`i_div`, `shares_repurchased = 0`) against a plan
    deploying the exact same total cash (`D + R`) with a positive share
    repurchase (`i_rep`, `shares_repurchased > 0`) on the same company:
    1. Both leave identical ending tangible equity and ending normalized earning power.
    2. Continuing holders under the repurchase achieve strictly greater total
       book-plus-dividend value per share iff `white_motor_asymmetric_transfer = true`.
    3. Whenever ending normalized earning power is strictly positive, the
       repurchase plan yields strictly higher ending EPS than the equal-cash dividend. -/
theorem repurchase_allocation_repurchase_vs_dividend_dominance
    (i_div i_rep : KernelRepurchaseAllocationInput)
    (a_div a_rep : KernelRepurchaseAllocationAudit)
    (hok_div : repurchase_allocation.evaluate_repurchase_allocation i_div =
      ok (core.result.Result.Ok a_div))
    (hok_rep : repurchase_allocation.evaluate_repurchase_allocation i_rep =
      ok (core.result.Result.Ok a_rep))
    (he0 : i_div.opening_common_tangible_equity = i_rep.opening_common_tangible_equity)
    (hn0 : i_div.opening_common_shares = i_rep.opening_common_shares)
    (hearn : i_div.normalized_earning_power = i_rep.normalized_earning_power)
    (hyn : i_div.cash_yield_num = i_rep.cash_yield_num)
    (hyd : i_div.cash_yield_den = i_rep.cash_yield_den)
    (hdiv_k0 : i_div.shares_repurchased.val = 0)
    (hrep_kpos : 0 < i_rep.shares_repurchased.val)
    (hsame_cash : i_div.cash_dividend_total.val + i_div.repurchase_cash_spent.val =
      i_rep.cash_dividend_total.val + i_rep.repurchase_cash_spent.val) :
    a_div.ending_common_tangible_equity.val = a_rep.ending_common_tangible_equity.val ∧
    (a_div.ending_normalized_earning_power.num.val : ℚ) /
      (a_div.ending_normalized_earning_power.den.val : ℚ) =
      (a_rep.ending_normalized_earning_power.num.val : ℚ) /
        (a_rep.ending_normalized_earning_power.den.val : ℚ) ∧
    ((a_div.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a_div.continuing_holder_total_value_per_share.den.val : ℚ) <
      (a_rep.continuing_holder_total_value_per_share.num.val : ℚ) /
        (a_rep.continuing_holder_total_value_per_share.den.val : ℚ) ↔
      a_rep.white_motor_asymmetric_transfer = true) ∧
    (0 < (a_rep.ending_normalized_earning_power.num.val : ℚ) /
      (a_rep.ending_normalized_earning_power.den.val : ℚ) →
      (a_div.ending_eps.num.val : ℚ) / (a_div.ending_eps.den.val : ℚ) <
        (a_rep.ending_eps.num.val : ℚ) / (a_rep.ending_eps.den.val : ℚ)) := by
  have hs_div := evaluate_repurchase_allocation_spec i_div
  rw [hok_div, WP.spec_ok] at hs_div
  have hs_rep := evaluate_repurchase_allocation_spec i_rep
  rw [hok_rep, WP.spec_ok] at hs_rep
  obtain ⟨hn0_div_pos, _, _, _, _, htot_div, _, _, he1_div, _, _, hob_div, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hep_div, _, heeps_div, _⟩ := hs_div
  obtain ⟨_, hk_rep_lt, _, _, _, htot_rep, hn1_rep_val, hn1_rep_pos, he1_rep, _, _, hob_rep,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hep_rep, _, heeps_rep, _⟩ := hs_rep
  have hneut := repurchase_allocation_pro_rata_dividend_neutrality i_div a_div hok_div hdiv_k0
  have ⟨hn1_div_eq, _, _, _, hct_div_eq, _, _⟩ := hneut
  have ⟨_, _, _, _, hwm_cont, _⟩ :=
    repurchase_allocation_white_motor_discount_law i_rep a_rep hok_rep hrep_kpos
  have htot_eq : a_div.total_cash_distributed.val = a_rep.total_cash_distributed.val := by
    rw [htot_div, htot_rep, hsame_cash]
  have he1_eq : a_div.ending_common_tangible_equity.val = a_rep.ending_common_tangible_equity.val := by
    rw [he1_div, he1_rep, he0, htot_eq]
  have hep_eq :
      (a_div.ending_normalized_earning_power.num.val : ℚ) /
        (a_div.ending_normalized_earning_power.den.val : ℚ) =
      (a_rep.ending_normalized_earning_power.num.val : ℚ) /
        (a_rep.ending_normalized_earning_power.den.val : ℚ) := by
    rw [hep_div, hep_rep, hearn, htot_eq, hyn, hyd]
  have hob_eq :
      (a_div.opening_bvps.num.val : ℚ) / (a_div.opening_bvps.den.val : ℚ) =
      (a_rep.opening_bvps.num.val : ℚ) / (a_rep.opening_bvps.den.val : ℚ) := by
    rw [hob_div, hob_rep, he0, hn0]
  refine ⟨he1_eq, hep_eq, ?_, ?_⟩
  · rw [hct_div_eq, hob_eq, hwm_cont]
  · intro hep_pos
    rw [heeps_div, heeps_rep, ← hep_div, ← hep_rep, hep_eq]
    have hn1_div_q : (0 : ℚ) < (a_div.ending_common_shares.val : ℚ) := by
      rw [hn1_div_eq]; exact_mod_cast hn0_div_pos
    have hn1_rep_q : (0 : ℚ) < (a_rep.ending_common_shares.val : ℚ) := by
      exact_mod_cast hn1_rep_pos
    have hn1_lt : (a_rep.ending_common_shares.val : ℚ) < (a_div.ending_common_shares.val : ℚ) := by
      have hnat : a_rep.ending_common_shares.val < a_div.ending_common_shares.val := by
        rw [hn1_rep_val, hn1_div_eq, hn0]; omega
      exact_mod_cast hnat
    exact div_lt_div_of_pos_left hep_pos hn1_rep_q hn1_lt

/-- Idle cash-hoard identity: when neither cash dividends nor share repurchases
    are executed (`cash_dividend_total = 0`, `shares_repurchased = 0`), every
    balance-sheet and earnings quantity is unchanged and all transfer/accretion
    metrics vanish. -/
theorem repurchase_allocation_idle_hoard_identity
    (input : KernelRepurchaseAllocationInput) (a : KernelRepurchaseAllocationAudit)
    (hok : repurchase_allocation.evaluate_repurchase_allocation input =
      ok (core.result.Result.Ok a))
    (hd0 : input.cash_dividend_total.val = 0)
    (hk0 : input.shares_repurchased.val = 0) :
    a.total_cash_distributed.val = 0 ∧
    a.ending_common_shares.val = input.opening_common_shares.val ∧
    a.ending_common_tangible_equity.val = input.opening_common_tangible_equity.val ∧
    a.ending_cash_position.val = (input.opening_cash_assets.val : ℤ) ∧
    (a.ending_bvps.num.val : ℚ) / (a.ending_bvps.den.val : ℚ) =
      (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) ∧
    (a.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a.continuing_holder_total_value_per_share.den.val : ℚ) =
      (a.opening_bvps.num.val : ℚ) / (a.opening_bvps.den.val : ℚ) ∧
    (a.bvps_accretion_to_continuing.num.val : ℚ) /
      (a.bvps_accretion_to_continuing.den.val : ℚ) = 0 ∧
    (a.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
      (a.aggregate_wealth_transfer_from_sellers.den.val : ℚ) = 0 ∧
    (a.ending_normalized_earning_power.num.val : ℚ) /
      (a.ending_normalized_earning_power.den.val : ℚ) =
      (input.normalized_earning_power.val : ℚ) ∧
    (a.ending_eps.num.val : ℚ) / (a.ending_eps.den.val : ℚ) =
      (a.opening_eps.num.val : ℚ) / (a.opening_eps.den.val : ℚ) ∧
    a.white_motor_asymmetric_transfer = false := by
  have hspec := evaluate_repurchase_allocation_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hrc0_imp, _, _, htot, hn1_val, _, he1, hcash1, _, hob, _, heb, _, _, _, _,
    _, _, _, _, _, _, _, _, hoeps, _, hep, _, heeps, _⟩ := hspec
  have hneut := repurchase_allocation_pro_rata_dividend_neutrality input a hok hk0
  obtain ⟨hn1_eq, _, hwm_false, _, hct_eq, hacc_zero, hwt_zero⟩ := hneut
  have hrc0 : input.repurchase_cash_spent.val = 0 := hrc0_imp hk0
  have htot0 : a.total_cash_distributed.val = 0 := by rw [htot, hd0, hrc0]
  have he1_eq : a.ending_common_tangible_equity.val = input.opening_common_tangible_equity.val := by
    rw [he1, htot0]; omega
  have hcash1_eq : a.ending_cash_position.val = (input.opening_cash_assets.val : ℤ) := by
    rw [hcash1, htot0]; omega
  refine ⟨htot0, hn1_eq, he1_eq, hcash1_eq, ?_, hct_eq, hacc_zero, hwt_zero, ?_, ?_, hwm_false⟩
  · rw [heb, hob, he1_eq, hn1_eq]
  · rw [hep, htot0]; simp
  · rw [heeps, hoeps, htot0, hn1_eq]; simp

/-- Monotonicity in repurchase price and foregone cash yield:
    holding opening equity, opening shares, cash dividend, shares repurchased,
    and normalized earning power fixed, raising repurchase cash spent
    (`R1 ≤ R2`) and/or raising the foregone cash yield (`y1 ≤ y2`) lowers:
    `ending_common_tangible_equity`, `ending_bvps`,
    `continuing_holder_total_value_per_share`, `bvps_accretion_to_continuing`,
    `aggregate_wealth_transfer_from_sellers`, `ending_normalized_earning_power`,
    and `ending_eps`. -/
theorem repurchase_allocation_price_and_yield_monotonicity
    (i1 i2 : KernelRepurchaseAllocationInput)
    (a1 a2 : KernelRepurchaseAllocationAudit)
    (hok1 : repurchase_allocation.evaluate_repurchase_allocation i1 =
      ok (core.result.Result.Ok a1))
    (hok2 : repurchase_allocation.evaluate_repurchase_allocation i2 =
      ok (core.result.Result.Ok a2))
    (he0 : i1.opening_common_tangible_equity = i2.opening_common_tangible_equity)
    (hn0 : i1.opening_common_shares = i2.opening_common_shares)
    (hdiv : i1.cash_dividend_total = i2.cash_dividend_total)
    (hk : i1.shares_repurchased = i2.shares_repurchased)
    (hearn : i1.normalized_earning_power = i2.normalized_earning_power)
    (hrc_le : i1.repurchase_cash_spent.val ≤ i2.repurchase_cash_spent.val)
    (hy_le :
      (i1.cash_yield_num.val : ℚ) / (i1.cash_yield_den.val : ℚ) ≤
        (i2.cash_yield_num.val : ℚ) / (i2.cash_yield_den.val : ℚ)) :
    a2.ending_common_tangible_equity.val ≤ a1.ending_common_tangible_equity.val ∧
    (a2.ending_bvps.num.val : ℚ) / (a2.ending_bvps.den.val : ℚ) ≤
      (a1.ending_bvps.num.val : ℚ) / (a1.ending_bvps.den.val : ℚ) ∧
    (a2.continuing_holder_total_value_per_share.num.val : ℚ) /
      (a2.continuing_holder_total_value_per_share.den.val : ℚ) ≤
      (a1.continuing_holder_total_value_per_share.num.val : ℚ) /
        (a1.continuing_holder_total_value_per_share.den.val : ℚ) ∧
    (a2.bvps_accretion_to_continuing.num.val : ℚ) /
      (a2.bvps_accretion_to_continuing.den.val : ℚ) ≤
      (a1.bvps_accretion_to_continuing.num.val : ℚ) /
        (a1.bvps_accretion_to_continuing.den.val : ℚ) ∧
    (a2.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
      (a2.aggregate_wealth_transfer_from_sellers.den.val : ℚ) ≤
      (a1.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a1.aggregate_wealth_transfer_from_sellers.den.val : ℚ) ∧
    (a2.ending_normalized_earning_power.num.val : ℚ) /
      (a2.ending_normalized_earning_power.den.val : ℚ) ≤
      (a1.ending_normalized_earning_power.num.val : ℚ) /
        (a1.ending_normalized_earning_power.den.val : ℚ) ∧
    (a2.ending_eps.num.val : ℚ) / (a2.ending_eps.den.val : ℚ) ≤
      (a1.ending_eps.num.val : ℚ) / (a1.ending_eps.den.val : ℚ) := by
  have hs1 := evaluate_repurchase_allocation_spec i1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_repurchase_allocation_spec i2
  rw [hok2, WP.spec_ok] at hs2
  obtain ⟨hn0_pos, _, _, _, _, htot1, hn1_1, hn1_pos, he1_1, _, _, _, _, heb1, _, _, _, _,
    _, _, hct1, _, hacc1, _, hwt1, _, _, _, hep1, _, heeps1, _⟩ := hs1
  obtain ⟨_, _, _, _, _, htot2, hn1_2, _, he1_2, _, _, _, _, heb2, _, _, _, _,
    _, _, hct2, _, hacc2, _, hwt2, _, _, _, hep2, _, heeps2, _⟩ := hs2
  have hn1_eq : a1.ending_common_shares.val = a2.ending_common_shares.val := by
    rw [hn1_1, hn1_2, hn0, hk]
  have htot_le : a1.total_cash_distributed.val ≤ a2.total_cash_distributed.val := by
    rw [htot1, htot2, hdiv]; omega
  have he1_le : a2.ending_common_tangible_equity.val ≤ a1.ending_common_tangible_equity.val := by
    rw [he1_1, he1_2, he0]; omega
  have hn0_q : (0 : ℚ) < (i1.opening_common_shares.val : ℚ) := by exact_mod_cast hn0_pos
  have hn1_q : (0 : ℚ) < (a1.ending_common_shares.val : ℚ) := by exact_mod_cast hn1_pos
  have hrc_q : (i1.repurchase_cash_spent.val : ℚ) ≤ (i2.repurchase_cash_spent.val : ℚ) := by
    exact_mod_cast hrc_le
  have htot_q : (a1.total_cash_distributed.val : ℚ) ≤ (a2.total_cash_distributed.val : ℚ) := by
    exact_mod_cast htot_le
  have heb_le :
      (a2.ending_bvps.num.val : ℚ) / (a2.ending_bvps.den.val : ℚ) ≤
      (a1.ending_bvps.num.val : ℚ) / (a1.ending_bvps.den.val : ℚ) := by
    rw [heb1, heb2, ← hn1_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast he1_le) (le_of_lt hn1_q)
  have hct_le :
      (a2.continuing_holder_total_value_per_share.num.val : ℚ) /
        (a2.continuing_holder_total_value_per_share.den.val : ℚ) ≤
      (a1.continuing_holder_total_value_per_share.num.val : ℚ) /
        (a1.continuing_holder_total_value_per_share.den.val : ℚ) := by
    rw [hct1, hct2, ← hn1_eq, ← hdiv, ← hn0]
    have := div_le_div_of_nonneg_right (a := (a2.ending_common_tangible_equity.val : ℚ))
      (b := (a1.ending_common_tangible_equity.val : ℚ)) (c := (a1.ending_common_shares.val : ℚ))
      (by exact_mod_cast he1_le) (le_of_lt hn1_q)
    linarith
  have hacc_le :
      (a2.bvps_accretion_to_continuing.num.val : ℚ) /
        (a2.bvps_accretion_to_continuing.den.val : ℚ) ≤
      (a1.bvps_accretion_to_continuing.num.val : ℚ) /
        (a1.bvps_accretion_to_continuing.den.val : ℚ) := by
    rw [hacc1, hacc2, ← hk, ← he0, ← hdiv, ← hn0, ← hn1_eq]
    apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hn0_q hn1_q))
    have := mul_le_mul_of_nonneg_left hrc_q (le_of_lt hn0_q)
    linarith
  have hwt_le :
      (a2.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a2.aggregate_wealth_transfer_from_sellers.den.val : ℚ) ≤
      (a1.aggregate_wealth_transfer_from_sellers.num.val : ℚ) /
        (a1.aggregate_wealth_transfer_from_sellers.den.val : ℚ) := by
    rw [hwt1, hwt2, ← hk, ← he0, ← hdiv, ← hn0]
    apply div_le_div_of_nonneg_right _ (le_of_lt hn0_q)
    have := mul_le_mul_of_nonneg_left hrc_q (le_of_lt hn0_q)
    linarith
  have hfore_le :
      (a1.total_cash_distributed.val : ℚ) *
        ((i1.cash_yield_num.val : ℚ) / (i1.cash_yield_den.val : ℚ)) ≤
      (a2.total_cash_distributed.val : ℚ) *
        ((i2.cash_yield_num.val : ℚ) / (i2.cash_yield_den.val : ℚ)) := by
    have hy1_nonneg : (0 : ℚ) ≤ (i1.cash_yield_num.val : ℚ) / (i1.cash_yield_den.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul htot_q hy_le hy1_nonneg (Nat.cast_nonneg _)
  have hep_le :
      (a2.ending_normalized_earning_power.num.val : ℚ) /
        (a2.ending_normalized_earning_power.den.val : ℚ) ≤
      (a1.ending_normalized_earning_power.num.val : ℚ) /
        (a1.ending_normalized_earning_power.den.val : ℚ) := by
    rw [hep1, hep2, ← hearn]; linarith
  have heeps_le :
      (a2.ending_eps.num.val : ℚ) / (a2.ending_eps.den.val : ℚ) ≤
      (a1.ending_eps.num.val : ℚ) / (a1.ending_eps.den.val : ℚ) := by
    rw [heeps1, heeps2, ← hep1, ← hep2, ← hn1_eq]
    exact div_le_div_of_nonneg_right hep_le (le_of_lt hn1_q)
  exact ⟨he1_le, heb_le, hct_le, hacc_le, hwt_le, hep_le, heeps_le⟩

end SecurityAnalysis
