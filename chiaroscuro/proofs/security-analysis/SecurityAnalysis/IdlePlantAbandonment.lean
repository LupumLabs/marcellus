/-
  Machine-checked proofs of idle-plant carrying-expense normalization,
  three-tier EBIT and fixed-charge coverage separation, Cumberland Pipe Line
  pure-abandonment value uplift, Stewart Warner surplus-bypass restoration,
  and exit-cost crossover economics (Graham and Dodd, Security Analysis,
  Ch. 32, pp. 430-431: Youngstown Sheet & Tube, Stewart Warner,
  Botany Worsted Mills, Cumberland Pipe Line).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.idle_plant_abandonment

namespace SecurityAnalysis

private theorem ip_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ip_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ip_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem ip_u128_gt_zero_iff (x : Std.U128) :
    decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem ip_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem ip_i128_lt_zero_iff (x : Std.I128) :
    (x < 0#i128) ↔ x.val < 0 := by
  constructor <;> (intro h; scalar_tac)

private theorem ip_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem ip_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ip_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ip_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem ip_cmp_u256_spec (a b : U256) :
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

private theorem ip_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem ip_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem ip_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem ip_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    idle_plant_abandonment.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold idle_plant_abandonment.scale_i128_acc
  apply ip_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  apply ip_bind_wp (ip_mul_u128_wide_spec mag f); intro u hu
  by_cases hlt : v < 0#i128
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hv_neg : v.val < 0 := (ip_i128_lt_zero_iff v).mp hlt
    have hmag_eq : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, ip_zero_u256_val]; push_cast; rw [hmag_eq]; ring
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hv_nn : 0 ≤ v.val := by
      have hnot : ¬ (v.val < 0) := fun h => hlt ((ip_i128_lt_zero_iff v).mpr h)
      omega
    have hmag_eq : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nn]
    rw [hu, ip_zero_u256_val]; push_cast; rw [hmag_eq, sub_zero]

private theorem ip_add_signed_acc_spec (a b : SignedAcc256) :
    idle_plant_abandonment.add_signed_acc a b ⦃ opt =>
      match opt with
      | none => True
      | some c =>
          (u256Val c.pos : ℤ) - (u256Val c.neg : ℤ) =
            ((u256Val a.pos : ℤ) - (u256Val a.neg : ℤ)) +
            ((u256Val b.pos : ℤ) - (u256Val b.neg : ℤ)) ⦄ := by
  unfold idle_plant_abandonment.add_signed_acc
  apply ip_bind_wp (add_u256_spec a.pos b.pos); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    apply ip_bind_wp (add_u256_spec a.neg b.neg); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      simp only [WP.spec_ok]
      rw [ho, ho1]; push_cast; ring

private theorem ip_checked_add_i128_u128_spec (a : Std.I128) (b : Std.U128) :
    idle_plant_abandonment.checked_add_i128_u128 a b ⦃ opt =>
      match opt with
      | none => True
      | some s => s.val = a.val + (b.val : ℤ) ⦄ := by
  unfold idle_plant_abandonment.checked_add_i128_u128
  apply ip_bind_wp (non_negative_i128_to_u128_spec a); intro o ho
  cases o with
  | none =>
    have ha_neg : a.val < 0 := ho
    apply ip_bind_wp (abs_i128_to_u128_spec a); intro mag hmag
    obtain ⟨o1, ho1_eq, ho1⟩ := WP.spec_imp_exists (checked_sub_u128_to_i128_spec b mag)
    rw [ho1_eq, WP.spec_ok]
    cases o1 with
    | none => trivial
    | some s =>
      dsimp only at ho1 ⊢
      have hmag_z : (mag.val : ℤ) = -a.val := by
        rw [hmag, Int.natCast_natAbs, abs_of_neg ha_neg]
      rw [ho1, hmag_z]; ring
  | some a_u =>
    have ha_eq : (a_u.val : ℤ) = a.val := ho.1
    apply ip_bind_wp (ip_checked_add_wp a_u b); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some sum_u =>
      dsimp only
      obtain ⟨o2, ho2_eq, ho2⟩ := WP.spec_imp_exists (u128_to_non_negative_i128_spec sum_u)
      rw [ho2_eq, WP.spec_ok]
      cases o2 with
      | none => trivial
      | some s =>
        dsimp only at ho1 ho2 ⊢
        rw [ho2.1, ho1]; push_cast; rw [ha_eq]

private theorem ip_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    idle_plant_abandonment.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold idle_plant_abandonment.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ip_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ip_u128_pos hd2
      apply ip_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        apply ip_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩; dsimp only at ho1 ⊢
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_exact : u256Val m1 * g1.val = u256Val mag :=
            ip_nat_div_exact_mul (hg1_eq ▸ Nat.gcd_dvd_left (u256Val mag) d1.val) hr1_lt hdiv1
          apply ip_bind_wp (ip_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
          have hd1_exact : d1_red.val * g1.val = d1.val := by
            rw [hd1_red]; exact Nat.div_mul_cancel (hg1_eq ▸ Nat.gcd_dvd_right (u256Val mag) d1.val)
          have hd1_red_pos : 0 < d1_red.val := by
            by_contra h0; have : d1_red.val = 0 := by omega
            rw [this, zero_mul] at hd1_exact; omega
          apply ip_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            apply ip_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩; dsimp only at ho3 ⊢
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_exact : u256Val m2 * g2.val = u256Val m1 :=
                ip_nat_div_exact_mul (hg2_eq ▸ Nat.gcd_dvd_left (u256Val m1) d2.val) hr2_lt hdiv2
              apply ip_bind_wp (ip_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
              have hd2_exact : d2_red.val * g2.val = d2.val := by
                rw [hd2_red]; exact Nat.div_mul_cancel (hg2_eq ▸ Nat.gcd_dvd_right (u256Val m1) d2.val)
              have hd2_red_pos : 0 < d2_red.val := by
                by_contra h0; have : d2_red.val = 0 := by omega
                rw [this, zero_mul] at hd2_exact; omega
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                apply ip_bind_wp (ip_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  simp only [WP.spec_ok]
                  have hm2_lo : u256Val m2 = m2.lo.val := ip_u256_hi_eq_zero m2 hhi
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · calc
                      m2.lo.val * (d1.val * d2.val)
                          = u256Val m2 * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                              rw [← hm2_lo, hd1_exact, hd2_exact]
                      _ = ((u256Val m2 * g2.val) * g1.val) * (d1_red.val * d2_red.val) := by ring
                      _ = u256Val mag * den.val := by rw [hm2_exact, hm1_exact, ho4]

private theorem ip_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    idle_plant_abandonment.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold idle_plant_abandonment.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ip_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ip_u128_pos hd2
      apply ip_bind_wp (ip_cmp_u256_spec pos neg); intro ro hro
      cases ro with
      | Less =>
        apply ip_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only at ho
          apply ip_bind_wp (ip_reduce_u256_over_product_spec diff d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply ip_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some num =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hdiff_z : (u256Val diff : ℤ) = (u256Val neg : ℤ) - (u256Val pos : ℤ) := by omega
              have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val diff : ℤ) * (red.den.val : ℤ) := by exact_mod_cast hcross
              rw [ho2, neg_mul, hcross_z, hdiff_z]; ring
      | Equal =>
        simp only [WP.spec_ok]
        have h1 : (1#u128).val = 1 := by decide
        have h0 : (0#i128).val = 0 := by decide
        refine ⟨hd1_pos, hd2_pos, by omega, ?_⟩
        rw [h0, h1, hro]; ring
      | Greater =>
        apply ip_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only at ho
          apply ip_bind_wp (ip_reduce_u256_over_product_spec diff d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply ip_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some num =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hdiff_z : (u256Val diff : ℤ) = (u256Val pos : ℤ) - (u256Val neg : ℤ) := by omega
              have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val diff : ℤ) * (red.den.val : ℤ) := by exact_mod_cast hcross
              have hnum_eq : num.val = (red.num.val : ℤ) := ho2.1
              rw [hnum_eq, hcross_z, hdiff_z]

private theorem ip_compute_abandonment_values_spec
    (input : KernelIdlePlantInput)
    (core_operating_ebit net_abandonment_cash_flow : Std.I128)
    (rate_num rate_den : Std.U128) :
    idle_plant_abandonment.compute_abandonment_values
      input core_operating_ebit net_abandonment_cash_flow rate_num rate_den ⦃ opt =>
      match opt with
      | none => True
      | some v =>
          0 < v.capitalized_drag_eliminated.den.val ∧
          v.capitalized_drag_eliminated.num.val * rate_num.val =
            input.idle_plant_carrying_expense.val * rate_den.val *
              v.capitalized_drag_eliminated.den.val ∧
          0 < v.reported_capitalized_value.den.val ∧
          v.reported_capitalized_value.num.val * (rate_num.val : ℤ) =
            input.reported_ebit.val * (rate_den.val : ℤ) *
              (v.reported_capitalized_value.den.val : ℤ) ∧
          0 < v.total_abandonment_value_uplift.den.val ∧
          v.total_abandonment_value_uplift.num.val * (rate_num.val : ℤ) =
            ((input.idle_plant_carrying_expense.val : ℤ) * (rate_den.val : ℤ) +
              net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
              (v.total_abandonment_value_uplift.den.val : ℤ) ∧
          0 < v.abandonment_value_uplift_per_share.den.val ∧
          v.abandonment_value_uplift_per_share.num.val *
              ((rate_num.val : ℤ) * (input.common_shares.val : ℤ)) =
            ((input.idle_plant_carrying_expense.val : ℤ) * (rate_den.val : ℤ) +
              net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
              (v.abandonment_value_uplift_per_share.den.val : ℤ) ∧
          0 < v.post_abandonment_intrinsic_value.den.val ∧
          v.post_abandonment_intrinsic_value.num.val * (rate_num.val : ℤ) =
            (core_operating_ebit.val * (rate_den.val : ℤ) +
              net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
              (v.post_abandonment_intrinsic_value.den.val : ℤ) ⦄ := by
  unfold idle_plant_abandonment.compute_abandonment_values
  apply ip_bind_wp (ip_mul_u128_wide_spec input.idle_plant_carrying_expense rate_den)
  intro drag_num_wide hdrag_wide
  apply ip_bind_wp (reduce_u256_over_u128_spec drag_num_wide rate_num)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some p =>
    rcases p with ⟨drag_num, drag_den⟩; dsimp only at ho ⊢
    obtain ⟨_, hdrag_den_pos, _, hdrag_cross⟩ := ho
    apply ip_bind_wp (ip_scale_i128_acc_spec input.reported_ebit rate_den)
    intro rep_val_acc hrep_acc
    apply ip_bind_wp (reduce_signed_u256_over_u128_spec rep_val_acc.pos rep_val_acc.neg rate_num)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some p1 =>
      rcases p1 with ⟨rep_num, rep_den⟩; dsimp only at ho1 ⊢
      obtain ⟨_, hrep_den_pos, _, hrep_cross⟩ := ho1
      apply ip_bind_wp (ip_scale_i128_acc_spec net_abandonment_cash_flow rate_num)
      intro cash_scaled hcash_acc
      apply ip_bind_wp (ip_add_signed_acc_spec
        { pos := drag_num_wide, neg := { hi := 0#u128, lo := 0#u128 } } cash_scaled)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some uplift_acc =>
        apply ip_bind_wp (reduce_signed_u256_over_u128_spec uplift_acc.pos uplift_acc.neg rate_num)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some p2 =>
          rcases p2 with ⟨up_num, up_den⟩; dsimp only at ho3 ⊢
          obtain ⟨_, hup_den_pos, _, hup_cross⟩ := ho3
          apply ip_bind_wp (ip_reduce_signed_u256_over_product_spec
            uplift_acc.pos uplift_acc.neg rate_num input.common_shares)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some up_ps =>
            obtain ⟨_, _, hup_ps_den_pos, hup_ps_cross⟩ := ho4
            apply ip_bind_wp (ip_scale_i128_acc_spec core_operating_ebit rate_den)
            intro core_val_acc hcore_acc
            apply ip_bind_wp (ip_add_signed_acc_spec core_val_acc cash_scaled)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some post_acc =>
              apply ip_bind_wp (reduce_signed_u256_over_u128_spec post_acc.pos post_acc.neg rate_num)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some p3 =>
                rcases p3 with ⟨post_num, post_den⟩; dsimp only at ho6 ⊢
                obtain ⟨_, hpost_den_pos, _, hpost_cross⟩ := ho6
                change ok (some _) ⦃ _ => _ ⦄
                rw [WP.spec_ok]
                have huplift_z :
                    (u256Val uplift_acc.pos : ℤ) - (u256Val uplift_acc.neg : ℤ) =
                      (input.idle_plant_carrying_expense.val : ℤ) * (rate_den.val : ℤ) +
                        net_abandonment_cash_flow.val * (rate_num.val : ℤ) := by
                  rw [ho2, ip_zero_u256_val, hdrag_wide, hcash_acc]; push_cast; ring
                have hpost_z :
                    (u256Val post_acc.pos : ℤ) - (u256Val post_acc.neg : ℤ) =
                      core_operating_ebit.val * (rate_den.val : ℤ) +
                        net_abandonment_cash_flow.val * (rate_num.val : ℤ) := by
                  rw [ho5, hcore_acc, hcash_acc]
                refine ⟨hdrag_den_pos, ?_, hrep_den_pos, ?_, hup_den_pos, ?_,
                  hup_ps_den_pos, ?_, hpost_den_pos, ?_⟩
                · rw [hdrag_wide] at hdrag_cross; exact hdrag_cross
                · rw [hrep_acc] at hrep_cross; exact hrep_cross
                · rw [huplift_z] at hup_cross; exact hup_cross
                · rw [huplift_z] at hup_ps_cross; exact hup_ps_cross
                · rw [hpost_z] at hpost_cross; exact hpost_cross

/-- **Theorem 1 (Full functional specification of `evaluate_idle_plant_abandonment`)**.
    Establishes strict validation precedence (`ZeroFixedCharges` before
    `ZeroCommonShares` before `InvalidCapRate` before `Overflow`) and exact
    rational identities for all three EBIT/coverage tiers, net abandonment cash
    flow, capitalized carrying drag eliminated, total and per-share abandonment
    value uplift, post-abandonment intrinsic value, and boolean flags. -/
theorem evaluate_idle_plant_abandonment_spec (input : KernelIdlePlantInput) :
    evaluate_idle_plant_abandonment input ⦃ r =>
      match r with
      | core.result.Result.Err IdlePlantKernelError.ZeroFixedCharges =>
          input.annual_fixed_charges.val = 0
      | core.result.Result.Err IdlePlantKernelError.ZeroCommonShares =>
          0 < input.annual_fixed_charges.val ∧ input.common_shares.val = 0
      | core.result.Result.Err IdlePlantKernelError.InvalidCapRate =>
          0 < input.annual_fixed_charges.val ∧
          0 < input.common_shares.val ∧
          (input.cap_rate_num.val = 0 ∨ input.cap_rate_den.val = 0)
      | core.result.Result.Err IdlePlantKernelError.Overflow =>
          0 < input.annual_fixed_charges.val ∧
          0 < input.common_shares.val ∧
          0 < input.cap_rate_num.val ∧
          0 < input.cap_rate_den.val
      | core.result.Result.Ok a =>
          0 < input.annual_fixed_charges.val ∧
          0 < input.common_shares.val ∧
          0 < input.cap_rate_num.val ∧
          0 < input.cap_rate_den.val ∧
          a.core_operating_ebit.val =
            input.reported_ebit.val + (input.idle_plant_carrying_expense.val : ℤ) ∧
          a.full_inclusive_ebit.val =
            input.reported_ebit.val - (input.idle_plant_depreciation_to_surplus.val : ℤ) ∧
          0 < a.reported_coverage.den.val ∧
          a.reported_coverage.num.val * (input.annual_fixed_charges.val : ℤ) =
            input.reported_ebit.val * (a.reported_coverage.den.val : ℤ) ∧
          0 < a.core_coverage.den.val ∧
          a.core_coverage.num.val * (input.annual_fixed_charges.val : ℤ) =
            a.core_operating_ebit.val * (a.core_coverage.den.val : ℤ) ∧
          0 < a.full_inclusive_coverage.den.val ∧
          a.full_inclusive_coverage.num.val * (input.annual_fixed_charges.val : ℤ) =
            a.full_inclusive_ebit.val * (a.full_inclusive_coverage.den.val : ℤ) ∧
          a.net_abandonment_cash_flow.val =
            (input.net_disposal_proceeds.val : ℤ) - (input.disposal_costs.val : ℤ) ∧
          0 < a.abandonment_cash_per_share.den.val ∧
          a.abandonment_cash_per_share.num.val * (input.common_shares.val : ℤ) =
            a.net_abandonment_cash_flow.val * (a.abandonment_cash_per_share.den.val : ℤ) ∧
          0 < a.capitalized_drag_eliminated.den.val ∧
          a.capitalized_drag_eliminated.num.val * input.cap_rate_num.val =
            input.idle_plant_carrying_expense.val * input.cap_rate_den.val *
              a.capitalized_drag_eliminated.den.val ∧
          0 < a.reported_capitalized_value.den.val ∧
          a.reported_capitalized_value.num.val * (input.cap_rate_num.val : ℤ) =
            input.reported_ebit.val * (input.cap_rate_den.val : ℤ) *
              (a.reported_capitalized_value.den.val : ℤ) ∧
          0 < a.total_abandonment_value_uplift.den.val ∧
          a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) =
            ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.total_abandonment_value_uplift.den.val : ℤ) ∧
          0 < a.abandonment_value_uplift_per_share.den.val ∧
          a.abandonment_value_uplift_per_share.num.val *
              ((input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ)) =
            ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.abandonment_value_uplift_per_share.den.val : ℤ) ∧
          0 < a.post_abandonment_intrinsic_value.den.val ∧
          a.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ) =
            (a.core_operating_ebit.val * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.post_abandonment_intrinsic_value.den.val : ℤ) ∧
          (a.abandonment_value_accretive = true ↔ 0 < a.total_abandonment_value_uplift.num.val) ∧
          (a.surplus_bypass_detected = true ↔
            0 < input.idle_plant_depreciation_to_surplus.val) ⦄ := by
  unfold idle_plant_abandonment.evaluate_idle_plant_abandonment
  by_cases hfc : input.annual_fixed_charges = 0#u128
  · simp only [hfc, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hfc, ↓reduceIte]
    have hfc_pos : 0 < input.annual_fixed_charges.val := ip_u128_pos hfc
    by_cases hsh : input.common_shares = 0#u128
    · simp only [hsh, ↓reduceIte, WP.spec_ok]; exact ⟨hfc_pos, by decide⟩
    · simp only [hsh, ↓reduceIte]
      have hsh_pos : 0 < input.common_shares.val := ip_u128_pos hsh
      by_cases hcn : input.cap_rate_num = 0#u128
      · simp only [hcn, ↓reduceIte, WP.spec_ok]
        exact ⟨hfc_pos, hsh_pos, Or.inl (by decide)⟩
      · simp only [hcn, ↓reduceIte]
        have hcn_pos : 0 < input.cap_rate_num.val := ip_u128_pos hcn
        by_cases hcd : input.cap_rate_den = 0#u128
        · simp only [hcd, ↓reduceIte, WP.spec_ok]
          exact ⟨hfc_pos, hsh_pos, Or.inr (by decide)⟩
        · simp only [hcd, ↓reduceIte]
          have hcd_pos : 0 < input.cap_rate_den.val := ip_u128_pos hcd
          apply ip_bind_wp (gcd_u128_spec input.cap_rate_num input.cap_rate_den)
          intro cap_g hcap_g
          have hcg_pos : 0 < cap_g.val := by
            rw [hcap_g]; exact Nat.gcd_pos_of_pos_left input.cap_rate_den.val hcn_pos
          apply ip_bind_wp (ip_u128_div_wp input.cap_rate_num cap_g (Nat.ne_of_gt hcg_pos))
          intro rate_num hrn_val
          apply ip_bind_wp (ip_u128_div_wp input.cap_rate_den cap_g (Nat.ne_of_gt hcg_pos))
          intro rate_den hrd_val
          have hrn_exact : rate_num.val * cap_g.val = input.cap_rate_num.val := by
            rw [hrn_val]
            exact Nat.div_mul_cancel (hcap_g ▸ Nat.gcd_dvd_left input.cap_rate_num.val input.cap_rate_den.val)
          have hrd_exact : rate_den.val * cap_g.val = input.cap_rate_den.val := by
            rw [hrd_val]
            exact Nat.div_mul_cancel (hcap_g ▸ Nat.gcd_dvd_right input.cap_rate_num.val input.cap_rate_den.val)
          have hrn_pos : 0 < rate_num.val := by
            by_contra h0; have : rate_num.val = 0 := by omega
            rw [this, zero_mul] at hrn_exact; omega
          have hrd_pos : 0 < rate_den.val := by
            by_contra h0; have : rate_den.val = 0 := by omega
            rw [this, zero_mul] at hrd_exact; omega
          apply ip_bind_wp (ip_checked_add_i128_u128_spec
            input.reported_ebit input.idle_plant_carrying_expense)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
          | some core_operating_ebit =>
            apply ip_bind_wp (checked_sub_i128_u128_spec
              input.reported_ebit input.idle_plant_depreciation_to_surplus)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
            | some full_inclusive_ebit =>
              apply ip_bind_wp (reduce_rational_i128_spec
                input.reported_ebit input.annual_fixed_charges)
              intro r hr
              cases r with
              | Err _ => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
              | Ok reported_coverage =>
                obtain ⟨_, hrc_den_pos, hrc_cross, _⟩ := hr
                apply ip_bind_wp (reduce_rational_i128_spec
                  core_operating_ebit input.annual_fixed_charges)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
                | Ok core_coverage =>
                  obtain ⟨_, hcc_den_pos, hcc_cross, _⟩ := hr1
                  apply ip_bind_wp (reduce_rational_i128_spec
                    full_inclusive_ebit input.annual_fixed_charges)
                  intro r2 hr2
                  cases r2 with
                  | Err _ => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
                  | Ok full_inclusive_coverage =>
                    obtain ⟨_, hfic_den_pos, hfic_cross, _⟩ := hr2
                    apply ip_bind_wp (checked_sub_u128_to_i128_spec
                      input.net_disposal_proceeds input.disposal_costs)
                    intro o2 ho2
                    cases o2 with
                    | none => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
                    | some net_abandonment_cash_flow =>
                      apply ip_bind_wp (reduce_rational_i128_spec
                        net_abandonment_cash_flow input.common_shares)
                      intro r3 hr3
                      cases r3 with
                      | Err _ => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
                      | Ok abandonment_cash_per_share =>
                        obtain ⟨_, hacs_den_pos, hacs_cross, _⟩ := hr3
                        apply ip_bind_wp (ip_compute_abandonment_values_spec
                          input core_operating_ebit net_abandonment_cash_flow
                          rate_num rate_den)
                        intro o3 ho3
                        cases o3 with
                        | none => simp only [WP.spec_ok]; exact ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos⟩
                        | some vals =>
                          obtain ⟨hdrag_den, hdrag_eq, hrep_den, hrep_eq, hup_den, hup_eq,
                            hup_ps_den, hup_ps_eq, hpost_den, hpost_eq⟩ := ho3
                          simp only [WP.spec_ok]
                          have hrn_z : (rate_num.val : ℤ) * (cap_g.val : ℤ) = (input.cap_rate_num.val : ℤ) := by
                            exact_mod_cast hrn_exact
                          have hrd_z : (rate_den.val : ℤ) * (cap_g.val : ℤ) = (input.cap_rate_den.val : ℤ) := by
                            exact_mod_cast hrd_exact
                          refine ⟨hfc_pos, hsh_pos, hcn_pos, hcd_pos,
                            ho, ho1,
                            hrc_den_pos, hrc_cross,
                            hcc_den_pos, hcc_cross,
                            hfic_den_pos, hfic_cross,
                            ho2,
                            hacs_den_pos, hacs_cross,
                            hdrag_den, ?_,
                            hrep_den, ?_,
                            hup_den, ?_,
                            hup_ps_den, ?_,
                            hpost_den, ?_,
                            ip_i128_gt_zero_iff vals.total_abandonment_value_uplift.num,
                            ip_u128_gt_zero_iff input.idle_plant_depreciation_to_surplus⟩
                          · calc
                              vals.capitalized_drag_eliminated.num.val * input.cap_rate_num.val
                                  = (vals.capitalized_drag_eliminated.num.val * rate_num.val) * cap_g.val := by
                                      rw [← hrn_exact]; ring
                              _ = (input.idle_plant_carrying_expense.val * rate_den.val *
                                    vals.capitalized_drag_eliminated.den.val) * cap_g.val := by
                                      rw [hdrag_eq]
                              _ = input.idle_plant_carrying_expense.val * (rate_den.val * cap_g.val) *
                                    vals.capitalized_drag_eliminated.den.val := by ring
                              _ = input.idle_plant_carrying_expense.val * input.cap_rate_den.val *
                                    vals.capitalized_drag_eliminated.den.val := by rw [hrd_exact]
                          · calc
                              vals.reported_capitalized_value.num.val * (input.cap_rate_num.val : ℤ)
                                  = (vals.reported_capitalized_value.num.val * (rate_num.val : ℤ)) *
                                      (cap_g.val : ℤ) := by rw [← hrn_z]; ring
                              _ = (input.reported_ebit.val * (rate_den.val : ℤ) *
                                    (vals.reported_capitalized_value.den.val : ℤ)) *
                                    (cap_g.val : ℤ) := by rw [hrep_eq]
                              _ = input.reported_ebit.val * ((rate_den.val : ℤ) * (cap_g.val : ℤ)) *
                                    (vals.reported_capitalized_value.den.val : ℤ) := by ring
                              _ = input.reported_ebit.val * (input.cap_rate_den.val : ℤ) *
                                    (vals.reported_capitalized_value.den.val : ℤ) := by rw [hrd_z]
                          · calc
                              vals.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ)
                                  = (vals.total_abandonment_value_uplift.num.val * (rate_num.val : ℤ)) *
                                      (cap_g.val : ℤ) := by rw [← hrn_z]; ring
                              _ = (((input.idle_plant_carrying_expense.val : ℤ) * (rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
                                    (vals.total_abandonment_value_uplift.den.val : ℤ)) *
                                    (cap_g.val : ℤ) := by rw [hup_eq]
                              _ = ((input.idle_plant_carrying_expense.val : ℤ) *
                                    ((rate_den.val : ℤ) * (cap_g.val : ℤ)) +
                                    net_abandonment_cash_flow.val *
                                    ((rate_num.val : ℤ) * (cap_g.val : ℤ))) *
                                    (vals.total_abandonment_value_uplift.den.val : ℤ) := by ring
                              _ = ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
                                    (vals.total_abandonment_value_uplift.den.val : ℤ) := by rw [hrd_z, hrn_z]
                          · calc
                              vals.abandonment_value_uplift_per_share.num.val *
                                  ((input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ))
                                  = (vals.abandonment_value_uplift_per_share.num.val *
                                      ((rate_num.val : ℤ) * (input.common_shares.val : ℤ))) *
                                      (cap_g.val : ℤ) := by rw [← hrn_z]; ring
                              _ = (((input.idle_plant_carrying_expense.val : ℤ) * (rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
                                    (vals.abandonment_value_uplift_per_share.den.val : ℤ)) *
                                    (cap_g.val : ℤ) := by rw [hup_ps_eq]
                              _ = ((input.idle_plant_carrying_expense.val : ℤ) *
                                    ((rate_den.val : ℤ) * (cap_g.val : ℤ)) +
                                    net_abandonment_cash_flow.val *
                                    ((rate_num.val : ℤ) * (cap_g.val : ℤ))) *
                                    (vals.abandonment_value_uplift_per_share.den.val : ℤ) := by ring
                              _ = ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
                                    (vals.abandonment_value_uplift_per_share.den.val : ℤ) := by rw [hrd_z, hrn_z]
                          · calc
                              vals.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ)
                                  = (vals.post_abandonment_intrinsic_value.num.val * (rate_num.val : ℤ)) *
                                      (cap_g.val : ℤ) := by rw [← hrn_z]; ring
                              _ = ((core_operating_ebit.val * (rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (rate_num.val : ℤ)) *
                                    (vals.post_abandonment_intrinsic_value.den.val : ℤ)) *
                                    (cap_g.val : ℤ) := by rw [hpost_eq]
                              _ = (core_operating_ebit.val * ((rate_den.val : ℤ) * (cap_g.val : ℤ)) +
                                    net_abandonment_cash_flow.val *
                                    ((rate_num.val : ℤ) * (cap_g.val : ℤ))) *
                                    (vals.post_abandonment_intrinsic_value.den.val : ℤ) := by ring
                              _ = (core_operating_ebit.val * (input.cap_rate_den.val : ℤ) +
                                    net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
                                    (vals.post_abandonment_intrinsic_value.den.val : ℤ) := by rw [hrd_z, hrn_z]

/-- **Theorem 2 (EBIT spread and exact abandonment value conservation)**.
    The core-to-full-inclusive EBIT spread equals carrying expense plus
    surplus-bypassed depreciation; total abandonment value uplift equals
    capitalized drag eliminated plus net abandonment cash flow; post-abandonment
    intrinsic value equals reported capitalized value plus total uplift; and
    per-share uplift multiplied by common shares equals total uplift. -/
theorem idle_plant_ebit_and_value_conservation
    (input : KernelIdlePlantInput) (a : KernelIdlePlantAudit)
    (hok : evaluate_idle_plant_abandonment input = ok (core.result.Result.Ok a)) :
    a.core_operating_ebit.val - a.full_inclusive_ebit.val =
      (input.idle_plant_carrying_expense.val : ℤ) +
        (input.idle_plant_depreciation_to_surplus.val : ℤ) ∧
    a.total_abandonment_value_uplift.num.val * (a.capitalized_drag_eliminated.den.val : ℤ) =
      ((a.capitalized_drag_eliminated.num.val : ℤ) +
        a.net_abandonment_cash_flow.val * (a.capitalized_drag_eliminated.den.val : ℤ)) *
        (a.total_abandonment_value_uplift.den.val : ℤ) ∧
    a.post_abandonment_intrinsic_value.num.val *
        ((a.reported_capitalized_value.den.val : ℤ) * (a.total_abandonment_value_uplift.den.val : ℤ)) =
      (a.reported_capitalized_value.num.val * (a.total_abandonment_value_uplift.den.val : ℤ) +
        a.total_abandonment_value_uplift.num.val * (a.reported_capitalized_value.den.val : ℤ)) *
        (a.post_abandonment_intrinsic_value.den.val : ℤ) ∧
    a.abandonment_value_uplift_per_share.num.val * (input.common_shares.val : ℤ) *
        (a.total_abandonment_value_uplift.den.val : ℤ) =
      a.total_abandonment_value_uplift.num.val *
        (a.abandonment_value_uplift_per_share.den.val : ℤ) := by
  have hspec := evaluate_idle_plant_abandonment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hcn_pos, _, hcore, hfull, _, _, _, _, _, _, _, _, _,
    _, hdrag, _, hrep, _, hup, _, hup_ps, _, hpost, _, _⟩ := hspec
  have hcn_ne : (input.cap_rate_num.val : ℤ) ≠ 0 := by omega
  have hdrag_z : (a.capitalized_drag_eliminated.num.val : ℤ) * (input.cap_rate_num.val : ℤ) =
      (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) *
        (a.capitalized_drag_eliminated.den.val : ℤ) := by exact_mod_cast hdrag
  refine ⟨by omega, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hcn_ne
    calc
      a.total_abandonment_value_uplift.num.val * (a.capitalized_drag_eliminated.den.val : ℤ) *
          (input.cap_rate_num.val : ℤ)
          = (a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ)) *
              (a.capitalized_drag_eliminated.den.val : ℤ) := by ring
      _ = ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) *
              (a.capitalized_drag_eliminated.den.val : ℤ) +
            a.net_abandonment_cash_flow.val * (a.capitalized_drag_eliminated.den.val : ℤ) *
              (input.cap_rate_num.val : ℤ)) *
            (a.total_abandonment_value_uplift.den.val : ℤ) := by rw [hup]; ring
      _ = ((a.capitalized_drag_eliminated.num.val : ℤ) +
            a.net_abandonment_cash_flow.val * (a.capitalized_drag_eliminated.den.val : ℤ)) *
            (a.total_abandonment_value_uplift.den.val : ℤ) * (input.cap_rate_num.val : ℤ) := by
            rw [← hdrag_z]; ring
  · apply mul_right_cancel₀ hcn_ne
    calc
      a.post_abandonment_intrinsic_value.num.val *
          ((a.reported_capitalized_value.den.val : ℤ) * (a.total_abandonment_value_uplift.den.val : ℤ)) *
          (input.cap_rate_num.val : ℤ)
          = (a.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ)) *
              (a.reported_capitalized_value.den.val : ℤ) *
              (a.total_abandonment_value_uplift.den.val : ℤ) := by ring
      _ = ((input.reported_ebit.val * (input.cap_rate_den.val : ℤ) *
              (a.reported_capitalized_value.den.val : ℤ)) *
              (a.total_abandonment_value_uplift.den.val : ℤ) +
            (((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.total_abandonment_value_uplift.den.val : ℤ)) *
              (a.reported_capitalized_value.den.val : ℤ)) *
            (a.post_abandonment_intrinsic_value.den.val : ℤ) := by rw [hpost, hcore]; ring
      _ = (a.reported_capitalized_value.num.val * (a.total_abandonment_value_uplift.den.val : ℤ) +
            a.total_abandonment_value_uplift.num.val * (a.reported_capitalized_value.den.val : ℤ)) *
            (a.post_abandonment_intrinsic_value.den.val : ℤ) * (input.cap_rate_num.val : ℤ) := by
            rw [← hrep, ← hup]; ring
  · apply mul_right_cancel₀ hcn_ne
    calc
      a.abandonment_value_uplift_per_share.num.val * (input.common_shares.val : ℤ) *
          (a.total_abandonment_value_uplift.den.val : ℤ) * (input.cap_rate_num.val : ℤ)
          = (a.abandonment_value_uplift_per_share.num.val *
              ((input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ))) *
              (a.total_abandonment_value_uplift.den.val : ℤ) := by ring
      _ = (((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.total_abandonment_value_uplift.den.val : ℤ)) *
            (a.abandonment_value_uplift_per_share.den.val : ℤ) := by rw [hup_ps]; ring
      _ = a.total_abandonment_value_uplift.num.val *
            (a.abandonment_value_uplift_per_share.den.val : ℤ) * (input.cap_rate_num.val : ℤ) := by
            rw [← hup]; ring

/-- **Theorem 3 (Three-tier EBIT and fixed-charge coverage ladder)**.
    Full-inclusive EBIT and coverage never exceed reported EBIT and coverage,
    which in turn never exceed core operating EBIT and coverage; positive
    carrying expense strictly separates core from reported, and positive
    surplus-bypassed depreciation strictly separates full-inclusive from
    reported. -/
theorem idle_plant_three_tier_earnings_and_coverage_ladder
    (input : KernelIdlePlantInput) (a : KernelIdlePlantAudit)
    (hok : evaluate_idle_plant_abandonment input = ok (core.result.Result.Ok a)) :
    a.full_inclusive_ebit.val ≤ input.reported_ebit.val ∧
    input.reported_ebit.val ≤ a.core_operating_ebit.val ∧
    a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ) ≤
      a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ) ∧
    a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ) ≤
      a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ) ∧
    (0 < input.idle_plant_carrying_expense.val →
      input.reported_ebit.val < a.core_operating_ebit.val ∧
      a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ) <
        a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ)) ∧
    (0 < input.idle_plant_depreciation_to_surplus.val →
      a.full_inclusive_ebit.val < input.reported_ebit.val ∧
      a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ) <
        a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ)) := by
  have hspec := evaluate_idle_plant_abandonment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hfc_pos, _, _, _, hcore, hfull,
    hrc_den, hrc_eq, hcc_den, hcc_eq, hfic_den, hfic_eq, _⟩ := hspec
  have hfc_z : (0 : ℤ) < (input.annual_fixed_charges.val : ℤ) := by omega
  have hrc_d : (0 : ℤ) < (a.reported_coverage.den.val : ℤ) := by omega
  have hcc_d : (0 : ℤ) < (a.core_coverage.den.val : ℤ) := by omega
  have hfic_d : (0 : ℤ) < (a.full_inclusive_coverage.den.val : ℤ) := by omega
  have hdiff_fr :
      (a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ) -
        a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ)) *
        (input.annual_fixed_charges.val : ℤ) =
      (input.idle_plant_depreciation_to_surplus.val : ℤ) *
        (a.reported_coverage.den.val : ℤ) * (a.full_inclusive_coverage.den.val : ℤ) := by
    calc
      (a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ) -
          a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ)) *
          (input.annual_fixed_charges.val : ℤ)
          = (a.reported_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.full_inclusive_coverage.den.val : ℤ) -
            (a.full_inclusive_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.reported_coverage.den.val : ℤ) := by ring
      _ = (input.reported_ebit.val - a.full_inclusive_ebit.val) *
            (a.reported_coverage.den.val : ℤ) * (a.full_inclusive_coverage.den.val : ℤ) := by
            rw [hrc_eq, hfic_eq]; ring
      _ = (input.idle_plant_depreciation_to_surplus.val : ℤ) *
            (a.reported_coverage.den.val : ℤ) * (a.full_inclusive_coverage.den.val : ℤ) := by
            rw [hfull]; ring
  have hdiff_rc :
      (a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ) -
        a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ)) *
        (input.annual_fixed_charges.val : ℤ) =
      (input.idle_plant_carrying_expense.val : ℤ) *
        (a.core_coverage.den.val : ℤ) * (a.reported_coverage.den.val : ℤ) := by
    calc
      (a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ) -
          a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ)) *
          (input.annual_fixed_charges.val : ℤ)
          = (a.core_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.reported_coverage.den.val : ℤ) -
            (a.reported_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.core_coverage.den.val : ℤ) := by ring
      _ = (a.core_operating_ebit.val - input.reported_ebit.val) *
            (a.core_coverage.den.val : ℤ) * (a.reported_coverage.den.val : ℤ) := by
            rw [hcc_eq, hrc_eq]; ring
      _ = (input.idle_plant_carrying_expense.val : ℤ) *
            (a.core_coverage.den.val : ℤ) * (a.reported_coverage.den.val : ℤ) := by
            rw [hcore]; ring
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ (input.idle_plant_depreciation_to_surplus.val : ℤ) *
        (a.reported_coverage.den.val : ℤ) * (a.full_inclusive_coverage.den.val : ℤ) :=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_of_lt hrc_d)) (le_of_lt hfic_d)
    nlinarith only [hdiff_fr, hfc_z, hnn]
  · have hnn : 0 ≤ (input.idle_plant_carrying_expense.val : ℤ) *
        (a.core_coverage.den.val : ℤ) * (a.reported_coverage.den.val : ℤ) :=
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (le_of_lt hcc_d)) (le_of_lt hrc_d)
    nlinarith only [hdiff_rc, hfc_z, hnn]
  · intro hcar
    have hcar_z : (0 : ℤ) < (input.idle_plant_carrying_expense.val : ℤ) := by omega
    have hpos : 0 < (input.idle_plant_carrying_expense.val : ℤ) *
        (a.core_coverage.den.val : ℤ) * (a.reported_coverage.den.val : ℤ) :=
      mul_pos (mul_pos hcar_z hcc_d) hrc_d
    refine ⟨by omega, ?_⟩
    nlinarith only [hdiff_rc, hfc_z, hpos]
  · intro hdep
    have hdep_z : (0 : ℤ) < (input.idle_plant_depreciation_to_surplus.val : ℤ) := by omega
    have hpos : 0 < (input.idle_plant_depreciation_to_surplus.val : ℤ) *
        (a.reported_coverage.den.val : ℤ) * (a.full_inclusive_coverage.den.val : ℤ) :=
      mul_pos (mul_pos hdep_z hrc_d) hfic_d
    refine ⟨by omega, ?_⟩
    nlinarith only [hdiff_fr, hfc_z, hpos]

/-- **Theorem 4 (Cumberland Pipe Line pure-abandonment strict uplift law)**.
    Whenever idle-plant carrying expense is strictly positive and disposal
    costs are zero, abandoning the idle plant is strictly value-accretive with
    strictly positive total and per-share uplift and strictly higher
    post-abandonment intrinsic value, even if disposal proceeds are zero and
    reported EBIT is non-positive. -/
theorem idle_plant_cumberland_pure_abandonment_law
    (input : KernelIdlePlantInput) (a : KernelIdlePlantAudit)
    (hok : evaluate_idle_plant_abandonment input = ok (core.result.Result.Ok a))
    (hcar : 0 < input.idle_plant_carrying_expense.val)
    (hcost : input.disposal_costs.val = 0) :
    a.abandonment_value_accretive = true ∧
    0 < a.total_abandonment_value_uplift.num.val ∧
    0 < a.abandonment_value_uplift_per_share.num.val ∧
    a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ) <
      a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) := by
  have hspec := evaluate_idle_plant_abandonment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, hsh_pos, hcn_pos, hcd_pos, hcore, _, _, _, _, _, _, _, hcash, _, _,
    _, _, hrep_den, hrep_eq, hup_den, hup_eq, hup_ps_den, hup_ps_eq, hpost_den, hpost_eq,
    hacc_iff, _⟩ := hspec
  have hnum_pos :
      (0 : ℤ) <
        (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) := by
    have h1 : (0 : ℤ) < (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) :=
      mul_pos (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) := by
      rw [hcash, hcost]; simp; exact mul_nonneg (by omega) (by omega)
    linarith
  have hup_pos : 0 < a.total_abandonment_value_uplift.num.val := by
    have hcn_z : (0 : ℤ) < (input.cap_rate_num.val : ℤ) := by omega
    have hup_d : (0 : ℤ) < (a.total_abandonment_value_uplift.den.val : ℤ) := by omega
    have hmul : 0 < a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) := by
      rw [hup_eq]; exact mul_pos hnum_pos hup_d
    exact pos_of_mul_pos_left hmul (le_of_lt hcn_z)
  have hup_ps_pos : 0 < a.abandonment_value_uplift_per_share.num.val := by
    have hcn_sh : (0 : ℤ) < (input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ) :=
      mul_pos (by omega) (by omega)
    have hup_ps_d : (0 : ℤ) < (a.abandonment_value_uplift_per_share.den.val : ℤ) := by omega
    have hmul : 0 < a.abandonment_value_uplift_per_share.num.val *
        ((input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ)) := by
      rw [hup_ps_eq]; exact mul_pos hnum_pos hup_ps_d
    exact pos_of_mul_pos_left hmul (le_of_lt hcn_sh)
  have hpost_gt :
      a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ) <
        a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) := by
    have hcn_z : (0 : ℤ) < (input.cap_rate_num.val : ℤ) := by omega
    have hrep_d : (0 : ℤ) < (a.reported_capitalized_value.den.val : ℤ) := by omega
    have hpost_d : (0 : ℤ) < (a.post_abandonment_intrinsic_value.den.val : ℤ) := by omega
    have hdiff :
        (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
          a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
          (input.cap_rate_num.val : ℤ) =
        ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
          (a.post_abandonment_intrinsic_value.den.val : ℤ) *
          (a.reported_capitalized_value.den.val : ℤ) := by
      calc
        (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
            a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
            (input.cap_rate_num.val : ℤ)
            = (a.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ)) *
                (a.reported_capitalized_value.den.val : ℤ) -
              (a.reported_capitalized_value.num.val * (input.cap_rate_num.val : ℤ)) *
                (a.post_abandonment_intrinsic_value.den.val : ℤ) := by ring
        _ = ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
              a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
              (a.post_abandonment_intrinsic_value.den.val : ℤ) *
              (a.reported_capitalized_value.den.val : ℤ) := by
              rw [hpost_eq, hrep_eq, hcore]; ring
    have hpos_rhs : 0 < (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
          a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
          (input.cap_rate_num.val : ℤ) := by
      rw [hdiff]; exact mul_pos (mul_pos hnum_pos hpost_d) hrep_d
    have hpos_diff := pos_of_mul_pos_left hpos_rhs (le_of_lt hcn_z)
    omega
  exact ⟨hacc_iff.mpr hup_pos, hup_pos, hup_ps_pos, hpost_gt⟩

/-- **Theorem 5 (Exit-cost crossover law)**.
    Abandonment is value-accretive if and only if disposal costs are strictly
    less than the capitalized carrying drag eliminated plus disposal proceeds,
    which holds if and only if post-abandonment intrinsic value strictly
    exceeds reported capitalized value. -/
theorem idle_plant_exit_cost_crossover_law
    (input : KernelIdlePlantInput) (a : KernelIdlePlantAudit)
    (hok : evaluate_idle_plant_abandonment input = ok (core.result.Result.Ok a)) :
    (a.abandonment_value_accretive = true ↔
      (input.disposal_costs.val : ℤ) * (input.cap_rate_num.val : ℤ) <
        (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          (input.net_disposal_proceeds.val : ℤ) * (input.cap_rate_num.val : ℤ)) ∧
    (a.abandonment_value_accretive = true ↔
      a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ) <
        a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ)) := by
  have hspec := evaluate_idle_plant_abandonment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, _, hcn_pos, _, hcore, _, _, _, _, _, _, _, hcash, _, _,
    _, _, hrep_den, hrep_eq, hup_den, hup_eq, _, _, hpost_den, hpost_eq, hacc_iff, _⟩ := hspec
  have hcn_z : (0 : ℤ) < (input.cap_rate_num.val : ℤ) := by omega
  have hup_d : (0 : ℤ) < (a.total_abandonment_value_uplift.den.val : ℤ) := by omega
  have hrep_d : (0 : ℤ) < (a.reported_capitalized_value.den.val : ℤ) := by omega
  have hpost_d : (0 : ℤ) < (a.post_abandonment_intrinsic_value.den.val : ℤ) := by omega
  have hdiff :
      (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
        a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
        (input.cap_rate_num.val : ℤ) =
      ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
        a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
        (a.post_abandonment_intrinsic_value.den.val : ℤ) *
        (a.reported_capitalized_value.den.val : ℤ) := by
    calc
      (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
          a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
          (input.cap_rate_num.val : ℤ)
          = (a.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ)) *
              (a.reported_capitalized_value.den.val : ℤ) -
            (a.reported_capitalized_value.num.val * (input.cap_rate_num.val : ℤ)) *
              (a.post_abandonment_intrinsic_value.den.val : ℤ) := by ring
      _ = ((input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
            a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ)) *
            (a.post_abandonment_intrinsic_value.den.val : ℤ) *
            (a.reported_capitalized_value.den.val : ℤ) := by
            rw [hpost_eq, hrep_eq, hcore]; ring
  have hterm_eq :
      (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
        a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) =
      (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
        (input.net_disposal_proceeds.val : ℤ) * (input.cap_rate_num.val : ℤ) -
        (input.disposal_costs.val : ℤ) * (input.cap_rate_num.val : ℤ) := by
    rw [hcash]; ring
  constructor
  · rw [hacc_iff]
    constructor
    · intro hpos
      have hprod : 0 < a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) :=
        mul_pos hpos hcn_z
      rw [hup_eq, hterm_eq] at hprod
      have hsub_pos := pos_of_mul_pos_left hprod (le_of_lt hup_d)
      omega
    · intro hlt
      have hterm_pos : 0 < (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) := by
        rw [hterm_eq]; omega
      have hprod : 0 < a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) := by
        rw [hup_eq]; exact mul_pos hterm_pos hup_d
      exact pos_of_mul_pos_left hprod (le_of_lt hcn_z)
  · rw [hacc_iff]
    constructor
    · intro hpos
      have hterm_pos : 0 < (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) := by
        have hprod : 0 < a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) :=
          mul_pos hpos hcn_z
        rw [hup_eq] at hprod
        exact pos_of_mul_pos_left hprod (le_of_lt hup_d)
      have hpos_rhs :
          0 < (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
                a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
                (input.cap_rate_num.val : ℤ) := by
        rw [hdiff]; exact mul_pos (mul_pos hterm_pos hpost_d) hrep_d
      have hpos_diff := pos_of_mul_pos_left hpos_rhs (le_of_lt hcn_z)
      omega
    · intro hgt
      have hterm_pos : 0 < (input.idle_plant_carrying_expense.val : ℤ) * (input.cap_rate_den.val : ℤ) +
          a.net_abandonment_cash_flow.val * (input.cap_rate_num.val : ℤ) := by
        have hpos_lhs :
            0 < (a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) -
                  a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ)) *
                  (input.cap_rate_num.val : ℤ) :=
          mul_pos (by omega) hcn_z
        rw [hdiff] at hpos_lhs
        have h1 := pos_of_mul_pos_left hpos_lhs (le_of_lt hrep_d)
        exact pos_of_mul_pos_left h1 (le_of_lt hpost_d)
      have hprod : 0 < a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) := by
        rw [hup_eq]; exact mul_pos hterm_pos hup_d
      exact pos_of_mul_pos_left hprod (le_of_lt hcn_z)

/-- **Theorem 6 (Stewart Warner surplus-bypass restoration and invariance)**.
    Diverting idle-plant depreciation from the income account to surplus
    strictly lowers full-inclusive EBIT and full-inclusive coverage and flags
    `surplus_bypass_detected`, while leaving core operating EBIT, core
    coverage, abandonment value uplift, post-abandonment intrinsic value, and
    the accretive verdict invariant. -/
theorem idle_plant_stewart_warner_surplus_bypass_invariance
    (input1 input2 : KernelIdlePlantInput) (a1 a2 : KernelIdlePlantAudit)
    (hok1 : evaluate_idle_plant_abandonment input1 = ok (core.result.Result.Ok a1))
    (hok2 : evaluate_idle_plant_abandonment input2 = ok (core.result.Result.Ok a2))
    (hrep : input1.reported_ebit = input2.reported_ebit)
    (hcar : input1.idle_plant_carrying_expense = input2.idle_plant_carrying_expense)
    (hfc : input1.annual_fixed_charges = input2.annual_fixed_charges)
    (hproc : input1.net_disposal_proceeds = input2.net_disposal_proceeds)
    (hcost : input1.disposal_costs = input2.disposal_costs)
    (hcn : input1.cap_rate_num = input2.cap_rate_num)
    (hcd : input1.cap_rate_den = input2.cap_rate_den)
    (hdep : input1.idle_plant_depreciation_to_surplus.val <
      input2.idle_plant_depreciation_to_surplus.val) :
    a2.full_inclusive_ebit.val < a1.full_inclusive_ebit.val ∧
    a2.full_inclusive_coverage.num.val * (a1.full_inclusive_coverage.den.val : ℤ) <
      a1.full_inclusive_coverage.num.val * (a2.full_inclusive_coverage.den.val : ℤ) ∧
    a2.surplus_bypass_detected = true ∧
    a1.core_operating_ebit.val = a2.core_operating_ebit.val ∧
    a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ) =
      a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) ∧
    a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) =
      a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) ∧
    a1.post_abandonment_intrinsic_value.num.val * (a2.post_abandonment_intrinsic_value.den.val : ℤ) =
      a2.post_abandonment_intrinsic_value.num.val * (a1.post_abandonment_intrinsic_value.den.val : ℤ) ∧
    a1.abandonment_value_accretive = a2.abandonment_value_accretive := by
  have h1 := evaluate_idle_plant_abandonment_spec input1
  have h2 := evaluate_idle_plant_abandonment_spec input2
  rw [hok1, WP.spec_ok] at h1
  rw [hok2, WP.spec_ok] at h2
  obtain ⟨hfc1, _, hcn1, _, hcore1, hfull1, _, _, hcc1_d, hcc1_eq, hfic1_d, hfic1_eq, hcash1,
    _, _, _, _, _, _, hup1_d, hup1_eq, _, _, hpost1_d, hpost1_eq, hacc1, _⟩ := h1
  obtain ⟨_, _, _, _, hcore2, hfull2, _, _, hcc2_d, hcc2_eq, hfic2_d, hfic2_eq, hcash2,
    _, _, _, _, _, _, hup2_d, hup2_eq, _, _, hpost2_d, hpost2_eq, hacc2, hsb2⟩ := h2
  have hfc_z : (0 : ℤ) < (input1.annual_fixed_charges.val : ℤ) := by omega
  have hcn_z : (0 : ℤ) < (input1.cap_rate_num.val : ℤ) := by omega
  have hcore_eq : a1.core_operating_ebit.val = a2.core_operating_ebit.val := by
    rw [hcore1, hcore2, hrep, hcar]
  have hcash_eq : a1.net_abandonment_cash_flow.val = a2.net_abandonment_cash_flow.val := by
    rw [hcash1, hcash2, hproc, hcost]
  have hfic_lt :
      a2.full_inclusive_coverage.num.val * (a1.full_inclusive_coverage.den.val : ℤ) <
        a1.full_inclusive_coverage.num.val * (a2.full_inclusive_coverage.den.val : ℤ) := by
    have hdiff :
        (a1.full_inclusive_coverage.num.val * (a2.full_inclusive_coverage.den.val : ℤ) -
          a2.full_inclusive_coverage.num.val * (a1.full_inclusive_coverage.den.val : ℤ)) *
          (input1.annual_fixed_charges.val : ℤ) =
        (a1.full_inclusive_ebit.val - a2.full_inclusive_ebit.val) *
          (a1.full_inclusive_coverage.den.val : ℤ) * (a2.full_inclusive_coverage.den.val : ℤ) := by
      rw [hfc] at hfic1_eq ⊢
      calc
        (a1.full_inclusive_coverage.num.val * (a2.full_inclusive_coverage.den.val : ℤ) -
            a2.full_inclusive_coverage.num.val * (a1.full_inclusive_coverage.den.val : ℤ)) *
            (input2.annual_fixed_charges.val : ℤ)
            = (a1.full_inclusive_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
                (a2.full_inclusive_coverage.den.val : ℤ) -
              (a2.full_inclusive_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
                (a1.full_inclusive_coverage.den.val : ℤ) := by ring
        _ = (a1.full_inclusive_ebit.val - a2.full_inclusive_ebit.val) *
              (a1.full_inclusive_coverage.den.val : ℤ) *
              (a2.full_inclusive_coverage.den.val : ℤ) := by rw [hfic1_eq, hfic2_eq]; ring
    have hlt_ebit : a2.full_inclusive_ebit.val < a1.full_inclusive_ebit.val := by
      rw [hfull1, hfull2, hrep]; omega
    have hpos_rhs :
        0 < (a1.full_inclusive_coverage.num.val * (a2.full_inclusive_coverage.den.val : ℤ) -
              a2.full_inclusive_coverage.num.val * (a1.full_inclusive_coverage.den.val : ℤ)) *
              (input1.annual_fixed_charges.val : ℤ) := by
      rw [hdiff]
      exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have hpos_diff := pos_of_mul_pos_left hpos_rhs (le_of_lt hfc_z)
    omega
  have hcc_eq_cross :
      a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ) =
        a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) := by
    apply mul_right_cancel₀ (ne_of_gt hfc_z)
    rw [hfc] at hcc1_eq ⊢
    calc
      a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ) * (input2.annual_fixed_charges.val : ℤ)
          = (a1.core_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
              (a2.core_coverage.den.val : ℤ) := by ring
      _ = (a2.core_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
            (a1.core_coverage.den.val : ℤ) := by rw [hcc1_eq, hcc2_eq, hcore_eq]; ring
      _ = a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) *
            (input2.annual_fixed_charges.val : ℤ) := by ring
  have hup_eq_cross :
      a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) =
        a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) := by
    apply mul_right_cancel₀ (ne_of_gt hcn_z)
    rw [hcn] at hup1_eq ⊢
    calc
      a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) *
          (input2.cap_rate_num.val : ℤ)
          = (a1.total_abandonment_value_uplift.num.val * (input2.cap_rate_num.val : ℤ)) *
              (a2.total_abandonment_value_uplift.den.val : ℤ) := by ring
      _ = (a2.total_abandonment_value_uplift.num.val * (input2.cap_rate_num.val : ℤ)) *
            (a1.total_abandonment_value_uplift.den.val : ℤ) := by
            rw [hup1_eq, hup2_eq, hcar, hcd, hcash_eq]; ring
      _ = a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) *
            (input2.cap_rate_num.val : ℤ) := by ring
  have hpost_eq_cross :
      a1.post_abandonment_intrinsic_value.num.val * (a2.post_abandonment_intrinsic_value.den.val : ℤ) =
        a2.post_abandonment_intrinsic_value.num.val * (a1.post_abandonment_intrinsic_value.den.val : ℤ) := by
    apply mul_right_cancel₀ (ne_of_gt hcn_z)
    rw [hcn] at hpost1_eq ⊢
    calc
      a1.post_abandonment_intrinsic_value.num.val * (a2.post_abandonment_intrinsic_value.den.val : ℤ) *
          (input2.cap_rate_num.val : ℤ)
          = (a1.post_abandonment_intrinsic_value.num.val * (input2.cap_rate_num.val : ℤ)) *
              (a2.post_abandonment_intrinsic_value.den.val : ℤ) := by ring
      _ = (a2.post_abandonment_intrinsic_value.num.val * (input2.cap_rate_num.val : ℤ)) *
            (a1.post_abandonment_intrinsic_value.den.val : ℤ) := by
            rw [hpost1_eq, hpost2_eq, hcore_eq, hcd, hcash_eq]; ring
      _ = a2.post_abandonment_intrinsic_value.num.val * (a1.post_abandonment_intrinsic_value.den.val : ℤ) *
            (input2.cap_rate_num.val : ℤ) := by ring
  have hacc_eq : a1.abandonment_value_accretive = a2.abandonment_value_accretive := by
    apply Bool.eq_iff_iff.mpr
    rw [hacc1, hacc2]
    have hd1 : (0 : ℤ) < (a1.total_abandonment_value_uplift.den.val : ℤ) := by omega
    have hd2 : (0 : ℤ) < (a2.total_abandonment_value_uplift.den.val : ℤ) := by omega
    constructor
    · intro hp
      have hmul : 0 < a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) := by
        rw [← hup_eq_cross]; exact mul_pos hp hd2
      exact pos_of_mul_pos_left hmul (le_of_lt hd1)
    · intro hp
      have hmul : 0 < a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) := by
        rw [hup_eq_cross]; exact mul_pos hp hd1
      exact pos_of_mul_pos_left hmul (le_of_lt hd2)
  exact ⟨by rw [hfull1, hfull2, hrep]; omega,
    hfic_lt, hsb2.mpr (by omega), hcore_eq, hcc_eq_cross, hup_eq_cross, hpost_eq_cross, hacc_eq⟩

/-- **Theorem 7 (Zero idle-plant identity)**.
    When idle-plant carrying expense, surplus-bypassed depreciation, disposal
    proceeds, and disposal costs are all zero, all three EBIT and coverage tiers
    coincide, abandonment cash flow and value uplifts vanish, post-abandonment
    intrinsic value equals reported capitalized value, and both flags are false. -/
theorem idle_plant_zero_idle_identity
    (input : KernelIdlePlantInput) (a : KernelIdlePlantAudit)
    (hok : evaluate_idle_plant_abandonment input = ok (core.result.Result.Ok a))
    (hcar : input.idle_plant_carrying_expense.val = 0)
    (hdep : input.idle_plant_depreciation_to_surplus.val = 0)
    (hproc : input.net_disposal_proceeds.val = 0)
    (hcost : input.disposal_costs.val = 0) :
    a.core_operating_ebit.val = input.reported_ebit.val ∧
    a.full_inclusive_ebit.val = input.reported_ebit.val ∧
    a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ) =
      a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ) ∧
    a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ) =
      a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ) ∧
    a.net_abandonment_cash_flow.val = 0 ∧
    a.capitalized_drag_eliminated.num.val = 0 ∧
    a.total_abandonment_value_uplift.num.val = 0 ∧
    a.abandonment_value_uplift_per_share.num.val = 0 ∧
    a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) =
      a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ) ∧
    a.abandonment_value_accretive = false ∧
    a.surplus_bypass_detected = false := by
  have hspec := evaluate_idle_plant_abandonment_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hfc_pos, hsh_pos, hcn_pos, _, hcore, hfull,
    _, hrc_eq, _, hcc_eq, _, hfic_eq, hcash, _, _,
    _, hdrag_eq, _, hrep_eq, _, hup_eq, _, hup_ps_eq, _, hpost_eq, hacc_iff, hsb_iff⟩ := hspec
  have hcore_eq : a.core_operating_ebit.val = input.reported_ebit.val := by rw [hcore, hcar]; simp
  have hfull_eq : a.full_inclusive_ebit.val = input.reported_ebit.val := by rw [hfull, hdep]; simp
  have hcash_eq : a.net_abandonment_cash_flow.val = 0 := by rw [hcash, hproc, hcost]; simp
  have hfc_ne : (input.annual_fixed_charges.val : ℤ) ≠ 0 := by omega
  have hcn_ne : (input.cap_rate_num.val : ℤ) ≠ 0 := by omega
  have hdrag0 : a.capitalized_drag_eliminated.num.val = 0 := by
    rw [hcar, zero_mul, zero_mul] at hdrag_eq
    exact (Nat.mul_eq_zero.mp hdrag_eq).resolve_right (Nat.ne_of_gt hcn_pos)
  have hup0 : a.total_abandonment_value_uplift.num.val = 0 := by
    rw [hcar, hcash_eq] at hup_eq
    have h0 : a.total_abandonment_value_uplift.num.val * (input.cap_rate_num.val : ℤ) = 0 := by
      simpa using hup_eq
    exact (mul_eq_zero.mp h0).resolve_right hcn_ne
  have hup_ps0 : a.abandonment_value_uplift_per_share.num.val = 0 := by
    rw [hcar, hcash_eq] at hup_ps_eq
    have h0 : a.abandonment_value_uplift_per_share.num.val *
        ((input.cap_rate_num.val : ℤ) * (input.common_shares.val : ℤ)) = 0 := by
      simpa using hup_ps_eq
    exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero hcn_ne (by omega))
  refine ⟨hcore_eq, hfull_eq, ?_, ?_, hcash_eq, hdrag0, hup0, hup_ps0, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hfc_ne
    calc
      a.core_coverage.num.val * (a.reported_coverage.den.val : ℤ) * (input.annual_fixed_charges.val : ℤ)
          = (a.core_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.reported_coverage.den.val : ℤ) := by ring
      _ = (a.reported_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
            (a.core_coverage.den.val : ℤ) := by rw [hcc_eq, hrc_eq, hcore_eq]; ring
      _ = a.reported_coverage.num.val * (a.core_coverage.den.val : ℤ) *
            (input.annual_fixed_charges.val : ℤ) := by ring
  · apply mul_right_cancel₀ hfc_ne
    calc
      a.full_inclusive_coverage.num.val * (a.reported_coverage.den.val : ℤ) *
          (input.annual_fixed_charges.val : ℤ)
          = (a.full_inclusive_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
              (a.reported_coverage.den.val : ℤ) := by ring
      _ = (a.reported_coverage.num.val * (input.annual_fixed_charges.val : ℤ)) *
            (a.full_inclusive_coverage.den.val : ℤ) := by rw [hfic_eq, hrc_eq, hfull_eq]; ring
      _ = a.reported_coverage.num.val * (a.full_inclusive_coverage.den.val : ℤ) *
            (input.annual_fixed_charges.val : ℤ) := by ring
  · apply mul_right_cancel₀ hcn_ne
    calc
      a.post_abandonment_intrinsic_value.num.val * (a.reported_capitalized_value.den.val : ℤ) *
          (input.cap_rate_num.val : ℤ)
          = (a.post_abandonment_intrinsic_value.num.val * (input.cap_rate_num.val : ℤ)) *
              (a.reported_capitalized_value.den.val : ℤ) := by ring
      _ = (a.reported_capitalized_value.num.val * (input.cap_rate_num.val : ℤ)) *
            (a.post_abandonment_intrinsic_value.den.val : ℤ) := by
            rw [hpost_eq, hrep_eq, hcore_eq, hcash_eq]; ring
      _ = a.reported_capitalized_value.num.val * (a.post_abandonment_intrinsic_value.den.val : ℤ) *
            (input.cap_rate_num.val : ℤ) := by ring
  · cases hacc : a.abandonment_value_accretive
    · rfl
    · have hgt := hacc_iff.mp hacc; omega
  · cases hsb : a.surplus_bypass_detected
    · rfl
    · have hgt := hsb_iff.mp hsb; omega

/-- **Theorem 8 (Monotonicity in carrying drag, proceeds, exit costs, and inverse cap rate)**.
    Holding fixed reported EBIT, fixed charges, and common shares, raising
    idle-plant carrying expense, raising disposal proceeds, lowering disposal
    costs, or lowering the capitalization rate (raising the capitalization
    multiple `cap_rate_den / cap_rate_num`) weakly increases core EBIT, core
    coverage, capitalized drag eliminated, total abandonment value uplift,
    per-share uplift, and preserves the `abandonment_value_accretive` verdict. -/
theorem idle_plant_carrying_proceeds_and_cap_rate_monotonicity
    (input1 input2 : KernelIdlePlantInput) (a1 a2 : KernelIdlePlantAudit)
    (hok1 : evaluate_idle_plant_abandonment input1 = ok (core.result.Result.Ok a1))
    (hok2 : evaluate_idle_plant_abandonment input2 = ok (core.result.Result.Ok a2))
    (hrep : input1.reported_ebit = input2.reported_ebit)
    (hfc : input1.annual_fixed_charges = input2.annual_fixed_charges)
    (hsh : input1.common_shares = input2.common_shares)
    (hcar : input1.idle_plant_carrying_expense.val ≤ input2.idle_plant_carrying_expense.val)
    (hproc : input1.net_disposal_proceeds.val ≤ input2.net_disposal_proceeds.val)
    (hcost : input2.disposal_costs.val ≤ input1.disposal_costs.val)
    (hcap : input2.cap_rate_num.val * input1.cap_rate_den.val ≤
      input1.cap_rate_num.val * input2.cap_rate_den.val) :
    a1.core_operating_ebit.val ≤ a2.core_operating_ebit.val ∧
    a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ) ≤
      a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) ∧
    a1.capitalized_drag_eliminated.num.val * a2.capitalized_drag_eliminated.den.val ≤
      a2.capitalized_drag_eliminated.num.val * a1.capitalized_drag_eliminated.den.val ∧
    a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) ≤
      a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) ∧
    a1.abandonment_value_uplift_per_share.num.val *
        (a2.abandonment_value_uplift_per_share.den.val : ℤ) ≤
      a2.abandonment_value_uplift_per_share.num.val *
        (a1.abandonment_value_uplift_per_share.den.val : ℤ) ∧
    (a1.abandonment_value_accretive = true → a2.abandonment_value_accretive = true) := by
  have h1 := evaluate_idle_plant_abandonment_spec input1
  have h2 := evaluate_idle_plant_abandonment_spec input2
  rw [hok1, WP.spec_ok] at h1
  rw [hok2, WP.spec_ok] at h2
  obtain ⟨hfc1, hsh1, hcn1, hcd1, hcore1, _, _, _, hcc1_d, hcc1_eq, _, _, hcash1,
    _, _, hdrag1_d, hdrag1_eq, _, _, hup1_d, hup1_eq, hup_ps1_d, hup_ps1_eq, _, _, hacc1, _⟩ := h1
  obtain ⟨_, _, hcn2, hcd2, hcore2, _, _, _, hcc2_d, hcc2_eq, _, _, hcash2,
    _, _, hdrag2_d, hdrag2_eq, _, _, hup2_d, hup2_eq, hup_ps2_d, hup_ps2_eq, _, _, hacc2, _⟩ := h2
  have hcore_le : a1.core_operating_ebit.val ≤ a2.core_operating_ebit.val := by
    rw [hcore1, hcore2, hrep]; omega
  have hcash_le : a1.net_abandonment_cash_flow.val ≤ a2.net_abandonment_cash_flow.val := by
    rw [hcash1, hcash2]; omega
  have hdrag_nat_le :
      input1.idle_plant_carrying_expense.val * input1.cap_rate_den.val * input2.cap_rate_num.val ≤
        input2.idle_plant_carrying_expense.val * input2.cap_rate_den.val * input1.cap_rate_num.val := by
    calc
      input1.idle_plant_carrying_expense.val * input1.cap_rate_den.val * input2.cap_rate_num.val
          = input1.idle_plant_carrying_expense.val * (input2.cap_rate_num.val * input1.cap_rate_den.val) := by
              ring
      _ ≤ input1.idle_plant_carrying_expense.val * (input1.cap_rate_num.val * input2.cap_rate_den.val) :=
            Nat.mul_le_mul_left _ hcap
      _ ≤ input2.idle_plant_carrying_expense.val * (input1.cap_rate_num.val * input2.cap_rate_den.val) :=
            Nat.mul_le_mul_right _ hcar
      _ = input2.idle_plant_carrying_expense.val * input2.cap_rate_den.val * input1.cap_rate_num.val := by
            ring
  have hdrag_le :
      a1.capitalized_drag_eliminated.num.val * a2.capitalized_drag_eliminated.den.val ≤
        a2.capitalized_drag_eliminated.num.val * a1.capitalized_drag_eliminated.den.val := by
    have hprod_pos : 0 < input1.cap_rate_num.val * input2.cap_rate_num.val :=
      Nat.mul_pos hcn1 hcn2
    have hscaled :
        a1.capitalized_drag_eliminated.num.val * a2.capitalized_drag_eliminated.den.val *
          (input1.cap_rate_num.val * input2.cap_rate_num.val) ≤
        a2.capitalized_drag_eliminated.num.val * a1.capitalized_drag_eliminated.den.val *
          (input1.cap_rate_num.val * input2.cap_rate_num.val) := by
      calc
        a1.capitalized_drag_eliminated.num.val * a2.capitalized_drag_eliminated.den.val *
            (input1.cap_rate_num.val * input2.cap_rate_num.val)
            = (a1.capitalized_drag_eliminated.num.val * input1.cap_rate_num.val) *
                input2.cap_rate_num.val * a2.capitalized_drag_eliminated.den.val := by ring
        _ = (input1.idle_plant_carrying_expense.val * input1.cap_rate_den.val *
                input2.cap_rate_num.val) *
              (a1.capitalized_drag_eliminated.den.val * a2.capitalized_drag_eliminated.den.val) := by
              rw [hdrag1_eq]; ring
        _ ≤ (input2.idle_plant_carrying_expense.val * input2.cap_rate_den.val *
                input1.cap_rate_num.val) *
              (a1.capitalized_drag_eliminated.den.val * a2.capitalized_drag_eliminated.den.val) :=
              Nat.mul_le_mul_right _ hdrag_nat_le
        _ = (a2.capitalized_drag_eliminated.num.val * input2.cap_rate_num.val) *
              input1.cap_rate_num.val * a1.capitalized_drag_eliminated.den.val := by
              rw [hdrag2_eq]; ring
        _ = a2.capitalized_drag_eliminated.num.val * a1.capitalized_drag_eliminated.den.val *
              (input1.cap_rate_num.val * input2.cap_rate_num.val) := by ring
    exact Nat.le_of_mul_le_mul_right hscaled hprod_pos
  have hup_term_le :
      ((input1.idle_plant_carrying_expense.val : ℤ) * (input1.cap_rate_den.val : ℤ) +
        a1.net_abandonment_cash_flow.val * (input1.cap_rate_num.val : ℤ)) *
        (input2.cap_rate_num.val : ℤ) ≤
      ((input2.idle_plant_carrying_expense.val : ℤ) * (input2.cap_rate_den.val : ℤ) +
        a2.net_abandonment_cash_flow.val * (input2.cap_rate_num.val : ℤ)) *
        (input1.cap_rate_num.val : ℤ) := by
    have hdrag_z :
        (input1.idle_plant_carrying_expense.val : ℤ) * (input1.cap_rate_den.val : ℤ) *
          (input2.cap_rate_num.val : ℤ) ≤
        (input2.idle_plant_carrying_expense.val : ℤ) * (input2.cap_rate_den.val : ℤ) *
          (input1.cap_rate_num.val : ℤ) := by exact_mod_cast hdrag_nat_le
    have hprod_z : (0 : ℤ) < (input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) :=
      mul_pos (by omega) (by omega)
    have hcash_scaled :
        a1.net_abandonment_cash_flow.val * ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ)) ≤
        a2.net_abandonment_cash_flow.val * ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ)) :=
      mul_le_mul_of_nonneg_right hcash_le (le_of_lt hprod_z)
    linarith only [hdrag_z, hcash_scaled]
  have hup_le :
      a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) ≤
        a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) := by
    have hprod_z : (0 : ℤ) < (input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) :=
      mul_pos (by omega) (by omega)
    have hds_nn : (0 : ℤ) ≤
        (a1.total_abandonment_value_uplift.den.val : ℤ) *
          (a2.total_abandonment_value_uplift.den.val : ℤ) :=
      mul_nonneg (by omega) (by omega)
    have hscaled :
        a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) *
          ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ)) ≤
        a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) *
          ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ)) := by
      calc
        a1.total_abandonment_value_uplift.num.val * (a2.total_abandonment_value_uplift.den.val : ℤ) *
            ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ))
            = (a1.total_abandonment_value_uplift.num.val * (input1.cap_rate_num.val : ℤ)) *
                (input2.cap_rate_num.val : ℤ) * (a2.total_abandonment_value_uplift.den.val : ℤ) := by
                ring
        _ = (((input1.idle_plant_carrying_expense.val : ℤ) * (input1.cap_rate_den.val : ℤ) +
                a1.net_abandonment_cash_flow.val * (input1.cap_rate_num.val : ℤ)) *
                (input2.cap_rate_num.val : ℤ)) *
              ((a1.total_abandonment_value_uplift.den.val : ℤ) *
                (a2.total_abandonment_value_uplift.den.val : ℤ)) := by rw [hup1_eq]; ring
        _ ≤ (((input2.idle_plant_carrying_expense.val : ℤ) * (input2.cap_rate_den.val : ℤ) +
                a2.net_abandonment_cash_flow.val * (input2.cap_rate_num.val : ℤ)) *
                (input1.cap_rate_num.val : ℤ)) *
              ((a1.total_abandonment_value_uplift.den.val : ℤ) *
                (a2.total_abandonment_value_uplift.den.val : ℤ)) :=
              mul_le_mul_of_nonneg_right hup_term_le hds_nn
        _ = (a2.total_abandonment_value_uplift.num.val * (input2.cap_rate_num.val : ℤ)) *
              (input1.cap_rate_num.val : ℤ) * (a1.total_abandonment_value_uplift.den.val : ℤ) := by
              rw [hup2_eq]; ring
        _ = a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) *
              ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ)) := by ring
    exact le_of_mul_le_mul_right hscaled hprod_z
  have hup_ps_le :
      a1.abandonment_value_uplift_per_share.num.val *
          (a2.abandonment_value_uplift_per_share.den.val : ℤ) ≤
        a2.abandonment_value_uplift_per_share.num.val *
          (a1.abandonment_value_uplift_per_share.den.val : ℤ) := by
    have hprod_z : (0 : ℤ) <
        (input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) *
          (input1.common_shares.val : ℤ) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    have hds_nn : (0 : ℤ) ≤
        (a1.abandonment_value_uplift_per_share.den.val : ℤ) *
          (a2.abandonment_value_uplift_per_share.den.val : ℤ) :=
      mul_nonneg (by omega) (by omega)
    have hscaled :
        a1.abandonment_value_uplift_per_share.num.val *
            (a2.abandonment_value_uplift_per_share.den.val : ℤ) *
            ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) *
              (input1.common_shares.val : ℤ)) ≤
        a2.abandonment_value_uplift_per_share.num.val *
            (a1.abandonment_value_uplift_per_share.den.val : ℤ) *
            ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) *
              (input1.common_shares.val : ℤ)) := by
      calc
        a1.abandonment_value_uplift_per_share.num.val *
            (a2.abandonment_value_uplift_per_share.den.val : ℤ) *
            ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) *
              (input1.common_shares.val : ℤ))
            = (a1.abandonment_value_uplift_per_share.num.val *
                ((input1.cap_rate_num.val : ℤ) * (input1.common_shares.val : ℤ))) *
                (input2.cap_rate_num.val : ℤ) *
                (a2.abandonment_value_uplift_per_share.den.val : ℤ) := by ring
        _ = (((input1.idle_plant_carrying_expense.val : ℤ) * (input1.cap_rate_den.val : ℤ) +
                a1.net_abandonment_cash_flow.val * (input1.cap_rate_num.val : ℤ)) *
                (input2.cap_rate_num.val : ℤ)) *
              ((a1.abandonment_value_uplift_per_share.den.val : ℤ) *
                (a2.abandonment_value_uplift_per_share.den.val : ℤ)) := by rw [hup_ps1_eq]; ring
        _ ≤ (((input2.idle_plant_carrying_expense.val : ℤ) * (input2.cap_rate_den.val : ℤ) +
                a2.net_abandonment_cash_flow.val * (input2.cap_rate_num.val : ℤ)) *
                (input1.cap_rate_num.val : ℤ)) *
              ((a1.abandonment_value_uplift_per_share.den.val : ℤ) *
                (a2.abandonment_value_uplift_per_share.den.val : ℤ)) :=
              mul_le_mul_of_nonneg_right hup_term_le hds_nn
        _ = (a2.abandonment_value_uplift_per_share.num.val *
              ((input2.cap_rate_num.val : ℤ) * (input2.common_shares.val : ℤ))) *
              (input1.cap_rate_num.val : ℤ) *
              (a1.abandonment_value_uplift_per_share.den.val : ℤ) := by rw [hup_ps2_eq]; ring
        _ = a2.abandonment_value_uplift_per_share.num.val *
              (a1.abandonment_value_uplift_per_share.den.val : ℤ) *
              ((input1.cap_rate_num.val : ℤ) * (input2.cap_rate_num.val : ℤ) *
                (input1.common_shares.val : ℤ)) := by rw [← hsh]; ring
    exact le_of_mul_le_mul_right hscaled hprod_z
  have hcc_le :
      a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ) ≤
        a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) := by
    have hfc_z : (0 : ℤ) < (input1.annual_fixed_charges.val : ℤ) := by omega
    have hdiff :
        (a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) -
          a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ)) *
          (input1.annual_fixed_charges.val : ℤ) =
        (a2.core_operating_ebit.val - a1.core_operating_ebit.val) *
          (a1.core_coverage.den.val : ℤ) * (a2.core_coverage.den.val : ℤ) := by
      rw [hfc] at hcc1_eq ⊢
      calc
        (a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) -
            a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ)) *
            (input2.annual_fixed_charges.val : ℤ)
            = (a2.core_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
                (a1.core_coverage.den.val : ℤ) -
              (a1.core_coverage.num.val * (input2.annual_fixed_charges.val : ℤ)) *
                (a2.core_coverage.den.val : ℤ) := by ring
        _ = (a2.core_operating_ebit.val - a1.core_operating_ebit.val) *
              (a1.core_coverage.den.val : ℤ) * (a2.core_coverage.den.val : ℤ) := by
              rw [hcc2_eq, hcc1_eq]; ring
    have hnn_rhs :
        0 ≤ (a2.core_coverage.num.val * (a1.core_coverage.den.val : ℤ) -
              a1.core_coverage.num.val * (a2.core_coverage.den.val : ℤ)) *
              (input1.annual_fixed_charges.val : ℤ) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hnn_diff := nonneg_of_mul_nonneg_left hnn_rhs hfc_z
    omega
  refine ⟨hcore_le, hcc_le, hdrag_le, hup_le, hup_ps_le, ?_⟩
  intro hacc1_t
  apply hacc2.mpr
  have h1_pos := hacc1.mp hacc1_t
  have hd1 : (0 : ℤ) < (a1.total_abandonment_value_uplift.den.val : ℤ) := by omega
  have hd2 : (0 : ℤ) < (a2.total_abandonment_value_uplift.den.val : ℤ) := by omega
  have hmul : 0 < a2.total_abandonment_value_uplift.num.val * (a1.total_abandonment_value_uplift.den.val : ℤ) :=
    lt_of_lt_of_le (mul_pos h1_pos hd2) hup_le
  exact pos_of_mul_pos_left hmul (le_of_lt hd1)

end SecurityAnalysis
