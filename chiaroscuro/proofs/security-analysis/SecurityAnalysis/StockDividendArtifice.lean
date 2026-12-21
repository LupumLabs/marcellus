/-
  Machine-checked proofs of Ch. 33 parent stock-dividend income padding,
  the 1929 NYSE surplus-charge cap rule, subsidiary fictitious revaluation
  pass-through, three-way parent earnings overstatement conservation, Tobacco
  Products / United Cigar Stores pyramiding, zero-wealth booking invariance,
  masked consolidated deficits, and clean consolidation exactness
  (Graham and Dodd, Security Analysis, Ch. 33, pp. 442-444 & Ch. 30).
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
open SecurityAnalysis.Generated.stock_dividend_artifice

namespace SecurityAnalysis

private theorem sda_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem sda_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem sda_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem sda_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem sda_u128_div_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a / b) ⦃ q => q.val = a.val / b.val ⦄ := by
  obtain ⟨q, hq_eq, hq_val⟩ := UScalar.div_spec (x := a) (y := b) (Nat.ne_of_gt hb)
  rw [hq_eq, WP.spec_ok]; exact hq_val

private theorem sda_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem sda_coprime_rat_i128_eq {a b : RationalI128}
    (ha_den : 0 < a.den.val) (hb_den : 0 < b.den.val)
    (ha_cop : Nat.Coprime a.num.val.natAbs a.den.val)
    (hb_cop : Nat.Coprime b.num.val.natAbs b.den.val)
    (hcross : a.num.val * (b.den.val : ℤ) = b.num.val * (a.den.val : ℤ)) :
    a = b := by
  have hnat : a.num.val.natAbs * b.den.val = b.num.val.natAbs * a.den.val := by
    have h1 := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hdvd1 : a.den.val ∣ b.den.val := by
    have : a.den.val ∣ a.num.val.natAbs * b.den.val := ⟨b.num.val.natAbs, by linarith⟩
    exact ha_cop.symm.dvd_of_dvd_mul_left this
  have hdvd2 : b.den.val ∣ a.den.val := by
    have : b.den.val ∣ b.num.val.natAbs * a.den.val := ⟨a.num.val.natAbs, by linarith⟩
    exact hb_cop.symm.dvd_of_dvd_mul_left this
  have hden_eq : a.den.val = b.den.val := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : a.num.val = b.num.val := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ (by positivity : (b.den.val : ℤ) ≠ 0) hcross
  cases a; cases b
  congr <;> scalar_tac

private theorem sda_acc_add_u128_pos_spec (acc : SignedAcc256) (v : Std.U128) :
    stock_dividend_artifice.acc_add_u128_pos acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (v.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_add_u128_pos
  apply sda_bind_wp (add_u256_u128_spec acc.pos v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v.val : ℤ) := by exact_mod_cast ho
    linarith

private theorem sda_acc_add_u128_neg_spec (acc : SignedAcc256) (v : Std.U128) :
    stock_dividend_artifice.acc_add_u128_neg acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - (v.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_add_u128_neg
  apply sda_bind_wp (add_u256_u128_spec acc.neg v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v.val : ℤ) := by exact_mod_cast ho
    linarith

private theorem sda_acc_add_scaled_i128_spec (acc : SignedAcc256) (v : Std.I128) (scale : Std.U128) :
    stock_dividend_artifice.acc_add_scaled_i128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + v.val * (scale.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_add_scaled_i128
  apply sda_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply sda_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      rcases ho1 with ⟨hmag_eq, _⟩
      apply sda_bind_wp (sda_mul_u128_wide_wp mag scale); intro prod hprod
      apply sda_bind_wp (add_u256_spec acc.neg prod); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some neg =>
        dsimp only at ho2
        rw [WP.spec_ok]
        unfold accVal
        have hneg : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
          rw [hprod] at ho2; exact_mod_cast ho2
        nlinarith
  | some mag =>
    rcases ho with ⟨hmag_eq, _⟩
    apply sda_bind_wp (sda_mul_u128_wide_wp mag scale); intro prod hprod
    apply sda_bind_wp (add_u256_spec acc.pos prod); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some pos =>
      dsimp only at ho1
      rw [WP.spec_ok]
      unfold accVal
      have hpos : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
        rw [hprod] at ho1; exact_mod_cast ho1
      nlinarith

private theorem sda_acc_sub_scaled_i128_spec (acc : SignedAcc256) (v : Std.I128) (scale : Std.U128) :
    stock_dividend_artifice.acc_sub_scaled_i128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - v.val * (scale.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_sub_scaled_i128
  apply sda_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply sda_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      rcases ho1 with ⟨hmag_eq, _⟩
      apply sda_bind_wp (sda_mul_u128_wide_wp mag scale); intro prod hprod
      apply sda_bind_wp (add_u256_spec acc.pos prod); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some pos =>
        dsimp only at ho2
        rw [WP.spec_ok]
        unfold accVal
        have hpos : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
          rw [hprod] at ho2; exact_mod_cast ho2
        nlinarith
  | some mag =>
    rcases ho with ⟨hmag_eq, _⟩
    apply sda_bind_wp (sda_mul_u128_wide_wp mag scale); intro prod hprod
    apply sda_bind_wp (add_u256_spec acc.neg prod); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      dsimp only at ho1
      rw [WP.spec_ok]
      unfold accVal
      have hneg : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
        rw [hprod] at ho1; exact_mod_cast ho1
      nlinarith

private theorem sda_acc_add_scaled_u128_spec (acc : SignedAcc256) (v scale : Std.U128) :
    stock_dividend_artifice.acc_add_scaled_u128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (v.val : ℤ) * (scale.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_add_scaled_u128
  apply sda_bind_wp (sda_mul_u128_wide_wp v scale); intro prod hprod
  apply sda_bind_wp (add_u256_spec acc.pos prod); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have hpos : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v.val : ℤ) * (scale.val : ℤ) := by
      rw [hprod] at ho; exact_mod_cast ho
    linarith

private theorem sda_acc_sub_scaled_u128_spec (acc : SignedAcc256) (v scale : Std.U128) :
    stock_dividend_artifice.acc_sub_scaled_u128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - (v.val : ℤ) * (scale.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.acc_sub_scaled_u128
  apply sda_bind_wp (sda_mul_u128_wide_wp v scale); intro prod hprod
  apply sda_bind_wp (add_u256_spec acc.neg prod); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    dsimp only at ho
    rw [WP.spec_ok]
    unfold accVal
    have hneg : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v.val : ℤ) * (scale.val : ℤ) := by
      rw [hprod] at ho; exact_mod_cast ho
    linarith

private theorem sda_acc_to_signed_mag_spec (acc : SignedAcc256) :
    stock_dividend_artifice.acc_to_signed_mag acc ⦃ o =>
      match o with
      | none => True
      | some (is_neg, mag) =>
          (if is_neg then -(u256Val mag : ℤ) else (u256Val mag : ℤ)) = accVal acc ⦄ := by
  unfold stock_dividend_artifice.acc_to_signed_mag
  apply sda_bind_wp (cmp_u256_spec acc.pos acc.neg); intro ro ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt_v : u256Val acc.pos < u256Val acc.neg := hlt.mp rfl
    apply sda_bind_wp (sub_u256_spec acc.neg acc.pos); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      dsimp only at ho
      rw [WP.spec_ok]; unfold accVal
      have : (u256Val mag : ℤ) + (u256Val acc.pos : ℤ) = (u256Val acc.neg : ℤ) := by
        exact_mod_cast ho
      simp only [↓reduceIte]; linarith
  | Equal =>
    have heq_v : u256Val acc.pos = u256Val acc.neg := heq.mp rfl
    rw [WP.spec_ok]; unfold accVal
    have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
    simp only [Bool.false_eq_true, ↓reduceIte, hz, heq_v]; ring
  | Greater =>
    have hgt_v : u256Val acc.neg < u256Val acc.pos := hgt.mp rfl
    apply sda_bind_wp (sub_u256_spec acc.pos acc.neg); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      dsimp only at ho
      rw [WP.spec_ok]; unfold accVal
      have : (u256Val mag : ℤ) + (u256Val acc.neg : ℤ) = (u256Val acc.pos : ℤ) := by
        exact_mod_cast ho
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private theorem sda_reduce_acc_over_u128_spec (acc : SignedAcc256) (den : Std.U128) :
    stock_dividend_artifice.reduce_acc_over_u128 acc den ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * (den.val : ℤ) = accVal acc * (r.den.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.reduce_acc_over_u128
  apply sda_bind_wp (reduce_signed_u256_over_u128_spec acc.pos acc.neg den); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some p =>
    rcases p with ⟨num, d⟩
    rcases ho with ⟨hden_pos, hd_pos, hcop, hcross⟩
    dsimp only
    exact ⟨hden_pos, hd_pos, hcop, hcross⟩

private theorem sda_reduce_acc_over_product_body
    (is_neg : Bool) (mag : U256) (d1 d2 : Std.U128) (val : ℤ)
    (hval : (if is_neg then -(u256Val mag : ℤ) else (u256Val mag : ℤ)) = val)
    (_hd1 : 0 < d1.val) (_hd2 : 0 < d2.val) :
    (do
      let o1 ← wide.gcd_u256_u128 mag d1
      match o1 with
      | none => ok none
      | some g1 =>
        let o2 ← wide.div_rem_u256_by_u128 mag g1
        match o2 with
        | none => ok none
        | some p1 =>
          let (m1, _) := p1
          let d1_red ← d1 / g1
          let o3 ← wide.gcd_u256_u128 m1 d2
          match o3 with
          | none => ok none
          | some g2 =>
            let o4 ← wide.div_rem_u256_by_u128 m1 g2
            match o4 with
            | none => ok none
            | some p2 =>
              let (m2, _) := p2
              let d2_red ← d2 / g2
              let o5 ← lift (U128.checked_mul d1_red d2_red)
              match o5 with
              | none => ok none
              | some den =>
                let (pos, neg) ←
                  if is_neg then ok (({ hi := 0#u128, lo := 0#u128 } : U256), m2)
                  else ok (m2, ({ hi := 0#u128, lo := 0#u128 } : U256))
                let o6 ← wide.reduce_signed_u256_over_u128 pos neg den
                match o6 with
                | none => ok none
                | some p3 =>
                  let (num, d) := p3
                  ok (some ({ num, den := d } : RationalI128))) ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = val * (r.den.val : ℤ) ⦄ := by
  apply sda_bind_wp (gcd_u256_u128_spec mag d1); intro o1 ho1
  cases o1 with
  | none => rw [WP.spec_ok]; trivial
  | some g1 =>
    rcases ho1 with ⟨_, hg1_pos, hg1_eq⟩
    apply sda_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o2 ho2
    cases o2 with
    | none => rw [WP.spec_ok]; trivial
    | some p1 =>
      rcases p1 with ⟨m1, r1⟩
      rcases ho2 with ⟨_, hr1_lt, hm1_id⟩
      apply sda_bind_wp (sda_u128_div_wp d1 g1 hg1_pos); intro d1_red hd1_red
      apply sda_bind_wp (gcd_u256_u128_spec m1 d2); intro o3 ho3
      cases o3 with
      | none => rw [WP.spec_ok]; trivial
      | some g2 =>
        rcases ho3 with ⟨_, hg2_pos, hg2_eq⟩
        apply sda_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o4 ho4
        cases o4 with
        | none => rw [WP.spec_ok]; trivial
        | some p2 =>
          rcases p2 with ⟨m2, r2⟩
          rcases ho4 with ⟨_, hr2_lt, hm2_id⟩
          apply sda_bind_wp (sda_u128_div_wp d2 g2 hg2_pos); intro d2_red hd2_red
          apply sda_bind_wp (sda_checked_mul_wp d1_red d2_red); intro o5 ho5
          cases o5 with
          | none => rw [WP.spec_ok]; trivial
          | some den =>
            dsimp only at ho5
            have hg1_dvd_m : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
            have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
            have hr1_0 : r1.val = 0 := by
              have : r1.val = u256Val mag % g1.val := by
                rw [← hm1_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
              rw [this, Nat.mod_eq_zero_of_dvd hg1_dvd_m]
            have hm1_mul : u256Val m1 * g1.val = u256Val mag := by
              rw [hr1_0, add_zero] at hm1_id; exact hm1_id
            have hd1_mul : d1_red.val * g1.val = d1.val := by
              rw [hd1_red, Nat.div_mul_cancel hg1_dvd_d1]
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            have hr2_0 : r2.val = 0 := by
              have : r2.val = u256Val m1 % g2.val := by
                rw [← hm2_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
              rw [this, Nat.mod_eq_zero_of_dvd hg2_dvd_m1]
            have hm2_mul : u256Val m2 * g2.val = u256Val m1 := by
              rw [hr2_0, add_zero] at hm2_id; exact hm2_id
            have hd2_mul : d2_red.val * g2.val = d2.val := by
              rw [hd2_red, Nat.div_mul_cancel hg2_dvd_d2]
            have hm2_full : u256Val m2 * (g1.val * g2.val) = u256Val mag := by
              calc u256Val m2 * (g1.val * g2.val) = (u256Val m2 * g2.val) * g1.val := by ring
                _ = u256Val m1 * g1.val := by rw [hm2_mul]
                _ = u256Val mag := hm1_mul
            have hden_full : den.val * (g1.val * g2.val) = d1.val * d2.val := by
              calc den.val * (g1.val * g2.val)
                  = (d1_red.val * g1.val) * (d2_red.val * g2.val) := by rw [ho5]; ring
                _ = d1.val * d2.val := by rw [hd1_mul, hd2_mul]
            have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
            cases is_neg with
            | true =>
              simp only [↓reduceIte, bind_tc_ok]
              simp only [↓reduceIte] at hval
              apply sda_bind_wp
                (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } m2 den)
              intro o6 ho6
              cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some p3 =>
                rcases p3 with ⟨num, d⟩
                rcases ho6 with ⟨_, hd_pos, hcop, hcross⟩
                dsimp only
                refine ⟨hd_pos, hcop, ?_⟩
                rw [hz] at hcross
                have hden_i : (den.val : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ)) =
                    (d1.val : ℤ) * (d2.val : ℤ) := by exact_mod_cast hden_full
                have hm2_i : (u256Val m2 : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ)) =
                    (u256Val mag : ℤ) := by exact_mod_cast hm2_full
                calc num.val * ((d1.val : ℤ) * (d2.val : ℤ))
                    = (num.val * (den.val : ℤ)) * ((g1.val : ℤ) * (g2.val : ℤ)) := by
                        rw [← hden_i]; ring
                  _ = (((0 : ℕ) : ℤ) - (u256Val m2 : ℤ)) * (d.val : ℤ) *
                        ((g1.val : ℤ) * (g2.val : ℤ)) := by rw [hcross]
                  _ = -((u256Val m2 : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ))) * (d.val : ℤ) := by
                        simp only [Nat.cast_zero]; ring
                  _ = -(u256Val mag : ℤ) * (d.val : ℤ) := by rw [hm2_i]
                  _ = val * (d.val : ℤ) := by rw [hval]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
              simp only [Bool.false_eq_true, ↓reduceIte] at hval
              apply sda_bind_wp
                (reduce_signed_u256_over_u128_spec m2 { hi := 0#u128, lo := 0#u128 } den)
              intro o6 ho6
              cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some p3 =>
                rcases p3 with ⟨num, d⟩
                rcases ho6 with ⟨_, hd_pos, hcop, hcross⟩
                dsimp only
                refine ⟨hd_pos, hcop, ?_⟩
                rw [hz] at hcross
                have hden_i : (den.val : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ)) =
                    (d1.val : ℤ) * (d2.val : ℤ) := by exact_mod_cast hden_full
                have hm2_i : (u256Val m2 : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ)) =
                    (u256Val mag : ℤ) := by exact_mod_cast hm2_full
                calc num.val * ((d1.val : ℤ) * (d2.val : ℤ))
                    = (num.val * (den.val : ℤ)) * ((g1.val : ℤ) * (g2.val : ℤ)) := by
                        rw [← hden_i]; ring
                  _ = ((u256Val m2 : ℤ) - ((0 : ℕ) : ℤ)) * (d.val : ℤ) *
                        ((g1.val : ℤ) * (g2.val : ℤ)) := by rw [hcross]
                  _ = ((u256Val m2 : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ))) * (d.val : ℤ) := by
                        simp only [Nat.cast_zero]; ring
                  _ = (u256Val mag : ℤ) * (d.val : ℤ) := by rw [hm2_i]
                  _ = val * (d.val : ℤ) := by rw [hval]

private theorem sda_reduce_acc_over_product_spec (acc : SignedAcc256) (d1 d2 : Std.U128) :
    stock_dividend_artifice.reduce_acc_over_product acc d1 d2 ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = accVal acc * (r.den.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.reduce_acc_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sda_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sda_u128_pos hd2
      apply sda_bind_wp (sda_acc_to_signed_mag_spec acc); intro o ho
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨is_neg, mag⟩
        dsimp only at ho ⊢
        have hbody := sda_reduce_acc_over_product_body is_neg mag d1 d2 (accVal acc) ho hd1_pos
          hd2_pos
        have hwrap : ∀ (opt : Option RationalI128),
            (match opt with
              | none => True
              | some r => 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
                  r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = accVal acc * (r.den.val : ℤ)) →
            (match opt with
              | none => True
              | some r => 0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
                  Nat.Coprime r.num.val.natAbs r.den.val ∧
                  r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = accVal acc * (r.den.val : ℤ)) := by
          intro opt hopt; cases opt with | none => trivial | some r => exact ⟨hd1_pos, hd2_pos, hopt⟩
        change (if mag.hi = 0#u128 then if mag.lo = 0#u128 then _ else _ else _) ⦃ _ ⦄
        by_cases hhi : mag.hi = 0#u128
        · rw [if_pos hhi]
          by_cases hlo : mag.lo = 0#u128
          · rw [if_pos hlo, WP.spec_ok]
            have hm0 : u256Val mag = 0 := by unfold u256Val; rw [hhi, hlo]; decide
            have hacc0 : accVal acc = 0 := by
              rw [hm0] at ho; cases is_neg <;> simp at ho <;> omega
            refine ⟨hd1_pos, hd2_pos, by decide, ?_, ?_⟩
            · simp
            · rw [hacc0]; simp
          · rw [if_neg hlo]
            exact sda_mono_wp hbody hwrap
        · rw [if_neg hhi]
          exact sda_mono_wp hbody hwrap

private theorem sda_scale_i128_by_ratio_spec (value : Std.I128) (num den : Std.U128) :
    stock_dividend_artifice.scale_i128_by_ratio value num den ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * (den.val : ℤ) = value.val * (num.val : ℤ) * (r.den.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.scale_i128_by_ratio
  have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
  apply sda_bind_wp (non_negative_i128_to_u128_spec value); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply sda_bind_wp (negative_i128_magnitude_spec value); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      rcases ho1 with ⟨_, hmag_eq⟩
      apply sda_bind_wp (sda_mul_u128_wide_wp mag num); intro u hu
      apply sda_bind_wp
        (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } u den)
      intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨n, d⟩
        rcases ho2 with ⟨hden_pos, hd_pos, hcop, hcross⟩
        dsimp only
        refine ⟨hden_pos, hd_pos, hcop, ?_⟩
        rw [hz, hu] at hcross; push_cast at hcross ⊢
        rw [hmag_eq] at hcross; linarith
  | some mag =>
    rcases ho with ⟨hmag_eq, _⟩
    apply sda_bind_wp (sda_mul_u128_wide_wp mag num); intro u hu
    apply sda_bind_wp
      (reduce_signed_u256_over_u128_spec u { hi := 0#u128, lo := 0#u128 } den)
    intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some p =>
      rcases p with ⟨n, d⟩
      rcases ho1 with ⟨hden_pos, hd_pos, hcop, hcross⟩
      dsimp only
      refine ⟨hden_pos, hd_pos, hcop, ?_⟩
      rw [hz, hu] at hcross; push_cast at hcross ⊢
      rw [hmag_eq] at hcross; linarith

private theorem sda_compute_parent_reported_outputs_spec
    (input : KernelStockDividendArtificeInput) :
    stock_dividend_artifice.compute_parent_reported_outputs input ⦃ o =>
      match o with
      | none => True
      | some p =>
          p.parent_reported_total_income.val =
            input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
              (input.stock_dividend_booked_income.val : ℤ) ∧
          p.parent_reported_common_earnings.val =
            p.parent_reported_total_income.val - (input.parent_preferred_dividends.val : ℤ) ∧
          p.stock_dividend_markup_over_surplus.val =
            (input.stock_dividend_booked_income.val : ℤ) -
              (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) ∧
          p.nyse_capped_total_income.val =
            input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
              (min input.stock_dividend_booked_income.val
                input.stock_dividend_subsidiary_surplus_charge.val : ℤ) ∧
          p.nyse_capped_common_earnings.val =
            p.nyse_capped_total_income.val - (input.parent_preferred_dividends.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.compute_parent_reported_outputs
  apply sda_bind_wp (acc_add_i128_spec SignedAcc256.ZERO input.parent_standalone_net_income)
  intro o ho; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some a0 =>
    rw [accVal_zero, zero_add] at ho
    apply sda_bind_wp (sda_acc_add_u128_pos_spec a0 input.cash_dividends_received)
    intro o1 ho1; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some a1 =>
      dsimp only at ho1
      apply sda_bind_wp (sda_acc_add_u128_pos_spec a1 input.stock_dividend_booked_income)
      intro o2 ho2; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some rep_tot_acc =>
        dsimp only at ho2
        apply sda_bind_wp (acc_to_i128_spec rep_tot_acc); intro o3 ho3; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some parent_reported_total_income =>
          dsimp only at ho3
          apply sda_bind_wp (sda_acc_add_u128_neg_spec rep_tot_acc input.parent_preferred_dividends)
          intro o4 ho4; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some rep_com_acc =>
            dsimp only at ho4
            apply sda_bind_wp (acc_to_i128_spec rep_com_acc); intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some parent_reported_common_earnings =>
              dsimp only at ho5
              apply sda_bind_wp
                (checked_sub_u128_to_i128_spec input.stock_dividend_booked_income
                  input.stock_dividend_subsidiary_surplus_charge)
              intro o6 ho6; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some stock_dividend_markup_over_surplus =>
                dsimp only at ho6
                have hnyse_wp :
                    (if input.stock_dividend_booked_income ≤
                        input.stock_dividend_subsidiary_surplus_charge
                      then ok input.stock_dividend_booked_income
                      else ok input.stock_dividend_subsidiary_surplus_charge) ⦃ nyse_sd =>
                      nyse_sd.val = min input.stock_dividend_booked_income.val
                        input.stock_dividend_subsidiary_surplus_charge.val ⦄ := by
                  by_cases hle :
                      input.stock_dividend_booked_income ≤
                        input.stock_dividend_subsidiary_surplus_charge
                  · simp only [hle, ↓reduceIte, WP.spec_ok]
                    have : input.stock_dividend_booked_income.val ≤
                        input.stock_dividend_subsidiary_surplus_charge.val := by scalar_tac
                    omega
                  · simp only [hle, ↓reduceIte, WP.spec_ok]
                    have : input.stock_dividend_subsidiary_surplus_charge.val <
                        input.stock_dividend_booked_income.val := by scalar_tac
                    omega
                apply sda_bind_wp hnyse_wp; intro nyse_sd hnyse_sd
                apply sda_bind_wp (sda_acc_add_u128_pos_spec a1 nyse_sd); intro o7 ho7; cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some nyse_tot_acc =>
                  dsimp only at ho7
                  apply sda_bind_wp (acc_to_i128_spec nyse_tot_acc); intro o8 ho8; cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some nyse_capped_total_income =>
                    dsimp only at ho8
                    apply sda_bind_wp
                      (sda_acc_add_u128_neg_spec nyse_tot_acc input.parent_preferred_dividends)
                    intro o9 ho9; cases o9 with
                    | none => rw [WP.spec_ok]; trivial
                    | some nyse_com_acc =>
                      dsimp only at ho9
                      apply sda_bind_wp (acc_to_i128_spec nyse_com_acc); intro o10 ho10
                      cases o10 with
                      | none => rw [WP.spec_ok]; trivial
                      | some nyse_capped_common_earnings =>
                        dsimp only at ho10
                        rw [WP.spec_ok]
                        refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
                        have : (nyse_sd.val : ℤ) =
                            (min input.stock_dividend_booked_income.val
                              input.stock_dividend_subsidiary_surplus_charge.val : ℤ) := by
                          exact_mod_cast hnyse_sd
                        linarith

private theorem sda_compute_consolidated_outputs_spec
    (input : KernelStockDividendArtificeInput) :
    stock_dividend_artifice.compute_consolidated_outputs input ⦃ o =>
      match o with
      | none => True
      | some c =>
          c.subsidiary_true_operating_earnings.val =
            input.subsidiary_reported_earnings.val -
              (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) ∧
          0 < c.parent_share_of_subsidiary_reported_earnings.den.val ∧
          Nat.Coprime c.parent_share_of_subsidiary_reported_earnings.num.val.natAbs
            c.parent_share_of_subsidiary_reported_earnings.den.val ∧
          c.parent_share_of_subsidiary_reported_earnings.num.val * (input.ownership_den.val : ℤ) =
            input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) *
              (c.parent_share_of_subsidiary_reported_earnings.den.val : ℤ) ∧
          0 < c.parent_share_of_subsidiary_true_earnings.den.val ∧
          Nat.Coprime c.parent_share_of_subsidiary_true_earnings.num.val.natAbs
            c.parent_share_of_subsidiary_true_earnings.den.val ∧
          c.parent_share_of_subsidiary_true_earnings.num.val * (input.ownership_den.val : ℤ) =
            c.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ) *
              (c.parent_share_of_subsidiary_true_earnings.den.val : ℤ) ∧
          0 < c.consolidated_true_total_income.den.val ∧
          Nat.Coprime c.consolidated_true_total_income.num.val.natAbs
            c.consolidated_true_total_income.den.val ∧
          c.consolidated_true_total_income.num.val * (input.ownership_den.val : ℤ) =
            (input.parent_standalone_net_income.val * (input.ownership_den.val : ℤ) +
              c.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
              (c.consolidated_true_total_income.den.val : ℤ) ∧
          0 < c.consolidated_true_common_earnings.den.val ∧
          Nat.Coprime c.consolidated_true_common_earnings.num.val.natAbs
            c.consolidated_true_common_earnings.den.val ∧
          c.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ) =
            ((input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
                (input.ownership_den.val : ℤ) +
              c.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
              (c.consolidated_true_common_earnings.den.val : ℤ) ∧
          0 < c.consolidated_true_eps.den.val ∧
          Nat.Coprime c.consolidated_true_eps.num.val.natAbs c.consolidated_true_eps.den.val ∧
          c.consolidated_true_eps.num.val *
              ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
            ((input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
                (input.ownership_den.val : ℤ) +
              c.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
              (c.consolidated_true_eps.den.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.compute_consolidated_outputs
  apply sda_bind_wp
    (checked_sub_i128_u128_spec input.subsidiary_reported_earnings
      input.subsidiary_fictitious_revaluation_in_earnings)
  intro o ho; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some sub_true =>
    dsimp only at ho
    apply sda_bind_wp
      (sda_scale_i128_by_ratio_spec input.subsidiary_reported_earnings
        input.ownership_num input.ownership_den)
    intro o1 ho1; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some pshare_rep =>
      rcases ho1 with ⟨_, hpr_den, hpr_cop, hpr_id⟩
      apply sda_bind_wp
        (sda_scale_i128_by_ratio_spec sub_true input.ownership_num input.ownership_den)
      intro o2 ho2; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some pshare_true =>
        rcases ho2 with ⟨_, hpt_den, hpt_cop, hpt_id⟩
        apply sda_bind_wp
          (sda_acc_add_scaled_i128_spec SignedAcc256.ZERO
            input.parent_standalone_net_income input.ownership_den)
        intro o3 ho3; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some c0 =>
          rw [accVal_zero, zero_add] at ho3
          apply sda_bind_wp
            (sda_acc_add_scaled_i128_spec c0 sub_true input.ownership_num)
          intro o4 ho4; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some cons_tot_acc =>
            dsimp only at ho4
            apply sda_bind_wp (sda_reduce_acc_over_u128_spec cons_tot_acc input.ownership_den)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some cons_tot =>
              rcases ho5 with ⟨_, hct_den, hct_cop, hct_id⟩
              apply sda_bind_wp
                (sda_acc_sub_scaled_u128_spec cons_tot_acc
                  input.parent_preferred_dividends input.ownership_den)
              intro o6 ho6; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some cons_com_acc =>
                dsimp only at ho6
                apply sda_bind_wp (sda_reduce_acc_over_u128_spec cons_com_acc input.ownership_den)
                intro o7 ho7; cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some cons_com =>
                  rcases ho7 with ⟨_, hcc_den, hcc_cop, hcc_id⟩
                  apply sda_bind_wp
                    (sda_reduce_acc_over_product_spec cons_com_acc
                      input.ownership_den input.parent_common_shares)
                  intro o8 ho8; cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some cons_eps =>
                    rcases ho8 with ⟨_, _, hce_den, hce_cop, hce_id⟩
                    rw [WP.spec_ok]
                    refine ⟨ho, hpr_den, hpr_cop, hpr_id, hpt_den, hpt_cop, hpt_id,
                      hct_den, hct_cop, ?_, hcc_den, hcc_cop, ?_, hce_den, hce_cop, ?_⟩
                    · rw [hct_id, ho4, ho3]
                    · rw [hcc_id, ho6, ho4, ho3]; ring
                    · rw [hce_id, ho6, ho4, ho3]; ring

private theorem sda_compute_overstatement_outputs_spec
    (input : KernelStockDividendArtificeInput)
    (sub_true : Std.I128) :
    stock_dividend_artifice.compute_overstatement_outputs input sub_true ⦃ o =>
      match o with
      | none => True
      | some ov =>
          0 < ov.excess_payout_over_sub_reported_component.den.val ∧
          Nat.Coprime ov.excess_payout_over_sub_reported_component.num.val.natAbs
            ov.excess_payout_over_sub_reported_component.den.val ∧
          ov.excess_payout_over_sub_reported_component.num.val * (input.ownership_den.val : ℤ) =
            (((input.cash_dividends_received.val : ℤ) +
                (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) *
                (input.ownership_den.val : ℤ) -
              input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ)) *
              (ov.excess_payout_over_sub_reported_component.den.val : ℤ) ∧
          0 < ov.fictitious_revaluation_pass_through.den.val ∧
          Nat.Coprime ov.fictitious_revaluation_pass_through.num.val
            ov.fictitious_revaluation_pass_through.den.val ∧
          ov.fictitious_revaluation_pass_through.num.val * input.ownership_den.val =
            input.subsidiary_fictitious_revaluation_in_earnings.val * input.ownership_num.val *
              ov.fictitious_revaluation_pass_through.den.val ∧
          0 < ov.total_parent_overstatement.den.val ∧
          Nat.Coprime ov.total_parent_overstatement.num.val.natAbs
            ov.total_parent_overstatement.den.val ∧
          ov.total_parent_overstatement.num.val * (input.ownership_den.val : ℤ) =
            (((input.cash_dividends_received.val : ℤ) +
                (input.stock_dividend_booked_income.val : ℤ)) *
                (input.ownership_den.val : ℤ) -
              sub_true.val * (input.ownership_num.val : ℤ)) *
              (ov.total_parent_overstatement.den.val : ℤ) ∧
          0 < ov.overstatement_per_share.den.val ∧
          Nat.Coprime ov.overstatement_per_share.num.val.natAbs
            ov.overstatement_per_share.den.val ∧
          ov.overstatement_per_share.num.val *
              ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
            (((input.cash_dividends_received.val : ℤ) +
                (input.stock_dividend_booked_income.val : ℤ)) *
                (input.ownership_den.val : ℤ) -
              sub_true.val * (input.ownership_num.val : ℤ)) *
              (ov.overstatement_per_share.den.val : ℤ) ⦄ := by
  unfold stock_dividend_artifice.compute_overstatement_outputs
  apply sda_bind_wp
    (sda_acc_add_scaled_u128_spec SignedAcc256.ZERO
      input.cash_dividends_received input.ownership_den)
  intro o ho; cases o with
  | none => rw [WP.spec_ok]; trivial
  | some p0 =>
    rw [accVal_zero, zero_add] at ho
    apply sda_bind_wp
      (sda_acc_add_scaled_u128_spec p0
        input.stock_dividend_subsidiary_surplus_charge input.ownership_den)
    intro o1 ho1; cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some p1 =>
      dsimp only at ho1
      apply sda_bind_wp
        (sda_acc_sub_scaled_i128_spec p1 input.subsidiary_reported_earnings input.ownership_num)
      intro o2 ho2; cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some excess_acc =>
        dsimp only at ho2
        apply sda_bind_wp (sda_reduce_acc_over_u128_spec excess_acc input.ownership_den)
        intro o3 ho3; cases o3 with
        | none => rw [WP.spec_ok]; trivial
        | some excess =>
          rcases ho3 with ⟨_, hex_den, hex_cop, hex_id⟩
          apply sda_bind_wp
            (sda_mul_u128_wide_wp input.subsidiary_fictitious_revaluation_in_earnings
              input.ownership_num)
          intro reval_w hreval_w
          apply sda_bind_wp (reduce_u256_over_u128_spec reval_w input.ownership_den)
          intro o4 ho4; cases o4 with
          | none => rw [WP.spec_ok]; trivial
          | some rp =>
            rcases rp with ⟨reval_num, reval_den⟩
            rcases ho4 with ⟨_, hrv_den, hrv_cop, hrv_id⟩
            apply sda_bind_wp
              (sda_acc_add_scaled_u128_spec p0 input.stock_dividend_booked_income input.ownership_den)
            intro o5 ho5; cases o5 with
            | none => rw [WP.spec_ok]; trivial
            | some ov1 =>
              dsimp only at ho5
              apply sda_bind_wp
                (sda_acc_sub_scaled_i128_spec ov1 sub_true input.ownership_num)
              intro o6 ho6; cases o6 with
              | none => rw [WP.spec_ok]; trivial
              | some over_acc =>
                dsimp only at ho6
                apply sda_bind_wp (sda_reduce_acc_over_u128_spec over_acc input.ownership_den)
                intro o7 ho7; cases o7 with
                | none => rw [WP.spec_ok]; trivial
                | some tot_ov =>
                  rcases ho7 with ⟨_, hto_den, hto_cop, hto_id⟩
                  apply sda_bind_wp
                    (sda_reduce_acc_over_product_spec over_acc
                      input.ownership_den input.parent_common_shares)
                  intro o8 ho8; cases o8 with
                  | none => rw [WP.spec_ok]; trivial
                  | some ov_ps =>
                    rcases ho8 with ⟨_, _, hop_den, hop_cop, hop_id⟩
                    rw [WP.spec_ok]
                    refine ⟨hex_den, hex_cop, ?_, hrv_den, hrv_cop, ?_,
                      hto_den, hto_cop, ?_, hop_den, hop_cop, ?_⟩
                    · rw [hex_id, ho2, ho1, ho]; ring
                    · rw [hrv_id, hreval_w]
                    · rw [hto_id, ho6, ho5, ho]; ring
                    · rw [hop_id, ho6, ho5, ho]; ring

/-- Exact relational specification of a `KernelStockDividendArtificeAudit` output. -/
def StockDividendArtificeAuditSpec (input : KernelStockDividendArtificeInput)
    (a : KernelStockDividendArtificeAudit) : Prop :=
  0 < input.parent_common_shares.val ∧
  0 < input.ownership_num.val ∧
  input.ownership_num.val ≤ input.ownership_den.val ∧
  a.parent_reported_total_income.val =
    input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
      (input.stock_dividend_booked_income.val : ℤ) ∧
  a.parent_reported_common_earnings.val =
    a.parent_reported_total_income.val - (input.parent_preferred_dividends.val : ℤ) ∧
  a.stock_dividend_markup_over_surplus.val =
    (input.stock_dividend_booked_income.val : ℤ) -
      (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) ∧
  a.nyse_capped_total_income.val =
    input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
      (min input.stock_dividend_booked_income.val
        input.stock_dividend_subsidiary_surplus_charge.val : ℤ) ∧
  a.nyse_capped_common_earnings.val =
    a.nyse_capped_total_income.val - (input.parent_preferred_dividends.val : ℤ) ∧
  a.subsidiary_true_operating_earnings.val =
    input.subsidiary_reported_earnings.val -
      (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) ∧
  0 < a.parent_share_of_subsidiary_reported_earnings.den.val ∧
  Nat.Coprime a.parent_share_of_subsidiary_reported_earnings.num.val.natAbs
    a.parent_share_of_subsidiary_reported_earnings.den.val ∧
  a.parent_share_of_subsidiary_reported_earnings.num.val * (input.ownership_den.val : ℤ) =
    input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) *
      (a.parent_share_of_subsidiary_reported_earnings.den.val : ℤ) ∧
  0 < a.parent_share_of_subsidiary_true_earnings.den.val ∧
  Nat.Coprime a.parent_share_of_subsidiary_true_earnings.num.val.natAbs
    a.parent_share_of_subsidiary_true_earnings.den.val ∧
  a.parent_share_of_subsidiary_true_earnings.num.val * (input.ownership_den.val : ℤ) =
    a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ) *
      (a.parent_share_of_subsidiary_true_earnings.den.val : ℤ) ∧
  0 < a.consolidated_true_total_income.den.val ∧
  Nat.Coprime a.consolidated_true_total_income.num.val.natAbs
    a.consolidated_true_total_income.den.val ∧
  a.consolidated_true_total_income.num.val * (input.ownership_den.val : ℤ) =
    (input.parent_standalone_net_income.val * (input.ownership_den.val : ℤ) +
      a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.consolidated_true_total_income.den.val : ℤ) ∧
  0 < a.consolidated_true_common_earnings.den.val ∧
  Nat.Coprime a.consolidated_true_common_earnings.num.val.natAbs
    a.consolidated_true_common_earnings.den.val ∧
  a.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ) =
    ((input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) +
      a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.consolidated_true_common_earnings.den.val : ℤ) ∧
  0 < a.excess_payout_over_sub_reported_component.den.val ∧
  Nat.Coprime a.excess_payout_over_sub_reported_component.num.val.natAbs
    a.excess_payout_over_sub_reported_component.den.val ∧
  a.excess_payout_over_sub_reported_component.num.val * (input.ownership_den.val : ℤ) =
    (((input.cash_dividends_received.val : ℤ) +
        (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) *
        (input.ownership_den.val : ℤ) -
      input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.excess_payout_over_sub_reported_component.den.val : ℤ) ∧
  0 < a.fictitious_revaluation_pass_through.den.val ∧
  Nat.Coprime a.fictitious_revaluation_pass_through.num.val
    a.fictitious_revaluation_pass_through.den.val ∧
  a.fictitious_revaluation_pass_through.num.val * input.ownership_den.val =
    input.subsidiary_fictitious_revaluation_in_earnings.val * input.ownership_num.val *
      a.fictitious_revaluation_pass_through.den.val ∧
  0 < a.total_parent_overstatement.den.val ∧
  Nat.Coprime a.total_parent_overstatement.num.val.natAbs
    a.total_parent_overstatement.den.val ∧
  a.total_parent_overstatement.num.val * (input.ownership_den.val : ℤ) =
    (((input.cash_dividends_received.val : ℤ) +
        (input.stock_dividend_booked_income.val : ℤ)) *
        (input.ownership_den.val : ℤ) -
      a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.total_parent_overstatement.den.val : ℤ) ∧
  0 < a.reported_eps.den.val ∧
  Nat.Coprime a.reported_eps.num.val.natAbs a.reported_eps.den.val ∧
  a.reported_eps.num.val * (input.parent_common_shares.val : ℤ) =
    a.parent_reported_common_earnings.val * (a.reported_eps.den.val : ℤ) ∧
  0 < a.nyse_capped_eps.den.val ∧
  Nat.Coprime a.nyse_capped_eps.num.val.natAbs a.nyse_capped_eps.den.val ∧
  a.nyse_capped_eps.num.val * (input.parent_common_shares.val : ℤ) =
    a.nyse_capped_common_earnings.val * (a.nyse_capped_eps.den.val : ℤ) ∧
  0 < a.consolidated_true_eps.den.val ∧
  Nat.Coprime a.consolidated_true_eps.num.val.natAbs a.consolidated_true_eps.den.val ∧
  a.consolidated_true_eps.num.val *
      ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    ((input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) +
      a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.consolidated_true_eps.den.val : ℤ) ∧
  0 < a.overstatement_per_share.den.val ∧
  Nat.Coprime a.overstatement_per_share.num.val.natAbs a.overstatement_per_share.den.val ∧
  a.overstatement_per_share.num.val *
      ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    (((input.cash_dividends_received.val : ℤ) +
        (input.stock_dividend_booked_income.val : ℤ)) *
        (input.ownership_den.val : ℤ) -
      a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
      (a.overstatement_per_share.den.val : ℤ) ∧
  (match a.stock_dividend_markup_multiple with
    | none => input.stock_dividend_subsidiary_surplus_charge.val = 0
    | some mult =>
        0 < input.stock_dividend_subsidiary_surplus_charge.val ∧
        0 < mult.den.val ∧
        Nat.Coprime mult.num.val mult.den.val ∧
        mult.num.val * input.stock_dividend_subsidiary_surplus_charge.val =
          input.stock_dividend_booked_income.val * mult.den.val) ∧
  (a.nyse_stock_dividend_rule_violated = true ↔
    input.stock_dividend_subsidiary_surplus_charge.val <
      input.stock_dividend_booked_income.val) ∧
  (a.subsidiary_revaluation_artifice_present = true ↔
    0 < input.subsidiary_fictitious_revaluation_in_earnings.val) ∧
  (a.parent_overstates_consolidated_earnings = true ↔
    0 < a.total_parent_overstatement.num.val) ∧
  (a.masked_consolidated_deficit = true ↔
    0 ≤ a.parent_reported_common_earnings.val ∧
    a.consolidated_true_common_earnings.num.val < 0)

/-- Theorem 1: Validation-precedence and output-correctness specification
    (`ZeroCommonShares` < `InvalidOwnershipFraction` < `Overflow`) of
    `evaluate_stock_dividend_artifice`. -/
theorem evaluate_stock_dividend_artifice_spec (input : KernelStockDividendArtificeInput) :
    evaluate_stock_dividend_artifice input ⦃ res =>
      match res with
      | core.result.Result.Err StockDividendArtificeKernelError.ZeroCommonShares =>
          input.parent_common_shares.val = 0
      | core.result.Result.Err StockDividendArtificeKernelError.InvalidOwnershipFraction =>
          0 < input.parent_common_shares.val ∧
          (input.ownership_num.val = 0 ∨ input.ownership_den.val = 0 ∨
            input.ownership_den.val < input.ownership_num.val)
      | core.result.Result.Err StockDividendArtificeKernelError.Overflow =>
          0 < input.parent_common_shares.val ∧
          0 < input.ownership_num.val ∧
          input.ownership_num.val ≤ input.ownership_den.val
      | core.result.Result.Ok a => StockDividendArtificeAuditSpec input a ⦄ := by
  unfold evaluate_stock_dividend_artifice
  by_cases hsh : input.parent_common_shares = 0#u128
  · simp only [hsh, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hsh, ↓reduceIte]
    have hsh_pos : 0 < input.parent_common_shares.val := sda_u128_pos hsh
    by_cases hon : input.ownership_num = 0#u128
    · simp only [hon, ↓reduceIte, WP.spec_ok]
      exact ⟨hsh_pos, Or.inl (by decide)⟩
    · simp only [hon, ↓reduceIte]
      have hon_pos : 0 < input.ownership_num.val := sda_u128_pos hon
      by_cases hod : input.ownership_den = 0#u128
      · simp only [hod, ↓reduceIte, WP.spec_ok]
        exact ⟨hsh_pos, Or.inr (Or.inl (by decide))⟩
      · simp only [hod, ↓reduceIte]
        by_cases hogt : input.ownership_num > input.ownership_den
        · simp only [hogt, ↓reduceIte, WP.spec_ok]
          exact ⟨hsh_pos, Or.inr (Or.inr (by scalar_tac))⟩
        · simp only [hogt, ↓reduceIte]
          have hole : input.ownership_num.val ≤ input.ownership_den.val := by scalar_tac
          have hvalid : 0 < input.parent_common_shares.val ∧ 0 < input.ownership_num.val ∧
              input.ownership_num.val ≤ input.ownership_den.val := ⟨hsh_pos, hon_pos, hole⟩
          apply sda_bind_wp (sda_compute_parent_reported_outputs_spec input)
          intro o ho; cases o with
          | none => rw [WP.spec_ok]; exact hvalid
          | some parent =>
            rcases ho with ⟨hp_tot, hp_com, hp_mk, hn_tot, hn_com⟩
            apply sda_bind_wp (sda_compute_consolidated_outputs_spec input)
            intro o1 ho1; cases o1 with
            | none => rw [WP.spec_ok]; exact hvalid
            | some cons =>
              rcases ho1 with ⟨hsub_t, hpr_d, hpr_c, hpr_id, hpt_d, hpt_c, hpt_id,
                hct_d, hct_c, hct_id, hcc_d, hcc_c, hcc_id, hce_d, hce_c, hce_id⟩
              apply sda_bind_wp
                (sda_compute_overstatement_outputs_spec input
                  cons.subsidiary_true_operating_earnings)
              intro o2 ho2; cases o2 with
              | none => rw [WP.spec_ok]; exact hvalid
              | some over =>
                rcases ho2 with ⟨hex_d, hex_c, hex_id, hrv_d, hrv_c, hrv_id,
                  hto_d, hto_c, hto_id, hop_d, hop_c, hop_id⟩
                apply sda_bind_wp
                  (reduce_rational_i128_spec parent.parent_reported_common_earnings
                    input.parent_common_shares)
                intro r hr; cases r with
                | Err _ => rw [WP.spec_ok]; exact hvalid
                | Ok reported_eps =>
                  rcases hr with ⟨_, hrep_d, hrep_id, hrep_c, _⟩
                  apply sda_bind_wp
                    (reduce_rational_i128_spec parent.nyse_capped_common_earnings
                      input.parent_common_shares)
                  intro r1 hr1; cases r1 with
                  | Err _ => rw [WP.spec_ok]; exact hvalid
                  | Ok nyse_capped_eps =>
                    rcases hr1 with ⟨_, hne_d, hne_id, hne_c, _⟩
                    have hflag_nyse :
                        decide (input.stock_dividend_booked_income >
                          input.stock_dividend_subsidiary_surplus_charge) = true ↔
                        input.stock_dividend_subsidiary_surplus_charge.val <
                          input.stock_dividend_booked_income.val := by
                      simp only [decide_eq_true_eq]
                      constructor <;> intro h <;> scalar_tac
                    have hflag_reval :
                        decide (input.subsidiary_fictitious_revaluation_in_earnings > 0#u128) = true ↔
                        0 < input.subsidiary_fictitious_revaluation_in_earnings.val := by
                      simp only [decide_eq_true_eq]
                      constructor <;> intro h <;> scalar_tac
                    have hflag_ov :
                        decide (over.total_parent_overstatement.num > 0#i128) = true ↔
                        0 < over.total_parent_overstatement.num.val := by
                      simp only [decide_eq_true_eq]
                      constructor <;> intro h <;> scalar_tac
                    have hflag_lt0 :
                        decide (cons.consolidated_true_common_earnings.num < 0#i128) = true ↔
                        cons.consolidated_true_common_earnings.num.val < 0 := by
                      simp only [decide_eq_true_eq]
                      constructor <;> intro h <;> scalar_tac
                    by_cases hsurp0 : input.stock_dividend_subsidiary_surplus_charge = 0#u128
                    · simp only [hsurp0, ↓reduceIte]
                      have hsurp0_v : input.stock_dividend_subsidiary_surplus_charge.val = 0 := by
                        rw [hsurp0]; decide
                      by_cases hge : parent.parent_reported_common_earnings ≥ 0#i128
                      · simp only [hge, ↓reduceIte, WP.spec_ok]
                        have hge_v : 0 ≤ parent.parent_reported_common_earnings.val := by scalar_tac
                        refine ⟨hsh_pos, hon_pos, hole, hp_tot, hp_com, hp_mk, hn_tot, hn_com,
                          hsub_t, hpr_d, hpr_c, hpr_id, hpt_d, hpt_c, hpt_id,
                          hct_d, hct_c, hct_id, hcc_d, hcc_c, hcc_id,
                          hex_d, hex_c, hex_id, hrv_d, hrv_c, hrv_id,
                          hto_d, hto_c, hto_id, hrep_d, hrep_c, hrep_id,
                          hne_d, hne_c, hne_id, hce_d, hce_c, hce_id,
                          hop_d, hop_c, hop_id, hsurp0_v, ?_, hflag_reval, hflag_ov, ?_⟩
                        · dsimp only; rw [hsurp0]; simp only [hsurp0] at hflag_nyse; exact hflag_nyse
                        · rw [hflag_lt0]; exact ⟨fun h => ⟨hge_v, h⟩, fun h => h.2⟩
                      · simp only [hge, ↓reduceIte, WP.spec_ok]
                        have hlt_v : parent.parent_reported_common_earnings.val < 0 := by scalar_tac
                        refine ⟨hsh_pos, hon_pos, hole, hp_tot, hp_com, hp_mk, hn_tot, hn_com,
                          hsub_t, hpr_d, hpr_c, hpr_id, hpt_d, hpt_c, hpt_id,
                          hct_d, hct_c, hct_id, hcc_d, hcc_c, hcc_id,
                          hex_d, hex_c, hex_id, hrv_d, hrv_c, hrv_id,
                          hto_d, hto_c, hto_id, hrep_d, hrep_c, hrep_id,
                          hne_d, hne_c, hne_id, hce_d, hce_c, hce_id,
                          hop_d, hop_c, hop_id, hsurp0_v, ?_, hflag_reval, hflag_ov, ?_⟩
                        · dsimp only; rw [hsurp0]; simp only [hsurp0] at hflag_nyse; exact hflag_nyse
                        · constructor
                          · intro h; cases h
                          · intro ⟨hge0, _⟩; dsimp only at hge0; exact False.elim (by omega)
                    · simp only [hsurp0, ↓reduceIte]
                      have hsurp_pos : 0 < input.stock_dividend_subsidiary_surplus_charge.val :=
                        sda_u128_pos hsurp0
                      apply sda_bind_wp
                        (reduce_rational_u128_spec input.stock_dividend_booked_income
                          input.stock_dividend_subsidiary_surplus_charge)
                      intro r2 hr2; cases r2 with
                      | Err _ => rw [WP.spec_ok]; exact hvalid
                      | Ok mult =>
                        rcases hr2 with ⟨_, hm_d, hm_id, hm_c⟩
                        by_cases hge : parent.parent_reported_common_earnings ≥ 0#i128
                        · simp only [hge, ↓reduceIte, WP.spec_ok]
                          have hge_v : 0 ≤ parent.parent_reported_common_earnings.val := by scalar_tac
                          refine ⟨hsh_pos, hon_pos, hole, hp_tot, hp_com, hp_mk, hn_tot, hn_com,
                            hsub_t, hpr_d, hpr_c, hpr_id, hpt_d, hpt_c, hpt_id,
                            hct_d, hct_c, hct_id, hcc_d, hcc_c, hcc_id,
                            hex_d, hex_c, hex_id, hrv_d, hrv_c, hrv_id,
                            hto_d, hto_c, hto_id, hrep_d, hrep_c, hrep_id,
                            hne_d, hne_c, hne_id, hce_d, hce_c, hce_id,
                            hop_d, hop_c, hop_id, ⟨hsurp_pos, hm_d, hm_c, hm_id⟩,
                            hflag_nyse, hflag_reval, hflag_ov, ?_⟩
                          rw [hflag_lt0]; exact ⟨fun h => ⟨hge_v, h⟩, fun h => h.2⟩
                        · simp only [hge, ↓reduceIte, WP.spec_ok]
                          have hlt_v : parent.parent_reported_common_earnings.val < 0 := by
                            scalar_tac
                          refine ⟨hsh_pos, hon_pos, hole, hp_tot, hp_com, hp_mk, hn_tot, hn_com,
                            hsub_t, hpr_d, hpr_c, hpr_id, hpt_d, hpt_c, hpt_id,
                            hct_d, hct_c, hct_id, hcc_d, hcc_c, hcc_id,
                            hex_d, hex_c, hex_id, hrv_d, hrv_c, hrv_id,
                            hto_d, hto_c, hto_id, hrep_d, hrep_c, hrep_id,
                            hne_d, hne_c, hne_id, hce_d, hce_c, hce_id,
                            hop_d, hop_c, hop_id, ⟨hsurp_pos, hm_d, hm_c, hm_id⟩,
                            hflag_nyse, hflag_reval, hflag_ov, ?_⟩
                          constructor
                          · intro h; cases h
                          · intro ⟨hge0, _⟩; dsimp only at hge0; exact False.elim (by omega)

/-- Theorem 2 (Three-Way Overstatement Conservation and Standalone Invariance):
    total parent overstatement equals the exact sum of the three additive
    components (stock-dividend markup over surplus charge, excess payout over
    parent's share of subsidiary reported earnings, and fictitious subsidiary
    revaluation pass-through); parent reported common earnings and EPS reconcile
    exactly to consolidated true earnings/EPS plus overstatement; and
    `total_parent_overstatement` is strictly invariant to
    `parent_standalone_net_income` and `parent_preferred_dividends`. -/
theorem stock_dividend_three_way_overstatement_conservation
    (input input2 : KernelStockDividendArtificeInput)
    (a a2 : KernelStockDividendArtificeAudit)
    (hspec : StockDividendArtificeAuditSpec input a)
    (hspec2 : StockDividendArtificeAuditSpec input2 a2)
    (hsub_same :
      input.cash_dividends_received = input2.cash_dividends_received ∧
      input.stock_dividend_booked_income = input2.stock_dividend_booked_income ∧
      input.stock_dividend_subsidiary_surplus_charge =
        input2.stock_dividend_subsidiary_surplus_charge ∧
      input.subsidiary_reported_earnings = input2.subsidiary_reported_earnings ∧
      input.subsidiary_fictitious_revaluation_in_earnings =
        input2.subsidiary_fictitious_revaluation_in_earnings ∧
      input.ownership_num = input2.ownership_num ∧
      input.ownership_den = input2.ownership_den) :
    -- 1. Three-way additive conservation: total = markup + excess + reval_pass_through
    a.total_parent_overstatement.num.val *
        ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
          (a.fictitious_revaluation_pass_through.den.val : ℤ)) =
      (a.stock_dividend_markup_over_surplus.val *
          ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
            (a.fictitious_revaluation_pass_through.den.val : ℤ)) +
        a.excess_payout_over_sub_reported_component.num.val *
          (a.fictitious_revaluation_pass_through.den.val : ℤ) +
        (a.fictitious_revaluation_pass_through.num.val : ℤ) *
          (a.excess_payout_over_sub_reported_component.den.val : ℤ)) *
        (a.total_parent_overstatement.den.val : ℤ) ∧
    -- 2. Common earnings reconciliation: reported = consolidated_true + total_overstatement
    a.parent_reported_common_earnings.val *
        ((a.consolidated_true_common_earnings.den.val : ℤ) *
          (a.total_parent_overstatement.den.val : ℤ)) =
      a.consolidated_true_common_earnings.num.val * (a.total_parent_overstatement.den.val : ℤ) +
        a.total_parent_overstatement.num.val * (a.consolidated_true_common_earnings.den.val : ℤ) ∧
    -- 3. Per-share EPS reconciliation: reported_eps = consolidated_true_eps + overstatement_per_share
    a.reported_eps.num.val *
        ((a.consolidated_true_eps.den.val : ℤ) * (a.overstatement_per_share.den.val : ℤ)) =
      (a.consolidated_true_eps.num.val * (a.overstatement_per_share.den.val : ℤ) +
        a.overstatement_per_share.num.val * (a.consolidated_true_eps.den.val : ℤ)) *
        (a.reported_eps.den.val : ℤ) ∧
    -- 4. Invariance of total_parent_overstatement to standalone income and preferred dividends
    a.total_parent_overstatement = a2.total_parent_overstatement := by
  rcases hspec with ⟨hsh, hon, hole, hp_tot, hp_com, hp_mk, _, _, hsub_t,
    _, _, _, _, _, _, _, _, _, hcc_d, _, hcc_id,
    hex_d, _, hex_id, hrv_d, _, hrv_id, hto_d, hto_c, hto_id,
    hrep_d, _, hrep_id, _, _, _, hce_d, _, hce_id, hop_d, _, hop_id, _⟩
  rcases hspec2 with ⟨_, _, _, _, _, _, _, _, hsub_t2,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hto_d2, hto_c2, hto_id2, _⟩
  rcases hsub_same with ⟨hcash, hbook, hsurp, hsubr, hrev, hon_eq, hod_eq⟩
  have hod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) := by omega
  have hsh_pos : (0 : ℤ) < (input.parent_common_shares.val : ℤ) := by omega
  have hrv_id_i : (a.fictitious_revaluation_pass_through.num.val : ℤ) * (input.ownership_den.val : ℤ) =
      (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) * (input.ownership_num.val : ℤ) *
        (a.fictitious_revaluation_pass_through.den.val : ℤ) := by exact_mod_cast hrv_id
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ (ne_of_gt hod_pos)
    have hL :
        (a.total_parent_overstatement.num.val *
            ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
              (a.fictitious_revaluation_pass_through.den.val : ℤ))) *
          (input.ownership_den.val : ℤ) =
        (((input.cash_dividends_received.val : ℤ) +
            (input.stock_dividend_booked_income.val : ℤ)) * (input.ownership_den.val : ℤ) -
          a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
          ((a.total_parent_overstatement.den.val : ℤ) *
            (a.excess_payout_over_sub_reported_component.den.val : ℤ) *
            (a.fictitious_revaluation_pass_through.den.val : ℤ)) := by
      calc (a.total_parent_overstatement.num.val *
              ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
                (a.fictitious_revaluation_pass_through.den.val : ℤ))) *
            (input.ownership_den.val : ℤ)
          = (a.total_parent_overstatement.num.val * (input.ownership_den.val : ℤ)) *
            ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
              (a.fictitious_revaluation_pass_through.den.val : ℤ)) := by ring
        _ = _ := by rw [hto_id]; ring
    have hR :
        ((a.stock_dividend_markup_over_surplus.val *
            ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
              (a.fictitious_revaluation_pass_through.den.val : ℤ)) +
          a.excess_payout_over_sub_reported_component.num.val *
            (a.fictitious_revaluation_pass_through.den.val : ℤ) +
          (a.fictitious_revaluation_pass_through.num.val : ℤ) *
            (a.excess_payout_over_sub_reported_component.den.val : ℤ)) *
          (a.total_parent_overstatement.den.val : ℤ)) * (input.ownership_den.val : ℤ) =
        (a.stock_dividend_markup_over_surplus.val * (input.ownership_den.val : ℤ) +
          (((input.cash_dividends_received.val : ℤ) +
              (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) *
              (input.ownership_den.val : ℤ) -
            input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ)) +
          (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) *
            (input.ownership_num.val : ℤ)) *
          ((a.total_parent_overstatement.den.val : ℤ) *
            (a.excess_payout_over_sub_reported_component.den.val : ℤ) *
            (a.fictitious_revaluation_pass_through.den.val : ℤ)) := by
      calc ((a.stock_dividend_markup_over_surplus.val *
              ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
                (a.fictitious_revaluation_pass_through.den.val : ℤ)) +
            a.excess_payout_over_sub_reported_component.num.val *
              (a.fictitious_revaluation_pass_through.den.val : ℤ) +
            (a.fictitious_revaluation_pass_through.num.val : ℤ) *
              (a.excess_payout_over_sub_reported_component.den.val : ℤ)) *
            (a.total_parent_overstatement.den.val : ℤ)) * (input.ownership_den.val : ℤ)
          = (a.stock_dividend_markup_over_surplus.val * (input.ownership_den.val : ℤ) *
              ((a.excess_payout_over_sub_reported_component.den.val : ℤ) *
                (a.fictitious_revaluation_pass_through.den.val : ℤ)) +
            (a.excess_payout_over_sub_reported_component.num.val * (input.ownership_den.val : ℤ)) *
              (a.fictitious_revaluation_pass_through.den.val : ℤ) +
            ((a.fictitious_revaluation_pass_through.num.val : ℤ) * (input.ownership_den.val : ℤ)) *
              (a.excess_payout_over_sub_reported_component.den.val : ℤ)) *
            (a.total_parent_overstatement.den.val : ℤ) := by ring
        _ = _ := by rw [hex_id, hrv_id_i]; ring
    rw [hL, hR, hp_mk, hsub_t]; ring
  · apply mul_right_cancel₀ (ne_of_gt hod_pos)
    have hR :
        (a.consolidated_true_common_earnings.num.val * (a.total_parent_overstatement.den.val : ℤ) +
          a.total_parent_overstatement.num.val * (a.consolidated_true_common_earnings.den.val : ℤ)) *
          (input.ownership_den.val : ℤ) =
        (a.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ)) *
          (a.total_parent_overstatement.den.val : ℤ) +
        (a.total_parent_overstatement.num.val * (input.ownership_den.val : ℤ)) *
          (a.consolidated_true_common_earnings.den.val : ℤ) := by ring
    rw [hR, hcc_id, hto_id, hp_com, hp_tot]; ring
  · have hprod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) :=
      mul_pos hod_pos hsh_pos
    apply mul_right_cancel₀ (ne_of_gt hprod_pos)
    have hL :
        (a.reported_eps.num.val *
            ((a.consolidated_true_eps.den.val : ℤ) * (a.overstatement_per_share.den.val : ℤ))) *
          ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (a.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (a.consolidated_true_eps.den.val : ℤ) *
            (a.overstatement_per_share.den.val : ℤ)) := by ring
    have hR :
        ((a.consolidated_true_eps.num.val * (a.overstatement_per_share.den.val : ℤ) +
            a.overstatement_per_share.num.val * (a.consolidated_true_eps.den.val : ℤ)) *
          (a.reported_eps.den.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        ((a.consolidated_true_eps.num.val *
            ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
          (a.overstatement_per_share.den.val : ℤ) +
        (a.overstatement_per_share.num.val *
            ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
          (a.consolidated_true_eps.den.val : ℤ)) * (a.reported_eps.den.val : ℤ) := by ring
    rw [hL, hR, hrep_id, hce_id, hop_id, hp_com, hp_tot]; ring
  · apply sda_coprime_rat_i128_eq hto_d hto_d2 hto_c hto_c2
    apply mul_right_cancel₀ (ne_of_gt hod_pos)
    have h1 :
        (a.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ)) *
          (input.ownership_den.val : ℤ) =
        (a.total_parent_overstatement.num.val * (input.ownership_den.val : ℤ)) *
          (a2.total_parent_overstatement.den.val : ℤ) := by ring
    have h2 :
        (a2.total_parent_overstatement.num.val * (a.total_parent_overstatement.den.val : ℤ)) *
          (input.ownership_den.val : ℤ) =
        (a2.total_parent_overstatement.num.val * (input2.ownership_den.val : ℤ)) *
          (a.total_parent_overstatement.den.val : ℤ) := by rw [← hod_eq]; ring
    rw [h1, h2, hto_id, hto_id2, hsub_t, hsub_t2, hcash, hbook, hsubr, hrev, hon_eq, hod_eq]
    ring

/-- Theorem 3 (Tobacco Products / United Cigar Stores Pyramiding Law): whenever
    a parent books stock dividends above the subsidiary's surplus charge, cash
    plus surplus charge is at least the parent's share of subsidiary reported
    earnings, and the subsidiary inflates earnings with fictitious revaluation,
    strict ordering holds across both common earnings and EPS
    (`consolidated_true < nyse_capped < parent_reported`) and all three
    artifice/violation/overstatement flags are `true`. -/
theorem stock_dividend_tobacco_products_pyramiding_law
    (input : KernelStockDividendArtificeInput) (a : KernelStockDividendArtificeAudit)
    (hspec : StockDividendArtificeAuditSpec input a)
    (hmarkup : input.stock_dividend_subsidiary_surplus_charge.val <
      input.stock_dividend_booked_income.val)
    (hpayout : input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) ≤
      ((input.cash_dividends_received.val : ℤ) +
        (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) *
        (input.ownership_den.val : ℤ))
    (hreval : 0 < input.subsidiary_fictitious_revaluation_in_earnings.val) :
    a.consolidated_true_common_earnings.num.val <
      a.nyse_capped_common_earnings.val * (a.consolidated_true_common_earnings.den.val : ℤ) ∧
    a.nyse_capped_common_earnings.val < a.parent_reported_common_earnings.val ∧
    a.consolidated_true_eps.num.val * (a.nyse_capped_eps.den.val : ℤ) <
      a.nyse_capped_eps.num.val * (a.consolidated_true_eps.den.val : ℤ) ∧
    a.nyse_capped_eps.num.val * (a.reported_eps.den.val : ℤ) <
      a.reported_eps.num.val * (a.nyse_capped_eps.den.val : ℤ) ∧
    a.nyse_stock_dividend_rule_violated = true ∧
    a.subsidiary_revaluation_artifice_present = true ∧
    a.parent_overstates_consolidated_earnings = true := by
  rcases hspec with ⟨hsh, hon, hole, hp_tot, hp_com, _, hn_tot, hn_com, hsub_t,
    _, _, _, _, _, _, _, _, _, hcc_d, _, hcc_id,
    _, _, _, _, _, _, hto_d, _, hto_id,
    hrep_d, _, hrep_id, hne_d, _, hne_id, hce_d, _, hce_id, _, _, _, _,
    hf_nyse, hf_reval, hf_ov, _⟩
  have hod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) := by omega
  have hsh_pos : (0 : ℤ) < (input.parent_common_shares.val : ℤ) := by omega
  have hmin : (min input.stock_dividend_booked_income.val
      input.stock_dividend_subsidiary_surplus_charge.val : ℤ) =
      (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) := by
    exact_mod_cast (by omega : min input.stock_dividend_booked_income.val
      input.stock_dividend_subsidiary_surplus_charge.val =
      input.stock_dividend_subsidiary_surplus_charge.val)
  have hnyse_lt_rep : a.nyse_capped_common_earnings.val < a.parent_reported_common_earnings.val := by
    rw [hn_com, hn_tot, hp_com, hp_tot, hmin]; omega
  have hreval_pos : (0 : ℤ) < (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) *
      (input.ownership_num.val : ℤ) := by positivity
  have hdiff : (input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) +
      (input.subsidiary_reported_earnings.val -
        (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
        (input.ownership_num.val : ℤ) <
    (input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
      (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) -
      (input.parent_preferred_dividends.val : ℤ)) * (input.ownership_den.val : ℤ) := by
    linarith [hpayout, hreval_pos]
  have hcons_lt_nyse : a.consolidated_true_common_earnings.num.val <
      a.nyse_capped_common_earnings.val * (a.consolidated_true_common_earnings.den.val : ℤ) := by
    apply lt_of_mul_lt_mul_right _ (le_of_lt hod_pos)
    rw [hcc_id, hn_com, hn_tot, hmin, hsub_t]
    have hmul := mul_lt_mul_of_pos_right hdiff (by positivity :
      (0 : ℤ) < (a.consolidated_true_common_earnings.den.val : ℤ))
    linarith
  have hce_lt_ne :
      a.consolidated_true_eps.num.val * (a.nyse_capped_eps.den.val : ℤ) <
        a.nyse_capped_eps.num.val * (a.consolidated_true_eps.den.val : ℤ) := by
    have hprod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) :=
      mul_pos hod_pos hsh_pos
    apply lt_of_mul_lt_mul_right _ (le_of_lt hprod_pos)
    have hL :
        (a.consolidated_true_eps.num.val * (a.nyse_capped_eps.den.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (a.consolidated_true_eps.num.val *
            ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
          (a.nyse_capped_eps.den.val : ℤ) := by ring
    have hR :
        (a.nyse_capped_eps.num.val * (a.consolidated_true_eps.den.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (a.nyse_capped_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (a.consolidated_true_eps.den.val : ℤ)) := by ring
    rw [hL, hR, hce_id, hne_id, hn_com, hn_tot, hmin, hsub_t]
    have hmul := mul_lt_mul_of_pos_right hdiff (by positivity :
      (0 : ℤ) < (a.consolidated_true_eps.den.val : ℤ) * (a.nyse_capped_eps.den.val : ℤ))
    linarith
  have hne_lt_rep :
      a.nyse_capped_eps.num.val * (a.reported_eps.den.val : ℤ) <
        a.reported_eps.num.val * (a.nyse_capped_eps.den.val : ℤ) := by
    apply lt_of_mul_lt_mul_right _ (le_of_lt hsh_pos)
    have hL : (a.nyse_capped_eps.num.val * (a.reported_eps.den.val : ℤ)) *
        (input.parent_common_shares.val : ℤ) =
        (a.nyse_capped_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          (a.reported_eps.den.val : ℤ) := by ring
    have hR : (a.reported_eps.num.val * (a.nyse_capped_eps.den.val : ℤ)) *
        (input.parent_common_shares.val : ℤ) =
        (a.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          (a.nyse_capped_eps.den.val : ℤ) := by ring
    rw [hL, hR, hne_id, hrep_id]
    have hmul := mul_lt_mul_of_pos_right hnyse_lt_rep (by positivity :
      (0 : ℤ) < (a.nyse_capped_eps.den.val : ℤ) * (a.reported_eps.den.val : ℤ))
    linarith
  have hov_pos : 0 < a.total_parent_overstatement.num.val := by
    apply lt_of_mul_lt_mul_right _ (le_of_lt hod_pos)
    rw [zero_mul, hto_id, hsub_t]
    have hmk_pos : (0 : ℤ) < ((input.stock_dividend_booked_income.val : ℤ) -
        (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) * (input.ownership_den.val : ℤ) := by
      have : (0 : ℤ) < (input.stock_dividend_booked_income.val : ℤ) -
          (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) := by omega
      exact mul_pos this hod_pos
    have hpos_num : (0 : ℤ) <
        ((input.cash_dividends_received.val : ℤ) + (input.stock_dividend_booked_income.val : ℤ)) *
          (input.ownership_den.val : ℤ) -
        (input.subsidiary_reported_earnings.val -
          (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
          (input.ownership_num.val : ℤ) := by linarith [hpayout, hreval_pos, hmk_pos]
    exact mul_pos hpos_num (by positivity)
  exact ⟨hcons_lt_nyse, hnyse_lt_rep, hce_lt_ne, hne_lt_rep,
    hf_nyse.mpr hmarkup, hf_reval.mpr hreval, hf_ov.mpr hov_pos⟩

/-- Theorem 4 (1929 NYSE Rule Sufficiency and Incompleteness Law): the NYSE
    surplus-charge rule removes exactly `max(0, stock_dividend_markup_over_surplus)`
    from parent reported earnings, yet complying with it (`booked ≤ surplus_charge`)
    still permits positive parent overstatement whenever subsidiary earnings
    contain fictitious revaluations (`reval > 0`) and payout covers the parent's
    share of subsidiary reported earnings. -/
theorem stock_dividend_nyse_rule_sufficiency_and_incompleteness_law
    (input : KernelStockDividendArtificeInput) (a : KernelStockDividendArtificeAudit)
    (hspec : StockDividendArtificeAuditSpec input a) :
    a.nyse_capped_common_earnings.val =
      a.parent_reported_common_earnings.val - max 0 a.stock_dividend_markup_over_surplus.val ∧
    (input.stock_dividend_booked_income.val ≤
        input.stock_dividend_subsidiary_surplus_charge.val →
      0 < input.subsidiary_fictitious_revaluation_in_earnings.val →
      input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) ≤
        ((input.cash_dividends_received.val : ℤ) +
          (input.stock_dividend_booked_income.val : ℤ)) * (input.ownership_den.val : ℤ) →
      a.nyse_stock_dividend_rule_violated = false ∧
      a.nyse_capped_common_earnings = a.parent_reported_common_earnings ∧
      a.parent_overstates_consolidated_earnings = true) := by
  rcases hspec with ⟨_, hon, hole, hp_tot, hp_com, hp_mk, hn_tot, hn_com, hsub_t,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hto_d, _, hto_id,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hf_nyse, _, hf_ov, _⟩
  have hod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) := by omega
  refine ⟨?_, ?_⟩
  · rw [hn_com, hn_tot, hp_com, hp_tot, hp_mk]
    by_cases hle : input.stock_dividend_booked_income.val ≤
        input.stock_dividend_subsidiary_surplus_charge.val
    · have hmin : (min input.stock_dividend_booked_income.val
          input.stock_dividend_subsidiary_surplus_charge.val : ℤ) =
          (input.stock_dividend_booked_income.val : ℤ) := by
        exact_mod_cast (by omega : min input.stock_dividend_booked_income.val
          input.stock_dividend_subsidiary_surplus_charge.val =
          input.stock_dividend_booked_income.val)
      rw [hmin]; omega
    · have hmin : (min input.stock_dividend_booked_income.val
          input.stock_dividend_subsidiary_surplus_charge.val : ℤ) =
          (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) := by
        exact_mod_cast (by omega : min input.stock_dividend_booked_income.val
          input.stock_dividend_subsidiary_surplus_charge.val =
          input.stock_dividend_subsidiary_surplus_charge.val)
      rw [hmin]; omega
  · intro hcomp hreval hpayout
    have hnyse_f : a.nyse_stock_dividend_rule_violated = false := by
      cases h : a.nyse_stock_dividend_rule_violated with
      | false => rfl
      | true => have := hf_nyse.mp h; omega
    have hmin : (min input.stock_dividend_booked_income.val
        input.stock_dividend_subsidiary_surplus_charge.val : ℤ) =
        (input.stock_dividend_booked_income.val : ℤ) := by
      exact_mod_cast (by omega : min input.stock_dividend_booked_income.val
        input.stock_dividend_subsidiary_surplus_charge.val =
        input.stock_dividend_booked_income.val)
    have hcom_eq : a.nyse_capped_common_earnings = a.parent_reported_common_earnings := by
      have : a.nyse_capped_common_earnings.val = a.parent_reported_common_earnings.val := by
        rw [hn_com, hn_tot, hp_com, hp_tot, hmin]
      scalar_tac
    have hov_pos : 0 < a.total_parent_overstatement.num.val := by
      apply lt_of_mul_lt_mul_right _ (le_of_lt hod_pos)
      rw [zero_mul, hto_id, hsub_t]
      have hrev_pos : (0 : ℤ) < (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) *
          (input.ownership_num.val : ℤ) := by positivity
      have hpos : (0 : ℤ) <
          ((input.cash_dividends_received.val : ℤ) +
            (input.stock_dividend_booked_income.val : ℤ)) * (input.ownership_den.val : ℤ) -
          (input.subsidiary_reported_earnings.val -
            (input.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
            (input.ownership_num.val : ℤ) := by linarith [hpayout, hrev_pos]
      exact mul_pos hpos (by positivity)
    exact ⟨hnyse_f, hcom_eq, hf_ov.mpr hov_pos⟩

/-- Theorem 5 (Zero-Wealth Stock-Dividend Booking Invariance): changing how
    much stock-dividend income the parent books or how much surplus the
    subsidiary charges leaves `consolidated_true_total_income`,
    `consolidated_true_common_earnings`, and `consolidated_true_eps` strictly
    invariant. -/
theorem stock_dividend_zero_wealth_booking_invariance
    (input1 input2 : KernelStockDividendArtificeInput)
    (a1 a2 : KernelStockDividendArtificeAudit)
    (h1 : StockDividendArtificeAuditSpec input1 a1)
    (h2 : StockDividendArtificeAuditSpec input2 a2)
    (hother :
      input1.parent_standalone_net_income = input2.parent_standalone_net_income ∧
      input1.parent_preferred_dividends = input2.parent_preferred_dividends ∧
      input1.parent_common_shares = input2.parent_common_shares ∧
      input1.subsidiary_reported_earnings = input2.subsidiary_reported_earnings ∧
      input1.subsidiary_fictitious_revaluation_in_earnings =
        input2.subsidiary_fictitious_revaluation_in_earnings ∧
      input1.ownership_num = input2.ownership_num ∧
      input1.ownership_den = input2.ownership_den) :
    a1.consolidated_true_total_income = a2.consolidated_true_total_income ∧
    a1.consolidated_true_common_earnings = a2.consolidated_true_common_earnings ∧
    a1.consolidated_true_eps = a2.consolidated_true_eps := by
  rcases hother with ⟨hstand, hpref, hsh_eq, hsubr, hrev, hon_eq, hod_eq⟩
  rcases h1 with ⟨hsh1, hon1, hole1, _, _, _, _, _, hsub_t1,
    _, _, _, _, _, _, hct_d1, hct_c1, hct_id1, hcc_d1, hcc_c1, hcc_id1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hce_d1, hce_c1, hce_id1, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _, hsub_t2,
    _, _, _, _, _, _, hct_d2, hct_c2, hct_id2, hcc_d2, hcc_c2, hcc_id2,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hce_d2, hce_c2, hce_id2, _⟩
  have hod_pos : (0 : ℤ) < (input1.ownership_den.val : ℤ) := by omega
  have hsh_pos : (0 : ℤ) < (input1.parent_common_shares.val : ℤ) := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply sda_coprime_rat_i128_eq hct_d1 hct_d2 hct_c1 hct_c2
    apply mul_right_cancel₀ (ne_of_gt hod_pos)
    have hL : (a1.consolidated_true_total_income.num.val * (a2.consolidated_true_total_income.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
        (a1.consolidated_true_total_income.num.val * (input1.ownership_den.val : ℤ)) *
          (a2.consolidated_true_total_income.den.val : ℤ) := by ring
    have hR : (a2.consolidated_true_total_income.num.val * (a1.consolidated_true_total_income.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
        (a2.consolidated_true_total_income.num.val * (input2.ownership_den.val : ℤ)) *
          (a1.consolidated_true_total_income.den.val : ℤ) := by rw [← hod_eq]; ring
    rw [hL, hR, hct_id1, hct_id2, hsub_t1, hsub_t2, hstand, hsubr, hrev, hon_eq, hod_eq]; ring
  · apply sda_coprime_rat_i128_eq hcc_d1 hcc_d2 hcc_c1 hcc_c2
    apply mul_right_cancel₀ (ne_of_gt hod_pos)
    have hL : (a1.consolidated_true_common_earnings.num.val * (a2.consolidated_true_common_earnings.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
        (a1.consolidated_true_common_earnings.num.val * (input1.ownership_den.val : ℤ)) *
          (a2.consolidated_true_common_earnings.den.val : ℤ) := by ring
    have hR : (a2.consolidated_true_common_earnings.num.val * (a1.consolidated_true_common_earnings.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
        (a2.consolidated_true_common_earnings.num.val * (input2.ownership_den.val : ℤ)) *
          (a1.consolidated_true_common_earnings.den.val : ℤ) := by rw [← hod_eq]; ring
    rw [hL, hR, hcc_id1, hcc_id2, hsub_t1, hsub_t2, hstand, hpref, hsubr, hrev, hon_eq, hod_eq]; ring
  · apply sda_coprime_rat_i128_eq hce_d1 hce_d2 hce_c1 hce_c2
    have hprod_pos : (0 : ℤ) < (input1.ownership_den.val : ℤ) * (input1.parent_common_shares.val : ℤ) :=
      mul_pos hod_pos hsh_pos
    apply mul_right_cancel₀ (ne_of_gt hprod_pos)
    have hL : (a1.consolidated_true_eps.num.val * (a2.consolidated_true_eps.den.val : ℤ)) *
        ((input1.ownership_den.val : ℤ) * (input1.parent_common_shares.val : ℤ)) =
        (a1.consolidated_true_eps.num.val *
            ((input1.ownership_den.val : ℤ) * (input1.parent_common_shares.val : ℤ))) *
          (a2.consolidated_true_eps.den.val : ℤ) := by ring
    have hR : (a2.consolidated_true_eps.num.val * (a1.consolidated_true_eps.den.val : ℤ)) *
        ((input1.ownership_den.val : ℤ) * (input1.parent_common_shares.val : ℤ)) =
        (a2.consolidated_true_eps.num.val *
            ((input2.ownership_den.val : ℤ) * (input2.parent_common_shares.val : ℤ))) *
          (a1.consolidated_true_eps.den.val : ℤ) := by rw [← hod_eq, ← hsh_eq]; ring
    rw [hL, hR, hce_id1, hce_id2, hsub_t1, hsub_t2, hstand, hpref, hsubr, hrev, hon_eq, hod_eq]; ring

/-- Theorem 6 (Masked Consolidated Deficit Law): whenever parent reported
    common earnings are non-negative while true consolidated common earnings are
    negative, `masked_consolidated_deficit = true`,
    `parent_overstates_consolidated_earnings = true`,
    `total_parent_overstatement > parent_reported_common_earnings`, and
    `overstatement_per_share > reported_eps`. -/
theorem stock_dividend_masked_consolidated_deficit_law
    (input : KernelStockDividendArtificeInput) (a : KernelStockDividendArtificeAudit)
    (hspec : StockDividendArtificeAuditSpec input a)
    (hrep_nn : 0 ≤ a.parent_reported_common_earnings.val)
    (hcons_neg : a.consolidated_true_common_earnings.num.val < 0) :
    a.masked_consolidated_deficit = true ∧
    a.parent_overstates_consolidated_earnings = true ∧
    a.parent_reported_common_earnings.val * (a.total_parent_overstatement.den.val : ℤ) <
      a.total_parent_overstatement.num.val ∧
    a.reported_eps.num.val * (a.overstatement_per_share.den.val : ℤ) <
      a.overstatement_per_share.num.val * (a.reported_eps.den.val : ℤ) := by
  have hcons := stock_dividend_three_way_overstatement_conservation input input a a hspec hspec
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hcons with ⟨_, hrec_com, hrec_eps, _⟩
  rcases hspec with ⟨hsh, hon, hole, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hcc_d, _, hcc_id,
    _, _, _, _, _, _, hto_d, _, _,
    hrep_d, _, _, _, _, _, hce_d, _, hce_id, hop_d, _, _, _, _, _, hf_ov, hf_mask⟩
  have hlt_com :
      a.parent_reported_common_earnings.val * (a.total_parent_overstatement.den.val : ℤ) <
        a.total_parent_overstatement.num.val := by
    have hneg_term : a.consolidated_true_common_earnings.num.val *
        (a.total_parent_overstatement.den.val : ℤ) < 0 :=
      mul_neg_of_neg_of_pos hcons_neg (by positivity)
    have hmul :
        (a.parent_reported_common_earnings.val * (a.total_parent_overstatement.den.val : ℤ)) *
          (a.consolidated_true_common_earnings.den.val : ℤ) <
        a.total_parent_overstatement.num.val * (a.consolidated_true_common_earnings.den.val : ℤ) := by
      linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hov_pos : 0 < a.total_parent_overstatement.num.val := by
    have : 0 ≤ a.parent_reported_common_earnings.val * (a.total_parent_overstatement.den.val : ℤ) := by
      positivity
    linarith
  have hce_neg : a.consolidated_true_eps.num.val < 0 := by
    have hhod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) := by omega
    have hsh_pos : (0 : ℤ) < (input.parent_common_shares.val : ℤ) := by omega
    have hbase_neg :
        (input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
          (input.ownership_den.val : ℤ) +
        a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ) < 0 := by
      have h1 : a.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ) < 0 :=
        mul_neg_of_neg_of_pos hcons_neg hhod_pos
      rw [hcc_id] at h1
      by_contra hge
      have : 0 ≤ ((input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
            (input.ownership_den.val : ℤ) +
          a.subsidiary_true_operating_earnings.val * (input.ownership_num.val : ℤ)) *
            (a.consolidated_true_common_earnings.den.val : ℤ) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hprod_neg : a.consolidated_true_eps.num.val *
        ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) < 0 := by
      rw [hce_id]
      exact mul_neg_of_neg_of_pos hbase_neg (by positivity)
    by_contra hge
    have : 0 ≤ a.consolidated_true_eps.num.val *
        ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hlt_eps :
      a.reported_eps.num.val * (a.overstatement_per_share.den.val : ℤ) <
        a.overstatement_per_share.num.val * (a.reported_eps.den.val : ℤ) := by
    have hneg_term : a.consolidated_true_eps.num.val * (a.overstatement_per_share.den.val : ℤ) *
        (a.reported_eps.den.val : ℤ) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hce_neg (by positivity)) (by positivity)
    have hmul :
        (a.reported_eps.num.val * (a.overstatement_per_share.den.val : ℤ)) *
          (a.consolidated_true_eps.den.val : ℤ) <
        (a.overstatement_per_share.num.val * (a.reported_eps.den.val : ℤ)) *
          (a.consolidated_true_eps.den.val : ℤ) := by linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  exact ⟨hf_mask.mpr ⟨hrep_nn, hcons_neg⟩, hf_ov.mpr hov_pos, hlt_com, hlt_eps⟩

/-- Theorem 7 (Clean Consolidation Exact Match): when stock dividends are booked
    at the subsidiary's exact surplus charge, no fictitious subsidiary
    revaluation exists, and total payout equals the parent's exact share of
    subsidiary reported earnings, overstatement vanishes identically, all three
    common-earnings and EPS figures coincide, and all four warning flags are
    `false`. -/
theorem stock_dividend_clean_consolidation_exact_match
    (input : KernelStockDividendArtificeInput) (a : KernelStockDividendArtificeAudit)
    (hspec : StockDividendArtificeAuditSpec input a)
    (hbook : input.stock_dividend_booked_income = input.stock_dividend_subsidiary_surplus_charge)
    (hreval0 : input.subsidiary_fictitious_revaluation_in_earnings.val = 0)
    (hpayout :
      ((input.cash_dividends_received.val : ℤ) +
        (input.stock_dividend_subsidiary_surplus_charge.val : ℤ)) *
        (input.ownership_den.val : ℤ) =
      input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ)) :
    a.total_parent_overstatement.num.val = 0 ∧
    a.total_parent_overstatement.den.val = 1 ∧
    a.overstatement_per_share.num.val = 0 ∧
    a.overstatement_per_share.den.val = 1 ∧
    a.nyse_capped_common_earnings = a.parent_reported_common_earnings ∧
    a.consolidated_true_common_earnings.num = a.parent_reported_common_earnings ∧
    a.consolidated_true_common_earnings.den.val = 1 ∧
    a.consolidated_true_eps = a.reported_eps ∧
    a.nyse_capped_eps = a.reported_eps ∧
    a.nyse_stock_dividend_rule_violated = false ∧
    a.subsidiary_revaluation_artifice_present = false ∧
    a.parent_overstates_consolidated_earnings = false ∧
    a.masked_consolidated_deficit = false := by
  rcases hspec with ⟨hsh, hon, hole, hp_tot, hp_com, _, hn_tot, hn_com, hsub_t,
    _, _, _, _, _, _, _, _, _, hcc_d, hcc_c, hcc_id,
    _, _, _, _, _, _, hto_d, hto_c, hto_id,
    hrep_d, hrep_c, hrep_id, hne_d, hne_c, hne_id, hce_d, hce_c, hce_id,
    hop_d, hop_c, hop_id, _, hf_nyse, hf_reval, hf_ov, hf_mask⟩
  have hod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) := by omega
  have hsh_pos : (0 : ℤ) < (input.parent_common_shares.val : ℤ) := by omega
  have hsub_eq : a.subsidiary_true_operating_earnings.val = input.subsidiary_reported_earnings.val := by
    omega
  have hto_num0 : a.total_parent_overstatement.num.val = 0 := by
    rw [hsub_eq, hbook, hpayout, sub_self, zero_mul] at hto_id
    rcases mul_eq_zero.mp hto_id with h | h
    · exact h
    · omega
  have hto_den1 : a.total_parent_overstatement.den.val = 1 := by
    simpa [hto_num0, Nat.Coprime] using hto_c
  have hop_num0 : a.overstatement_per_share.num.val = 0 := by
    rw [hsub_eq, hbook, hpayout, sub_self, zero_mul] at hop_id
    rcases mul_eq_zero.mp hop_id with h | h
    · exact h
    · have : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) :=
        mul_pos hod_pos hsh_pos
      omega
  have hop_den1 : a.overstatement_per_share.den.val = 1 := by
    simpa [hop_num0, Nat.Coprime] using hop_c
  have hnyse_eq : a.nyse_capped_common_earnings = a.parent_reported_common_earnings := by
    have hv : a.nyse_capped_common_earnings.val = a.parent_reported_common_earnings.val := by
      rw [hn_com, hn_tot, hp_com, hp_tot, hbook, min_self]
    clear * - hv
    scalar_tac
  have h1u : (1#u128 : Std.U128).val = 1 := by decide
  have hcc_rat_eq : a.consolidated_true_common_earnings =
      { num := a.parent_reported_common_earnings, den := 1#u128 } := by
    apply sda_coprime_rat_i128_eq hcc_d (by dsimp; omega) hcc_c
      (by dsimp; rw [h1u]; exact Nat.coprime_one_right _)
    apply mul_right_cancel₀ (ne_of_gt hod_pos)
    dsimp only
    rw [h1u, Nat.cast_one, mul_one, hcc_id, hsub_eq, hp_com, hp_tot, hbook]
    have hcore :
        (input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
          (input.ownership_den.val : ℤ) +
        input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) =
        (input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
          (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) -
          (input.parent_preferred_dividends.val : ℤ)) * (input.ownership_den.val : ℤ) := by
      linarith [hpayout]
    rw [hcore]; ring
  have hcc_num_eq : a.consolidated_true_common_earnings.num = a.parent_reported_common_earnings :=
    congrArg RationalI128.num hcc_rat_eq
  have hcc_den_eq : a.consolidated_true_common_earnings.den.val = 1 := by
    rw [congrArg RationalI128.den hcc_rat_eq]; exact h1u
  have hce_eq : a.consolidated_true_eps = a.reported_eps := by
    apply sda_coprime_rat_i128_eq hce_d hrep_d hce_c hrep_c
    have hprod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) :=
      mul_pos hod_pos hsh_pos
    apply mul_right_cancel₀ (ne_of_gt hprod_pos)
    have hL : (a.consolidated_true_eps.num.val * (a.reported_eps.den.val : ℤ)) *
        ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (a.consolidated_true_eps.num.val *
            ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
          (a.reported_eps.den.val : ℤ) := by ring
    have hR : (a.reported_eps.num.val * (a.consolidated_true_eps.den.val : ℤ)) *
        ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (a.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (a.consolidated_true_eps.den.val : ℤ)) := by ring
    rw [hL, hR, hce_id, hrep_id, hsub_eq, hp_com, hp_tot, hbook]
    have hcore :
        (input.parent_standalone_net_income.val - (input.parent_preferred_dividends.val : ℤ)) *
          (input.ownership_den.val : ℤ) +
        input.subsidiary_reported_earnings.val * (input.ownership_num.val : ℤ) =
        (input.parent_standalone_net_income.val + (input.cash_dividends_received.val : ℤ) +
          (input.stock_dividend_subsidiary_surplus_charge.val : ℤ) -
          (input.parent_preferred_dividends.val : ℤ)) * (input.ownership_den.val : ℤ) := by
      linarith [hpayout]
    rw [hcore]; ring
  have hne_eq : a.nyse_capped_eps = a.reported_eps := by
    apply sda_coprime_rat_i128_eq hne_d hrep_d hne_c hrep_c
    apply mul_right_cancel₀ (ne_of_gt hsh_pos)
    have hL : (a.nyse_capped_eps.num.val * (a.reported_eps.den.val : ℤ)) *
        (input.parent_common_shares.val : ℤ) =
        (a.nyse_capped_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          (a.reported_eps.den.val : ℤ) := by ring
    have hR : (a.reported_eps.num.val * (a.nyse_capped_eps.den.val : ℤ)) *
        (input.parent_common_shares.val : ℤ) =
        (a.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) *
          (a.nyse_capped_eps.den.val : ℤ) := by ring
    rw [hL, hR, hne_id, hrep_id, hnyse_eq]; ring
  have hf1 : a.nyse_stock_dividend_rule_violated = false := by
    cases h : a.nyse_stock_dividend_rule_violated with
    | false => rfl
    | true => have := hf_nyse.mp h; rw [hbook] at this; omega
  have hf2 : a.subsidiary_revaluation_artifice_present = false := by
    cases h : a.subsidiary_revaluation_artifice_present with
    | false => rfl
    | true => have := hf_reval.mp h; omega
  have hf3 : a.parent_overstates_consolidated_earnings = false := by
    cases h : a.parent_overstates_consolidated_earnings with
    | false => rfl
    | true => have := hf_ov.mp h; omega
  have hf4 : a.masked_consolidated_deficit = false := by
    cases h : a.masked_consolidated_deficit with
    | false => rfl
    | true =>
      rcases hf_mask.mp h with ⟨hge, hlt⟩
      rw [hcc_num_eq] at hlt; omega
  exact ⟨hto_num0, hto_den1, hop_num0, hop_den1, hnyse_eq, hcc_num_eq, hcc_den_eq,
    hce_eq, hne_eq, hf1, hf2, hf3, hf4⟩

/-- Theorem 8 (Markup and Revaluation Sensitivity / Monotonicity):
    (A) raising `stock_dividend_booked_income` increases parent reported common
    earnings and `total_parent_overstatement` dollar-for-dollar while leaving
    `consolidated_true_common_earnings` invariant;
    (B) raising `subsidiary_fictitious_revaluation_in_earnings` lowers
    `consolidated_true_common_earnings` and raises `total_parent_overstatement`
    by `ownership * Δ` while leaving `parent_reported_common_earnings` and
    `nyse_capped_common_earnings` invariant. -/
theorem stock_dividend_markup_and_revaluation_monotonicity
    (input1 input2 : KernelStockDividendArtificeInput)
    (a1 a2 : KernelStockDividendArtificeAudit)
    (h1 : StockDividendArtificeAuditSpec input1 a1)
    (h2 : StockDividendArtificeAuditSpec input2 a2)
    (hbook_le : input1.stock_dividend_booked_income.val ≤ input2.stock_dividend_booked_income.val)
    (hreval_le : input1.subsidiary_fictitious_revaluation_in_earnings.val ≤
      input2.subsidiary_fictitious_revaluation_in_earnings.val)
    (hfixed :
      input1.parent_standalone_net_income = input2.parent_standalone_net_income ∧
      input1.parent_preferred_dividends = input2.parent_preferred_dividends ∧
      input1.parent_common_shares = input2.parent_common_shares ∧
      input1.cash_dividends_received = input2.cash_dividends_received ∧
      input1.stock_dividend_subsidiary_surplus_charge =
        input2.stock_dividend_subsidiary_surplus_charge ∧
      input1.subsidiary_reported_earnings = input2.subsidiary_reported_earnings ∧
      input1.ownership_num = input2.ownership_num ∧
      input1.ownership_den = input2.ownership_den) :
    -- Exact parent reported shift equals Δ_book
    a2.parent_reported_common_earnings.val - a1.parent_reported_common_earnings.val =
      (input2.stock_dividend_booked_income.val : ℤ) -
        (input1.stock_dividend_booked_income.val : ℤ) ∧
    -- Weak monotonicity of consolidated true earnings (drops by own * Δ_reval)
    (a1.consolidated_true_common_earnings.num.val *
        (a2.consolidated_true_common_earnings.den.val : ℤ) -
      a2.consolidated_true_common_earnings.num.val *
        (a1.consolidated_true_common_earnings.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
      ((input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
        (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
        (input1.ownership_num.val : ℤ) *
        ((a1.consolidated_true_common_earnings.den.val : ℤ) *
          (a2.consolidated_true_common_earnings.den.val : ℤ)) ∧
    a2.consolidated_true_common_earnings.num.val *
        (a1.consolidated_true_common_earnings.den.val : ℤ) ≤
      a1.consolidated_true_common_earnings.num.val *
        (a2.consolidated_true_common_earnings.den.val : ℤ) ∧
    -- Exact total overstatement shift equals Δ_book + own * Δ_reval ≥ 0
    (a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) -
      a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) =
      (((input2.stock_dividend_booked_income.val : ℤ) -
          (input1.stock_dividend_booked_income.val : ℤ)) * (input1.ownership_den.val : ℤ) +
        ((input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
          (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
          (input1.ownership_num.val : ℤ)) *
        ((a1.total_parent_overstatement.den.val : ℤ) *
          (a2.total_parent_overstatement.den.val : ℤ)) ∧
    a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ) ≤
      a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) ∧
    -- Pure revaluation change leaves reported and NYSE-capped earnings invariant
    (input1.stock_dividend_booked_income = input2.stock_dividend_booked_income →
      a1.parent_reported_common_earnings = a2.parent_reported_common_earnings ∧
      a1.nyse_capped_common_earnings = a2.nyse_capped_common_earnings) := by
  rcases hfixed with ⟨hstand, hpref, hsh_eq, hcash, hsurp, hsubr, hon_eq, hod_eq⟩
  rcases h1 with ⟨_, hon1, hole1, hp_tot1, hp_com1, _, hn_tot1, hn_com1, hsub_t1,
    _, _, _, _, _, _, _, _, _, hcc_d1, _, hcc_id1,
    _, _, _, _, _, _, hto_d1, _, hto_id1, _⟩
  rcases h2 with ⟨_, _, _, hp_tot2, hp_com2, _, hn_tot2, hn_com2, hsub_t2,
    _, _, _, _, _, _, _, _, _, hcc_d2, _, hcc_id2,
    _, _, _, _, _, _, hto_d2, _, hto_id2, _⟩
  have hod_pos : (0 : ℤ) < (input1.ownership_den.val : ℤ) := by omega
  have hcons_diff :
      (a1.consolidated_true_common_earnings.num.val *
          (a2.consolidated_true_common_earnings.den.val : ℤ) -
        a2.consolidated_true_common_earnings.num.val *
          (a1.consolidated_true_common_earnings.den.val : ℤ)) *
          (input1.ownership_den.val : ℤ) =
        ((input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
          (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
          (input1.ownership_num.val : ℤ) *
          ((a1.consolidated_true_common_earnings.den.val : ℤ) *
            (a2.consolidated_true_common_earnings.den.val : ℤ)) := by
    have hL :
        (a1.consolidated_true_common_earnings.num.val *
            (a2.consolidated_true_common_earnings.den.val : ℤ) -
          a2.consolidated_true_common_earnings.num.val *
            (a1.consolidated_true_common_earnings.den.val : ℤ)) *
            (input1.ownership_den.val : ℤ) =
        (a1.consolidated_true_common_earnings.num.val * (input1.ownership_den.val : ℤ)) *
          (a2.consolidated_true_common_earnings.den.val : ℤ) -
        (a2.consolidated_true_common_earnings.num.val * (input2.ownership_den.val : ℤ)) *
          (a1.consolidated_true_common_earnings.den.val : ℤ) := by rw [← hod_eq]; ring
    rw [hL, hcc_id1, hcc_id2, hsub_t1, hsub_t2, hstand, hpref, hsubr, hon_eq, hod_eq]; ring
  have hov_diff :
      (a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) -
        a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ)) *
          (input1.ownership_den.val : ℤ) =
        (((input2.stock_dividend_booked_income.val : ℤ) -
            (input1.stock_dividend_booked_income.val : ℤ)) * (input1.ownership_den.val : ℤ) +
          ((input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
            (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
            (input1.ownership_num.val : ℤ)) *
          ((a1.total_parent_overstatement.den.val : ℤ) *
            (a2.total_parent_overstatement.den.val : ℤ)) := by
    have hL :
        (a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) -
          a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ)) *
            (input1.ownership_den.val : ℤ) =
        (a2.total_parent_overstatement.num.val * (input2.ownership_den.val : ℤ)) *
          (a1.total_parent_overstatement.den.val : ℤ) -
        (a1.total_parent_overstatement.num.val * (input1.ownership_den.val : ℤ)) *
          (a2.total_parent_overstatement.den.val : ℤ) := by rw [← hod_eq]; ring
    rw [hL, hto_id1, hto_id2, hsub_t1, hsub_t2, hcash, hsubr, hon_eq, hod_eq]; ring
  refine ⟨?_, hcons_diff, ?_, hov_diff, ?_, ?_⟩
  · rw [hp_com1, hp_tot1, hp_com2, hp_tot2, hstand, hcash, hpref]; ring
  · have hnn : 0 ≤ (a1.consolidated_true_common_earnings.num.val *
        (a2.consolidated_true_common_earnings.den.val : ℤ) -
      a2.consolidated_true_common_earnings.num.val *
        (a1.consolidated_true_common_earnings.den.val : ℤ)) * (input1.ownership_den.val : ℤ) := by
      rw [hcons_diff]
      have h1_nn : (0 : ℤ) ≤ (input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
          (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) := by omega
      positivity
    have : 0 ≤ a1.consolidated_true_common_earnings.num.val *
        (a2.consolidated_true_common_earnings.den.val : ℤ) -
      a2.consolidated_true_common_earnings.num.val *
        (a1.consolidated_true_common_earnings.den.val : ℤ) :=
      nonneg_of_mul_nonneg_left hnn hod_pos
    linarith
  · have hnn : 0 ≤ (a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) -
      a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ)) *
        (input1.ownership_den.val : ℤ) := by
      rw [hov_diff]
      have h1_nn : (0 : ℤ) ≤ (input2.stock_dividend_booked_income.val : ℤ) -
          (input1.stock_dividend_booked_income.val : ℤ) := by omega
      have h2_nn : (0 : ℤ) ≤ (input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
          (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) := by omega
      have hsum_nn : 0 ≤ ((input2.stock_dividend_booked_income.val : ℤ) -
          (input1.stock_dividend_booked_income.val : ℤ)) * (input1.ownership_den.val : ℤ) +
        ((input2.subsidiary_fictitious_revaluation_in_earnings.val : ℤ) -
          (input1.subsidiary_fictitious_revaluation_in_earnings.val : ℤ)) *
          (input1.ownership_num.val : ℤ) := by positivity
      exact mul_nonneg hsum_nn (by positivity)
    have : 0 ≤ a2.total_parent_overstatement.num.val * (a1.total_parent_overstatement.den.val : ℤ) -
      a1.total_parent_overstatement.num.val * (a2.total_parent_overstatement.den.val : ℤ) :=
      nonneg_of_mul_nonneg_left hnn hod_pos
    linarith
  · intro hbook_eq
    constructor
    · have : a1.parent_reported_common_earnings.val = a2.parent_reported_common_earnings.val := by
        rw [hp_com1, hp_tot1, hp_com2, hp_tot2, hstand, hcash, hbook_eq, hpref]
      scalar_tac
    · have : a1.nyse_capped_common_earnings.val = a2.nyse_capped_common_earnings.val := by
        rw [hn_com1, hn_tot1, hn_com2, hn_tot2, hstand, hcash, hbook_eq, hsurp, hpref]
      scalar_tac

end SecurityAnalysis
