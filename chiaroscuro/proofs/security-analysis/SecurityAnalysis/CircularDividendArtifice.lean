/-
  Machine-checked proofs of Ch. 33 parent-subsidiary circular surplus-to-dividend
  laundering (Western Pacific 1925, Nickel Plate 1930-1931), accumulated
  subsidiary-surplus special-dividend stripping (Erie 1922, Northern Pacific
  1930-1931), unconsolidated subsidiary loss separation, unpaid declared-dividend
  booking, and legal-list fixed-charge coverage manufacture (Wabash Railway /
  Ann Arbor Railroad Dec. 1930, fn. 10)
  (Graham and Dodd, Security Analysis, Ch. 33, pp. 447-449).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.circular_dividend_artifice

namespace SecurityAnalysis

private theorem cda_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem cda_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem cda_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem cda_cmp_u256_wp (lhs rhs : U256) :
    wide.cmp_u256 lhs rhs ⦃ ord =>
      (ord = RatioOrdering.Less ↔ u256Val lhs < u256Val rhs) ∧
      (ord = RatioOrdering.Equal ↔ u256Val lhs = u256Val rhs) ∧
      (ord = RatioOrdering.Greater ↔ u256Val lhs > u256Val rhs) ⦄ := by
  obtain ⟨ord, hord_eq, hord_spec⟩ := WP.spec_imp_exists (cmp_u256_spec lhs rhs)
  rw [hord_eq, WP.spec_ok]; unfold u256Val; exact hord_spec

private theorem cda_u128_div_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a / b) ⦃ q => q.val = a.val / b.val ⦄ := by
  step as ⟨q, hq⟩; scalar_tac

private theorem cda_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ d => d.val = a.val - b.val ⦄ := by
  step as ⟨d, hd⟩; scalar_tac

private theorem cda_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem cda_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem cda_coprime_rat_i128_eq {a b : RationalI128}
    (ha_den : 0 < a.den.val) (hb_den : 0 < b.den.val)
    (ha_cop : Nat.Coprime a.num.val.natAbs a.den.val)
    (hb_cop : Nat.Coprime b.num.val.natAbs b.den.val)
    (hcross : a.num.val * (b.den.val : ℤ) = b.num.val * (a.den.val : ℤ)) :
    a = b := by
  have hnat : a.num.val.natAbs * b.den.val = b.num.val.natAbs * a.den.val := by
    have h1 := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hdvd1 : a.den.val ∣ b.den.val :=
    ha_cop.symm.dvd_of_dvd_mul_left ⟨b.num.val.natAbs, by linarith⟩
  have hdvd2 : b.den.val ∣ a.den.val :=
    hb_cop.symm.dvd_of_dvd_mul_left ⟨a.num.val.natAbs, by linarith⟩
  have hden_eq : a.den.val = b.den.val := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : a.num.val = b.num.val := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ (by positivity : (b.den.val : ℤ) ≠ 0) hcross
  cases a; cases b; congr <;> scalar_tac

private theorem cda_acc_add_u128_pos_spec (acc : SignedAcc256) (v : Std.U128) :
    circular_dividend_artifice.acc_add_u128_pos acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (v.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_add_u128_pos
  apply cda_bind_wp (add_u256_u128_spec acc.pos v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho; rw [WP.spec_ok]; unfold accVal
    have : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v.val : ℤ) := by exact_mod_cast ho
    linarith

private theorem cda_acc_add_u128_neg_spec (acc : SignedAcc256) (v : Std.U128) :
    circular_dividend_artifice.acc_add_u128_neg acc v ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - (v.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_add_u128_neg
  apply cda_bind_wp (add_u256_u128_spec acc.neg v); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    dsimp only at ho; rw [WP.spec_ok]; unfold accVal
    have : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v.val : ℤ) := by exact_mod_cast ho
    linarith

private theorem cda_acc_add_scaled_u128_spec (acc : SignedAcc256) (v scale : Std.U128) :
    circular_dividend_artifice.acc_add_scaled_u128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + (v.val : ℤ) * (scale.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_add_scaled_u128
  apply cda_bind_wp (cda_mul_u128_wide_wp v scale); intro prod hprod
  apply cda_bind_wp (add_u256_spec acc.pos prod); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some pos =>
    dsimp only at ho; rw [WP.spec_ok]; unfold accVal
    have : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (v.val : ℤ) * (scale.val : ℤ) := by
      rw [hprod] at ho; exact_mod_cast ho
    linarith

private theorem cda_acc_sub_scaled_u128_spec (acc : SignedAcc256) (v scale : Std.U128) :
    circular_dividend_artifice.acc_sub_scaled_u128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - (v.val : ℤ) * (scale.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_sub_scaled_u128
  apply cda_bind_wp (cda_mul_u128_wide_wp v scale); intro prod hprod
  apply cda_bind_wp (add_u256_spec acc.neg prod); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some neg =>
    dsimp only at ho; rw [WP.spec_ok]; unfold accVal
    have : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (v.val : ℤ) * (scale.val : ℤ) := by
      rw [hprod] at ho; exact_mod_cast ho
    linarith

private theorem cda_acc_add_scaled_i128_spec (acc : SignedAcc256) (v : Std.I128) (scale : Std.U128) :
    circular_dividend_artifice.acc_add_scaled_i128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc + v.val * (scale.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_add_scaled_i128
  apply cda_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply cda_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      rcases ho1 with ⟨hmag_eq, _⟩
      apply cda_bind_wp (cda_mul_u128_wide_wp mag scale); intro prod hprod
      apply cda_bind_wp (add_u256_spec acc.neg prod); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some neg =>
        dsimp only at ho2; rw [WP.spec_ok]; unfold accVal
        have : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
          rw [hprod] at ho2; exact_mod_cast ho2
        nlinarith
  | some mag =>
    rcases ho with ⟨hmag_eq, _⟩
    apply cda_bind_wp (cda_mul_u128_wide_wp mag scale); intro prod hprod
    apply cda_bind_wp (add_u256_spec acc.pos prod); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some pos =>
      dsimp only at ho1; rw [WP.spec_ok]; unfold accVal
      have : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
        rw [hprod] at ho1; exact_mod_cast ho1
      nlinarith

private theorem cda_acc_sub_scaled_i128_spec (acc : SignedAcc256) (v : Std.I128) (scale : Std.U128) :
    circular_dividend_artifice.acc_sub_scaled_i128 acc v scale ⦃ o =>
      match o with
      | none => True
      | some out => accVal out = accVal acc - v.val * (scale.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_sub_scaled_i128
  apply cda_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho
    apply cda_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      rcases ho1 with ⟨hmag_eq, _⟩
      apply cda_bind_wp (cda_mul_u128_wide_wp mag scale); intro prod hprod
      apply cda_bind_wp (add_u256_spec acc.pos prod); intro o2 ho2
      cases o2 with
      | none => rw [WP.spec_ok]; trivial
      | some pos =>
        dsimp only at ho2; rw [WP.spec_ok]; unfold accVal
        have : (u256Val pos : ℤ) = (u256Val acc.pos : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
          rw [hprod] at ho2; exact_mod_cast ho2
        nlinarith
  | some mag =>
    rcases ho with ⟨hmag_eq, _⟩
    apply cda_bind_wp (cda_mul_u128_wide_wp mag scale); intro prod hprod
    apply cda_bind_wp (add_u256_spec acc.neg prod); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some neg =>
      dsimp only at ho1; rw [WP.spec_ok]; unfold accVal
      have : (u256Val neg : ℤ) = (u256Val acc.neg : ℤ) + (mag.val : ℤ) * (scale.val : ℤ) := by
        rw [hprod] at ho1; exact_mod_cast ho1
      nlinarith

private theorem cda_acc_to_signed_mag_spec (acc : SignedAcc256) :
    circular_dividend_artifice.acc_to_signed_mag acc ⦃ o =>
      match o with
      | none => True
      | some (is_neg, mag) =>
        accVal acc = if is_neg then -(u256Val mag : ℤ) else (u256Val mag : ℤ) ⦄ := by
  unfold circular_dividend_artifice.acc_to_signed_mag
  apply cda_bind_wp (cda_cmp_u256_wp acc.pos acc.neg); intro ro hro
  rcases hro with ⟨hlt, heq, hgt⟩
  cases ro with
  | Less =>
    have hlt_v := hlt.mp rfl
    apply cda_bind_wp (sub_u256_spec acc.neg acc.pos); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      dsimp only at ho; rw [WP.spec_ok]; unfold accVal
      have : (u256Val mag : ℤ) + (u256Val acc.pos : ℤ) = (u256Val acc.neg : ℤ) := by exact_mod_cast ho
      simp only [↓reduceIte]; linarith
  | Equal =>
    have heq_v := heq.mp rfl
    rw [WP.spec_ok]; unfold accVal
    have h0 : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
      unfold u256Val
      have hz : (0#u128).val = 0 := by scalar_tac
      simp [hz]
    have heq_z : (u256Val acc.pos : ℤ) = (u256Val acc.neg : ℤ) := by exact_mod_cast heq_v
    simp only [Bool.false_eq_true, ↓reduceIte, h0, heq_z]; simp
  | Greater =>
    have hgt_v := hgt.mp rfl
    apply cda_bind_wp (sub_u256_spec acc.pos acc.neg); intro o ho
    cases o with
    | none => rw [WP.spec_ok]; trivial
    | some mag =>
      dsimp only at ho; rw [WP.spec_ok]; unfold accVal
      have : (u256Val mag : ℤ) + (u256Val acc.neg : ℤ) = (u256Val acc.pos : ℤ) := by exact_mod_cast ho
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private theorem cda_reduce_acc_over_u128_spec (acc : SignedAcc256) (den : Std.U128) :
    circular_dividend_artifice.reduce_acc_over_u128 acc den ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
        r.num.val * (den.val : ℤ) = accVal acc * (r.den.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.reduce_acc_over_u128
  apply cda_bind_wp (reduce_signed_u256_over_u128_spec acc.pos acc.neg den); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some p =>
    rcases p with ⟨n, d⟩; dsimp only at ho ⊢
    rcases ho with ⟨hd_pos, hrd_pos, hcop, hcross⟩
    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]; unfold accVal
    exact ⟨hd_pos, hrd_pos, hcop, hcross⟩

private theorem cda_reduce_acc_over_product_spec (acc : SignedAcc256) (d1 d2 : Std.U128) :
    circular_dividend_artifice.reduce_acc_over_product acc d1 d2 ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
        r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) = accVal acc * (r.den.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.reduce_acc_over_product
  split
  next _ => rw [WP.spec_ok]; trivial
  next hd1_ne =>
    have hd1_pos : 0 < d1.val := cda_u128_pos hd1_ne
    split
    next _ => rw [WP.spec_ok]; trivial
    next hd2_ne =>
      have hd2_pos : 0 < d2.val := cda_u128_pos hd2_ne
      apply cda_bind_wp (cda_acc_to_signed_mag_spec acc); intro o ho
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨is_neg, mag⟩
        dsimp only at ho ⊢
        change (if mag.hi = 0#u128 then _ else _) ⦃ _ ⦄
        split
        next hhi0 =>
          split
          next hlo0 =>
            rw [WP.spec_ok]
            have hmag0 : u256Val mag = 0 := by
              unfold u256Val
              have h1 : mag.hi.val = 0 := by scalar_tac
              have h2 : mag.lo.val = 0 := by scalar_tac
              rw [h1, h2]; simp
            rw [hmag0] at ho
            have hacc0 : accVal acc = 0 := by cases is_neg <;> simp at ho <;> exact ho
            have h0i : (0#i128).val = 0 := by scalar_tac
            have h1u : (1#u128).val = 1 := by scalar_tac
            exact ⟨hd1_pos, hd2_pos, by rw [h1u]; omega, by simp [h0i, h1u], by simp [h0i, hacc0]⟩
          next _ =>
            apply cda_bind_wp (gcd_u256_u128_spec mag d1); intro o1 ho1
            cases o1 with | none => rw [WP.spec_ok]; trivial | some g1 =>
            dsimp only at ho1 ⊢
            rcases ho1 with ⟨_, hg1_pos, hg1_eq⟩
            have hg1_dvd_m : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
            have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
            apply cda_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o2 ho2
            cases o2 with | none => rw [WP.spec_ok]; trivial | some p1 =>
            rcases p1 with ⟨m1, rem1⟩; dsimp only at ho2 ⊢
            rcases ho2 with ⟨_, hrem1_lt, hdiv1⟩
            have hm1_eq : u256Val m1 * g1.val = u256Val mag := by
              have hrem0 : rem1.val = 0 := by
                have hdvd_rem : g1.val ∣ rem1.val := by
                  have h1 : g1.val ∣ u256Val m1 * g1.val + rem1.val := by rw [hdiv1]; exact hg1_dvd_m
                  exact (Nat.dvd_add_right (dvd_mul_left g1.val _)).mp h1
                exact Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem1_lt
              omega
            apply cda_bind_wp (cda_u128_div_wp d1 g1 hg1_pos); intro d1_red hd1_red
            have hd1_mul : d1_red.val * g1.val = d1.val := by
              rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
            apply cda_bind_wp (gcd_u256_u128_spec m1 d2); intro o3 ho3
            cases o3 with | none => rw [WP.spec_ok]; trivial | some g2 =>
            dsimp only at ho3 ⊢
            rcases ho3 with ⟨_, hg2_pos, hg2_eq⟩
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply cda_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o4 ho4
            cases o4 with | none => rw [WP.spec_ok]; trivial | some p2 =>
            rcases p2 with ⟨m2, rem2⟩; dsimp only at ho4 ⊢
            rcases ho4 with ⟨_, hrem2_lt, hdiv2⟩
            have hm2_eq : u256Val m2 * g2.val = u256Val m1 := by
              have hrem0 : rem2.val = 0 := by
                have hdvd_rem : g2.val ∣ rem2.val := by
                  have h1 : g2.val ∣ u256Val m2 * g2.val + rem2.val := by rw [hdiv2]; exact hg2_dvd_m1
                  exact (Nat.dvd_add_right (dvd_mul_left g2.val _)).mp h1
                exact Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem2_lt
              omega
            apply cda_bind_wp (cda_u128_div_wp d2 g2 hg2_pos); intro d2_red hd2_red
            have hd2_mul : d2_red.val * g2.val = d2.val := by
              rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
            apply cda_bind_wp (cda_checked_mul_wp d1_red d2_red); intro o5 ho5
            cases o5 with | none => rw [WP.spec_ok]; trivial | some den =>
            dsimp only at ho5 ⊢
            have h0u : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
              unfold u256Val
              have h0 : (0#u128).val = 0 := by scalar_tac
              simp [h0]
            by_cases hneg : is_neg = true
            · simp only [hneg, ↓reduceIte, bind_tc_ok]
              apply cda_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } m2 den)
              intro o6 ho6
              cases o6 with | none => rw [WP.spec_ok]; trivial | some p3 =>
              rcases p3 with ⟨num, d⟩; dsimp only at ho6 ⊢
              rcases ho6 with ⟨_, hd_r_pos, hcop, hcross⟩
              rw [h0u] at hcross; rw [hneg] at ho; simp only [↓reduceIte] at ho
              change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hd_r_pos, hcop, ?_⟩
              have hm_z : (u256Val mag : ℤ) = (u256Val m2 : ℤ) * (g2.val : ℤ) * (g1.val : ℤ) := by
                have : u256Val mag = u256Val m2 * g2.val * g1.val := by rw [← hm1_eq, ← hm2_eq]
                exact_mod_cast this
              have hd_z : (d1.val : ℤ) * (d2.val : ℤ) = (den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ) := by
                have : d1.val * d2.val = den.val * g1.val * g2.val := by
                  rw [ho5, ← hd1_mul, ← hd2_mul]; ring
                exact_mod_cast this
              rw [ho, hm_z, hd_z]
              have hc : num.val * (den.val : ℤ) = -(u256Val m2 : ℤ) * (d.val : ℤ) := by simpa using hcross
              calc
                num.val * ((den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ))
                    = (num.val * (den.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by ring
                _ = (-(u256Val m2 : ℤ) * (d.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by rw [hc]
                _ = _ := by ring
            · simp only [hneg, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
              apply cda_bind_wp (reduce_signed_u256_over_u128_spec m2 { hi := 0#u128, lo := 0#u128 } den)
              intro o6 ho6
              cases o6 with | none => rw [WP.spec_ok]; trivial | some p3 =>
              rcases p3 with ⟨num, d⟩; dsimp only at ho6 ⊢
              rcases ho6 with ⟨_, hd_r_pos, hcop, hcross⟩
              rw [h0u] at hcross; simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ho
              change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hd_r_pos, hcop, ?_⟩
              have hm_z : (u256Val mag : ℤ) = (u256Val m2 : ℤ) * (g2.val : ℤ) * (g1.val : ℤ) := by
                have : u256Val mag = u256Val m2 * g2.val * g1.val := by rw [← hm1_eq, ← hm2_eq]
                exact_mod_cast this
              have hd_z : (d1.val : ℤ) * (d2.val : ℤ) = (den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ) := by
                have : d1.val * d2.val = den.val * g1.val * g2.val := by
                  rw [ho5, ← hd1_mul, ← hd2_mul]; ring
                exact_mod_cast this
              rw [ho, hm_z, hd_z]
              have hc : num.val * (den.val : ℤ) = (u256Val m2 : ℤ) * (d.val : ℤ) := by simpa using hcross
              calc
                num.val * ((den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ))
                    = (num.val * (den.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by ring
                _ = ((u256Val m2 : ℤ) * (d.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by rw [hc]
                _ = _ := by ring
        next _ =>
          apply cda_bind_wp (gcd_u256_u128_spec mag d1); intro o1 ho1
          cases o1 with | none => rw [WP.spec_ok]; trivial | some g1 =>
          dsimp only at ho1 ⊢
          rcases ho1 with ⟨_, hg1_pos, hg1_eq⟩
          have hg1_dvd_m : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
          have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
          apply cda_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o2 ho2
          cases o2 with | none => rw [WP.spec_ok]; trivial | some p1 =>
          rcases p1 with ⟨m1, rem1⟩; dsimp only at ho2 ⊢
          rcases ho2 with ⟨_, hrem1_lt, hdiv1⟩
          have hm1_eq : u256Val m1 * g1.val = u256Val mag := by
            have hrem0 : rem1.val = 0 := by
              have hdvd_rem : g1.val ∣ rem1.val := by
                have h1 : g1.val ∣ u256Val m1 * g1.val + rem1.val := by rw [hdiv1]; exact hg1_dvd_m
                exact (Nat.dvd_add_right (dvd_mul_left g1.val _)).mp h1
              exact Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem1_lt
            omega
          apply cda_bind_wp (cda_u128_div_wp d1 g1 hg1_pos); intro d1_red hd1_red
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
          apply cda_bind_wp (gcd_u256_u128_spec m1 d2); intro o3 ho3
          cases o3 with | none => rw [WP.spec_ok]; trivial | some g2 =>
          dsimp only at ho3 ⊢
          rcases ho3 with ⟨_, hg2_pos, hg2_eq⟩
          have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
          have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
          apply cda_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o4 ho4
          cases o4 with | none => rw [WP.spec_ok]; trivial | some p2 =>
          rcases p2 with ⟨m2, rem2⟩; dsimp only at ho4 ⊢
          rcases ho4 with ⟨_, hrem2_lt, hdiv2⟩
          have hm2_eq : u256Val m2 * g2.val = u256Val m1 := by
            have hrem0 : rem2.val = 0 := by
              have hdvd_rem : g2.val ∣ rem2.val := by
                have h1 : g2.val ∣ u256Val m2 * g2.val + rem2.val := by rw [hdiv2]; exact hg2_dvd_m1
                exact (Nat.dvd_add_right (dvd_mul_left g2.val _)).mp h1
              exact Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem2_lt
            omega
          apply cda_bind_wp (cda_u128_div_wp d2 g2 hg2_pos); intro d2_red hd2_red
          have hd2_mul : d2_red.val * g2.val = d2.val := by
            rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
          apply cda_bind_wp (cda_checked_mul_wp d1_red d2_red); intro o5 ho5
          cases o5 with | none => rw [WP.spec_ok]; trivial | some den =>
          dsimp only at ho5 ⊢
          have h0u : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
            unfold u256Val
            have h0 : (0#u128).val = 0 := by scalar_tac
            simp [h0]
          by_cases hneg : is_neg = true
          · simp only [hneg, ↓reduceIte, bind_tc_ok]
            apply cda_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } m2 den)
            intro o6 ho6
            cases o6 with | none => rw [WP.spec_ok]; trivial | some p3 =>
            rcases p3 with ⟨num, d⟩; dsimp only at ho6 ⊢
            rcases ho6 with ⟨_, hd_r_pos, hcop, hcross⟩
            rw [h0u] at hcross; rw [hneg] at ho; simp only [↓reduceIte] at ho
            change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨hd1_pos, hd2_pos, hd_r_pos, hcop, ?_⟩
            have hm_z : (u256Val mag : ℤ) = (u256Val m2 : ℤ) * (g2.val : ℤ) * (g1.val : ℤ) := by
              have : u256Val mag = u256Val m2 * g2.val * g1.val := by rw [← hm1_eq, ← hm2_eq]
              exact_mod_cast this
            have hd_z : (d1.val : ℤ) * (d2.val : ℤ) = (den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ) := by
              have : d1.val * d2.val = den.val * g1.val * g2.val := by
                rw [ho5, ← hd1_mul, ← hd2_mul]; ring
              exact_mod_cast this
            rw [ho, hm_z, hd_z]
            have hc : num.val * (den.val : ℤ) = -(u256Val m2 : ℤ) * (d.val : ℤ) := by simpa using hcross
            calc
              num.val * ((den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ))
                  = (num.val * (den.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by ring
              _ = (-(u256Val m2 : ℤ) * (d.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by rw [hc]
              _ = _ := by ring
          · simp only [hneg, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
            apply cda_bind_wp (reduce_signed_u256_over_u128_spec m2 { hi := 0#u128, lo := 0#u128 } den)
            intro o6 ho6
            cases o6 with | none => rw [WP.spec_ok]; trivial | some p3 =>
            rcases p3 with ⟨num, d⟩; dsimp only at ho6 ⊢
            rcases ho6 with ⟨_, hd_r_pos, hcop, hcross⟩
            rw [h0u] at hcross; simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ho
            change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨hd1_pos, hd2_pos, hd_r_pos, hcop, ?_⟩
            have hm_z : (u256Val mag : ℤ) = (u256Val m2 : ℤ) * (g2.val : ℤ) * (g1.val : ℤ) := by
              have : u256Val mag = u256Val m2 * g2.val * g1.val := by rw [← hm1_eq, ← hm2_eq]
              exact_mod_cast this
            have hd_z : (d1.val : ℤ) * (d2.val : ℤ) = (den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ) := by
              have : d1.val * d2.val = den.val * g1.val * g2.val := by
                rw [ho5, ← hd1_mul, ← hd2_mul]; ring
              exact_mod_cast this
            rw [ho, hm_z, hd_z]
            have hc : num.val * (den.val : ℤ) = (u256Val m2 : ℤ) * (d.val : ℤ) := by simpa using hcross
            calc
              num.val * ((den.val : ℤ) * (g1.val : ℤ) * (g2.val : ℤ))
                  = (num.val * (den.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by ring
              _ = ((u256Val m2 : ℤ) * (d.val : ℤ)) * (g1.val : ℤ) * (g2.val : ℤ) := by rw [hc]
              _ = _ := by ring

private theorem cda_scale_i128_by_ratio_spec (v : Std.I128) (num den : Std.U128) :
    circular_dividend_artifice.scale_i128_by_ratio v num den ⦃ o =>
      match o with
      | none => True
      | some r =>
        0 < den.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val.natAbs r.den.val ∧
        r.num.val * (den.val : ℤ) = v.val * (num.val : ℤ) * (r.den.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.scale_i128_by_ratio
  have h0u : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
    unfold u256Val
    have h0 : (0#u128).val = 0 := by scalar_tac
    simp [h0]
  apply cda_bind_wp (non_negative_i128_to_u128_spec v); intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    apply cda_bind_wp (negative_i128_magnitude_spec v); intro o1 ho1
    cases o1 with | none => rw [WP.spec_ok]; trivial | some mag =>
    dsimp only at ho1 ⊢
    rcases ho1 with ⟨_, hmag_eq⟩
    apply cda_bind_wp (cda_mul_u128_wide_wp mag num); intro prod hprod
    apply cda_bind_wp (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } prod den)
    intro o2 ho2
    cases o2 with | none => rw [WP.spec_ok]; trivial | some p =>
    rcases p with ⟨n, d⟩; dsimp only at ho2 ⊢
    rcases ho2 with ⟨hd_pos, hrd_pos, hcop, hcross⟩
    rw [h0u, hprod] at hcross; change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
    refine ⟨hd_pos, hrd_pos, hcop, ?_⟩
    have hcast : ((mag.val * num.val : ℕ) : ℤ) = (mag.val : ℤ) * (num.val : ℤ) := by push_cast; rfl
    rw [hcast, hmag_eq] at hcross
    simpa using hcross
  | some mag =>
    dsimp only at ho ⊢
    rcases ho with ⟨hmag_eq, _⟩
    apply cda_bind_wp (cda_mul_u128_wide_wp mag num); intro prod hprod
    apply cda_bind_wp (reduce_signed_u256_over_u128_spec prod { hi := 0#u128, lo := 0#u128 } den)
    intro o2 ho2
    cases o2 with | none => rw [WP.spec_ok]; trivial | some p =>
    rcases p with ⟨n, d⟩; dsimp only at ho2 ⊢
    rcases ho2 with ⟨hd_pos, hrd_pos, hcop, hcross⟩
    rw [h0u, hprod] at hcross; change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
    refine ⟨hd_pos, hrd_pos, hcop, ?_⟩
    have hcast : ((mag.val * num.val : ℕ) : ℤ) = (mag.val : ℤ) * (num.val : ℤ) := by push_cast; rfl
    rw [hcast, hmag_eq] at hcross
    simpa using hcross

private theorem cda_ratio_ord_eq_spec (a b : RatioOrdering) :
    wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases a <;> cases b <;> simp [wide.RatioOrdering.read_discriminant]

private theorem cda_ratio_ord_ne_spec (a b : RatioOrdering) :
    core.cmp.PartialEq.ne.trait_default wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering a b
      ⦃ r => r = true ↔ a ≠ b ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default
  unfold wide.RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering
  dsimp only
  apply cda_bind_wp (cda_ratio_ord_eq_spec a b); intro eq_b heq_b
  rw [WP.spec_ok]
  cases eq_b
  · simp; intro h; have := heq_b.mpr h; simp at this
  · simp [heq_b.mp rfl]

private theorem cda_coverage_meets_threshold_spec (cov : RationalI128) (th_n th_d : Std.U128)
    (hth_d : 0 < th_d.val) (_hth_ge : th_d.val ≤ th_n.val) (_hcov_d : 0 < cov.den.val) :
    circular_dividend_artifice.coverage_meets_threshold cov th_n th_d ⦃ b =>
      b = decide ((cov.den.val : ℤ) * (th_n.val : ℤ) ≤ cov.num.val * (th_d.val : ℤ)) ⦄ := by
  unfold circular_dividend_artifice.coverage_meets_threshold
  apply cda_bind_wp (non_negative_i128_to_u128_spec cov.num); intro o ho
  cases o with
  | none =>
    dsimp only at ho; rw [WP.spec_ok]
    have hlt : cov.num.val * (th_d.val : ℤ) < (cov.den.val : ℤ) * (th_n.val : ℤ) := by nlinarith
    symm; rw [decide_eq_false_iff_not]; omega
  | some nu =>
    rcases ho with ⟨hnu_eq, _⟩
    apply cda_bind_wp (cmp_u128_ratio_spec nu cov.den th_n th_d); intro ro hro
    apply cda_bind_wp (cda_ratio_ord_ne_spec ro RatioOrdering.Less); intro b hb
    rw [WP.spec_ok]
    rcases hro with ⟨hlt, _, _⟩
    cases b
    · symm; rw [decide_eq_false_iff_not]; intro hge
      have hro_eq : ro = RatioOrdering.Less := by
        by_contra hne; have := hb.mpr hne; simp at this
      have hlt_n := hlt.mp hro_eq
      have hlt_z : (nu.val : ℤ) * (th_d.val : ℤ) < (th_n.val : ℤ) * (cov.den.val : ℤ) := by exact_mod_cast hlt_n
      nlinarith
    · symm; rw [decide_eq_true_eq]
      have hne := hb.mp rfl
      have hnlt : ¬(nu.val * th_d.val < th_n.val * cov.den.val) := fun h => hne (hlt.mpr h)
      have hge_n : th_n.val * cov.den.val ≤ nu.val * th_d.val := by omega
      have hge_z : (th_n.val : ℤ) * (cov.den.val : ℤ) ≤ (nu.val : ℤ) * (th_d.val : ℤ) := by exact_mod_cast hge_n
      nlinarith

/-- Exact specification for `compute_parent_reported_outputs`. -/
def CdaParentSpec (input : KernelCircularDividendInput) (p : ParentReportedOutputs) : Prop :=
  p.total_booked_sub_dividends.val =
    input.cash_dividends_paid_by_sub.val + input.unpaid_declared_dividends_booked.val ∧
  p.round_trip_laundered_component.val =
    min input.parent_surplus_donation_to_sub.val input.cash_dividends_paid_by_sub.val ∧
  p.net_cash_dividends_ex_round_trip.val =
    input.cash_dividends_paid_by_sub.val - p.round_trip_laundered_component.val ∧
  p.parent_reported_ebit.val =
    input.parent_standalone_ebit.val + (p.total_booked_sub_dividends.val : ℤ) ∧
  p.parent_reported_common_earnings.val =
    p.parent_reported_ebit.val - (input.parent_fixed_charges.val : ℤ) -
      (input.parent_preferred_dividends.val : ℤ)

private theorem cda_compute_parent_reported_outputs_spec (input : KernelCircularDividendInput) :
    circular_dividend_artifice.compute_parent_reported_outputs input ⦃ o =>
      match o with
      | none => True
      | some p => CdaParentSpec input p ⦄ := by
  unfold circular_dividend_artifice.compute_parent_reported_outputs
  apply cda_bind_wp (cda_checked_add_wp input.cash_dividends_paid_by_sub
    input.unpaid_declared_dividends_booked); intro o ho
  cases o with | none => rw [WP.spec_ok]; trivial | some tot_booked =>
  dsimp only at ho
  have hrt_wp : (if input.parent_surplus_donation_to_sub ≤ input.cash_dividends_paid_by_sub
      then ok input.parent_surplus_donation_to_sub else ok input.cash_dividends_paid_by_sub) ⦃ rt =>
      rt.val = min input.parent_surplus_donation_to_sub.val input.cash_dividends_paid_by_sub.val ⦄ := by
    split
    next hle =>
      rw [WP.spec_ok]; have : input.parent_surplus_donation_to_sub.val ≤ input.cash_dividends_paid_by_sub.val := by scalar_tac
      omega
    next hgt =>
      rw [WP.spec_ok]; have : input.cash_dividends_paid_by_sub.val < input.parent_surplus_donation_to_sub.val := by scalar_tac
      omega
  apply cda_bind_wp hrt_wp; intro rt hrt
  apply cda_bind_wp (cda_u128_sub_wp input.cash_dividends_paid_by_sub rt (by omega)); intro net_cash hnet_cash
  apply cda_bind_wp (acc_add_i128_spec
    { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } }
    input.parent_standalone_ebit); intro o1 ho1
  cases o1 with | none => rw [WP.spec_ok]; trivial | some ebit_acc =>
  dsimp only at ho1
  have hzero_acc : accVal { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } } = 0 := by
    unfold accVal u256Val
    have h0 : (0#u128).val = 0 := by scalar_tac
    simp [h0]
  rw [hzero_acc, zero_add] at ho1
  apply cda_bind_wp (cda_acc_add_u128_pos_spec ebit_acc tot_booked); intro o2 ho2
  cases o2 with | none => rw [WP.spec_ok]; trivial | some ebit_acc1 =>
  dsimp only at ho2
  apply cda_bind_wp (acc_to_i128_spec ebit_acc1); intro o3 ho3
  cases o3 with | none => rw [WP.spec_ok]; trivial | some rep_ebit =>
  dsimp only at ho3
  apply cda_bind_wp (cda_acc_add_u128_neg_spec ebit_acc1 input.parent_fixed_charges); intro o4 ho4
  cases o4 with | none => rw [WP.spec_ok]; trivial | some com_acc =>
  dsimp only at ho4
  apply cda_bind_wp (cda_acc_add_u128_neg_spec com_acc input.parent_preferred_dividends); intro o5 ho5
  cases o5 with | none => rw [WP.spec_ok]; trivial | some com_acc1 =>
  dsimp only at ho5
  apply cda_bind_wp (acc_to_i128_spec com_acc1); intro o6 ho6
  cases o6 with | none => rw [WP.spec_ok]; trivial | some rep_com =>
  dsimp only at ho6; rw [WP.spec_ok]
  exact ⟨ho, hrt, hnet_cash, by linarith, by linarith⟩

private theorem cda_compute_prior_surplus_and_loss_spec (input : KernelCircularDividendInput)
    (net_cash : Std.U128) (_hown_d : 0 < input.ownership_den.val) :
    circular_dividend_artifice.compute_prior_surplus_and_loss_components input net_cash ⦃ o =>
      match o with
      | none => True
      | some (draw, loss) =>
        0 < draw.den.val ∧ Nat.Coprime draw.num.val.natAbs draw.den.val ∧
        0 < loss.den.val ∧ Nat.Coprime loss.num.val.natAbs loss.den.val ∧
        draw.num.val * (input.ownership_den.val : ℤ) =
          ((net_cash.val : ℤ) * (input.ownership_den.val : ℤ) -
            max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) *
            (draw.den.val : ℤ) ∧
        loss.num.val * (input.ownership_den.val : ℤ) =
          max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 *
            (loss.den.val : ℤ) ⦄ := by
  unfold circular_dividend_artifice.compute_prior_surplus_and_loss_components
  have h0u : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
    unfold u256Val
    have h0 : (0#u128).val = 0 := by scalar_tac
    simp [h0]
  apply cda_bind_wp (non_negative_i128_to_u128_spec input.subsidiary_current_earnings); intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    apply cda_bind_wp (reduce_signed_u256_over_u128_spec
      { hi := 0#u128, lo := net_cash } { hi := 0#u128, lo := 0#u128 } 1#u128); intro o1 ho1
    cases o1 with | none => rw [WP.spec_ok]; trivial | some p =>
    rcases p with ⟨dn, dd⟩; dsimp only at ho1 ⊢
    rcases ho1 with ⟨_, hdd_pos, hd_cop, hd_cross⟩
    have hnc_u : u256Val { hi := 0#u128, lo := net_cash } = net_cash.val := by
      unfold u256Val
      have h0 : (0#u128).val = 0 := by scalar_tac
      simp [h0]
    have h1u : (1#u128).val = 1 := by scalar_tac
    rw [h0u, hnc_u, h1u] at hd_cross
    apply cda_bind_wp (negative_i128_magnitude_spec input.subsidiary_current_earnings); intro o2 ho2
    cases o2 with | none => rw [WP.spec_ok]; trivial | some lmag =>
    dsimp only at ho2 ⊢
    rcases ho2 with ⟨_, hlmag_eq⟩
    apply cda_bind_wp (cda_mul_u128_wide_wp lmag input.ownership_num); intro lprod hlprod
    apply cda_bind_wp (reduce_signed_u256_over_u128_spec lprod { hi := 0#u128, lo := 0#u128 } input.ownership_den)
    intro o3 ho3
    cases o3 with | none => rw [WP.spec_ok]; trivial | some p1 =>
    rcases p1 with ⟨ln, ld⟩; dsimp only at ho3 ⊢
    rcases ho3 with ⟨_, hld_pos, hl_cop, hl_cross⟩
    rw [h0u, hlprod] at hl_cross; change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
    have hsub_prod_le : input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) ≤ 0 := by
      have hon_nn : (0 : ℤ) ≤ (input.ownership_num.val : ℤ) := Nat.cast_nonneg _
      nlinarith only [ho, hon_nn]
    have hmax1 : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 = 0 :=
      max_eq_right hsub_prod_le
    have hmax2 : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 =
        -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) :=
      max_eq_left (by omega)
    refine ⟨hdd_pos, hd_cop, hld_pos, hl_cop, ?_, ?_⟩
    · rw [hmax1]
      have hd_cross' : dn.val = (net_cash.val : ℤ) * (dd.val : ℤ) := by
        simpa using hd_cross
      rw [hd_cross']; ring
    · rw [hmax2]
      have hcast : ((lmag.val * input.ownership_num.val : ℕ) : ℤ) =
          (lmag.val : ℤ) * (input.ownership_num.val : ℤ) := by push_cast; rfl
      rw [hcast, hlmag_eq] at hl_cross
      simpa using hl_cross
  | some pos_sub =>
    dsimp only at ho ⊢
    rcases ho with ⟨hpos_eq, hsub_nn⟩
    apply cda_bind_wp (cda_acc_add_scaled_u128_spec
      { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } }
      net_cash input.ownership_den); intro o1 ho1
    cases o1 with | none => rw [WP.spec_ok]; trivial | some draw_acc =>
    dsimp only at ho1 ⊢
    have hzero_acc : accVal { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } } = 0 := by
      unfold accVal u256Val
      have h0 : (0#u128).val = 0 := by scalar_tac
      simp [h0]
    rw [hzero_acc, zero_add] at ho1
    apply cda_bind_wp (cda_acc_sub_scaled_u128_spec draw_acc pos_sub input.ownership_num); intro o2 ho2
    cases o2 with | none => rw [WP.spec_ok]; trivial | some draw_acc1 =>
    dsimp only at ho2 ⊢
    apply cda_bind_wp (cda_reduce_acc_over_u128_spec draw_acc1 input.ownership_den); intro o3 ho3
    cases o3 with | none => rw [WP.spec_ok]; trivial | some draw =>
    dsimp only at ho3 ⊢
    rcases ho3 with ⟨_, hdd_pos, hd_cop, hd_cross⟩
    rw [WP.spec_ok]
    have hsub_prod_ge : 0 ≤ input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) := by
      have hon_nn : (0 : ℤ) ≤ (input.ownership_num.val : ℤ) := Nat.cast_nonneg _
      nlinarith only [hsub_nn, hon_nn]
    have hmax1 : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 =
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) := max_eq_left hsub_prod_ge
    have hmax2 : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 = 0 :=
      max_eq_right (by omega)
    have h0i : (0#i128).val = 0 := by scalar_tac
    have h1u : (1#u128).val = 1 := by scalar_tac
    refine ⟨hdd_pos, hd_cop, by rw [h1u]; omega, by simp [h0i, h1u], ?_, ?_⟩
    · rw [hmax1]; rw [ho2, ho1, hpos_eq] at hd_cross; exact hd_cross
    · rw [hmax2]; simp [h0i]

/-- Exact specification for `compute_consolidated_outputs`. -/
def CdaConsSpec (input : KernelCircularDividendInput) (parent : ParentReportedOutputs)
    (c : ConsolidatedOutputs) : Prop :=
  0 < c.parent_share_of_sub_current_earnings.den.val ∧
  Nat.Coprime c.parent_share_of_sub_current_earnings.num.val.natAbs
    c.parent_share_of_sub_current_earnings.den.val ∧
  c.parent_share_of_sub_current_earnings.num.val * (input.ownership_den.val : ℤ) =
    input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) *
      (c.parent_share_of_sub_current_earnings.den.val : ℤ) ∧
  0 < c.prior_surplus_draw_component.den.val ∧
  Nat.Coprime c.prior_surplus_draw_component.num.val.natAbs c.prior_surplus_draw_component.den.val ∧
  c.prior_surplus_draw_component.num.val * (input.ownership_den.val : ℤ) =
    ((parent.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) -
      max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) *
      (c.prior_surplus_draw_component.den.val : ℤ) ∧
  0 < c.concealed_sub_loss_component.den.val ∧
  Nat.Coprime c.concealed_sub_loss_component.num.val.natAbs c.concealed_sub_loss_component.den.val ∧
  c.concealed_sub_loss_component.num.val * (input.ownership_den.val : ℤ) =
    max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 *
      (c.concealed_sub_loss_component.den.val : ℤ) ∧
  accVal c.true_ebit_acc =
    input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) ∧
  0 < c.consolidated_true_ebit.den.val ∧
  Nat.Coprime c.consolidated_true_ebit.num.val.natAbs c.consolidated_true_ebit.den.val ∧
  c.consolidated_true_ebit.num.val * (input.ownership_den.val : ℤ) =
    accVal c.true_ebit_acc * (c.consolidated_true_ebit.den.val : ℤ) ∧
  accVal c.true_common_acc =
    accVal c.true_ebit_acc -
      ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) ∧
  0 < c.consolidated_true_common_earnings.den.val ∧
  Nat.Coprime c.consolidated_true_common_earnings.num.val.natAbs
    c.consolidated_true_common_earnings.den.val ∧
  c.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ) =
    accVal c.true_common_acc * (c.consolidated_true_common_earnings.den.val : ℤ) ∧
  accVal c.overstatement_acc =
    (parent.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) ∧
  0 < c.total_earnings_overstatement.den.val ∧
  Nat.Coprime c.total_earnings_overstatement.num.val.natAbs c.total_earnings_overstatement.den.val ∧
  c.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ) =
    accVal c.overstatement_acc * (c.total_earnings_overstatement.den.val : ℤ)

private theorem cda_compute_consolidated_outputs_spec (input : KernelCircularDividendInput)
    (parent : ParentReportedOutputs) (hown_d : 0 < input.ownership_den.val) :
    circular_dividend_artifice.compute_consolidated_outputs input parent ⦃ o =>
      match o with
      | none => True
      | some c => CdaConsSpec input parent c ⦄ := by
  unfold circular_dividend_artifice.compute_consolidated_outputs
  have hzero_acc : accVal { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } } = 0 := by
    unfold accVal u256Val
    have h0 : (0#u128).val = 0 := by scalar_tac
    simp [h0]
  apply cda_bind_wp (cda_scale_i128_by_ratio_spec input.subsidiary_current_earnings
    input.ownership_num input.ownership_den); intro o ho
  cases o with | none => rw [WP.spec_ok]; trivial | some psh =>
  dsimp only at ho ⊢
  rcases ho with ⟨_, hpsh_d, hpsh_c, hpsh_x⟩
  apply cda_bind_wp (cda_compute_prior_surplus_and_loss_spec input parent.net_cash_dividends_ex_round_trip hown_d)
  intro o1 ho1
  cases o1 with | none => rw [WP.spec_ok]; trivial | some p =>
  rcases p with ⟨draw, loss⟩; dsimp only at ho1 ⊢
  rcases ho1 with ⟨hdr_d, hdr_c, hlo_d, hlo_c, hdr_x, hlo_x⟩
  apply cda_bind_wp (cda_acc_add_scaled_i128_spec
    { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } }
    input.parent_standalone_ebit input.ownership_den); intro o2 ho2
  cases o2 with | none => rw [WP.spec_ok]; trivial | some te1 =>
  dsimp only at ho2 ⊢; rw [hzero_acc, zero_add] at ho2
  apply cda_bind_wp (cda_acc_add_scaled_i128_spec te1 input.subsidiary_current_earnings input.ownership_num)
  intro o3 ho3
  cases o3 with | none => rw [WP.spec_ok]; trivial | some te2 =>
  dsimp only at ho3 ⊢
  apply cda_bind_wp (cda_reduce_acc_over_u128_spec te2 input.ownership_den); intro o4 ho4
  cases o4 with | none => rw [WP.spec_ok]; trivial | some cte =>
  dsimp only at ho4 ⊢
  rcases ho4 with ⟨_, hcte_d, hcte_c, hcte_x⟩
  apply cda_bind_wp (cda_acc_sub_scaled_u128_spec te2 input.parent_fixed_charges input.ownership_den)
  intro o5 ho5
  cases o5 with | none => rw [WP.spec_ok]; trivial | some tc1 =>
  dsimp only at ho5 ⊢
  apply cda_bind_wp (cda_acc_sub_scaled_u128_spec tc1 input.parent_preferred_dividends input.ownership_den)
  intro o6 ho6
  cases o6 with | none => rw [WP.spec_ok]; trivial | some tc2 =>
  dsimp only at ho6 ⊢
  apply cda_bind_wp (cda_reduce_acc_over_u128_spec tc2 input.ownership_den); intro o7 ho7
  cases o7 with | none => rw [WP.spec_ok]; trivial | some ctc =>
  dsimp only at ho7 ⊢
  rcases ho7 with ⟨_, hctc_d, hctc_c, hctc_x⟩
  apply cda_bind_wp (cda_acc_add_scaled_u128_spec
    { pos := { hi := 0#u128, lo := 0#u128 }, neg := { hi := 0#u128, lo := 0#u128 } }
    parent.total_booked_sub_dividends input.ownership_den); intro o8 ho8
  cases o8 with | none => rw [WP.spec_ok]; trivial | some ov1 =>
  dsimp only at ho8 ⊢; rw [hzero_acc, zero_add] at ho8
  apply cda_bind_wp (cda_acc_sub_scaled_i128_spec ov1 input.subsidiary_current_earnings input.ownership_num)
  intro o9 ho9
  cases o9 with | none => rw [WP.spec_ok]; trivial | some ov2 =>
  dsimp only at ho9 ⊢
  apply cda_bind_wp (cda_reduce_acc_over_u128_spec ov2 input.ownership_den); intro o10 ho10
  cases o10 with | none => rw [WP.spec_ok]; trivial | some tov =>
  dsimp only at ho10 ⊢
  rcases ho10 with ⟨_, htov_d, htov_c, htov_x⟩
  rw [WP.spec_ok]
  exact ⟨hpsh_d, hpsh_c, hpsh_x, hdr_d, hdr_c, hdr_x, hlo_d, hlo_c, hlo_x,
    by linarith, hcte_d, hcte_c, hcte_x, by linarith, hctc_d, hctc_c, hctc_x,
    by linarith, htov_d, htov_c, htov_x⟩

/-- Exact specification for `compute_ratios_and_coverage`. -/
def CdaRatiosSpec (input : KernelCircularDividendInput) (parent : ParentReportedOutputs)
    (cons : ConsolidatedOutputs) (r : RatiosAndCoverageOutputs) : Prop :=
  0 < r.reported_eps.den.val ∧ Nat.Coprime r.reported_eps.num.val.natAbs r.reported_eps.den.val ∧
  r.reported_eps.num.val * (input.parent_common_shares.val : ℤ) =
    parent.parent_reported_common_earnings.val * (r.reported_eps.den.val : ℤ) ∧
  0 < r.consolidated_true_eps.den.val ∧
  Nat.Coprime r.consolidated_true_eps.num.val.natAbs r.consolidated_true_eps.den.val ∧
  r.consolidated_true_eps.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    accVal cons.true_common_acc * (r.consolidated_true_eps.den.val : ℤ) ∧
  0 < r.overstatement_per_share.den.val ∧
  Nat.Coprime r.overstatement_per_share.num.val.natAbs r.overstatement_per_share.den.val ∧
  r.overstatement_per_share.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    accVal cons.overstatement_acc * (r.overstatement_per_share.den.val : ℤ) ∧
  (if input.parent_fixed_charges.val = 0
   then
     r.reported_fixed_charge_coverage = none ∧
     r.true_fixed_charge_coverage = none ∧
     r.reported_passes_legal_threshold = decide (0 ≤ parent.parent_reported_ebit.val) ∧
     r.true_passes_legal_threshold = decide (0 ≤ cons.consolidated_true_ebit.num.val)
   else
     ∃ rcov tcov : RationalI128,
       r.reported_fixed_charge_coverage = some rcov ∧
       r.true_fixed_charge_coverage = some tcov ∧
       0 < rcov.den.val ∧ Nat.Coprime rcov.num.val.natAbs rcov.den.val ∧
       rcov.num.val * (input.parent_fixed_charges.val : ℤ) =
         parent.parent_reported_ebit.val * (rcov.den.val : ℤ) ∧
       0 < tcov.den.val ∧ Nat.Coprime tcov.num.val.natAbs tcov.den.val ∧
       tcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) =
         accVal cons.true_ebit_acc * (tcov.den.val : ℤ) ∧
       r.reported_passes_legal_threshold =
         decide ((input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ) ≤
           parent.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ)) ∧
       r.true_passes_legal_threshold =
         decide ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
             (input.coverage_threshold_num.val : ℤ) ≤
           accVal cons.true_ebit_acc * (input.coverage_threshold_den.val : ℤ)))

private theorem cda_compute_ratios_and_coverage_spec (input : KernelCircularDividendInput)
    (parent : ParentReportedOutputs) (cons : ConsolidatedOutputs)
    (hth_d : 0 < input.coverage_threshold_den.val)
    (hth_ge : input.coverage_threshold_den.val ≤ input.coverage_threshold_num.val) :
    circular_dividend_artifice.compute_ratios_and_coverage input parent cons ⦃ o =>
      match o with
      | none => True
      | some r => CdaRatiosSpec input parent cons r ⦄ := by
  unfold circular_dividend_artifice.compute_ratios_and_coverage
  apply cda_bind_wp (reduce_rational_i128_spec parent.parent_reported_common_earnings input.parent_common_shares)
  intro r hr
  cases r with | Err _ => rw [WP.spec_ok]; trivial | Ok reps =>
  dsimp only at hr ⊢
  rcases hr with ⟨_, hreps_d, hreps_x, hreps_c, _⟩
  apply cda_bind_wp (cda_reduce_acc_over_product_spec cons.true_common_acc input.ownership_den input.parent_common_shares)
  intro o ho
  cases o with | none => rw [WP.spec_ok]; trivial | some teps =>
  dsimp only at ho ⊢
  rcases ho with ⟨hown_d, _, hteps_d, hteps_c, hteps_x⟩
  apply cda_bind_wp (cda_reduce_acc_over_product_spec cons.overstatement_acc input.ownership_den input.parent_common_shares)
  intro o1 ho1
  cases o1 with | none => rw [WP.spec_ok]; trivial | some oeps =>
  dsimp only at ho1 ⊢
  rcases ho1 with ⟨_, _, hoeps_d, hoeps_c, hoeps_x⟩
  split
  next hfc0 =>
    have hfc0_val : input.parent_fixed_charges.val = 0 := by scalar_tac
    rw [WP.spec_ok]
    refine ⟨hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x, hoeps_d, hoeps_c, hoeps_x, ?_⟩
    simp only [hfc0_val, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · by_cases h : parent.parent_reported_ebit ≥ 0#i128
      · have hv : 0 ≤ parent.parent_reported_ebit.val := by scalar_tac
        simp [h, hv]
      · have hv : ¬(0 ≤ parent.parent_reported_ebit.val) := by scalar_tac
        simp [h, hv]
    · by_cases h : cons.consolidated_true_ebit.num ≥ 0#i128
      · have hv : 0 ≤ cons.consolidated_true_ebit.num.val := by scalar_tac
        simp [h, hv]
      · have hv : ¬(0 ≤ cons.consolidated_true_ebit.num.val) := by scalar_tac
        simp [h, hv]
  next hfc_ne =>
    have hfc_pos : 0 < input.parent_fixed_charges.val := cda_u128_pos hfc_ne
    have hfc_ne0 : input.parent_fixed_charges.val ≠ 0 := Nat.ne_of_gt hfc_pos
    apply cda_bind_wp (reduce_rational_i128_spec parent.parent_reported_ebit input.parent_fixed_charges)
    intro r1 hr1
    cases r1 with | Err _ => rw [WP.spec_ok]; trivial | Ok rcov =>
    dsimp only at hr1 ⊢
    rcases hr1 with ⟨_, hrc_d, hrc_x, hrc_c, _⟩
    apply cda_bind_wp (cda_reduce_acc_over_product_spec cons.true_ebit_acc input.ownership_den input.parent_fixed_charges)
    intro o2 ho2
    cases o2 with | none => rw [WP.spec_ok]; trivial | some tcov =>
    dsimp only at ho2 ⊢
    rcases ho2 with ⟨_, _, htc_d, htc_c, htc_x⟩
    apply cda_bind_wp (cda_coverage_meets_threshold_spec rcov input.coverage_threshold_num input.coverage_threshold_den
      hth_d hth_ge hrc_d); intro rp hrp
    apply cda_bind_wp (cda_coverage_meets_threshold_spec tcov input.coverage_threshold_num input.coverage_threshold_den
      hth_d hth_ge htc_d); intro tp htp
    rw [WP.spec_ok]
    refine ⟨hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x, hoeps_d, hoeps_c, hoeps_x, ?_⟩
    simp only [hfc_ne0, ↓reduceIte]
    refine ⟨rcov, tcov, rfl, rfl, hrc_d, hrc_c, hrc_x, htc_d, htc_c, htc_x, ?_, ?_⟩
    · rw [hrp]; apply decide_eq_decide.mpr
      have hfc_z : (0 : ℤ) < (input.parent_fixed_charges.val : ℤ) := by positivity
      have hrc_dz : (0 : ℤ) < (rcov.den.val : ℤ) := by positivity
      constructor
      · intro h
        have h1 : (rcov.den.val : ℤ) * ((input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ)) ≤
            (rcov.den.val : ℤ) * (parent.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ)) := by
          have := mul_le_mul_of_nonneg_right h (le_of_lt hfc_z)
          calc
            (rcov.den.val : ℤ) * ((input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ))
                = (rcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) * (input.parent_fixed_charges.val : ℤ) := by ring
            _ ≤ rcov.num.val * (input.coverage_threshold_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) := this
            _ = (rcov.num.val * (input.parent_fixed_charges.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by ring
            _ = (parent.parent_reported_ebit.val * (rcov.den.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by rw [hrc_x]
            _ = _ := by ring
        nlinarith only [h1, hrc_dz]
      · intro h
        have h1 : (rcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) * (input.parent_fixed_charges.val : ℤ) ≤
            rcov.num.val * (input.coverage_threshold_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) := by
          have := mul_le_mul_of_nonneg_right h (le_of_lt hrc_dz)
          calc
            (rcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) * (input.parent_fixed_charges.val : ℤ)
                = (input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ) * (rcov.den.val : ℤ) := by ring
            _ ≤ parent.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ) * (rcov.den.val : ℤ) := this
            _ = (parent.parent_reported_ebit.val * (rcov.den.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by ring
            _ = (rcov.num.val * (input.parent_fixed_charges.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by rw [← hrc_x]
            _ = _ := by ring
        nlinarith only [h1, hfc_z]
    · rw [htp]; apply decide_eq_decide.mpr
      have hden_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) := by positivity
      have htc_dz : (0 : ℤ) < (tcov.den.val : ℤ) := by positivity
      constructor
      · intro h
        have h1 : (tcov.den.val : ℤ) * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
              (input.coverage_threshold_num.val : ℤ)) ≤
            (tcov.den.val : ℤ) * (accVal cons.true_ebit_acc * (input.coverage_threshold_den.val : ℤ)) := by
          have := mul_le_mul_of_nonneg_right h (le_of_lt hden_pos)
          calc
            (tcov.den.val : ℤ) * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
                  (input.coverage_threshold_num.val : ℤ))
                = (tcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) *
                  ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) := by ring
            _ ≤ tcov.num.val * (input.coverage_threshold_den.val : ℤ) *
                  ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) := this
            _ = (tcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))) *
                  (input.coverage_threshold_den.val : ℤ) := by ring
            _ = (accVal cons.true_ebit_acc * (tcov.den.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by rw [htc_x]
            _ = _ := by ring
        nlinarith only [h1, htc_dz]
      · intro h
        have h1 : (tcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) *
              ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) ≤
            tcov.num.val * (input.coverage_threshold_den.val : ℤ) *
              ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) := by
          have := mul_le_mul_of_nonneg_right h (le_of_lt htc_dz)
          calc
            (tcov.den.val : ℤ) * (input.coverage_threshold_num.val : ℤ) *
                  ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))
                = (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
                  (input.coverage_threshold_num.val : ℤ) * (tcov.den.val : ℤ) := by ring
            _ ≤ accVal cons.true_ebit_acc * (input.coverage_threshold_den.val : ℤ) * (tcov.den.val : ℤ) := this
            _ = (accVal cons.true_ebit_acc * (tcov.den.val : ℤ)) * (input.coverage_threshold_den.val : ℤ) := by ring
            _ = (tcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))) *
                  (input.coverage_threshold_den.val : ℤ) := by rw [← htc_x]
            _ = _ := by ring
        nlinarith only [h1, hden_pos]

/-- Full exact specification predicate for a successful Ch. 33 circular-dividend audit. -/
def CircularDividendAuditSpec (input : KernelCircularDividendInput)
    (out : KernelCircularDividendAudit) : Prop :=
  0 < input.parent_common_shares.val ∧
  0 < input.ownership_den.val ∧
  0 < input.ownership_num.val ∧
  input.ownership_num.val ≤ input.ownership_den.val ∧
  0 < input.coverage_threshold_den.val ∧
  input.coverage_threshold_den.val ≤ input.coverage_threshold_num.val ∧
  out.total_booked_sub_dividends.val =
    input.cash_dividends_paid_by_sub.val + input.unpaid_declared_dividends_booked.val ∧
  out.round_trip_laundered_component.val =
    min input.parent_surplus_donation_to_sub.val input.cash_dividends_paid_by_sub.val ∧
  out.net_cash_dividends_ex_round_trip.val =
    input.cash_dividends_paid_by_sub.val - out.round_trip_laundered_component.val ∧
  0 < out.parent_share_of_sub_current_earnings.den.val ∧
  Nat.Coprime out.parent_share_of_sub_current_earnings.num.val.natAbs
    out.parent_share_of_sub_current_earnings.den.val ∧
  out.parent_share_of_sub_current_earnings.num.val * (input.ownership_den.val : ℤ) =
    input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) *
      (out.parent_share_of_sub_current_earnings.den.val : ℤ) ∧
  0 < out.prior_surplus_draw_component.den.val ∧
  Nat.Coprime out.prior_surplus_draw_component.num.val.natAbs out.prior_surplus_draw_component.den.val ∧
  out.prior_surplus_draw_component.num.val * (input.ownership_den.val : ℤ) =
    ((out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) -
      max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) *
      (out.prior_surplus_draw_component.den.val : ℤ) ∧
  0 < out.concealed_sub_loss_component.den.val ∧
  Nat.Coprime out.concealed_sub_loss_component.num.val.natAbs out.concealed_sub_loss_component.den.val ∧
  out.concealed_sub_loss_component.num.val * (input.ownership_den.val : ℤ) =
    max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 *
      (out.concealed_sub_loss_component.den.val : ℤ) ∧
  out.parent_reported_ebit.val =
    input.parent_standalone_ebit.val + (out.total_booked_sub_dividends.val : ℤ) ∧
  out.parent_reported_common_earnings.val =
    out.parent_reported_ebit.val - (input.parent_fixed_charges.val : ℤ) -
      (input.parent_preferred_dividends.val : ℤ) ∧
  0 < out.consolidated_true_ebit.den.val ∧
  Nat.Coprime out.consolidated_true_ebit.num.val.natAbs out.consolidated_true_ebit.den.val ∧
  out.consolidated_true_ebit.num.val * (input.ownership_den.val : ℤ) =
    (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
      (out.consolidated_true_ebit.den.val : ℤ) ∧
  0 < out.consolidated_true_common_earnings.den.val ∧
  Nat.Coprime out.consolidated_true_common_earnings.num.val.natAbs
    out.consolidated_true_common_earnings.den.val ∧
  out.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ) =
    (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
      ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ)) *
      (out.consolidated_true_common_earnings.den.val : ℤ) ∧
  0 < out.total_earnings_overstatement.den.val ∧
  Nat.Coprime out.total_earnings_overstatement.num.val.natAbs out.total_earnings_overstatement.den.val ∧
  out.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ) =
    ((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
      (out.total_earnings_overstatement.den.val : ℤ) ∧
  0 < out.reported_eps.den.val ∧ Nat.Coprime out.reported_eps.num.val.natAbs out.reported_eps.den.val ∧
  out.reported_eps.num.val * (input.parent_common_shares.val : ℤ) =
    out.parent_reported_common_earnings.val * (out.reported_eps.den.val : ℤ) ∧
  0 < out.consolidated_true_eps.den.val ∧
  Nat.Coprime out.consolidated_true_eps.num.val.natAbs out.consolidated_true_eps.den.val ∧
  out.consolidated_true_eps.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
      ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ)) * (out.consolidated_true_eps.den.val : ℤ) ∧
  0 < out.overstatement_per_share.den.val ∧
  Nat.Coprime out.overstatement_per_share.num.val.natAbs out.overstatement_per_share.den.val ∧
  out.overstatement_per_share.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
    ((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
      (out.overstatement_per_share.den.val : ℤ) ∧
  (if input.parent_fixed_charges.val = 0
   then
     out.reported_fixed_charge_coverage = none ∧
     out.true_fixed_charge_coverage = none ∧
     out.reported_passes_legal_threshold = decide (0 ≤ out.parent_reported_ebit.val) ∧
     out.true_passes_legal_threshold = decide (0 ≤ out.consolidated_true_ebit.num.val)
   else
     ∃ rcov tcov : RationalI128,
       out.reported_fixed_charge_coverage = some rcov ∧
       out.true_fixed_charge_coverage = some tcov ∧
       0 < rcov.den.val ∧ Nat.Coprime rcov.num.val.natAbs rcov.den.val ∧
       rcov.num.val * (input.parent_fixed_charges.val : ℤ) =
         out.parent_reported_ebit.val * (rcov.den.val : ℤ) ∧
       0 < tcov.den.val ∧ Nat.Coprime tcov.num.val.natAbs tcov.den.val ∧
       tcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) =
         (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
          input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) * (tcov.den.val : ℤ) ∧
       out.reported_passes_legal_threshold =
         decide ((input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ) ≤
           out.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ)) ∧
       out.true_passes_legal_threshold =
         decide ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
             (input.coverage_threshold_num.val : ℤ) ≤
           (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
            input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
             (input.coverage_threshold_den.val : ℤ))) ∧
  out.round_trip_laundering_detected = decide (0 < out.round_trip_laundered_component.val) ∧
  out.unpaid_dividend_booking_detected = decide (0 < input.unpaid_declared_dividends_booked.val) ∧
  out.prior_surplus_stripping_detected = decide (0 < out.prior_surplus_draw_component.num.val) ∧
  out.concealed_sub_loss_detected = decide (0 < out.concealed_sub_loss_component.num.val) ∧
  out.parent_overstates_current_earnings = decide (0 < out.total_earnings_overstatement.num.val) ∧
  out.coverage_threshold_manufactured =
    (decide (0 < input.parent_fixed_charges.val) &&
      out.reported_passes_legal_threshold && !out.true_passes_legal_threshold) ∧
  out.masked_consolidated_deficit =
    decide (0 ≤ out.parent_reported_common_earnings.val ∧
      out.consolidated_true_common_earnings.num.val < 0)

/-- Theorem 1: Full exact rational specification and validation precedence for
    `evaluate_circular_dividend_artifice`. -/
theorem evaluate_circular_dividend_artifice_spec (input : KernelCircularDividendInput) :
    circular_dividend_artifice.evaluate_circular_dividend_artifice input ⦃ res =>
      match res with
      | core.result.Result.Err CircularDividendKernelError.ZeroCommonShares =>
        input.parent_common_shares.val = 0
      | core.result.Result.Err CircularDividendKernelError.InvalidOwnershipFraction =>
        0 < input.parent_common_shares.val ∧
        (input.ownership_den.val = 0 ∨ input.ownership_num.val = 0 ∨
          input.ownership_den.val < input.ownership_num.val)
      | core.result.Result.Err CircularDividendKernelError.InvalidCoverageThreshold =>
        0 < input.parent_common_shares.val ∧
        0 < input.ownership_den.val ∧
        0 < input.ownership_num.val ∧
        input.ownership_num.val ≤ input.ownership_den.val ∧
        (input.coverage_threshold_den.val = 0 ∨
          input.coverage_threshold_num.val < input.coverage_threshold_den.val)
      | core.result.Result.Err CircularDividendKernelError.Overflow =>
        0 < input.parent_common_shares.val ∧
        0 < input.ownership_den.val ∧
        0 < input.ownership_num.val ∧
        input.ownership_num.val ≤ input.ownership_den.val ∧
        0 < input.coverage_threshold_den.val ∧
        input.coverage_threshold_den.val ≤ input.coverage_threshold_num.val
      | core.result.Result.Ok out => CircularDividendAuditSpec input out ⦄ := by
  unfold circular_dividend_artifice.evaluate_circular_dividend_artifice
  split
  next hsh0 => rw [WP.spec_ok]; scalar_tac
  next hsh_ne =>
    have hsh_pos : 0 < input.parent_common_shares.val := cda_u128_pos hsh_ne
    split
    next hod0 => rw [WP.spec_ok]; exact ⟨hsh_pos, Or.inl (by scalar_tac)⟩
    next hod_ne =>
      have hod_pos : 0 < input.ownership_den.val := cda_u128_pos hod_ne
      split
      next hon0 => rw [WP.spec_ok]; exact ⟨hsh_pos, Or.inr (Or.inl (by scalar_tac))⟩
      next hon_ne =>
        have hon_pos : 0 < input.ownership_num.val := cda_u128_pos hon_ne
        split
        next hogt => rw [WP.spec_ok]; exact ⟨hsh_pos, Or.inr (Or.inr (by scalar_tac))⟩
        next hole =>
          have hon_le : input.ownership_num.val ≤ input.ownership_den.val := by scalar_tac
          split
          next htd0 => rw [WP.spec_ok]; exact ⟨hsh_pos, hod_pos, hon_pos, hon_le, Or.inl (by scalar_tac)⟩
          next htd_ne =>
            have htd_pos : 0 < input.coverage_threshold_den.val := cda_u128_pos htd_ne
            split
            next htlt => rw [WP.spec_ok]; exact ⟨hsh_pos, hod_pos, hon_pos, hon_le, Or.inr (by scalar_tac)⟩
            next htge =>
              have hth_ge : input.coverage_threshold_den.val ≤ input.coverage_threshold_num.val := by scalar_tac
              apply cda_bind_wp (cda_compute_parent_reported_outputs_spec input); intro o ho
              cases o with
              | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hod_pos, hon_pos, hon_le, htd_pos, hth_ge⟩
              | some parent =>
              rcases ho with ⟨htb, hrt, hnc, hre, hrc⟩
              apply cda_bind_wp (cda_compute_consolidated_outputs_spec input parent hod_pos); intro o1 ho1
              cases o1 with
              | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hod_pos, hon_pos, hon_le, htd_pos, hth_ge⟩
              | some cons =>
              rcases ho1 with ⟨hpsh_d, hpsh_c, hpsh_x, hdr_d, hdr_c, hdr_x, hlo_d, hlo_c, hlo_x,
                hte_acc, hcte_d, hcte_c, hcte_x, htc_acc, hctc_d, hctc_c, hctc_x,
                hov_acc, htov_d, htov_c, htov_x⟩
              apply cda_bind_wp (cda_compute_ratios_and_coverage_spec input parent cons htd_pos hth_ge)
              intro o2 ho2
              cases o2 with
              | none => rw [WP.spec_ok]; exact ⟨hsh_pos, hod_pos, hon_pos, hon_le, htd_pos, hth_ge⟩
              | some ratios =>
              rcases ho2 with ⟨hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x,
                hoeps_d, hoeps_c, hoeps_x, hcov_spec⟩
              have hcov_man_wp : (if input.parent_fixed_charges > 0#u128
                then do
                  let (b, b1) ← if ratios.reported_passes_legal_threshold
                    then ok (true, ¬ ratios.true_passes_legal_threshold)
                    else ok (false, false)
                  ok ({ ratios with reported_passes_legal_threshold := b }, b1)
                else ok (ratios, false)) ⦃ p =>
                  p.1 = ratios ∧
                  p.2 = (decide (0 < input.parent_fixed_charges.val) &&
                    ratios.reported_passes_legal_threshold && !ratios.true_passes_legal_threshold) ⦄ := by
                split
                next hfc_gt =>
                  have hfc_pos : 0 < input.parent_fixed_charges.val := by scalar_tac
                  cases hrp : ratios.reported_passes_legal_threshold
                  · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
                    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
                    refine ⟨?_, by simp [hfc_pos]⟩
                    cases ratios; simp at hrp; subst hrp; rfl
                  · simp only [↓reduceIte, bind_tc_ok]
                    change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
                    refine ⟨?_, by cases ratios.true_passes_legal_threshold <;> simp [hfc_pos]⟩
                    cases ratios; simp at hrp; subst hrp; rfl
                next hfc_ngt =>
                  have hfc_npos : ¬(0 < input.parent_fixed_charges.val) := by scalar_tac
                  rw [WP.spec_ok]; exact ⟨rfl, by simp [hfc_npos]⟩
              apply cda_bind_wp hcov_man_wp; intro p hp
              rcases p with ⟨ratios1, ctm⟩; dsimp only at hp ⊢
              rcases hp with ⟨hrat_eq, hctm_eq⟩
              subst hrat_eq
              rw [hte_acc] at hcte_x htc_acc
              rw [htc_acc] at hctc_x hteps_x
              rw [hov_acc] at htov_x hoeps_x
              rw [hte_acc] at hcov_spec
              have hbool_u : ∀ x : Std.U128, (decide (x > 0#u128)) = decide (0 < x.val) := by
                intro x; by_cases h : x > 0#u128
                · have hv : 0 < x.val := by scalar_tac
                  simp [h, hv]
                · have hv : ¬(0 < x.val) := by scalar_tac
                  simp [h, hv]
              have hbool_i : ∀ x : Std.I128, (decide (x > 0#i128)) = decide (0 < x.val) := by
                intro x; by_cases h : x > 0#i128
                · have hv : 0 < x.val := by scalar_tac
                  simp [h, hv]
                · have hv : ¬(0 < x.val) := by scalar_tac
                  simp [h, hv]
              split
              next hge0 =>
                have hge0_v : 0 ≤ parent.parent_reported_common_earnings.val := by scalar_tac
                change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
                refine ⟨hsh_pos, hod_pos, hon_pos, hon_le, htd_pos, hth_ge,
                  htb, hrt, hnc, hpsh_d, hpsh_c, hpsh_x, hdr_d, hdr_c, hdr_x, hlo_d, hlo_c, hlo_x,
                  hre, hrc, hcte_d, hcte_c, hcte_x, hctc_d, hctc_c, hctc_x, htov_d, htov_c, htov_x,
                  hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x, hoeps_d, hoeps_c, hoeps_x,
                  hcov_spec, hbool_u _, hbool_u _, hbool_i _, hbool_i _, hbool_i _, hctm_eq, ?_⟩
                by_cases hlt : cons.consolidated_true_common_earnings.num < 0#i128
                · have hlt_v : cons.consolidated_true_common_earnings.num.val < 0 := by scalar_tac
                  simp [hge0_v, hlt, hlt_v]
                · have hlt_v : ¬(cons.consolidated_true_common_earnings.num.val < 0) := by scalar_tac
                  simp [hge0_v, hlt, hlt_v]
              next hnge0 =>
                have hnge0_v : ¬(0 ≤ parent.parent_reported_common_earnings.val) := by scalar_tac
                change ok _ ⦃ _ ⦄; rw [WP.spec_ok]
                refine ⟨hsh_pos, hod_pos, hon_pos, hon_le, htd_pos, hth_ge,
                  htb, hrt, hnc, hpsh_d, hpsh_c, hpsh_x, hdr_d, hdr_c, hdr_x, hlo_d, hlo_c, hlo_x,
                  hre, hrc, hcte_d, hcte_c, hcte_x, hctc_d, hctc_c, hctc_x, htov_d, htov_c, htov_x,
                  hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x, hoeps_d, hoeps_c, hoeps_x,
                  hcov_spec, hbool_u _, hbool_u _, hbool_i _, hbool_i _, hbool_i _, hctm_eq, ?_⟩
                simp [hnge0_v]

private theorem cda_rat_i128_cross_eq {n1 n2 d1 d2 k g : ℤ}
    (hk : k ≠ 0) (h1 : n1 * k = g * d1) (h2 : n2 * k = g * d2) :
    n1 * d2 = n2 * d1 := by
  apply mul_right_cancel₀ hk
  calc
    n1 * d2 * k = (n1 * k) * d2 := by ring
    _ = (g * d1) * d2 := by rw [h1]
    _ = (g * d2) * d1 := by ring
    _ = (n2 * k) * d1 := by rw [← h2]
    _ = n2 * d1 * k := by ring

private theorem cda_rat_i128_le_of_cross {n1 n2 g1 g2 d1 d2 k : ℤ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hk : 0 < k)
    (h1 : n1 * k = g1 * d1) (h2 : n2 * k = g2 * d2)
    (hg : g1 ≤ g2) : n1 * d2 ≤ n2 * d1 := by
  have hdd : 0 ≤ d1 * d2 := by positivity
  have hmul : n1 * d2 * k ≤ n2 * d1 * k := by
    calc
      n1 * d2 * k = (n1 * k) * d2 := by ring
      _ = (g1 * d1) * d2 := by rw [h1]
      _ = g1 * (d1 * d2) := by ring
      _ ≤ g2 * (d1 * d2) := mul_le_mul_of_nonneg_right hg hdd
      _ = (g2 * d2) * d1 := by ring
      _ = (n2 * k) * d1 := by rw [← h2]
      _ = n2 * d1 * k := by ring
  nlinarith only [hmul, hk]

/-- Theorem 2: Exact four-way overstatement decomposition and earnings/EPS conservation.
    `total_earnings_overstatement` equals the exact sum of the four mutually
    distinct distortion channels:
    (1) `round_trip_laundered_component`,
    (2) `unpaid_declared_dividends_booked`,
    (3) `prior_surplus_draw_component` (`net_cash - max(alpha * sub_curr, 0)`), and
    (4) `concealed_sub_loss_component` (`max(-alpha * sub_curr, 0)`).
    Furthermore, `parent_reported_ebit = consolidated_true_ebit + total_earnings_overstatement`,
    `parent_reported_common_earnings = consolidated_true_common_earnings + total_earnings_overstatement`,
    and `reported_eps = consolidated_true_eps + overstatement_per_share`. -/
theorem circular_dividend_four_way_overstatement_conservation
    (input : KernelCircularDividendInput) (out : KernelCircularDividendAudit)
    (hspec : CircularDividendAuditSpec input out) :
    out.total_booked_sub_dividends.val =
      out.round_trip_laundered_component.val + out.net_cash_dividends_ex_round_trip.val +
        input.unpaid_declared_dividends_booked.val ∧
    out.total_earnings_overstatement.num.val *
        ((out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ)) =
      (((out.round_trip_laundered_component.val : ℤ) + (input.unpaid_declared_dividends_booked.val : ℤ)) *
          ((out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ)) +
        out.prior_surplus_draw_component.num.val * (out.concealed_sub_loss_component.den.val : ℤ) +
        out.concealed_sub_loss_component.num.val * (out.prior_surplus_draw_component.den.val : ℤ)) *
        (out.total_earnings_overstatement.den.val : ℤ) ∧
    out.parent_reported_ebit.val *
        ((out.consolidated_true_ebit.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ)) =
      out.consolidated_true_ebit.num.val * (out.total_earnings_overstatement.den.val : ℤ) +
      out.total_earnings_overstatement.num.val * (out.consolidated_true_ebit.den.val : ℤ) ∧
    out.parent_reported_common_earnings.val *
        ((out.consolidated_true_common_earnings.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ)) =
      out.consolidated_true_common_earnings.num.val * (out.total_earnings_overstatement.den.val : ℤ) +
      out.total_earnings_overstatement.num.val * (out.consolidated_true_common_earnings.den.val : ℤ) ∧
    out.reported_eps.num.val *
        ((out.consolidated_true_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ)) =
      (out.consolidated_true_eps.num.val * (out.overstatement_per_share.den.val : ℤ) +
       out.overstatement_per_share.num.val * (out.consolidated_true_eps.den.val : ℤ)) *
        (out.reported_eps.den.val : ℤ) := by
  rcases hspec with ⟨hsh, hod, _, _, _, _, htb, hrt, hnc, _, _, _, hdr_d, _, hdr_x, hlo_d, _, hlo_x,
    hre, hrc, hcte_d, _, hcte_x, hctc_d, _, hctc_x, htov_d, _, htov_x,
    hreps_d, _, hreps_x, hteps_d, _, hteps_x, hoeps_d, _, hoeps_x, _, _, _, _, _, _, _, _⟩
  have hpart : out.total_booked_sub_dividends.val =
      out.round_trip_laundered_component.val + out.net_cash_dividends_ex_round_trip.val +
        input.unpaid_declared_dividends_booked.val := by omega
  have hmax_id : ∀ x : ℤ, max x 0 - max (-x) 0 = x := by
    intro x; by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, max_eq_right (by omega)]; omega
    · rw [max_eq_right (by omega), max_eq_left (by omega)]; omega
  have hod_z_ne : (input.ownership_den.val : ℤ) ≠ 0 := by positivity
  have hprod_z_ne : (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) ≠ 0 := by positivity
  have hpart_z : (out.total_booked_sub_dividends.val : ℤ) =
      (out.round_trip_laundered_component.val : ℤ) + (out.net_cash_dividends_ex_round_trip.val : ℤ) +
        (input.unpaid_declared_dividends_booked.val : ℤ) := by exact_mod_cast hpart
  refine ⟨hpart, ?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hod_z_ne
    have hm := hmax_id (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))
    calc
      out.total_earnings_overstatement.num.val *
          ((out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ)) *
          (input.ownership_den.val : ℤ)
          = (out.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ)) *
              (out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ) := by ring
      _ = (((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
              input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
              (out.total_earnings_overstatement.den.val : ℤ)) *
              (out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ) := by rw [htov_x]
      _ = (((out.round_trip_laundered_component.val : ℤ) + (input.unpaid_declared_dividends_booked.val : ℤ)) *
              (input.ownership_den.val : ℤ) +
            ((out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) -
              max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) +
            max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0) *
              (out.total_earnings_overstatement.den.val : ℤ) *
              (out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ) := by
            have hlin : (out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
                input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) =
                ((out.round_trip_laundered_component.val : ℤ) + (input.unpaid_declared_dividends_booked.val : ℤ)) *
                  (input.ownership_den.val : ℤ) +
                ((out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) -
                  max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) +
                max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 := by
              nlinarith only [hpart_z, hm]
            rw [hlin]
      _ = ((out.round_trip_laundered_component.val : ℤ) + (input.unpaid_declared_dividends_booked.val : ℤ)) *
              ((out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ)) *
              (out.total_earnings_overstatement.den.val : ℤ) * (input.ownership_den.val : ℤ) +
          (((out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) -
              max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0) *
              (out.prior_surplus_draw_component.den.val : ℤ)) *
              (out.concealed_sub_loss_component.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ) +
          (max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 *
              (out.concealed_sub_loss_component.den.val : ℤ)) *
              (out.prior_surplus_draw_component.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ) := by ring
      _ = ((out.round_trip_laundered_component.val : ℤ) + (input.unpaid_declared_dividends_booked.val : ℤ)) *
              ((out.prior_surplus_draw_component.den.val : ℤ) * (out.concealed_sub_loss_component.den.val : ℤ)) *
              (out.total_earnings_overstatement.den.val : ℤ) * (input.ownership_den.val : ℤ) +
          (out.prior_surplus_draw_component.num.val * (input.ownership_den.val : ℤ)) *
              (out.concealed_sub_loss_component.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ) +
          (out.concealed_sub_loss_component.num.val * (input.ownership_den.val : ℤ)) *
              (out.prior_surplus_draw_component.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ) := by
            rw [← hdr_x, ← hlo_x]
      _ = _ := by ring
  · apply mul_right_cancel₀ hod_z_ne
    calc
      out.parent_reported_ebit.val *
          ((out.consolidated_true_ebit.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ)) *
          (input.ownership_den.val : ℤ)
          = ((input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
                input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
                (out.consolidated_true_ebit.den.val : ℤ)) * (out.total_earnings_overstatement.den.val : ℤ) +
            (((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
                input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
                (out.total_earnings_overstatement.den.val : ℤ)) * (out.consolidated_true_ebit.den.val : ℤ) := by
            rw [hre]; ring
      _ = (out.consolidated_true_ebit.num.val * (input.ownership_den.val : ℤ)) *
              (out.total_earnings_overstatement.den.val : ℤ) +
          (out.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ)) *
              (out.consolidated_true_ebit.den.val : ℤ) := by rw [← hcte_x, ← htov_x]
      _ = _ := by ring
  · apply mul_right_cancel₀ hod_z_ne
    calc
      out.parent_reported_common_earnings.val *
          ((out.consolidated_true_common_earnings.den.val : ℤ) * (out.total_earnings_overstatement.den.val : ℤ)) *
          (input.ownership_den.val : ℤ)
          = ((input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
                input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
                ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
                  (input.ownership_den.val : ℤ)) *
                (out.consolidated_true_common_earnings.den.val : ℤ)) * (out.total_earnings_overstatement.den.val : ℤ) +
            (((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
                input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
                (out.total_earnings_overstatement.den.val : ℤ)) * (out.consolidated_true_common_earnings.den.val : ℤ) := by
            rw [hrc, hre]; ring
      _ = (out.consolidated_true_common_earnings.num.val * (input.ownership_den.val : ℤ)) *
              (out.total_earnings_overstatement.den.val : ℤ) +
          (out.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ)) *
              (out.consolidated_true_common_earnings.den.val : ℤ) := by rw [← hctc_x, ← htov_x]
      _ = _ := by ring
  · apply mul_right_cancel₀ hprod_z_ne
    calc
      out.reported_eps.num.val *
          ((out.consolidated_true_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ)) *
          ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))
          = (out.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) *
              (input.ownership_den.val : ℤ) *
              (out.consolidated_true_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by ring
      _ = (out.parent_reported_common_earnings.val * (out.reported_eps.den.val : ℤ)) *
              (input.ownership_den.val : ℤ) *
              (out.consolidated_true_eps.den.val : ℤ) * (out.overstatement_per_share.den.val : ℤ) := by rw [hreps_x]
      _ = ((input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
              input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
              ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
                (input.ownership_den.val : ℤ)) * (out.consolidated_true_eps.den.val : ℤ)) *
              (out.overstatement_per_share.den.val : ℤ) * (out.reported_eps.den.val : ℤ) +
          (((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
              input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
              (out.overstatement_per_share.den.val : ℤ)) *
              (out.consolidated_true_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ) := by
            rw [hrc, hre]; ring
      _ = (out.consolidated_true_eps.num.val *
              ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
              (out.overstatement_per_share.den.val : ℤ) * (out.reported_eps.den.val : ℤ) +
          (out.overstatement_per_share.num.val *
              ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))) *
              (out.consolidated_true_eps.den.val : ℤ) * (out.reported_eps.den.val : ℤ) := by rw [← hteps_x, ← hoeps_x]
      _ = _ := by ring

/-- Theorem 3: Western Pacific (1925, Ch. 33, p. 448) circular round-trip invariance law.
    Donating `delta` from parent surplus to the subsidiary and returning `delta`
    back as a cash dividend inflates `round_trip_laundered_component`,
    `total_booked_sub_dividends`, `parent_reported_ebit`,
    `parent_reported_common_earnings`, and `total_earnings_overstatement` by
    exactly `+delta`, while leaving ALL consolidated economic fundamentals
    (`net_cash_dividends_ex_round_trip`, `parent_share_of_sub_current_earnings`,
    `prior_surplus_draw_component`, `concealed_sub_loss_component`,
    `consolidated_true_ebit`, `consolidated_true_common_earnings`,
    `consolidated_true_eps`, `true_fixed_charge_coverage`, and
    `true_passes_legal_threshold`) identically invariant. -/
theorem circular_dividend_western_pacific_round_trip_invariance_law
    (i1 i2 : KernelCircularDividendInput)
    (o1 o2 : KernelCircularDividendAudit)
    (h1 : CircularDividendAuditSpec i1 o1)
    (h2 : CircularDividendAuditSpec i2 o2)
    (delta : ℕ)
    (hse : i2.parent_standalone_ebit = i1.parent_standalone_ebit)
    (hfc : i2.parent_fixed_charges = i1.parent_fixed_charges)
    (hpf : i2.parent_preferred_dividends = i1.parent_preferred_dividends)
    (hsh : i2.parent_common_shares = i1.parent_common_shares)
    (hon : i2.ownership_num = i1.ownership_num)
    (hod : i2.ownership_den = i1.ownership_den)
    (hsub : i2.subsidiary_current_earnings = i1.subsidiary_current_earnings)
    (hunp : i2.unpaid_declared_dividends_booked = i1.unpaid_declared_dividends_booked)
    (htn : i2.coverage_threshold_num = i1.coverage_threshold_num)
    (htd : i2.coverage_threshold_den = i1.coverage_threshold_den)
    (hdon : i2.parent_surplus_donation_to_sub.val = i1.parent_surplus_donation_to_sub.val + delta)
    (hcash : i2.cash_dividends_paid_by_sub.val = i1.cash_dividends_paid_by_sub.val + delta) :
    o2.round_trip_laundered_component.val = o1.round_trip_laundered_component.val + delta ∧
    o2.total_booked_sub_dividends.val = o1.total_booked_sub_dividends.val + delta ∧
    o2.net_cash_dividends_ex_round_trip = o1.net_cash_dividends_ex_round_trip ∧
    o2.parent_reported_ebit.val = o1.parent_reported_ebit.val + (delta : ℤ) ∧
    o2.parent_reported_common_earnings.val = o1.parent_reported_common_earnings.val + (delta : ℤ) ∧
    o2.total_earnings_overstatement.num.val * (o1.total_earnings_overstatement.den.val : ℤ) =
      (o1.total_earnings_overstatement.num.val +
        (delta : ℤ) * (o1.total_earnings_overstatement.den.val : ℤ)) *
        (o2.total_earnings_overstatement.den.val : ℤ) ∧
    o2.parent_share_of_sub_current_earnings = o1.parent_share_of_sub_current_earnings ∧
    o2.prior_surplus_draw_component = o1.prior_surplus_draw_component ∧
    o2.concealed_sub_loss_component = o1.concealed_sub_loss_component ∧
    o2.consolidated_true_ebit = o1.consolidated_true_ebit ∧
    o2.consolidated_true_common_earnings = o1.consolidated_true_common_earnings ∧
    o2.consolidated_true_eps = o1.consolidated_true_eps ∧
    o2.true_fixed_charge_coverage = o1.true_fixed_charge_coverage ∧
    o2.true_passes_legal_threshold = o1.true_passes_legal_threshold ∧
    (0 < delta → o2.round_trip_laundering_detected = true) := by
  rcases h1 with ⟨hsh1, hod1, _, _, _, _, htb1, hrt1, hnc1, hpsh1_d, hpsh1_c, hpsh1_x,
    hdr1_d, hdr1_c, hdr1_x, hlo1_d, hlo1_c, hlo1_x, hre1, hrc1,
    hcte1_d, hcte1_c, hcte1_x, hctc1_d, hctc1_c, hctc1_x, _, _, htov1_x,
    _, _, _, hteps1_d, hteps1_c, hteps1_x, _, _, _, hcov1, _, _, _, _, _, _, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, htb2, hrt2, hnc2, hpsh2_d, hpsh2_c, hpsh2_x,
    hdr2_d, hdr2_c, hdr2_x, hlo2_d, hlo2_c, hlo2_x, hre2, hrc2,
    hcte2_d, hcte2_c, hcte2_x, hctc2_d, hctc2_c, hctc2_x, _, _, htov2_x,
    _, _, _, hteps2_d, hteps2_c, hteps2_x, _, _, _, hcov2, hrt_det2, _, _, _, _, _, _⟩
  simp only [hse, hfc, hpf, hsh, hon, hod, hsub, hunp, htn, htd] at htb2 hpsh2_x hdr2_x hlo2_x hre2 hrc2 hcte2_x hctc2_x htov2_x hteps2_x hcov2
  have hrt_eq : o2.round_trip_laundered_component.val = o1.round_trip_laundered_component.val + delta := by
    omega
  have htb_eq : o2.total_booked_sub_dividends.val = o1.total_booked_sub_dividends.val + delta := by
    omega
  have hnc_val : o2.net_cash_dividends_ex_round_trip.val = o1.net_cash_dividends_ex_round_trip.val := by
    omega
  have hod_z_ne : (i1.ownership_den.val : ℤ) ≠ 0 := by positivity
  have hprod_z_ne : (i1.ownership_den.val : ℤ) * (i1.parent_common_shares.val : ℤ) ≠ 0 := by positivity
  have htov_delta : o2.total_earnings_overstatement.num.val * (o1.total_earnings_overstatement.den.val : ℤ) =
      (o1.total_earnings_overstatement.num.val +
        (delta : ℤ) * (o1.total_earnings_overstatement.den.val : ℤ)) *
        (o2.total_earnings_overstatement.den.val : ℤ) := by
    have htb_z : (o2.total_booked_sub_dividends.val : ℤ) = (o1.total_booked_sub_dividends.val : ℤ) + (delta : ℤ) := by
      exact_mod_cast htb_eq
    apply mul_right_cancel₀ hod_z_ne
    calc
      o2.total_earnings_overstatement.num.val * (o1.total_earnings_overstatement.den.val : ℤ) *
          (i1.ownership_den.val : ℤ)
          = (o2.total_earnings_overstatement.num.val * (i1.ownership_den.val : ℤ)) *
              (o1.total_earnings_overstatement.den.val : ℤ) := by ring
      _ = (((o2.total_booked_sub_dividends.val : ℤ) * (i1.ownership_den.val : ℤ) -
              i1.subsidiary_current_earnings.val * (i1.ownership_num.val : ℤ)) *
              (o2.total_earnings_overstatement.den.val : ℤ)) *
              (o1.total_earnings_overstatement.den.val : ℤ) := by rw [htov2_x]
      _ = (((o1.total_booked_sub_dividends.val : ℤ) * (i1.ownership_den.val : ℤ) -
              i1.subsidiary_current_earnings.val * (i1.ownership_num.val : ℤ)) *
              (o1.total_earnings_overstatement.den.val : ℤ)) *
              (o2.total_earnings_overstatement.den.val : ℤ) +
          (delta : ℤ) * (o1.total_earnings_overstatement.den.val : ℤ) *
              (o2.total_earnings_overstatement.den.val : ℤ) * (i1.ownership_den.val : ℤ) := by
            rw [htb_z]; ring
      _ = (o1.total_earnings_overstatement.num.val * (i1.ownership_den.val : ℤ)) *
              (o2.total_earnings_overstatement.den.val : ℤ) +
          (delta : ℤ) * (o1.total_earnings_overstatement.den.val : ℤ) *
              (o2.total_earnings_overstatement.den.val : ℤ) * (i1.ownership_den.val : ℤ) := by rw [← htov1_x]
      _ = _ := by ring
  have hcte_eq : o2.consolidated_true_ebit = o1.consolidated_true_ebit :=
    cda_coprime_rat_i128_eq hcte2_d hcte1_d hcte2_c hcte1_c
      (cda_rat_i128_cross_eq hod_z_ne hcte2_x hcte1_x)
  refine ⟨hrt_eq, htb_eq, by scalar_tac, by omega, by omega, htov_delta,
    cda_coprime_rat_i128_eq hpsh2_d hpsh1_d hpsh2_c hpsh1_c
      (cda_rat_i128_cross_eq hod_z_ne hpsh2_x hpsh1_x),
    cda_coprime_rat_i128_eq hdr2_d hdr1_d hdr2_c hdr1_c
      (by rw [hnc_val] at hdr2_x; exact cda_rat_i128_cross_eq hod_z_ne hdr2_x hdr1_x),
    cda_coprime_rat_i128_eq hlo2_d hlo1_d hlo2_c hlo1_c
      (cda_rat_i128_cross_eq hod_z_ne hlo2_x hlo1_x),
    hcte_eq,
    cda_coprime_rat_i128_eq hctc2_d hctc1_d hctc2_c hctc1_c
      (cda_rat_i128_cross_eq hod_z_ne hctc2_x hctc1_x),
    cda_coprime_rat_i128_eq hteps2_d hteps1_d hteps2_c hteps1_c
      (cda_rat_i128_cross_eq hprod_z_ne hteps2_x hteps1_x),
    ?_, ?_, fun hdp => by rw [hrt_det2]; simp; omega⟩
  · by_cases hfc0 : i1.parent_fixed_charges.val = 0
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2; rw [hcov1.2.1, hcov2.2.1]
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2
      rcases hcov1 with ⟨_, tc1, _, htc1_eq, _, _, _, htc1_d, htc1_c, htc1_x, _, _⟩
      rcases hcov2 with ⟨_, tc2, _, htc2_eq, _, _, _, htc2_d, htc2_c, htc2_x, _, _⟩
      rw [htc1_eq, htc2_eq]; congr 1
      have hden_ne : (i1.ownership_den.val : ℤ) * (i1.parent_fixed_charges.val : ℤ) ≠ 0 := by
        have : 0 < i1.parent_fixed_charges.val := Nat.pos_of_ne_zero hfc0
        positivity
      exact cda_coprime_rat_i128_eq htc2_d htc1_d htc2_c htc1_c
        (cda_rat_i128_cross_eq hden_ne htc2_x htc1_x)
  · by_cases hfc0 : i1.parent_fixed_charges.val = 0
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2; rw [hcov1.2.2.2, hcov2.2.2.2, hcte_eq]
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2
      rcases hcov1 with ⟨_, _, _, _, _, _, _, _, _, _, _, htp1⟩
      rcases hcov2 with ⟨_, _, _, _, _, _, _, _, _, _, _, htp2⟩
      rw [htp1, htp2]

/-- Theorem 4: Wabash Railway / Ann Arbor Railroad (Dec. 1930, Ch. 33, p. 449, fn. 10)
    legal-list fixed-charge coverage manufacture law and unlevered immunity.
    1. When unlevered (`parent_fixed_charges = 0`), both coverage ratios are `none`
       and `coverage_threshold_manufactured = false`.
    2. `coverage_threshold_manufactured = true` if and only if fixed charges are
       strictly positive, parent reported EBIT meets the legal threshold, and
       consolidated true EBIT fails it.
    3. Whenever `coverage_threshold_manufactured = true`, parent strictly overstates
       current earnings (`total_earnings_overstatement > 0`), and reported coverage
       strictly exceeds true consolidated coverage. -/
theorem circular_dividend_wabash_legal_list_coverage_manufacture_law
    (input : KernelCircularDividendInput) (out : KernelCircularDividendAudit)
    (hspec : CircularDividendAuditSpec input out) :
    (input.parent_fixed_charges.val = 0 →
      out.reported_fixed_charge_coverage = none ∧
      out.true_fixed_charge_coverage = none ∧
      out.coverage_threshold_manufactured = false) ∧
    (out.coverage_threshold_manufactured = true ↔
      0 < input.parent_fixed_charges.val ∧
      (input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ) ≤
        out.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ) ∧
      (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
          (input.coverage_threshold_den.val : ℤ) <
        (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
          (input.coverage_threshold_num.val : ℤ)) ∧
    (out.coverage_threshold_manufactured = true →
      0 < out.total_earnings_overstatement.num.val ∧
      out.parent_overstates_current_earnings = true ∧
      ∃ rcov tcov : RationalI128,
        out.reported_fixed_charge_coverage = some rcov ∧
        out.true_fixed_charge_coverage = some tcov ∧
        tcov.num.val * (rcov.den.val : ℤ) < rcov.num.val * (tcov.den.val : ℤ)) := by
  rcases hspec with ⟨_, hod, _, _, htd, _, _, _, _, _, _, _, _, _, _, _, _, _, hre, _,
    _, _, _, _, _, _, htov_d, _, htov_x, _, _, _, _, _, _, _, _, _, hcov, _, _, _, _, hpov, hctm, _⟩
  have hiff : out.coverage_threshold_manufactured = true ↔
      0 < input.parent_fixed_charges.val ∧
      (input.parent_fixed_charges.val : ℤ) * (input.coverage_threshold_num.val : ℤ) ≤
        out.parent_reported_ebit.val * (input.coverage_threshold_den.val : ℤ) ∧
      (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
          (input.coverage_threshold_den.val : ℤ) <
        (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
          (input.coverage_threshold_num.val : ℤ) := by
    by_cases hfc0 : input.parent_fixed_charges.val = 0
    · rw [hctm, hfc0]; simp
    · have hfc_pos : 0 < input.parent_fixed_charges.val := Nat.pos_of_ne_zero hfc0
      simp only [hfc0, ↓reduceIte] at hcov
      rcases hcov with ⟨_, _, _, _, _, _, _, _, _, _, hrp, htp⟩
      rw [hctm, hrp, htp]
      simp only [hfc_pos, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, not_le, true_and]
  refine ⟨fun hfc0 => ?_, hiff, fun hman => ?_⟩
  · simp only [hfc0, ↓reduceIte] at hcov
    exact ⟨hcov.1, hcov.2.1, by rw [hctm, hfc0]; simp⟩
  · rcases hiff.mp hman with ⟨hfc_pos, hrep_ge, htrue_lt⟩
    have hfc_ne0 : input.parent_fixed_charges.val ≠ 0 := Nat.ne_of_gt hfc_pos
    simp only [hfc_ne0, ↓reduceIte] at hcov
    rcases hcov with ⟨rcov, tcov, hrc_eq, htc_eq, hrc_d, _, hrc_x, htc_d, _, htc_x, _, _⟩
    have hod_z : (0 : ℤ) < (input.ownership_den.val : ℤ) := by positivity
    have htd_z : (0 : ℤ) < (input.coverage_threshold_den.val : ℤ) := by positivity
    have htov_dz : (0 : ℤ) < (out.total_earnings_overstatement.den.val : ℤ) := by positivity
    have h1 : (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
        (input.coverage_threshold_den.val : ℤ) <
        out.parent_reported_ebit.val * (input.ownership_den.val : ℤ) *
        (input.coverage_threshold_den.val : ℤ) := by
      have hrep_scaled : (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) *
          (input.coverage_threshold_num.val : ℤ) ≤
          out.parent_reported_ebit.val * (input.ownership_den.val : ℤ) *
          (input.coverage_threshold_den.val : ℤ) := by
        have := mul_le_mul_of_nonneg_left hrep_ge (le_of_lt hod_z)
        linarith
      linarith
    have hdiff_pos : 0 < (out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) := by
      have hlt_ebit : input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
          input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) <
          out.parent_reported_ebit.val * (input.ownership_den.val : ℤ) := by
        nlinarith only [h1, htd_z]
      rw [hre] at hlt_ebit; linarith
    have hover_pos : 0 < out.total_earnings_overstatement.num.val := by
      have hrhs_pos : 0 < ((out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
          input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
          (out.total_earnings_overstatement.den.val : ℤ) := mul_pos hdiff_pos htov_dz
      nlinarith only [htov_x, hrhs_pos, hod_z]
    refine ⟨hover_pos, by rw [hpov]; simp [hover_pos], rcov, tcov, hrc_eq, htc_eq, ?_⟩
    have hden_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) := by positivity
    have hdd_pos : (0 : ℤ) < (rcov.den.val : ℤ) * (tcov.den.val : ℤ) := by positivity
    have hlt_ebit : input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
        input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) <
        out.parent_reported_ebit.val * (input.ownership_den.val : ℤ) := by
      rw [hre]; linarith
    have hmul : tcov.num.val * (rcov.den.val : ℤ) *
          ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) <
        rcov.num.val * (tcov.den.val : ℤ) *
          ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) := by
      calc
        tcov.num.val * (rcov.den.val : ℤ) *
              ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))
            = (tcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))) *
              (rcov.den.val : ℤ) := by ring
        _ = ((input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
              input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
              (tcov.den.val : ℤ)) * (rcov.den.val : ℤ) := by rw [htc_x]
        _ = (input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
              input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
              ((rcov.den.val : ℤ) * (tcov.den.val : ℤ)) := by ring
        _ < (out.parent_reported_ebit.val * (input.ownership_den.val : ℤ)) *
              ((rcov.den.val : ℤ) * (tcov.den.val : ℤ)) := mul_lt_mul_of_pos_right hlt_ebit hdd_pos
        _ = (out.parent_reported_ebit.val * (rcov.den.val : ℤ)) *
              (tcov.den.val : ℤ) * (input.ownership_den.val : ℤ) := by ring
        _ = (rcov.num.val * (input.parent_fixed_charges.val : ℤ)) *
              (tcov.den.val : ℤ) * (input.ownership_den.val : ℤ) := by rw [← hrc_x]
        _ = _ := by ring
    nlinarith only [hmul, hden_pos]

/-- Theorem 5: Erie / Northern Pacific special-dividend stripping and unconsolidated
    subsidiary-loss separation law (Ch. 33, pp. 447-449).
    1. `prior_surplus_stripping_detected = true` requires strictly positive
       non-round-trip cash dividends exceeding parent's equity in positive current
       subsidiary earnings; zero cash dividends NEVER trigger surplus stripping.
    2. `concealed_sub_loss_detected = true` holds if and only if
       `subsidiary_current_earnings < 0`.
    3. A loss-making subsidiary paying zero dividends with zero donations and zero
       unpaid declarations yields `prior_surplus_draw_component = 0`,
       `prior_surplus_stripping_detected = false`, `concealed_sub_loss_detected = true`,
       and `total_earnings_overstatement = concealed_sub_loss_component`. -/
theorem circular_dividend_erie_special_dividend_stripping_law
    (input : KernelCircularDividendInput) (out : KernelCircularDividendAudit)
    (hspec : CircularDividendAuditSpec input out) :
    (out.prior_surplus_stripping_detected = true ↔
      0 < out.net_cash_dividends_ex_round_trip.val ∧
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) <
        (out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ)) ∧
    (out.concealed_sub_loss_detected = true ↔ input.subsidiary_current_earnings.val < 0) ∧
    (input.cash_dividends_paid_by_sub.val = 0 →
     input.unpaid_declared_dividends_booked.val = 0 →
     input.subsidiary_current_earnings.val < 0 →
     out.prior_surplus_draw_component = { num := 0#i128, den := 1#u128 } ∧
     out.prior_surplus_stripping_detected = false ∧
     out.concealed_sub_loss_detected = true ∧
     out.total_earnings_overstatement = out.concealed_sub_loss_component) := by
  rcases hspec with ⟨_, hod, hon, _, _, _, htb, hrt, hnc, _, _, _, hdr_d, hdr_c, hdr_x,
    hlo_d, hlo_c, hlo_x, _, _, _, _, _, _, _, _, htov_d, htov_c, htov_x,
    _, _, _, _, _, _, _, _, _, _, _, _, hps_det, hcl_det, _, _, _⟩
  have hod_z : (0 : ℤ) < (input.ownership_den.val : ℤ) := by positivity
  have hon_z : (0 : ℤ) < (input.ownership_num.val : ℤ) := by positivity
  have hdr_dz : (0 : ℤ) < (out.prior_surplus_draw_component.den.val : ℤ) := by positivity
  have hlo_dz : (0 : ℤ) < (out.concealed_sub_loss_component.den.val : ℤ) := by positivity
  have hstrip : out.prior_surplus_stripping_detected = true ↔
      0 < out.net_cash_dividends_ex_round_trip.val ∧
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) <
        (out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) := by
    rw [hps_det, decide_eq_true_iff]
    by_cases hsub : 0 ≤ input.subsidiary_current_earnings.val
    · have hprod_nn : 0 ≤ input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) :=
        mul_nonneg hsub (le_of_lt hon_z)
      have hmax : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 =
          input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) := max_eq_left hprod_nn
      rw [hmax] at hdr_x
      constructor
      · intro hpos
        have hlt : input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) <
            (out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) := by
          nlinarith only [hpos, hdr_x, hod_z, hdr_dz]
        have hnc_pos_z : (0 : ℤ) < (out.net_cash_dividends_ex_round_trip.val : ℤ) := by
          nlinarith only [hlt, hprod_nn, hod_z]
        exact ⟨by exact_mod_cast hnc_pos_z, hlt⟩
      · intro ⟨_, hlt⟩; nlinarith only [hlt, hdr_x, hod_z, hdr_dz]
    · have hprod_neg : input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) < 0 := by
        nlinarith only [hsub, hon_z]
      have hmax : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 = 0 :=
        max_eq_right (le_of_lt hprod_neg)
      rw [hmax, sub_zero] at hdr_x
      constructor
      · intro hpos
        have hnc_pos_z : (0 : ℤ) < (out.net_cash_dividends_ex_round_trip.val : ℤ) := by
          have h1 : 0 < (out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) := by
            nlinarith only [hpos, hdr_x, hod_z, hdr_dz]
          nlinarith only [h1, hod_z]
        exact ⟨by exact_mod_cast hnc_pos_z, by nlinarith only [hprod_neg, hnc_pos_z, hod_z]⟩
      · intro ⟨hnc_pos, _⟩
        have hnc_pos_z : (0 : ℤ) < (out.net_cash_dividends_ex_round_trip.val : ℤ) := by positivity
        have h1 : 0 < (out.net_cash_dividends_ex_round_trip.val : ℤ) * (input.ownership_den.val : ℤ) :=
          mul_pos hnc_pos_z hod_z
        nlinarith only [h1, hdr_x, hod_z, hdr_dz]
  have hloss_iff : out.concealed_sub_loss_detected = true ↔ input.subsidiary_current_earnings.val < 0 := by
    rw [hcl_det, decide_eq_true_iff]
    by_cases hsub : input.subsidiary_current_earnings.val < 0
    · have hprod_pos : 0 < -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) := by
        nlinarith only [hsub, hon_z]
      have hmax : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 =
          -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) :=
        max_eq_left (le_of_lt hprod_pos)
      rw [hmax] at hlo_x
      exact ⟨fun _ => hsub, fun _ => by nlinarith only [hprod_pos, hlo_x, hod_z, hlo_dz]⟩
    · have hprod_le : -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) ≤ 0 := by
        nlinarith only [hsub, hon_z]
      have hmax : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 = 0 :=
        max_eq_right hprod_le
      rw [hmax, zero_mul] at hlo_x
      exact ⟨fun h => by nlinarith only [h, hlo_x, hod_z], fun h => absurd h hsub⟩
  refine ⟨hstrip, hloss_iff, fun hcash0 hunp0 hsub_neg => ?_⟩
  have hnc0 : out.net_cash_dividends_ex_round_trip.val = 0 := by omega
  have htb0 : out.total_booked_sub_dividends.val = 0 := by omega
  have hmax1 : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 = 0 :=
    max_eq_right (by nlinarith only [hsub_neg, hon_z])
  have hmax2 : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 =
      -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) :=
    max_eq_left (by nlinarith only [hsub_neg, hon_z])
  rw [hnc0, hmax1] at hdr_x; simp at hdr_x
  have hdraw_eq : out.prior_surplus_draw_component = { num := 0#i128, den := 1#u128 } := by
    have hnum0 : out.prior_surplus_draw_component.num.val = 0 := by
      rcases hdr_x with h | h; exact h; omega
    have h0i : (0#i128).val = 0 := by scalar_tac
    have h1u : (1#u128).val = 1 := by scalar_tac
    exact cda_coprime_rat_i128_eq hdr_d (by rw [h1u]; omega) hdr_c (by simp [h0i, h1u]) (by simp [hnum0, h0i])
  have hod_z_ne : (input.ownership_den.val : ℤ) ≠ 0 := ne_of_gt hod_z
  rw [htb0] at htov_x; rw [hmax2] at hlo_x
  have htov_x' : out.total_earnings_overstatement.num.val * (input.ownership_den.val : ℤ) =
      -(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) *
        (out.total_earnings_overstatement.den.val : ℤ) := by simpa using htov_x
  refine ⟨hdraw_eq, by rw [hps_det, hdraw_eq]; simp, hloss_iff.mpr hsub_neg,
    cda_coprime_rat_i128_eq htov_d hlo_d htov_c hlo_c
      (cda_rat_i128_cross_eq hod_z_ne htov_x' hlo_x)⟩

/-- Theorem 6: Masked consolidated deficit law.
    `masked_consolidated_deficit = true` if and only if parent reported common
    earnings are non-negative while consolidated true common earnings are strictly
    negative. Whenever a deficit is masked, parent strictly overstates current
    earnings (`parent_overstates_current_earnings = true`), `reported_eps ≥ 0`,
    and `consolidated_true_eps < 0`. -/
theorem circular_dividend_masked_consolidated_deficit_law
    (input : KernelCircularDividendInput) (out : KernelCircularDividendAudit)
    (hspec : CircularDividendAuditSpec input out) :
    (out.masked_consolidated_deficit = true ↔
      0 ≤ out.parent_reported_common_earnings.val ∧
      out.consolidated_true_common_earnings.num.val < 0) ∧
    (out.masked_consolidated_deficit = true →
      0 < out.total_earnings_overstatement.num.val ∧
      out.parent_overstates_current_earnings = true ∧
      0 ≤ out.reported_eps.num.val ∧
      out.consolidated_true_eps.num.val < 0) := by
  rcases hspec with ⟨hsh, hod, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hre, hrc,
    _, _, _, hctc_d, _, hctc_x, htov_d, _, htov_x,
    hreps_d, _, hreps_x, hteps_d, _, hteps_x, _, _, _, _, _, _, _, _, hpov, _, hmask⟩
  have hiff : out.masked_consolidated_deficit = true ↔
      0 ≤ out.parent_reported_common_earnings.val ∧
      out.consolidated_true_common_earnings.num.val < 0 := by
    rw [hmask, decide_eq_true_iff]
  refine ⟨hiff, fun hm => ?_⟩
  rcases hiff.mp hm with ⟨hrep_nn, htrue_neg⟩
  have hod_z : (0 : ℤ) < (input.ownership_den.val : ℤ) := by positivity
  have hsh_z : (0 : ℤ) < (input.parent_common_shares.val : ℤ) := by positivity
  have hctc_dz : (0 : ℤ) < (out.consolidated_true_common_earnings.den.val : ℤ) := by positivity
  have htov_dz : (0 : ℤ) < (out.total_earnings_overstatement.den.val : ℤ) := by positivity
  have hreps_dz : (0 : ℤ) < (out.reported_eps.den.val : ℤ) := by positivity
  have hteps_dz : (0 : ℤ) < (out.consolidated_true_eps.den.val : ℤ) := by positivity
  have htc_neg : input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
      ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) < 0 := by
    nlinarith only [hctc_x, htrue_neg, hod_z, hctc_dz]
  have hrep_scaled : 0 ≤ out.parent_reported_common_earnings.val * (input.ownership_den.val : ℤ) :=
    mul_nonneg hrep_nn (le_of_lt hod_z)
  have hdiff_pos : 0 < (out.total_booked_sub_dividends.val : ℤ) * (input.ownership_den.val : ℤ) -
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) := by
    rw [hrc, hre] at hrep_scaled; linarith
  have hover_pos : 0 < out.total_earnings_overstatement.num.val := by
    nlinarith only [htov_x, hdiff_pos, hod_z, htov_dz]
  refine ⟨hover_pos, by rw [hpov]; simp [hover_pos], ?_, ?_⟩
  · nlinarith only [hreps_x, hrep_nn, hsh_z, hreps_dz]
  · have hprod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) :=
      mul_pos hod_z hsh_z
    nlinarith only [hteps_x, htc_neg, hprod_pos, hteps_dz]

/-- Theorem 7: Clean full-payout exact match.
    When there is no surplus donation, no unpaid declared dividend, non-negative
    subsidiary current earnings, and cash dividends exactly equal parent's
    ownership share of subsidiary current earnings, all distortion components
    vanish identically, consolidated earnings, EPS, and fixed-charge coverage
    match parent reported figures, and every artifice/distortion flag is `false`. -/
theorem circular_dividend_clean_full_payout_exact_match
    (input : KernelCircularDividendInput) (out : KernelCircularDividendAudit)
    (hspec : CircularDividendAuditSpec input out)
    (hdon0 : input.parent_surplus_donation_to_sub.val = 0)
    (hunp0 : input.unpaid_declared_dividends_booked.val = 0)
    (hsub_nn : 0 ≤ input.subsidiary_current_earnings.val)
    (hfull : (input.cash_dividends_paid_by_sub.val : ℤ) * (input.ownership_den.val : ℤ) =
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) :
    out.round_trip_laundered_component.val = 0 ∧
    out.prior_surplus_draw_component = { num := 0#i128, den := 1#u128 } ∧
    out.concealed_sub_loss_component = { num := 0#i128, den := 1#u128 } ∧
    out.total_earnings_overstatement = { num := 0#i128, den := 1#u128 } ∧
    out.overstatement_per_share = { num := 0#i128, den := 1#u128 } ∧
    out.consolidated_true_ebit = { num := out.parent_reported_ebit, den := 1#u128 } ∧
    out.consolidated_true_common_earnings =
      { num := out.parent_reported_common_earnings, den := 1#u128 } ∧
    out.consolidated_true_eps = out.reported_eps ∧
    out.true_fixed_charge_coverage = out.reported_fixed_charge_coverage ∧
    out.round_trip_laundering_detected = false ∧
    out.unpaid_dividend_booking_detected = false ∧
    out.prior_surplus_stripping_detected = false ∧
    out.concealed_sub_loss_detected = false ∧
    out.parent_overstates_current_earnings = false ∧
    out.coverage_threshold_manufactured = false ∧
    out.masked_consolidated_deficit = false := by
  rcases hspec with ⟨hsh, hod, hon, _, htd, _, htb, hrt, hnc, _, _, _, hdr_d, hdr_c, hdr_x,
    hlo_d, hlo_c, hlo_x, hre, hrc, hcte_d, hcte_c, hcte_x, hctc_d, hctc_c, hctc_x,
    htov_d, htov_c, htov_x, hreps_d, hreps_c, hreps_x, hteps_d, hteps_c, hteps_x,
    hoeps_d, hoeps_c, hoeps_x, hcov, hrt_det, hunp_det, hps_det, hcl_det, hpov, hctm, hmask⟩
  have hrt0 : out.round_trip_laundered_component.val = 0 := by omega
  have hnc_eq : out.net_cash_dividends_ex_round_trip.val = input.cash_dividends_paid_by_sub.val := by omega
  have htb_eq : out.total_booked_sub_dividends.val = input.cash_dividends_paid_by_sub.val := by omega
  have h0i : (0#i128).val = 0 := by scalar_tac
  have h1u : (1#u128).val = 1 := by scalar_tac
  have hcop01 : Nat.Coprime (0#i128).val.natAbs (1#u128).val := by simp [h0i, h1u]
  have hod_z : (0 : ℤ) < (input.ownership_den.val : ℤ) := by positivity
  have hon_z : (0 : ℤ) < (input.ownership_num.val : ℤ) := by positivity
  have hod_ne : (input.ownership_den.val : ℤ) ≠ 0 := ne_of_gt hod_z
  have hprod_pos : (0 : ℤ) < (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) := by positivity
  have hprod_ne : (input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ) ≠ 0 := ne_of_gt hprod_pos
  have hmax1 : max (input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ)) 0 =
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) :=
    max_eq_left (mul_nonneg hsub_nn (le_of_lt hon_z))
  have hmax2 : max (-(input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ))) 0 = 0 :=
    max_eq_right (by have := mul_nonneg hsub_nn (le_of_lt hon_z); linarith)
  have hdraw0 : out.prior_surplus_draw_component = { num := 0#i128, den := 1#u128 } := by
    rw [hnc_eq, hmax1, hfull] at hdr_x; simp at hdr_x
    have hnum0 : out.prior_surplus_draw_component.num.val = 0 := by
      rcases hdr_x with h | h; exact h; omega
    exact cda_coprime_rat_i128_eq hdr_d (by rw [h1u]; omega) hdr_c hcop01 (by simp [hnum0, h0i])
  have hloss0 : out.concealed_sub_loss_component = { num := 0#i128, den := 1#u128 } := by
    rw [hmax2] at hlo_x; simp at hlo_x
    have hnum0 : out.concealed_sub_loss_component.num.val = 0 := by
      rcases hlo_x with h | h; exact h; omega
    exact cda_coprime_rat_i128_eq hlo_d (by rw [h1u]; omega) hlo_c hcop01 (by simp [hnum0, h0i])
  have hover0 : out.total_earnings_overstatement = { num := 0#i128, den := 1#u128 } := by
    rw [htb_eq, hfull] at htov_x; simp at htov_x
    have hnum0 : out.total_earnings_overstatement.num.val = 0 := by
      rcases htov_x with h | h; exact h; omega
    exact cda_coprime_rat_i128_eq htov_d (by rw [h1u]; omega) htov_c hcop01 (by simp [hnum0, h0i])
  have hoeps0 : out.overstatement_per_share = { num := 0#i128, den := 1#u128 } := by
    rw [htb_eq, hfull] at hoeps_x; simp at hoeps_x
    have hnum0 : out.overstatement_per_share.num.val = 0 := by
      rcases hoeps_x with h | h | h; exact h; omega; omega
    exact cda_coprime_rat_i128_eq hoeps_d (by rw [h1u]; omega) hoeps_c hcop01 (by simp [hnum0, h0i])
  have hte_eq : input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) =
      out.parent_reported_ebit.val * (input.ownership_den.val : ℤ) := by
    rw [hre, htb_eq]; linarith
  have htc_eq : input.parent_standalone_ebit.val * (input.ownership_den.val : ℤ) +
      input.subsidiary_current_earnings.val * (input.ownership_num.val : ℤ) -
      ((input.parent_fixed_charges.val : ℤ) + (input.parent_preferred_dividends.val : ℤ)) *
        (input.ownership_den.val : ℤ) =
      out.parent_reported_common_earnings.val * (input.ownership_den.val : ℤ) := by
    rw [hrc, hte_eq]; ring
  have hcte_eq : out.consolidated_true_ebit = { num := out.parent_reported_ebit, den := 1#u128 } := by
    have hcross : out.consolidated_true_ebit.num.val * (1#u128).val =
        out.parent_reported_ebit.val * (out.consolidated_true_ebit.den.val : ℤ) := by
      apply mul_right_cancel₀ hod_ne
      rw [h1u]; push_cast; rw [mul_one, hcte_x, hte_eq]; ring
    exact cda_coprime_rat_i128_eq hcte_d (by rw [h1u]; omega) hcte_c (by simp [h1u]) hcross
  have hctc_eq : out.consolidated_true_common_earnings =
      { num := out.parent_reported_common_earnings, den := 1#u128 } := by
    have hcross : out.consolidated_true_common_earnings.num.val * (1#u128).val =
        out.parent_reported_common_earnings.val * (out.consolidated_true_common_earnings.den.val : ℤ) := by
      apply mul_right_cancel₀ hod_ne
      rw [h1u]; push_cast; rw [mul_one, hctc_x, htc_eq]; ring
    exact cda_coprime_rat_i128_eq hctc_d (by rw [h1u]; omega) hctc_c (by simp [h1u]) hcross
  have hteps_eq : out.consolidated_true_eps = out.reported_eps := by
    have hreps_x' : out.reported_eps.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ)) =
        (out.parent_reported_common_earnings.val * (input.ownership_den.val : ℤ)) * (out.reported_eps.den.val : ℤ) := by
      calc
        out.reported_eps.num.val * ((input.ownership_den.val : ℤ) * (input.parent_common_shares.val : ℤ))
            = (out.reported_eps.num.val * (input.parent_common_shares.val : ℤ)) * (input.ownership_den.val : ℤ) := by ring
        _ = (out.parent_reported_common_earnings.val * (out.reported_eps.den.val : ℤ)) * (input.ownership_den.val : ℤ) := by rw [hreps_x]
        _ = _ := by ring
    rw [htc_eq] at hteps_x
    exact cda_coprime_rat_i128_eq hteps_d hreps_d hteps_c hreps_c
      (cda_rat_i128_cross_eq hprod_ne hteps_x hreps_x')
  have hcov_eq : out.true_fixed_charge_coverage = out.reported_fixed_charge_coverage ∧
      out.coverage_threshold_manufactured = false := by
    by_cases hfc0 : input.parent_fixed_charges.val = 0
    · simp only [hfc0, ↓reduceIte] at hcov
      exact ⟨by rw [hcov.1, hcov.2.1], by rw [hctm, hfc0]; simp⟩
    · simp only [hfc0, ↓reduceIte] at hcov
      rcases hcov with ⟨rcov, tcov, hrc_eq, htc_eq', hrc_d, hrc_c, hrc_x, htc_d, htc_c, htc_x, hrp, htp⟩
      have hfc_pos : 0 < input.parent_fixed_charges.val := Nat.pos_of_ne_zero hfc0
      have hden_ne : (input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ) ≠ 0 := by positivity
      have hrc_x' : rcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ)) =
          (out.parent_reported_ebit.val * (input.ownership_den.val : ℤ)) * (rcov.den.val : ℤ) := by
        calc
          rcov.num.val * ((input.ownership_den.val : ℤ) * (input.parent_fixed_charges.val : ℤ))
              = (rcov.num.val * (input.parent_fixed_charges.val : ℤ)) * (input.ownership_den.val : ℤ) := by ring
          _ = (out.parent_reported_ebit.val * (rcov.den.val : ℤ)) * (input.ownership_den.val : ℤ) := by rw [hrc_x]
          _ = _ := by ring
      rw [hte_eq] at htc_x
      have htc_rc : tcov = rcov :=
        cda_coprime_rat_i128_eq htc_d hrc_d htc_c hrc_c
          (cda_rat_i128_cross_eq hden_ne htc_x hrc_x')
      have hrp_eq_tp : out.reported_passes_legal_threshold = out.true_passes_legal_threshold := by
        rw [hrp, htp, hte_eq]; apply decide_eq_decide.mpr
        constructor <;> intro h <;> nlinarith only [h, hod_z]
      refine ⟨by rw [hrc_eq, htc_eq', htc_rc], ?_⟩
      rw [hctm, hrp_eq_tp]; cases out.true_passes_legal_threshold <;> simp
  refine ⟨hrt0, hdraw0, hloss0, hover0, hoeps0, hcte_eq, hctc_eq, hteps_eq, hcov_eq.1,
    by rw [hrt_det, hrt0]; simp, by rw [hunp_det, hunp0]; simp, by rw [hps_det, hdraw0]; simp,
    by rw [hcl_det, hloss0]; simp, by rw [hpov, hover0]; simp, hcov_eq.2, ?_⟩
  rw [hmask, hctc_eq]; simp

/-- Theorem 8: Dividend-booking and unpaid-declaration monotonicity.
    Holding standalone EBIT, fixed charges, preferred dividends, share count,
    ownership fraction, subsidiary current earnings, and coverage threshold fixed,
    raising cash dividends or unpaid declared dividends weakly increases
    `total_booked_sub_dividends`, `parent_reported_ebit`,
    `parent_reported_common_earnings`, `total_earnings_overstatement`,
    `reported_eps`, and `overstatement_per_share`, while leaving all
    consolidated true metrics identically unchanged. -/
theorem circular_dividend_laundering_and_unpaid_monotonicity
    (i1 i2 : KernelCircularDividendInput)
    (o1 o2 : KernelCircularDividendAudit)
    (h1 : CircularDividendAuditSpec i1 o1)
    (h2 : CircularDividendAuditSpec i2 o2)
    (hse : i2.parent_standalone_ebit = i1.parent_standalone_ebit)
    (hfc : i2.parent_fixed_charges = i1.parent_fixed_charges)
    (hpf : i2.parent_preferred_dividends = i1.parent_preferred_dividends)
    (hsh : i2.parent_common_shares = i1.parent_common_shares)
    (hon : i2.ownership_num = i1.ownership_num)
    (hod : i2.ownership_den = i1.ownership_den)
    (hsub : i2.subsidiary_current_earnings = i1.subsidiary_current_earnings)
    (htn : i2.coverage_threshold_num = i1.coverage_threshold_num)
    (htd : i2.coverage_threshold_den = i1.coverage_threshold_den)
    (hcash_le : i1.cash_dividends_paid_by_sub.val ≤ i2.cash_dividends_paid_by_sub.val)
    (hunp_le : i1.unpaid_declared_dividends_booked.val ≤ i2.unpaid_declared_dividends_booked.val) :
    o1.total_booked_sub_dividends.val ≤ o2.total_booked_sub_dividends.val ∧
    o1.parent_reported_ebit.val ≤ o2.parent_reported_ebit.val ∧
    o1.parent_reported_common_earnings.val ≤ o2.parent_reported_common_earnings.val ∧
    o1.total_earnings_overstatement.num.val * (o2.total_earnings_overstatement.den.val : ℤ) ≤
      o2.total_earnings_overstatement.num.val * (o1.total_earnings_overstatement.den.val : ℤ) ∧
    o1.reported_eps.num.val * (o2.reported_eps.den.val : ℤ) ≤
      o2.reported_eps.num.val * (o1.reported_eps.den.val : ℤ) ∧
    o1.overstatement_per_share.num.val * (o2.overstatement_per_share.den.val : ℤ) ≤
      o2.overstatement_per_share.num.val * (o1.overstatement_per_share.den.val : ℤ) ∧
    o2.consolidated_true_ebit = o1.consolidated_true_ebit ∧
    o2.consolidated_true_common_earnings = o1.consolidated_true_common_earnings ∧
    o2.consolidated_true_eps = o1.consolidated_true_eps ∧
    o2.true_fixed_charge_coverage = o1.true_fixed_charge_coverage := by
  rcases h1 with ⟨hsh1, hod1, _, _, _, _, htb1, _, _, _, _, _, _, _, _, _, _, _, hre1, hrc1,
    hcte1_d, hcte1_c, hcte1_x, hctc1_d, hctc1_c, hctc1_x, htov1_d, _, htov1_x,
    hreps1_d, _, hreps1_x, hteps1_d, hteps1_c, hteps1_x, hoeps1_d, _, hoeps1_x,
    hcov1, _, _, _, _, _, _, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, htb2, _, _, _, _, _, _, _, _, _, _, _, hre2, hrc2,
    hcte2_d, hcte2_c, hcte2_x, hctc2_d, hctc2_c, hctc2_x, htov2_d, _, htov2_x,
    hreps2_d, _, hreps2_x, hteps2_d, hteps2_c, hteps2_x, hoeps2_d, _, hoeps2_x,
    hcov2, _, _, _, _, _, _, _⟩
  simp only [hse, hfc, hpf, hsh, hon, hod, hsub, htn, htd] at hre2 hrc2 hcte2_x hctc2_x htov2_x hreps2_x hteps2_x hoeps2_x hcov2
  have htb_le : o1.total_booked_sub_dividends.val ≤ o2.total_booked_sub_dividends.val := by omega
  have htb_le_z : (o1.total_booked_sub_dividends.val : ℤ) ≤ (o2.total_booked_sub_dividends.val : ℤ) := by
    exact_mod_cast htb_le
  have hod_z : (0 : ℤ) < (i1.ownership_den.val : ℤ) := by positivity
  have hsh_z : (0 : ℤ) < (i1.parent_common_shares.val : ℤ) := by positivity
  have hod_z_ne : (i1.ownership_den.val : ℤ) ≠ 0 := ne_of_gt hod_z
  have hprod_pos : (0 : ℤ) < (i1.ownership_den.val : ℤ) * (i1.parent_common_shares.val : ℤ) :=
    mul_pos hod_z hsh_z
  have hprod_ne : (i1.ownership_den.val : ℤ) * (i1.parent_common_shares.val : ℤ) ≠ 0 := ne_of_gt hprod_pos
  have hov_le : (o1.total_booked_sub_dividends.val : ℤ) * (i1.ownership_den.val : ℤ) -
        i1.subsidiary_current_earnings.val * (i1.ownership_num.val : ℤ) ≤
      (o2.total_booked_sub_dividends.val : ℤ) * (i1.ownership_den.val : ℤ) -
        i1.subsidiary_current_earnings.val * (i1.ownership_num.val : ℤ) := by
    have := mul_le_mul_of_nonneg_right htb_le_z (le_of_lt hod_z); linarith
  refine ⟨htb_le, by omega, by omega, ?_, ?_, ?_,
    cda_coprime_rat_i128_eq hcte2_d hcte1_d hcte2_c hcte1_c
      (cda_rat_i128_cross_eq hod_z_ne hcte2_x hcte1_x),
    cda_coprime_rat_i128_eq hctc2_d hctc1_d hctc2_c hctc1_c
      (cda_rat_i128_cross_eq hod_z_ne hctc2_x hctc1_x),
    cda_coprime_rat_i128_eq hteps2_d hteps1_d hteps2_c hteps1_c
      (cda_rat_i128_cross_eq hprod_ne hteps2_x hteps1_x), ?_⟩
  · exact cda_rat_i128_le_of_cross (by positivity) (by positivity) hod_z htov1_x htov2_x hov_le
  · exact cda_rat_i128_le_of_cross (by positivity) (by positivity) hsh_z hreps1_x hreps2_x (by omega)
  · exact cda_rat_i128_le_of_cross (by positivity) (by positivity) hprod_pos hoeps1_x hoeps2_x hov_le
  · by_cases hfc0 : i1.parent_fixed_charges.val = 0
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2; rw [hcov1.2.1, hcov2.2.1]
    · simp only [hfc0, ↓reduceIte] at hcov1 hcov2
      rcases hcov1 with ⟨_, tc1, _, htc1_eq, _, _, _, htc1_d, htc1_c, htc1_x, _, _⟩
      rcases hcov2 with ⟨_, tc2, _, htc2_eq, _, _, _, htc2_d, htc2_c, htc2_x, _, _⟩
      rw [htc1_eq, htc2_eq]; congr 1
      have hden_ne : (i1.ownership_den.val : ℤ) * (i1.parent_fixed_charges.val : ℤ) ≠ 0 := by
        have : 0 < i1.parent_fixed_charges.val := Nat.pos_of_ne_zero hfc0
        positivity
      exact cda_coprime_rat_i128_eq htc2_d htc1_d htc2_c htc1_c
        (cda_rat_i128_cross_eq hden_ne htc2_x htc1_x)

end SecurityAnalysis
