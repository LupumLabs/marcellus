/-
  Machine-checked proofs of Graham and Dodd's "Rule of Maximum Valuation for
  Senior Issues" on a communized basis, unpaid dividend-arrears illusion,
  zero-sum enterprise conservation, American Zinc arrears-common anti-synergy,
  common-stock carveout dominance, and NCAV par-coverage floor (Graham and Dodd,
  Security Analysis, Ch. 26, pp. 328-336: American Zinc Preferred, American
  Hide and Leather Preferred, Crucible Steel 5s, Belding, Heminway 6s).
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
open SecurityAnalysis.Generated.senior_maximum_valuation

namespace SecurityAnalysis

/-- Exact natural-number value of a 384-bit unsigned integer `hi * 2^256 + mid * 2^128 + lo`. -/
def u384Val (u : senior_maximum_valuation.U384) : ℕ :=
  u.hi.val * (2 ^ 256) + u.mid.val * (2 ^ 128) + u.lo.val

private theorem sm_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem sm_mono_wp {α : Type} {m : Result α} {P Q : α → Prop}
    (hm : m ⦃ x => P x ⦄) (himp : ∀ x, P x → Q x) : m ⦃ x => Q x ⦄ := by
  obtain ⟨x, hx_eq, hx_p⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]; exact himp x hx_p

private theorem sm_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem sm_i128_ge_zero_iff (x : Std.I128) :
    (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor <;> (intro h; scalar_tac)

private theorem sm_i128_lt_zero_iff (x : Std.I128) :
    (x < 0#i128) ↔ x.val < 0 := by
  constructor <;> (intro h; scalar_tac)

private theorem sm_u128_ge_iff (a b : Std.U128) :
    decide (a >= b) = true ↔ b.val ≤ a.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem sm_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem sm_u128_rem_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a % b) ⦃ z => z.val = a.val % b.val ⦄ :=
  UScalar.rem_spec (x := a) (y := b) h

private theorem sm_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem sm_u128_add_wp (a b : Std.U128) (h : a.val + b.val ≤ UScalar.max UScalarTy.U128) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem sm_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem sm_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem sm_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem sm_cmp_u256_spec (a b : U256) :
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

private theorem sm_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem sm_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem sm_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem sm_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    senior_maximum_valuation.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ∧
      (0 ≤ v.val → u256Val acc.neg = 0 ∧ u256Val acc.pos = v.val.natAbs * f.val) ∧
      (v.val < 0 → u256Val acc.pos = 0 ∧ u256Val acc.neg = v.val.natAbs * f.val) ⦄ := by
  unfold senior_maximum_valuation.scale_i128_acc
  apply sm_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  apply sm_bind_wp (sm_mul_u128_wide_spec mag f); intro u hu
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_nn : 0 ≤ v.val := (sm_i128_ge_zero_iff v).mp hge
    have hmag_z : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nn]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu, sm_zero_u256_val]; push_cast; rw [hmag_z, sub_zero]
    · intro _; exact ⟨sm_zero_u256_val, by rw [hu, hmag]⟩
    · intro hlt; omega
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have : ¬ (0 ≤ v.val) := fun h => hge ((sm_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_z : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu, sm_zero_u256_val]; push_cast; rw [hmag_z]; ring
    · intro hnn; omega
    · intro _; exact ⟨sm_zero_u256_val, by rw [hu, hmag]⟩

private theorem sm_add_u128_with_carry_spec (a b : Std.U128) :
    senior_maximum_valuation.add_u128_with_carry a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.2.val * (2 ^ 128) + p.1.val = a.val + b.val ⦄ := by
  unfold senior_maximum_valuation.add_u128_with_carry
  have hmax_val : core.num.U128.MAX.val = 2 ^ 128 - 1 := by decide
  have ha_le : a.val ≤ core.num.U128.MAX.val := by scalar_tac
  apply sm_bind_wp (sm_u128_sub_wp core.num.U128.MAX a ha_le); intro headroom hhead
  by_cases hle : b <= headroom
  · simp only [hle, ↓reduceIte]
    have hsum_le : a.val + b.val ≤ UScalar.max UScalarTy.U128 := by
      have hb_le : b.val ≤ headroom.val := by scalar_tac
      scalar_tac
    apply sm_bind_wp (sm_u128_add_wp a b hsum_le); intro s hs
    simp only [WP.spec_ok]
    refine ⟨by decide, ?_⟩
    have hz : (0#u128).val = 0 := by decide
    rw [hz, hs]; omega
  · simp only [hle, ↓reduceIte]
    have hgt : headroom.val < b.val := by scalar_tac
    apply sm_bind_wp (sm_u128_sub_wp b headroom (by omega)); intro i hi
    have hi_pos : (1#u128).val ≤ i.val := by
      have h1 : (1#u128).val = 1 := by decide
      omega
    apply sm_bind_wp (sm_u128_sub_wp i 1#u128 hi_pos); intro i1 hi1
    simp only [WP.spec_ok]
    have h1 : (1#u128).val = 1 := by decide
    refine ⟨by rw [h1], ?_⟩
    rw [h1, hi1, hi, hhead, hmax_val]
    have h2 : (1 : ℕ) * 2 ^ 128 = 2 ^ 128 := by ring
    omega

private theorem sm_add_u256_to_u384_spec (a b : U256) :
    senior_maximum_valuation.add_u256_to_u384 a b ⦃ u =>
      u384Val u = u256Val a + u256Val b ⦄ := by
  unfold senior_maximum_valuation.add_u256_to_u384
  apply sm_bind_wp (sm_add_u128_with_carry_spec a.lo b.lo); intro p1 hp1
  rcases p1 with ⟨lo, c1⟩; dsimp only at hp1 ⊢
  apply sm_bind_wp (sm_add_u128_with_carry_spec a.hi b.hi); intro p2 hp2
  rcases p2 with ⟨m0, c2⟩; dsimp only at hp2 ⊢
  apply sm_bind_wp (sm_add_u128_with_carry_spec m0 c1); intro p3 hp3
  rcases p3 with ⟨mid, c3⟩; dsimp only at hp3 ⊢
  have hsum_c : c2.val + c3.val ≤ UScalar.max UScalarTy.U128 := by
    scalar_tac
  apply sm_bind_wp (sm_u128_add_wp c2 c3 hsum_c); intro hi hhi
  simp only [WP.spec_ok]
  unfold u384Val u256Val
  rw [hhi]
  have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
  rw [hp256]
  nlinarith [hp1.2, hp2.2, hp3.2]

private theorem sm_mul_u256_u128_spec (a : U256) (b : Std.U128) :
    senior_maximum_valuation.mul_u256_u128 a b ⦃ opt =>
      match opt with
      | none => True
      | some u => u384Val u = u256Val a * b.val ⦄ := by
  unfold senior_maximum_valuation.mul_u256_u128
  apply sm_bind_wp (sm_mul_u128_wide_spec a.lo b); intro p0 hp0
  apply sm_bind_wp (sm_mul_u128_wide_spec a.hi b); intro p1 hp1
  apply sm_bind_wp (sm_add_u128_with_carry_spec p1.lo p0.hi); intro pm hpm
  rcases pm with ⟨mid, carry⟩; dsimp only at hpm ⊢
  apply sm_bind_wp (sm_checked_add_wp p1.hi carry); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some hi =>
    simp only [WP.spec_ok]
    unfold u384Val; unfold u256Val at hp0 hp1 ⊢
    rw [ho]
    have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
    rw [hp256]
    nlinarith [hp0, hp1, hpm.2]

private theorem sm_cmp_u384_spec (a b : senior_maximum_valuation.U384) :
    senior_maximum_valuation.cmp_u384 a b ⦃ ord =>
      match ord with
      | RatioOrdering.Less => u384Val a < u384Val b
      | RatioOrdering.Equal => u384Val a = u384Val b
      | RatioOrdering.Greater => u384Val b < u384Val a ⦄ := by
  unfold senior_maximum_valuation.cmp_u384
  have hbound : ∀ x : Std.U128, x.val < 2 ^ 128 := fun x => by
    have hle : x.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
    have hmax : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
    omega
  have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
  have ha_mid := hbound a.mid; have ha_lo := hbound a.lo
  have hb_mid := hbound b.mid; have hb_lo := hbound b.lo
  by_cases h1 : a.hi < b.hi
  · simp only [h1, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : a.hi.val < b.hi.val := by scalar_tac
    rw [hp256]; nlinarith
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.hi > b.hi
    · simp only [h2, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : b.hi.val < a.hi.val := by scalar_tac
      rw [hp256]; nlinarith
    · simp only [h2, ↓reduceIte]
      have hhi : a.hi.val = b.hi.val := by scalar_tac
      by_cases h3 : a.mid < b.mid
      · simp only [h3, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : a.mid.val < b.mid.val := by scalar_tac
        rw [hhi]; nlinarith
      · simp only [h3, ↓reduceIte]
        by_cases h4 : a.mid > b.mid
        · simp only [h4, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : b.mid.val < a.mid.val := by scalar_tac
          rw [hhi]; nlinarith
        · simp only [h4, ↓reduceIte]
          have hmid : a.mid.val = b.mid.val := by scalar_tac
          by_cases h5 : a.lo < b.lo
          · simp only [h5, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : a.lo.val < b.lo.val := by scalar_tac
            rw [hhi, hmid]; omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : a.lo > b.lo
            · simp only [h6, ↓reduceIte, WP.spec_ok]; unfold u384Val; have : b.lo.val < a.lo.val := by scalar_tac
              rw [hhi, hmid]; omega
            · simp only [h6, ↓reduceIte, WP.spec_ok]; unfold u384Val; have hlo : a.lo.val = b.lo.val := by scalar_tac
              rw [hhi, hmid, hlo]

private theorem sm_div_rem_u384_by_u128_spec (a : senior_maximum_valuation.U384) (d : Std.U128) :
    senior_maximum_valuation.div_rem_u384_by_u128 a d ⦃ opt =>
      match opt with
      | none => True
      | some (q, r) => 0 < d.val ∧ r.val < d.val ∧ u384Val q * d.val + r.val = u384Val a ⦄ := by
  unfold senior_maximum_valuation.div_rem_u384_by_u128
  by_cases hd : d = 0#u128
  · simp only [hd, ↓reduceIte, WP.spec_ok]
  · simp only [hd, ↓reduceIte]
    have hd_pos : 0 < d.val := sm_u128_pos hd
    have hd_ne : d.val ≠ 0 := Nat.ne_of_gt hd_pos
    apply sm_bind_wp (sm_u128_div_wp a.hi d hd_ne); intro q_hi hq_hi
    apply sm_bind_wp (sm_u128_rem_wp a.hi d hd_ne); intro r_hi hr_hi
    apply sm_bind_wp (div_rem_u256_by_u128_spec { hi := r_hi, lo := a.mid } d); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some p =>
      rcases p with ⟨q_mid, r_mid⟩; dsimp only at ho ⊢
      obtain ⟨_, hrm_lt, hdiv_m⟩ := ho
      apply sm_bind_wp (div_rem_u256_by_u128_spec { hi := r_mid, lo := a.lo } d); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p1 =>
        rcases p1 with ⟨q_lo, r_lo⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hrl_lt, hdiv_l⟩ := ho1
        change (if (q_mid.hi != 0#u128) = true then ok none
          else if (q_lo.hi != 0#u128) = true then ok none
          else ok (some (({ hi := q_hi, mid := q_mid.lo, lo := q_lo.lo } : senior_maximum_valuation.U384), r_lo))) ⦃ _ => _ ⦄
        by_cases hm : (q_mid.hi != 0#u128) = true
        · simp only [hm, ↓reduceIte, WP.spec_ok]
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          by_cases hl : (q_lo.hi != 0#u128) = true
          · simp only [hl, ↓reduceIte, WP.spec_ok]
          · simp only [hl, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            refine ⟨hd_pos, hrl_lt, ?_⟩
            have hqm_val : u256Val q_mid = q_mid.lo.val := sm_u256_hi_eq_zero q_mid hm
            have hql_val : u256Val q_lo = q_lo.lo.val := sm_u256_hi_eq_zero q_lo hl
            have hdiv_hi : q_hi.val * d.val + r_hi.val = a.hi.val := by
              rw [hq_hi, hr_hi, mul_comm]; exact Nat.div_add_mod a.hi.val d.val
            rw [hqm_val] at hdiv_m; rw [hql_val] at hdiv_l
            unfold u256Val at hdiv_m hdiv_l
            unfold u384Val
            have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
            rw [hp256]
            nlinarith [hdiv_hi, hdiv_m, hdiv_l]

private theorem sm_gcd_u384_u128_spec (a : senior_maximum_valuation.U384) (b : Std.U128) :
    senior_maximum_valuation.gcd_u384_u128 a b ⦃ opt =>
      match opt with
      | none => True
      | some g => 0 < b.val ∧ 0 < g.val ∧ g.val = Nat.gcd (u384Val a) b.val ⦄ := by
  unfold senior_maximum_valuation.gcd_u384_u128
  by_cases hb : b = 0#u128
  · simp only [hb, ↓reduceIte, WP.spec_ok]
  · simp only [hb, ↓reduceIte]
    have hb_pos : 0 < b.val := sm_u128_pos hb
    apply sm_bind_wp (sm_div_rem_u384_by_u128_spec a b); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some p =>
      rcases p with ⟨q, rem⟩; dsimp only at ho ⊢
      obtain ⟨_, hrem_lt, hdiv⟩ := ho
      apply sm_bind_wp (gcd_u128_spec b rem); intro g hg
      simp only [WP.spec_ok]
      have hmod : u384Val a % b.val = rem.val := by
        rw [← hdiv, mul_comm (u384Val q) b.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hgcd_eq : Nat.gcd (u384Val a) b.val = Nat.gcd b.val rem.val := by
        rw [Nat.gcd_comm (u384Val a) b.val, Nat.gcd_rec, hmod, Nat.gcd_comm]
      refine ⟨hb_pos, ?_, ?_⟩
      · rw [hg]; exact Nat.gcd_pos_of_pos_left rem.val hb_pos
      · rw [hg, ← hgcd_eq]

private theorem sm_reduce_u384_over_3_factors_spec
    (mag : senior_maximum_valuation.U384) (d1 d2 d3 : Std.U128) :
    senior_maximum_valuation.reduce_u384_over_3_factors mag d1 d2 d3 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val * d3.val) = u384Val mag * r.den.val ⦄ := by
  unfold senior_maximum_valuation.reduce_u384_over_3_factors
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sm_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sm_u128_pos hd2
      by_cases hd3 : d3 = 0#u128
      · simp only [hd3, ↓reduceIte, WP.spec_ok]
      · simp only [hd3, ↓reduceIte]
        have hd3_pos : 0 < d3.val := sm_u128_pos hd3
        apply sm_bind_wp (sm_gcd_u384_u128_spec mag d1); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some g1 =>
          dsimp only at ho
          obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
          have hg1_dvd_m : g1.val ∣ u384Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
          have hg1_dvd_d : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
          apply sm_bind_wp (sm_div_rem_u384_by_u128_spec mag g1); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨m1, r1⟩; dsimp only at ho1
            obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
            have hm1_eq : u384Val m1 * g1.val = u384Val mag :=
              sm_nat_div_exact_mul hg1_dvd_m hr1_lt hdiv1
            apply sm_bind_wp (sm_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
            have hd1_red_pos : 0 < d1_red.val := by
              rw [hd1_red]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d) hg1_pos
            have hd1_mul : d1_red.val * g1.val = d1.val := by
              rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d
            apply sm_bind_wp (sm_gcd_u384_u128_spec m1 d2); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some g2 =>
              dsimp only at ho2
              obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
              have hg2_dvd_m : g2.val ∣ u384Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
              have hg2_dvd_d : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
              apply sm_bind_wp (sm_div_rem_u384_by_u128_spec m1 g2); intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some p2 =>
                rcases p2 with ⟨m2, r2⟩; dsimp only at ho3
                obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
                have hm2_eq : u384Val m2 * g2.val = u384Val m1 :=
                  sm_nat_div_exact_mul hg2_dvd_m hr2_lt hdiv2
                apply sm_bind_wp (sm_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
                have hd2_red_pos : 0 < d2_red.val := by
                  rw [hd2_red]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d) hg2_pos
                have hd2_mul : d2_red.val * g2.val = d2.val := by
                  rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d
                apply sm_bind_wp (sm_gcd_u384_u128_spec m2 d3); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some g3 =>
                  dsimp only at ho4
                  obtain ⟨_, hg3_pos, hg3_eq⟩ := ho4
                  have hg3_dvd_m : g3.val ∣ u384Val m2 := by rw [hg3_eq]; exact Nat.gcd_dvd_left _ _
                  have hg3_dvd_d : g3.val ∣ d3.val := by rw [hg3_eq]; exact Nat.gcd_dvd_right _ _
                  apply sm_bind_wp (sm_div_rem_u384_by_u128_spec m2 g3); intro o5 ho5
                  cases o5 with
                  | none => simp only [WP.spec_ok]
                  | some p3 =>
                    rcases p3 with ⟨m3, r3⟩; dsimp only at ho5
                    obtain ⟨_, hr3_lt, hdiv3⟩ := ho5
                    have hm3_eq : u384Val m3 * g3.val = u384Val m2 :=
                      sm_nat_div_exact_mul hg3_dvd_m hr3_lt hdiv3
                    apply sm_bind_wp (sm_u128_div_wp d3 g3 (Nat.ne_of_gt hg3_pos)); intro d3_red hd3_red
                    have hd3_red_pos : 0 < d3_red.val := by
                      rw [hd3_red]; exact Nat.div_pos (Nat.le_of_dvd hd3_pos hg3_dvd_d) hg3_pos
                    have hd3_mul : d3_red.val * g3.val = d3.val := by
                      rw [hd3_red]; exact Nat.div_mul_cancel hg3_dvd_d
                    by_cases hhi : (m3.hi != 0#u128) = true
                    · simp only [hhi, ↓reduceIte, WP.spec_ok]
                    · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                      by_cases hmid : (m3.mid != 0#u128) = true
                      · simp only [hmid, ↓reduceIte, WP.spec_ok]
                      · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
                        have hm3_hi : m3.hi.val = 0 := by simpa [bne_iff_ne] using hhi
                        have hm3_mid : m3.mid.val = 0 := by simpa [bne_iff_ne] using hmid
                        have hm3_val : u384Val m3 = m3.lo.val := by
                          unfold u384Val; rw [hm3_hi, hm3_mid]; simp
                        apply sm_bind_wp (sm_checked_mul_wp d1_red d2_red); intro o6 ho6
                        cases o6 with
                        | none => simp only [WP.spec_ok]
                        | some d12 =>
                          dsimp only at ho6 ⊢
                          apply sm_bind_wp (sm_checked_mul_wp d12 d3_red); intro o7 ho7
                          cases o7 with
                          | none => simp only [WP.spec_ok]
                          | some den =>
                            simp only [WP.spec_ok]
                            refine ⟨hd1_pos, hd2_pos, hd3_pos, ?_, ?_⟩
                            · rw [ho7, ho6]; exact Nat.mul_pos (Nat.mul_pos hd1_red_pos hd2_red_pos) hd3_red_pos
                            · rw [ho7, ho6, ← hd1_mul, ← hd2_mul, ← hd3_mul,
                                ← hm1_eq, ← hm2_eq, ← hm3_eq, hm3_val]; ring

private theorem sm_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    senior_maximum_valuation.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold senior_maximum_valuation.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sm_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sm_u128_pos hd2
      apply sm_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_m : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply sm_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩; dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_eq : u256Val m1 * g1.val = u256Val mag :=
            sm_nat_div_exact_mul hg1_dvd_m hr1_lt hdiv1
          apply sm_bind_wp (sm_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d
          apply sm_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply sm_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩; dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 :=
                sm_nat_div_exact_mul hg2_dvd_m hr2_lt hdiv2
              apply sm_bind_wp (sm_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_val : u256Val m2 = m2.lo.val := sm_u256_hi_eq_zero m2 hhi
                apply sm_bind_wp (sm_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hd1_mul, ← hd2_mul, ← hm1_eq, ← hm2_eq, hm2_val]; ring

private theorem sm_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    senior_maximum_valuation.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold senior_maximum_valuation.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sm_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sm_u128_pos hd2
      apply sm_bind_wp (sm_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord ⊢
        apply sm_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply sm_bind_wp (sm_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply sm_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hsub_z : (u256Val m : ℤ) = (u256Val neg : ℤ) - (u256Val pos : ℤ) := by
                have := congrArg (fun k : ℕ => (k : ℤ)) ho; push_cast at this; linarith
              have hcross_z :
                  (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                    (u256Val m : ℤ) * (red.den.val : ℤ) := by
                have := congrArg (fun k : ℕ => (k : ℤ)) hcross; push_cast at this; exact this
              rw [ho2, neg_mul, hcross_z, hsub_z]; ring
      | Equal =>
        simp only [WP.spec_ok]
        refine ⟨hd1_pos, hd2_pos, by decide, ?_⟩
        rw [hord]; simp
      | Greater =>
        dsimp only at hord ⊢
        apply sm_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply sm_bind_wp (sm_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply sm_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, hden_pos, ?_⟩
              have hsub_z : (u256Val m : ℤ) = (u256Val pos : ℤ) - (u256Val neg : ℤ) := by
                have := congrArg (fun k : ℕ => (k : ℤ)) ho; push_cast at this; linarith
              have hcross_z :
                  (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                    (u256Val m : ℤ) * (red.den.val : ℤ) := by
                have := congrArg (fun k : ℕ => (k : ℤ)) hcross; push_cast at this; exact this
              rw [ho2.1, hcross_z, hsub_z]

private theorem sm_claim_as_signed_rational_spec (c : Std.U128) :
    senior_maximum_valuation.claim_as_signed_rational c ⦃ opt =>
      match opt with
      | none => True
      | some r => 0 < r.den.val ∧ (r.num.val : ℚ) / (r.den.val : ℚ) = (c.val : ℚ) ⦄ := by
  unfold senior_maximum_valuation.claim_as_signed_rational
  apply sm_bind_wp (u128_to_non_negative_i128_spec c); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some ci =>
    simp only [WP.spec_ok]
    refine ⟨by decide, ?_⟩
    have h1 : (1#u128).val = 1 := by decide
    rw [h1, ho.1]; simp

private theorem sm_rat_eq_of_cross_nat {num den d1 d2 d3 m : ℕ}
    (hden : 0 < den) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hcross : num * (d1 * d2 * d3) = m * den) :
    (num : ℚ) / (den : ℚ) = (m : ℚ) / ((d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ)) := by
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hd_q : (d1 : ℚ) * (d2 : ℚ) * (d3 : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd1))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd2))) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd3))
  rw [div_eq_div_iff hden_q hd_q]
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hcross
  simpa only [Nat.cast_mul] using hq

/-- Full exact specification of `evaluate_senior_maximum_valuation`, including
    strict validation precedence on every error variant (including `Overflow`). -/
def SeniorMaxValPost (input : KernelSeniorMaxValInput)
    (res : core.result.Result KernelSeniorMaxValAudit SeniorMaxValKernelError) : Prop :=
  match res with
  | .Err .ZeroSeniorUnits => input.senior_units.val = 0
  | .Err .ZeroSeniorPar => 0 < input.senior_units.val ∧ input.senior_par_per_unit.val = 0
  | .Err .ZeroCapRate =>
      0 < input.senior_units.val ∧ 0 < input.senior_par_per_unit.val ∧
      (input.cap_rate_num.val = 0 ∨ input.cap_rate_den.val = 0)
  | .Err .InvalidCommonCarveout =>
      0 < input.senior_units.val ∧ 0 < input.senior_par_per_unit.val ∧
      0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
      (input.common_carveout_den.val = 0 ∨ input.common_carveout_den.val ≤ input.common_carveout_num.val)
  | .Err .Overflow =>
      0 < input.senior_units.val ∧ 0 < input.senior_par_per_unit.val ∧
      0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
      0 < input.common_carveout_den.val ∧ input.common_carveout_num.val < input.common_carveout_den.val
  | .Ok audit =>
      0 < input.senior_units.val ∧ 0 < input.senior_par_per_unit.val ∧
      0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
      0 < input.common_carveout_den.val ∧ input.common_carveout_num.val < input.common_carveout_den.val ∧
      audit.contractual_claim_per_unit.val =
        input.senior_par_per_unit.val + input.senior_arrears_per_unit.val ∧
      audit.total_par_claim.val = input.senior_units.val * input.senior_par_per_unit.val ∧
      audit.total_contractual_claim.val =
        input.senior_units.val * audit.contractual_claim_per_unit.val ∧
      0 < audit.enterprise_capitalized_value.den.val ∧
      (audit.enterprise_capitalized_value.num.val : ℚ) /
        (audit.enterprise_capitalized_value.den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
          (input.cap_rate_num.val : ℚ) ∧
      0 < audit.communized_earning_power_per_unit.den.val ∧
      (audit.communized_earning_power_per_unit.num.val : ℚ) /
        (audit.communized_earning_power_per_unit.den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) / (input.senior_units.val : ℚ) ∧
      0 < audit.communized_earnings_value_per_unit.den.val ∧
      (audit.communized_earnings_value_per_unit.num.val : ℚ) /
        (audit.communized_earnings_value_per_unit.den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
          ((input.cap_rate_num.val : ℚ) * (input.senior_units.val : ℚ)) ∧
      0 < audit.communized_tangible_assets_per_unit.den.val ∧
      (audit.communized_tangible_assets_per_unit.num.val : ℚ) /
        (audit.communized_tangible_assets_per_unit.den.val : ℚ) =
        (input.enterprise_net_tangible_assets.val : ℚ) / (input.senior_units.val : ℚ) ∧
      0 < audit.communized_ncav_per_unit.den.val ∧
      (audit.communized_ncav_per_unit.num.val : ℚ) /
        (audit.communized_ncav_per_unit.den.val : ℚ) =
        (input.enterprise_net_current_assets.val : ℚ) / (input.senior_units.val : ℚ) ∧
      0 < audit.ncav_to_par_coverage.den.val ∧
      (audit.ncav_to_par_coverage.num.val : ℚ) / (audit.ncav_to_par_coverage.den.val : ℚ) =
        (input.enterprise_net_current_assets.val : ℚ) / (audit.total_par_claim.val : ℚ) ∧
      0 < audit.max_senior_value_per_unit.den.val ∧
      (audit.max_senior_value_per_unit.num.val : ℚ) /
        (audit.max_senior_value_per_unit.den.val : ℚ) =
        min (audit.contractual_claim_per_unit.val : ℚ)
          ((audit.communized_earnings_value_per_unit.num.val : ℚ) /
            (audit.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      0 < audit.net_senior_value_per_unit.den.val ∧
      (input.enterprise_earning_power.val < 0 →
        (audit.net_senior_value_per_unit.num.val : ℚ) /
          (audit.net_senior_value_per_unit.den.val : ℚ) =
          (audit.communized_earnings_value_per_unit.num.val : ℚ) /
            (audit.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      (0 ≤ input.enterprise_earning_power.val →
        (audit.net_senior_value_per_unit.num.val : ℚ) /
          (audit.net_senior_value_per_unit.den.val : ℚ) =
          min (audit.contractual_claim_per_unit.val : ℚ)
            (((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
              (input.common_carveout_den.val : ℚ) *
              ((audit.communized_earnings_value_per_unit.num.val : ℚ) /
                (audit.communized_earnings_value_per_unit.den.val : ℚ)))) ∧
      0 < audit.unbacked_claim_illusion_per_unit.den.val ∧
      (audit.unbacked_claim_illusion_per_unit.num.val : ℚ) /
        (audit.unbacked_claim_illusion_per_unit.den.val : ℚ) =
        max 0 ((audit.contractual_claim_per_unit.val : ℚ) -
          (audit.communized_earnings_value_per_unit.num.val : ℚ) /
            (audit.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      0 < audit.implied_common_residual_value.den.val ∧
      (audit.implied_common_residual_value.num.val : ℚ) /
        (audit.implied_common_residual_value.den.val : ℚ) =
        max 0 ((audit.enterprise_capitalized_value.num.val : ℚ) /
          (audit.enterprise_capitalized_value.den.val : ℚ) -
          (audit.total_contractual_claim.val : ℚ)) ∧
      (audit.communized_cap_binding = true ↔
        (audit.communized_earnings_value_per_unit.num.val : ℚ) /
          (audit.communized_earnings_value_per_unit.den.val : ℚ) <
          (audit.contractual_claim_per_unit.val : ℚ)) ∧
      (audit.ncav_covers_par_in_full = true ↔
        (audit.total_par_claim.val : ℤ) ≤ input.enterprise_net_current_assets.val)

private def ValCapPost (input : KernelSeniorMaxValInput)
    (claim_unit total_claim : Std.U128) (opt : Option ValuationCapOutputs) : Prop :=
  match opt with
  | none => True
  | some c =>
      0 < c.enterprise_capitalized_value.den.val ∧
      (c.enterprise_capitalized_value.num.val : ℚ) / (c.enterprise_capitalized_value.den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
          (input.cap_rate_num.val : ℚ) ∧
      0 < c.communized_earnings_value_per_unit.den.val ∧
      (c.communized_earnings_value_per_unit.num.val : ℚ) /
        (c.communized_earnings_value_per_unit.den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
          ((input.cap_rate_num.val : ℚ) * (input.senior_units.val : ℚ)) ∧
      0 < c.max_senior_value_per_unit.den.val ∧
      (c.max_senior_value_per_unit.num.val : ℚ) / (c.max_senior_value_per_unit.den.val : ℚ) =
        min (claim_unit.val : ℚ)
          ((c.communized_earnings_value_per_unit.num.val : ℚ) /
            (c.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      0 < c.net_senior_value_per_unit.den.val ∧
      (input.enterprise_earning_power.val < 0 →
        (c.net_senior_value_per_unit.num.val : ℚ) / (c.net_senior_value_per_unit.den.val : ℚ) =
          (c.communized_earnings_value_per_unit.num.val : ℚ) /
            (c.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      (0 ≤ input.enterprise_earning_power.val →
        (c.net_senior_value_per_unit.num.val : ℚ) / (c.net_senior_value_per_unit.den.val : ℚ) =
          min (claim_unit.val : ℚ)
            (((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
              (input.common_carveout_den.val : ℚ) *
              ((c.communized_earnings_value_per_unit.num.val : ℚ) /
                (c.communized_earnings_value_per_unit.den.val : ℚ)))) ∧
      0 < c.unbacked_claim_illusion_per_unit.den.val ∧
      (c.unbacked_claim_illusion_per_unit.num.val : ℚ) /
        (c.unbacked_claim_illusion_per_unit.den.val : ℚ) =
        max 0 ((claim_unit.val : ℚ) -
          (c.communized_earnings_value_per_unit.num.val : ℚ) /
            (c.communized_earnings_value_per_unit.den.val : ℚ)) ∧
      0 < c.implied_common_residual_value.den.val ∧
      (c.implied_common_residual_value.num.val : ℚ) / (c.implied_common_residual_value.den.val : ℚ) =
        max 0 ((c.enterprise_capitalized_value.num.val : ℚ) /
          (c.enterprise_capitalized_value.den.val : ℚ) - (total_claim.val : ℚ)) ∧
      (c.communized_cap_binding = true ↔
        (c.communized_earnings_value_per_unit.num.val : ℚ) /
          (c.communized_earnings_value_per_unit.den.val : ℚ) < (claim_unit.val : ℚ))

private theorem sm_compute_claim_cap_split_spec
    (input : KernelSeniorMaxValInput)
    (cap_num_red cap_den_red : Std.U128) (cap_acc : SignedAcc256)
    (claim_scaled : U256) (claim_unit total_claim : Std.U128)
    (ev comm_ev : RationalI128)
    (hunits : 0 < input.senior_units.val)
    (hcn : 0 < cap_num_red.val) (hcd : 0 < cap_den_red.val)
    (htot : total_claim.val = input.senior_units.val * claim_unit.val)
    (hcs : u256Val claim_scaled = total_claim.val * cap_num_red.val)
    (hacc_z : (u256Val cap_acc.pos : ℤ) - (u256Val cap_acc.neg : ℤ) =
      input.enterprise_earning_power.val * (cap_den_red.val : ℤ))
    (hacc_nn : 0 ≤ input.enterprise_earning_power.val →
      u256Val cap_acc.neg = 0 ∧ u256Val cap_acc.pos = input.enterprise_earning_power.val.natAbs * cap_den_red.val)
    (hacc_neg : input.enterprise_earning_power.val < 0 →
      u256Val cap_acc.pos = 0 ∧ u256Val cap_acc.neg = input.enterprise_earning_power.val.natAbs * cap_den_red.val)
    (hev_den : 0 < ev.den.val)
    (hev_q : (ev.num.val : ℚ) / (ev.den.val : ℚ) =
      (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) / (cap_num_red.val : ℚ))
    (hcomm_den : 0 < comm_ev.den.val)
    (hcomm_q : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) =
      (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) /
        ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ))) :
    senior_maximum_valuation.compute_claim_cap_split
      input cap_num_red cap_acc claim_scaled claim_unit comm_ev ⦃ opt =>
      match opt with
      | none => True
      | some sp =>
          0 < sp.max_senior_value_per_unit.den.val ∧
          (sp.max_senior_value_per_unit.num.val : ℚ) / (sp.max_senior_value_per_unit.den.val : ℚ) =
            min (claim_unit.val : ℚ) ((comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ)) ∧
          0 < sp.unbacked_claim_illusion_per_unit.den.val ∧
          (sp.unbacked_claim_illusion_per_unit.num.val : ℚ) /
            (sp.unbacked_claim_illusion_per_unit.den.val : ℚ) =
            max 0 ((claim_unit.val : ℚ) - (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ)) ∧
          0 < sp.implied_common_residual_value.den.val ∧
          (sp.implied_common_residual_value.num.val : ℚ) /
            (sp.implied_common_residual_value.den.val : ℚ) =
            max 0 ((ev.num.val : ℚ) / (ev.den.val : ℚ) - (total_claim.val : ℚ)) ∧
          (sp.communized_cap_binding = true ↔
            (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) < (claim_unit.val : ℚ)) ⦄ := by
  unfold senior_maximum_valuation.compute_claim_cap_split
  have hu_q : (0 : ℚ) < (input.senior_units.val : ℚ) := Nat.cast_pos.mpr hunits
  have hcn_q : (0 : ℚ) < (cap_num_red.val : ℚ) := Nat.cast_pos.mpr hcn
  have hcd_q : (0 : ℚ) < (cap_den_red.val : ℚ) := Nat.cast_pos.mpr hcd
  have htot_q : (total_claim.val : ℚ) = (input.senior_units.val : ℚ) * (claim_unit.val : ℚ) := by
    exact_mod_cast htot
  by_cases hneg : input.enterprise_earning_power < 0#i128
  · simp only [hneg, ↓reduceIte]
    have hep_lt : input.enterprise_earning_power.val < 0 := (sm_i128_lt_zero_iff _).mp hneg
    have ⟨_, hneg_val⟩ := hacc_neg hep_lt
    apply sm_bind_wp (sm_add_u256_to_u384_spec claim_scaled cap_acc.neg); intro ill_w hill_w
    apply sm_bind_wp (sm_reduce_u384_over_3_factors_spec ill_w cap_num_red input.senior_units 1#u128)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some ill =>
      dsimp only at ho ⊢
      obtain ⟨_, _, h1_pos, hill_den, hill_cross⟩ := ho
      simp only [WP.spec_ok]
      have hcomm_neg : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) < 0 := by
        rw [hcomm_q, div_lt_iff₀ (mul_pos hcn_q hu_q), zero_mul]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hep_lt) hcd_q
      have hev_neg : (ev.num.val : ℚ) / (ev.den.val : ℚ) < 0 := by
        rw [hev_q, div_lt_iff₀ hcn_q, zero_mul]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hep_lt) hcd_q
      have hclaim_nn : (0 : ℚ) ≤ (claim_unit.val : ℚ) := Nat.cast_nonneg _
      have htot_nn : (0 : ℚ) ≤ (total_claim.val : ℚ) := Nat.cast_nonneg _
      have hlt_comm : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) < (claim_unit.val : ℚ) := by
        linarith
      have hill_q : (ill.num.val : ℚ) / (ill.den.val : ℚ) =
          (claim_unit.val : ℚ) - (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) := by
        have h3 := sm_rat_eq_of_cross_nat hill_den hcn hunits h1_pos hill_cross
        have h1v : (1#u128).val = 1 := by decide
        rw [h3, hill_w, hcs, hneg_val, h1v, hcomm_q]
        have hna : (input.enterprise_earning_power.val.natAbs : ℚ) = -(input.enterprise_earning_power.val : ℚ) := by
          have hz : (input.enterprise_earning_power.val.natAbs : ℤ) = -input.enterprise_earning_power.val := by
            rw [Int.natCast_natAbs, abs_of_neg hep_lt]
          have hq := congrArg (fun z : ℤ => (z : ℚ)) hz
          simpa only [Int.cast_natCast, Int.cast_neg] using hq
        push_cast
        rw [hna, htot_q]
        field_simp; ring
      refine ⟨hcomm_den, (min_eq_right (le_of_lt hlt_comm)).symm, hill_den, ?_, by decide, ?_, ?_⟩
      · rw [hill_q, max_eq_right (by linarith)]
      · have h0 : (0#u128).val = 0 := by decide
        have h1 : (1#u128).val = 1 := by decide
        rw [h0, h1]; simp [max_eq_left (by linarith : (ev.num.val : ℚ) / (ev.den.val : ℚ) - (total_claim.val : ℚ) ≤ 0)]
      · simp [hlt_comm]
  · simp only [hneg, ↓reduceIte]
    have hep_nn : 0 ≤ input.enterprise_earning_power.val := by
      have : ¬ (input.enterprise_earning_power.val < 0) := fun h => hneg ((sm_i128_lt_zero_iff _).mpr h)
      omega
    have ⟨_, hpos_val⟩ := hacc_nn hep_nn
    have hep_q_eq : (input.enterprise_earning_power.val.natAbs : ℚ) = (input.enterprise_earning_power.val : ℚ) := by
      have hz : (input.enterprise_earning_power.val.natAbs : ℤ) = input.enterprise_earning_power.val := by
        rw [Int.natCast_natAbs, abs_of_nonneg hep_nn]
      have hq := congrArg (fun z : ℤ => (z : ℚ)) hz
      simpa only [Int.cast_natCast] using hq
    have hpos_q : (u256Val cap_acc.pos : ℚ) = (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) := by
      rw [hpos_val]; push_cast; rw [hep_q_eq]
    have hcs_q : (u256Val claim_scaled : ℚ) =
        (input.senior_units.val : ℚ) * (claim_unit.val : ℚ) * (cap_num_red.val : ℚ) := by
      rw [hcs]; push_cast; rw [htot_q]
    apply sm_bind_wp (sm_cmp_u256_spec cap_acc.pos claim_scaled); intro ord hord
    cases ord with
    | Less =>
      dsimp only at hord ⊢
      have hlt_q : (u256Val cap_acc.pos : ℚ) < (u256Val claim_scaled : ℚ) := by exact_mod_cast hord
      have hcomm_lt : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) < (claim_unit.val : ℚ) := by
        rw [hcomm_q, div_lt_iff₀ (mul_pos hcn_q hu_q)]; linarith
      have hev_lt : (ev.num.val : ℚ) / (ev.den.val : ℚ) < (total_claim.val : ℚ) := by
        rw [hev_q, div_lt_iff₀ hcn_q, htot_q]; linarith
      apply sm_bind_wp (sub_u256_spec claim_scaled cap_acc.pos); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some ill_w =>
        dsimp only at ho ⊢
        apply sm_bind_wp (sm_reduce_u256_over_product_spec ill_w cap_num_red input.senior_units); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some ill =>
          dsimp only at ho1 ⊢
          obtain ⟨_, _, hill_den, hill_cross⟩ := ho1
          simp only [WP.spec_ok]
          have hill_w_q : (u256Val ill_w : ℚ) = (u256Val claim_scaled : ℚ) - (u256Val cap_acc.pos : ℚ) := by
            have := congrArg (fun k : ℕ => (k : ℚ)) ho; push_cast at this; linarith
          have hill_q : (ill.num.val : ℚ) / (ill.den.val : ℚ) =
              (claim_unit.val : ℚ) - (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) := by
            have hden_q : (ill.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hill_den)
            have hprod_q : (cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) ≠ 0 :=
              ne_of_gt (mul_pos hcn_q hu_q)
            have hq : (ill.num.val : ℚ) / (ill.den.val : ℚ) =
                (u256Val ill_w : ℚ) / ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ)) := by
              rw [div_eq_div_iff hden_q hprod_q]
              have hc := congrArg (fun k : ℕ => (k : ℚ)) hill_cross
              simpa only [Nat.cast_mul] using hc
            rw [hq, hill_w_q, hcs_q, hpos_q, hcomm_q]; field_simp
          refine ⟨hcomm_den, (min_eq_right (le_of_lt hcomm_lt)).symm, hill_den, ?_, by decide, ?_, ?_⟩
          · rw [hill_q, max_eq_right (by linarith)]
          · have h0 : (0#u128).val = 0 := by decide
            have h1 : (1#u128).val = 1 := by decide
            rw [h0, h1]; simp [max_eq_left (by linarith : (ev.num.val : ℚ) / (ev.den.val : ℚ) - (total_claim.val : ℚ) ≤ 0)]
          · simp [hcomm_lt]
    | Equal =>
      dsimp only at hord ⊢
      have heq_q : (u256Val cap_acc.pos : ℚ) = (u256Val claim_scaled : ℚ) := by exact_mod_cast hord
      have hcomm_eq : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) = (claim_unit.val : ℚ) := by
        rw [hcomm_q, div_eq_iff (ne_of_gt (mul_pos hcn_q hu_q))]; linarith
      have hev_eq : (ev.num.val : ℚ) / (ev.den.val : ℚ) = (total_claim.val : ℚ) := by
        rw [hev_q, div_eq_iff (ne_of_gt hcn_q), htot_q]; linarith
      apply sm_bind_wp (sm_claim_as_signed_rational_spec claim_unit); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some cr =>
        dsimp only at ho ⊢
        simp only [WP.spec_ok]
        have h0 : (0#u128).val = 0 := by decide
        have h1 : (1#u128).val = 1 := by decide
        refine ⟨ho.1, ?_, by decide, ?_, by decide, ?_, ?_⟩
        · rw [ho.2, hcomm_eq, min_self]
        · rw [h0, h1, hcomm_eq]; simp
        · rw [h0, h1, hev_eq]; simp
        · simp [hcomm_eq]
    | Greater =>
      dsimp only at hord ⊢
      have hgt_q : (u256Val claim_scaled : ℚ) < (u256Val cap_acc.pos : ℚ) := by exact_mod_cast hord
      have hcomm_gt : (claim_unit.val : ℚ) < (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) := by
        rw [hcomm_q, lt_div_iff₀ (mul_pos hcn_q hu_q)]; linarith
      have hev_gt : (total_claim.val : ℚ) < (ev.num.val : ℚ) / (ev.den.val : ℚ) := by
        rw [hev_q, lt_div_iff₀ hcn_q, htot_q]; linarith
      apply sm_bind_wp (sm_claim_as_signed_rational_spec claim_unit); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some cr =>
        dsimp only at ho ⊢
        apply sm_bind_wp (sub_u256_spec cap_acc.pos claim_scaled); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some res_w =>
          dsimp only at ho1 ⊢
          apply sm_bind_wp (reduce_u256_over_u128_spec res_w cap_num_red); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some p2 =>
            rcases p2 with ⟨res_num, res_den⟩; dsimp only at ho2 ⊢
            obtain ⟨_, hres_den, _, hres_cross⟩ := ho2
            change ok (some ({
              max_senior_value_per_unit := cr,
              unbacked_claim_illusion_per_unit := { num := 0#u128, den := 1#u128 },
              implied_common_residual_value := { num := res_num, den := res_den },
              communized_cap_binding := false
            } : ClaimCapSplit)) ⦃ _ => _ ⦄
            rw [WP.spec_ok]; dsimp only
            have hres_w_q : (u256Val res_w : ℚ) = (u256Val cap_acc.pos : ℚ) - (u256Val claim_scaled : ℚ) := by
              have := congrArg (fun k : ℕ => (k : ℚ)) ho1; push_cast at this; linarith
            have hres_q : (res_num.val : ℚ) / (res_den.val : ℚ) =
                (ev.num.val : ℚ) / (ev.den.val : ℚ) - (total_claim.val : ℚ) := by
              have hden_q : (res_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hres_den)
              have hq : (res_num.val : ℚ) / (res_den.val : ℚ) =
                  (u256Val res_w : ℚ) / (cap_num_red.val : ℚ) := by
                rw [div_eq_div_iff hden_q (ne_of_gt hcn_q)]
                have hc := congrArg (fun k : ℕ => (k : ℚ)) hres_cross
                simpa only [Nat.cast_mul] using hc
              rw [hq, hres_w_q, hpos_q, hcs_q, hev_q, htot_q]; field_simp
            have h0 : (0#u128).val = 0 := by decide
            have h1 : (1#u128).val = 1 := by decide
            refine ⟨ho.1, ?_, by decide, ?_, hres_den, ?_, ?_⟩
            · rw [ho.2, min_eq_left (le_of_lt hcomm_gt)]
            · rw [h0, h1]; simp [max_eq_left (by linarith : (claim_unit.val : ℚ) - (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) ≤ 0)]
            · rw [hres_q, max_eq_right (by linarith)]
            · have hnot : ¬ ((comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) < (claim_unit.val : ℚ)) :=
                not_lt.mpr (le_of_lt hcomm_gt)
              exact ⟨fun hf => Bool.noConfusion hf, fun hlt => absurd hlt hnot⟩

private theorem sm_compute_carveout_senior_value_spec
    (input : KernelSeniorMaxValInput)
    (cap_num_red cap_den_red : Std.U128) (cap_acc : SignedAcc256)
    (claim_scaled : U256) (claim_unit total_claim : Std.U128)
    (comm_ev max_val : RationalI128)
    (hunits : 0 < input.senior_units.val)
    (hcn : 0 < cap_num_red.val) (hcd : 0 < cap_den_red.val)
    (hcarve_den : 0 < input.common_carveout_den.val)
    (hcarve_lt : input.common_carveout_num.val < input.common_carveout_den.val)
    (htot : total_claim.val = input.senior_units.val * claim_unit.val)
    (hcs : u256Val claim_scaled = total_claim.val * cap_num_red.val)
    (hacc_nn : 0 ≤ input.enterprise_earning_power.val →
      u256Val cap_acc.neg = 0 ∧ u256Val cap_acc.pos = input.enterprise_earning_power.val.natAbs * cap_den_red.val)
    (hcomm_den : 0 < comm_ev.den.val)
    (hcomm_q : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) =
      (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) /
        ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ)))
    (hmax_den : 0 < max_val.den.val)
    (hmax_q : (max_val.num.val : ℚ) / (max_val.den.val : ℚ) =
      min (claim_unit.val : ℚ) ((comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ))) :
    senior_maximum_valuation.compute_carveout_senior_value
      input cap_num_red cap_acc claim_scaled claim_unit comm_ev max_val ⦃ opt =>
      match opt with
      | none => True
      | some nv =>
          0 < nv.den.val ∧
          (input.enterprise_earning_power.val < 0 →
            (nv.num.val : ℚ) / (nv.den.val : ℚ) = (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ)) ∧
          (0 ≤ input.enterprise_earning_power.val →
            (nv.num.val : ℚ) / (nv.den.val : ℚ) =
              min (claim_unit.val : ℚ)
                (((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
                  (input.common_carveout_den.val : ℚ) *
                  ((comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ)))) ⦄ := by
  unfold senior_maximum_valuation.compute_carveout_senior_value
  have hu_q : (0 : ℚ) < (input.senior_units.val : ℚ) := Nat.cast_pos.mpr hunits
  have hcn_q : (0 : ℚ) < (cap_num_red.val : ℚ) := Nat.cast_pos.mpr hcn
  have hcd_q : (0 : ℚ) < (cap_den_red.val : ℚ) := Nat.cast_pos.mpr hcd
  have hkd_q : (0 : ℚ) < (input.common_carveout_den.val : ℚ) := Nat.cast_pos.mpr hcarve_den
  have htot_q : (total_claim.val : ℚ) = (input.senior_units.val : ℚ) * (claim_unit.val : ℚ) := by
    exact_mod_cast htot
  by_cases hneg : input.enterprise_earning_power < 0#i128
  · simp only [hneg, ↓reduceIte, WP.spec_ok]
    have hep_lt : input.enterprise_earning_power.val < 0 := (sm_i128_lt_zero_iff _).mp hneg
    exact ⟨hcomm_den, fun _ => trivial, fun hnn => by omega⟩
  · simp only [hneg, ↓reduceIte]
    have hep_nn : 0 ≤ input.enterprise_earning_power.val := by
      have : ¬ (input.enterprise_earning_power.val < 0) := fun h => hneg ((sm_i128_lt_zero_iff _).mpr h)
      omega
    by_cases hcarve0 : input.common_carveout_num = 0#u128
    · simp only [hcarve0, ↓reduceIte, WP.spec_ok]
      have hc0 : (0#u128).val = 0 := by decide
      refine ⟨hmax_den, fun hlt => by omega, fun _ => ?_⟩
      rw [hmax_q, hc0]; simp [div_self (ne_of_gt hkd_q)]
    · simp only [hcarve0, ↓reduceIte]
      apply sm_bind_wp (sm_u128_sub_wp input.common_carveout_den input.common_carveout_num (by omega))
      intro keep_raw hkeep_raw
      have hkr_pos : 0 < keep_raw.val := by omega
      apply sm_bind_wp (gcd_u128_spec keep_raw input.common_carveout_den); intro gk hgk
      have hgk_pos : 0 < gk.val := by rw [hgk]; exact Nat.gcd_pos_of_pos_left _ hkr_pos
      have hgk_dvd_n : gk.val ∣ keep_raw.val := by rw [hgk]; exact Nat.gcd_dvd_left _ _
      have hgk_dvd_d : gk.val ∣ input.common_carveout_den.val := by rw [hgk]; exact Nat.gcd_dvd_right _ _
      apply sm_bind_wp (sm_u128_div_wp keep_raw gk (Nat.ne_of_gt hgk_pos)); intro keep_num hkn
      apply sm_bind_wp (sm_u128_div_wp input.common_carveout_den gk (Nat.ne_of_gt hgk_pos)); intro keep_den hkd
      have hkn_pos : 0 < keep_num.val := by
        rw [hkn]; exact Nat.div_pos (Nat.le_of_dvd hkr_pos hgk_dvd_n) hgk_pos
      have hkd_pos : 0 < keep_den.val := by
        rw [hkd]; exact Nat.div_pos (Nat.le_of_dvd hcarve_den hgk_dvd_d) hgk_pos
      have hkn_mul : keep_num.val * gk.val = keep_raw.val := by rw [hkn]; exact Nat.div_mul_cancel hgk_dvd_n
      have hkd_mul : keep_den.val * gk.val = input.common_carveout_den.val := by
        rw [hkd]; exact Nat.div_mul_cancel hgk_dvd_d
      have hfrac_eq : (keep_num.val : ℚ) / (keep_den.val : ℚ) =
          ((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
            (input.common_carveout_den.val : ℚ) := by
        have hkr_q : (keep_raw.val : ℚ) =
            (input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ) := by
          rw [hkeep_raw, Nat.cast_sub (le_of_lt hcarve_lt)]
        have hkn_q : (keep_num.val : ℚ) * (gk.val : ℚ) = (keep_raw.val : ℚ) := by exact_mod_cast hkn_mul
        have hkd_q2 : (keep_den.val : ℚ) * (gk.val : ℚ) = (input.common_carveout_den.val : ℚ) := by
          exact_mod_cast hkd_mul
        have hgk_q : (gk.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgk_pos)
        rw [← hkr_q, ← hkn_q, ← hkd_q2, mul_div_mul_right _ _ hgk_q]
      have ⟨_, hpos_val⟩ := hacc_nn hep_nn
      have hep_q_eq : (input.enterprise_earning_power.val.natAbs : ℚ) =
          (input.enterprise_earning_power.val : ℚ) := by
        have hz : (input.enterprise_earning_power.val.natAbs : ℤ) = input.enterprise_earning_power.val := by
          rw [Int.natCast_natAbs, abs_of_nonneg hep_nn]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hz
        simpa only [Int.cast_natCast] using hq
      have hpos_q : (u256Val cap_acc.pos : ℚ) =
          (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) := by
        rw [hpos_val]; push_cast; rw [hep_q_eq]
      have hcs_q : (u256Val claim_scaled : ℚ) =
          (input.senior_units.val : ℚ) * (claim_unit.val : ℚ) * (cap_num_red.val : ℚ) := by
        rw [hcs]; push_cast; rw [htot_q]
      apply sm_bind_wp (sm_mul_u256_u128_spec cap_acc.pos keep_num); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some carved_lhs =>
        dsimp only at ho1 ⊢
        apply sm_bind_wp (sm_mul_u256_u128_spec claim_scaled keep_den); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some claim_rhs =>
          dsimp only at ho2 ⊢
          have hlhs_q : (u384Val carved_lhs : ℚ) =
              (input.enterprise_earning_power.val : ℚ) * (cap_den_red.val : ℚ) * (keep_num.val : ℚ) := by
            rw [ho1]; push_cast; rw [hpos_q]
          have hrhs_q : (u384Val claim_rhs : ℚ) =
              (input.senior_units.val : ℚ) * (claim_unit.val : ℚ) * (cap_num_red.val : ℚ) * (keep_den.val : ℚ) := by
            rw [ho2]; push_cast; rw [hcs_q]
          have hkd_pos_q : (0 : ℚ) < (keep_den.val : ℚ) := Nat.cast_pos.mpr hkd_pos
          have hden3_pos : (0 : ℚ) < (cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) * (keep_den.val : ℚ) :=
            mul_pos (mul_pos hcn_q hu_q) hkd_pos_q
          have hcarved_expr :
              ((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
                (input.common_carveout_den.val : ℚ) *
                ((comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ)) =
              (u384Val carved_lhs : ℚ) /
                ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) * (keep_den.val : ℚ)) := by
            rw [← hfrac_eq, hcomm_q, hlhs_q]; ring
          apply sm_bind_wp (sm_cmp_u384_spec carved_lhs claim_rhs); intro ord hord
          cases ord with
          | Less =>
            dsimp only at hord ⊢
            have hlt_q : (u384Val carved_lhs : ℚ) < (u384Val claim_rhs : ℚ) := by exact_mod_cast hord
            have hlt_carve :
                (u384Val carved_lhs : ℚ) /
                  ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) * (keep_den.val : ℚ)) <
                  (claim_unit.val : ℚ) := by
              rw [div_lt_iff₀ hden3_pos]; linarith
            apply sm_bind_wp (sm_reduce_u384_over_3_factors_spec carved_lhs cap_num_red input.senior_units keep_den)
            intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some carved =>
              dsimp only at ho3 ⊢
              obtain ⟨_, _, _, hc_den, hc_cross⟩ := ho3
              apply sm_bind_wp (u128_to_non_negative_i128_spec carved.num); intro o4 ho4
              cases o4 with
              | none => simp only [WP.spec_ok]
              | some cn =>
                simp only [WP.spec_ok]
                refine ⟨hc_den, fun hlt => by omega, fun _ => ?_⟩
                have h3 := sm_rat_eq_of_cross_nat hc_den hcn hunits hkd_pos hc_cross
                rw [hcarved_expr, min_eq_right (le_of_lt hlt_carve), ho4.1]
                simpa only [Int.cast_natCast] using h3
          | Equal =>
            dsimp only at hord ⊢
            have heq_q : (u384Val carved_lhs : ℚ) = (u384Val claim_rhs : ℚ) := by exact_mod_cast hord
            have heq_carve :
                (u384Val carved_lhs : ℚ) /
                  ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) * (keep_den.val : ℚ)) =
                  (claim_unit.val : ℚ) := by
              rw [div_eq_iff (ne_of_gt hden3_pos)]; linarith
            exact sm_mono_wp (sm_claim_as_signed_rational_spec claim_unit) (by
              intro o3 ho3
              cases o3 with
              | none => trivial
              | some cr =>
                refine ⟨ho3.1, fun hlt => by omega, fun _ => ?_⟩
                rw [hcarved_expr, heq_carve, min_self, ho3.2])
          | Greater =>
            dsimp only at hord ⊢
            have hgt_q : (u384Val claim_rhs : ℚ) < (u384Val carved_lhs : ℚ) := by exact_mod_cast hord
            have hgt_carve :
                (claim_unit.val : ℚ) <
                (u384Val carved_lhs : ℚ) /
                  ((cap_num_red.val : ℚ) * (input.senior_units.val : ℚ) * (keep_den.val : ℚ)) := by
              rw [lt_div_iff₀ hden3_pos]; linarith
            exact sm_mono_wp (sm_claim_as_signed_rational_spec claim_unit) (by
              intro o3 ho3
              cases o3 with
              | none => trivial
              | some cr =>
                refine ⟨ho3.1, fun hlt => by omega, fun _ => ?_⟩
                rw [hcarved_expr, min_eq_left (le_of_lt hgt_carve), ho3.2])

private theorem sm_compute_valuation_cap_outputs_spec
    (input : KernelSeniorMaxValInput)
    (claim_unit total_claim : Std.U128)
    (hunits : 0 < input.senior_units.val)
    (hcn : 0 < input.cap_rate_num.val) (hcd : 0 < input.cap_rate_den.val)
    (hcarve_den : 0 < input.common_carveout_den.val)
    (hcarve_lt : input.common_carveout_num.val < input.common_carveout_den.val)
    (htot : total_claim.val = input.senior_units.val * claim_unit.val) :
    senior_maximum_valuation.compute_valuation_cap_outputs input claim_unit total_claim ⦃ opt =>
      ValCapPost input claim_unit total_claim opt ⦄ := by
  unfold senior_maximum_valuation.compute_valuation_cap_outputs
  apply sm_bind_wp (gcd_u128_spec input.cap_rate_num input.cap_rate_den); intro g_cap hg_cap
  have hgc_pos : 0 < g_cap.val := by rw [hg_cap]; exact Nat.gcd_pos_of_pos_left _ hcn
  have hgc_dvd_n : g_cap.val ∣ input.cap_rate_num.val := by rw [hg_cap]; exact Nat.gcd_dvd_left _ _
  have hgc_dvd_d : g_cap.val ∣ input.cap_rate_den.val := by rw [hg_cap]; exact Nat.gcd_dvd_right _ _
  apply sm_bind_wp (sm_u128_div_wp input.cap_rate_num g_cap (Nat.ne_of_gt hgc_pos)); intro cn_r hcn_r
  apply sm_bind_wp (sm_u128_div_wp input.cap_rate_den g_cap (Nat.ne_of_gt hgc_pos)); intro cd_r hcd_r
  have hcn_r_pos : 0 < cn_r.val := by rw [hcn_r]; exact Nat.div_pos (Nat.le_of_dvd hcn hgc_dvd_n) hgc_pos
  have hcd_r_pos : 0 < cd_r.val := by rw [hcd_r]; exact Nat.div_pos (Nat.le_of_dvd hcd hgc_dvd_d) hgc_pos
  have hcn_mul : cn_r.val * g_cap.val = input.cap_rate_num.val := by
    rw [hcn_r]; exact Nat.div_mul_cancel hgc_dvd_n
  have hcd_mul : cd_r.val * g_cap.val = input.cap_rate_den.val := by
    rw [hcd_r]; exact Nat.div_mul_cancel hgc_dvd_d
  have hcap_ratio_eq :
      (cd_r.val : ℚ) / (cn_r.val : ℚ) = (input.cap_rate_den.val : ℚ) / (input.cap_rate_num.val : ℚ) := by
    have h1 : (cn_r.val : ℚ) * (g_cap.val : ℚ) = (input.cap_rate_num.val : ℚ) := by exact_mod_cast hcn_mul
    have h2 : (cd_r.val : ℚ) * (g_cap.val : ℚ) = (input.cap_rate_den.val : ℚ) := by exact_mod_cast hcd_mul
    have hgq : (g_cap.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgc_pos)
    rw [← h1, ← h2, mul_div_mul_right _ _ hgq]
  apply sm_bind_wp (sm_scale_i128_acc_spec input.enterprise_earning_power cd_r); intro cap_acc hcap_acc
  obtain ⟨hacc_z, hacc_nn, hacc_neg⟩ := hcap_acc
  apply sm_bind_wp (reduce_signed_u256_over_u128_spec cap_acc.pos cap_acc.neg cn_r); intro o ho
  cases o with
  | none => simp only [WP.spec_ok, ValCapPost]
  | some p =>
    rcases p with ⟨ev_num, ev_den⟩; dsimp only at ho ⊢
    obtain ⟨_, hev_den, _, hev_cross⟩ := ho
    rw [hacc_z] at hev_cross
    have hev_q_r : (ev_num.val : ℚ) / (ev_den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (cd_r.val : ℚ) / (cn_r.val : ℚ) := by
      have hd1 : (ev_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hev_den)
      have hd2 : (cn_r.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn_r_pos)
      rw [div_eq_div_iff hd1 hd2]
      have hz := congrArg (fun z : ℤ => (z : ℚ)) hev_cross
      simpa only [Int.cast_mul, Int.cast_natCast] using hz
    have hev_q : (ev_num.val : ℚ) / (ev_den.val : ℚ) =
        (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
          (input.cap_rate_num.val : ℚ) := by
      rw [hev_q_r, mul_div_assoc, hcap_ratio_eq, ← mul_div_assoc]
    apply sm_bind_wp (sm_reduce_signed_u256_over_product_spec
      cap_acc.pos cap_acc.neg cn_r input.senior_units); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok, ValCapPost]
    | some comm_ev =>
      dsimp only at ho1 ⊢
      obtain ⟨_, _, hcomm_den, hcomm_cross⟩ := ho1
      rw [hacc_z] at hcomm_cross
      have hcomm_q_r : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) =
          (input.enterprise_earning_power.val : ℚ) * (cd_r.val : ℚ) /
            ((cn_r.val : ℚ) * (input.senior_units.val : ℚ)) := by
        have hd1 : (comm_ev.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcomm_den)
        have hd2 : (cn_r.val : ℚ) * (input.senior_units.val : ℚ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn_r_pos))
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hunits))
        rw [div_eq_div_iff hd1 hd2]
        have hz := congrArg (fun z : ℤ => (z : ℚ)) hcomm_cross
        simpa only [Int.cast_mul, Int.cast_natCast] using hz
      have hcomm_q : (comm_ev.num.val : ℚ) / (comm_ev.den.val : ℚ) =
          (input.enterprise_earning_power.val : ℚ) * (input.cap_rate_den.val : ℚ) /
            ((input.cap_rate_num.val : ℚ) * (input.senior_units.val : ℚ)) := by
        have hu_ne : (input.senior_units.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hunits)
        rw [hcomm_q_r]
        have : (input.enterprise_earning_power.val : ℚ) * (cd_r.val : ℚ) /
            ((cn_r.val : ℚ) * (input.senior_units.val : ℚ)) =
            ((input.enterprise_earning_power.val : ℚ) / (input.senior_units.val : ℚ)) *
              ((cd_r.val : ℚ) / (cn_r.val : ℚ)) := by ring
        rw [this, hcap_ratio_eq]; ring
      apply sm_bind_wp (sm_mul_u128_wide_spec total_claim cn_r); intro claim_scaled hcs
      apply sm_bind_wp (sm_compute_claim_cap_split_spec input cn_r cd_r cap_acc claim_scaled
        claim_unit total_claim { num := ev_num, den := ev_den } comm_ev
        hunits hcn_r_pos hcd_r_pos htot hcs hacc_z hacc_nn hacc_neg
        hev_den hev_q_r hcomm_den hcomm_q_r); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok, ValCapPost]
      | some split =>
        dsimp only at ho2 ⊢
        obtain ⟨hmax_den, hmax_q, hill_den, hill_q, hres_den, hres_q, hbind⟩ := ho2
        apply sm_bind_wp (sm_compute_carveout_senior_value_spec input cn_r cd_r cap_acc claim_scaled
          claim_unit total_claim comm_ev split.max_senior_value_per_unit
          hunits hcn_r_pos hcd_r_pos hcarve_den hcarve_lt htot hcs hacc_nn
          hcomm_den hcomm_q_r hmax_den hmax_q); intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok, ValCapPost]
        | some nv =>
          dsimp only at ho3 ⊢
          obtain ⟨hnv_den, hnv_neg, hnv_nn⟩ := ho3
          simp only [WP.spec_ok, ValCapPost]
          refine ⟨hev_den, hev_q, hcomm_den, hcomm_q, hmax_den, hmax_q,
            hnv_den, hnv_neg, hnv_nn, hill_den, hill_q, hres_den, ?_, hbind⟩
          rw [hres_q, hev_q_r, mul_div_assoc, hcap_ratio_eq, ← mul_div_assoc]

/-- Theorem 1: Full exact specification of `evaluate_senior_maximum_valuation`. -/
theorem evaluate_senior_maximum_valuation_spec (input : KernelSeniorMaxValInput) :
    senior_maximum_valuation.evaluate_senior_maximum_valuation input ⦃ res =>
      SeniorMaxValPost input res ⦄ := by
  unfold senior_maximum_valuation.evaluate_senior_maximum_valuation
  by_cases hu0 : input.senior_units = 0#u128
  · simp only [hu0, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
    decide
  · simp only [hu0, ↓reduceIte]
    have hunits : 0 < input.senior_units.val := sm_u128_pos hu0
    by_cases hp0 : input.senior_par_per_unit = 0#u128
    · simp only [hp0, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
      exact ⟨hunits, by decide⟩
    · simp only [hp0, ↓reduceIte]
      have hpar : 0 < input.senior_par_per_unit.val := sm_u128_pos hp0
      by_cases hcn0 : input.cap_rate_num = 0#u128
      · simp only [hcn0, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
        exact ⟨hunits, hpar, Or.inl (by decide)⟩
      · simp only [hcn0, ↓reduceIte]
        have hcn : 0 < input.cap_rate_num.val := sm_u128_pos hcn0
        by_cases hcd0 : input.cap_rate_den = 0#u128
        · simp only [hcd0, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
          exact ⟨hunits, hpar, Or.inr (by decide)⟩
        · simp only [hcd0, ↓reduceIte]
          have hcd : 0 < input.cap_rate_den.val := sm_u128_pos hcd0
          by_cases hkd0 : input.common_carveout_den = 0#u128
          · simp only [hkd0, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
            exact ⟨hunits, hpar, hcn, hcd, Or.inl (by decide)⟩
          · simp only [hkd0, ↓reduceIte]
            have hkd : 0 < input.common_carveout_den.val := sm_u128_pos hkd0
            by_cases hkge : input.common_carveout_num >= input.common_carveout_den
            · simp only [hkge, ↓reduceIte, WP.spec_ok, SeniorMaxValPost]
              exact ⟨hunits, hpar, hcn, hcd, Or.inr (by scalar_tac)⟩
            · simp only [hkge, ↓reduceIte]
              have hklt : input.common_carveout_num.val < input.common_carveout_den.val := by scalar_tac
              apply sm_bind_wp (sm_checked_add_wp input.senior_par_per_unit input.senior_arrears_per_unit)
              intro o ho
              cases o with
              | none =>
                simp only [WP.spec_ok, SeniorMaxValPost]
                exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
              | some claim_unit =>
                dsimp only at ho ⊢
                apply sm_bind_wp (sm_checked_mul_wp input.senior_units input.senior_par_per_unit)
                intro o1 ho1
                cases o1 with
                | none =>
                  simp only [WP.spec_ok, SeniorMaxValPost]
                  exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                | some total_par =>
                  dsimp only at ho1 ⊢
                  apply sm_bind_wp (sm_checked_mul_wp input.senior_units claim_unit)
                  intro o2 ho2
                  cases o2 with
                  | none =>
                    simp only [WP.spec_ok, SeniorMaxValPost]
                    exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                  | some total_claim =>
                    dsimp only at ho2 ⊢
                    apply sm_bind_wp (reduce_rational_i128_spec input.enterprise_earning_power input.senior_units)
                    intro r1 hr1
                    cases r1 with
                    | Err _ =>
                      simp only [WP.spec_ok, SeniorMaxValPost]
                      exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                    | Ok comm_ep =>
                      dsimp only at hr1 ⊢
                      obtain ⟨_, hcep_den, _, _, hcep_q⟩ := hr1
                      apply sm_bind_wp (reduce_rational_i128_spec input.enterprise_net_tangible_assets input.senior_units)
                      intro r2 hr2
                      cases r2 with
                      | Err _ =>
                        simp only [WP.spec_ok, SeniorMaxValPost]
                        exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                      | Ok comm_nta =>
                        dsimp only at hr2 ⊢
                        obtain ⟨_, hcnta_den, _, _, hcnta_q⟩ := hr2
                        apply sm_bind_wp (reduce_rational_i128_spec input.enterprise_net_current_assets input.senior_units)
                        intro r3 hr3
                        cases r3 with
                        | Err _ =>
                          simp only [WP.spec_ok, SeniorMaxValPost]
                          exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                        | Ok comm_ncav =>
                          dsimp only at hr3 ⊢
                          obtain ⟨_, hcncav_den, _, _, hcncav_q⟩ := hr3
                          apply sm_bind_wp (reduce_rational_i128_spec input.enterprise_net_current_assets total_par)
                          intro r4 hr4
                          cases r4 with
                          | Err _ =>
                            simp only [WP.spec_ok, SeniorMaxValPost]
                            exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                          | Ok ncav_cov =>
                            dsimp only at hr4 ⊢
                            obtain ⟨_, hncov_den, _, _, hncov_q⟩ := hr4
                            apply sm_bind_wp (sm_compute_valuation_cap_outputs_spec
                              input claim_unit total_claim hunits hcn hcd hkd hklt ho2)
                            intro o3 ho3
                            cases o3 with
                            | none =>
                              simp only [WP.spec_ok, SeniorMaxValPost]
                              exact ⟨hunits, hpar, hcn, hcd, hkd, hklt⟩
                            | some caps =>
                              dsimp only [ValCapPost] at ho3
                              rcases ho3 with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩
                              apply sm_bind_wp (non_negative_i128_to_u128_spec input.enterprise_net_current_assets)
                              intro o4 ho4
                              cases o4 with
                              | none =>
                                simp only [WP.spec_ok, SeniorMaxValPost]
                                refine ⟨hunits, hpar, hcn, hcd, hkd, hklt, ho, ho1, ho2,
                                  c1, c2, hcep_den, hcep_q, c3, c4, hcnta_den, hcnta_q,
                                  hcncav_den, hcncav_q, hncov_den, hncov_q,
                                  c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, ?_⟩
                                constructor
                                · intro hf; cases hf
                                · intro hle; omega
                              | some ncav_u =>
                                dsimp only at ho4 ⊢
                                simp only [WP.spec_ok, SeniorMaxValPost]
                                refine ⟨hunits, hpar, hcn, hcd, hkd, hklt, ho, ho1, ho2,
                                  c1, c2, hcep_den, hcep_q, c3, c4, hcnta_den, hcnta_q,
                                  hcncav_den, hcncav_q, hncov_den, hncov_q,
                                  c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, ?_⟩
                                rw [sm_u128_ge_iff, ← Int.ofNat_le, ← ho4.1]

/-- Theorem 2 (Zero-sum enterprise-value conservation and claim-illusion identity):
    `senior_units * max_senior_value_per_unit + implied_common_residual_value = enterprise_capitalized_value`
    and `max_senior_value_per_unit + unbacked_claim_illusion_per_unit = contractual_claim_per_unit`. -/
theorem senior_max_val_enterprise_conservation
    (input : KernelSeniorMaxValInput) (audit : KernelSeniorMaxValAudit)
    (hok : senior_maximum_valuation.evaluate_senior_maximum_valuation input =
      ok (core.result.Result.Ok audit)) :
    (input.senior_units.val : ℚ) *
      ((audit.max_senior_value_per_unit.num.val : ℚ) / (audit.max_senior_value_per_unit.den.val : ℚ)) +
      ((audit.implied_common_residual_value.num.val : ℚ) /
        (audit.implied_common_residual_value.den.val : ℚ)) =
      (audit.enterprise_capitalized_value.num.val : ℚ) /
        (audit.enterprise_capitalized_value.den.val : ℚ) ∧
    ((audit.max_senior_value_per_unit.num.val : ℚ) / (audit.max_senior_value_per_unit.den.val : ℚ)) +
      ((audit.unbacked_claim_illusion_per_unit.num.val : ℚ) /
        (audit.unbacked_claim_illusion_per_unit.den.val : ℚ)) =
      (audit.contractual_claim_per_unit.val : ℚ) := by
  have hspec := evaluate_senior_maximum_valuation_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨hunits, _, hcn, _, _, _, _, _, htot, _, hev, _, _, _, hcomm,
    _, _, _, _, _, _, _, hmax, _, _, _, _, hill, _, hres, _, _⟩
  have hu_q : (0 : ℚ) < (input.senior_units.val : ℚ) := Nat.cast_pos.mpr hunits
  have htot_q : (audit.total_contractual_claim.val : ℚ) =
      (input.senior_units.val : ℚ) * (audit.contractual_claim_per_unit.val : ℚ) := by
    exact_mod_cast htot
  have hev_eq : (audit.enterprise_capitalized_value.num.val : ℚ) /
      (audit.enterprise_capitalized_value.den.val : ℚ) =
      (input.senior_units.val : ℚ) *
        ((audit.communized_earnings_value_per_unit.num.val : ℚ) /
          (audit.communized_earnings_value_per_unit.den.val : ℚ)) := by
    rw [hev, hcomm]; field_simp
  rw [hmax, hill, hres, hev_eq, htot_q]
  set C : ℚ := (audit.contractual_claim_per_unit.val : ℚ)
  set V : ℚ := (audit.communized_earnings_value_per_unit.num.val : ℚ) /
    (audit.communized_earnings_value_per_unit.den.val : ℚ)
  set S : ℚ := (input.senior_units.val : ℚ)
  rcases le_total C V with hle | hge
  · have hmul_le : S * C ≤ S * V := mul_le_mul_of_nonneg_left hle (le_of_lt hu_q)
    rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hmul_le)]
    constructor <;> ring
  · have hmul_le : S * V ≤ S * C := mul_le_mul_of_nonneg_left hge (le_of_lt hu_q)
    rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge), max_eq_left (sub_nonpos.mpr hmul_le)]
    constructor <;> ring

/-- Theorem 3 (Communized and contractual upper bounds):
    `net_senior_value_per_unit <= max_senior_value_per_unit`,
    `max_senior_value_per_unit <= contractual_claim_per_unit`, and
    `max_senior_value_per_unit <= communized_earnings_value_per_unit`. -/
theorem senior_max_val_communized_and_claim_upper_bounds
    (input : KernelSeniorMaxValInput) (audit : KernelSeniorMaxValAudit)
    (hok : senior_maximum_valuation.evaluate_senior_maximum_valuation input =
      ok (core.result.Result.Ok audit)) :
    (audit.net_senior_value_per_unit.num.val : ℚ) / (audit.net_senior_value_per_unit.den.val : ℚ) ≤
      (audit.max_senior_value_per_unit.num.val : ℚ) / (audit.max_senior_value_per_unit.den.val : ℚ) ∧
    (audit.max_senior_value_per_unit.num.val : ℚ) / (audit.max_senior_value_per_unit.den.val : ℚ) ≤
      (audit.contractual_claim_per_unit.val : ℚ) ∧
    (audit.max_senior_value_per_unit.num.val : ℚ) / (audit.max_senior_value_per_unit.den.val : ℚ) ≤
      (audit.communized_earnings_value_per_unit.num.val : ℚ) /
        (audit.communized_earnings_value_per_unit.den.val : ℚ) := by
  have hspec := evaluate_senior_maximum_valuation_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨hunits, _, hcn, hcd, hkd, hklt, _, _, _, _, _, _, _, _, hcomm,
    _, _, _, _, _, _, _, hmax, _, hnet_neg, hnet_nn, _, _, _, _, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_ge input.enterprise_earning_power.val 0 with hlt | hnn
    · rw [hnet_neg hlt, hmax]
      have hcomm_neg : (audit.communized_earnings_value_per_unit.num.val : ℚ) /
          (audit.communized_earnings_value_per_unit.den.val : ℚ) < 0 := by
        rw [hcomm, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hcn) (Nat.cast_pos.mpr hunits)), zero_mul]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) (Nat.cast_pos.mpr hcd)
      have hc_nn : (0 : ℚ) ≤ (audit.contractual_claim_per_unit.val : ℚ) := Nat.cast_nonneg _
      rw [min_eq_right (by linarith)]
    · rw [hnet_nn hnn, hmax]
      have hcomm_nn : (0 : ℚ) ≤ (audit.communized_earnings_value_per_unit.num.val : ℚ) /
          (audit.communized_earnings_value_per_unit.den.val : ℚ) := by
        rw [hcomm]
        exact div_nonneg
          (mul_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hfac_le :
          ((input.common_carveout_den.val : ℚ) - (input.common_carveout_num.val : ℚ)) /
            (input.common_carveout_den.val : ℚ) ≤ 1 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hkd), one_mul]
        have : (0 : ℚ) ≤ (input.common_carveout_num.val : ℚ) := Nat.cast_nonneg _
        linarith
      exact min_le_min_left _ (by
        have := mul_le_mul_of_nonneg_right hfac_le hcomm_nn
        simpa [one_mul] using this)
  · rw [hmax]; exact min_le_left _ _
  · rw [hmax]; exact min_le_right _ _

/-- Theorem 4 (Ch. 26, pp. 332-334 American Hide & Leather arrears invariance
    and illusion law): Adding unpaid dividend arrears never changes communized
    enterprise value per unit; whenever the communized ceiling already binds,
    raising arrears leaves both `max_senior_value_per_unit` and
    `net_senior_value_per_unit` strictly unchanged and increases
    `unbacked_claim_illusion_per_unit` dollar-for-dollar. -/
theorem senior_max_val_arrears_invariance_and_illusion_law
    (in1 in2 : KernelSeniorMaxValInput) (a1 a2 : KernelSeniorMaxValAudit)
    (hok1 : senior_maximum_valuation.evaluate_senior_maximum_valuation in1 =
      ok (core.result.Result.Ok a1))
    (hok2 : senior_maximum_valuation.evaluate_senior_maximum_valuation in2 =
      ok (core.result.Result.Ok a2))
    (hep : in1.enterprise_earning_power = in2.enterprise_earning_power)
    (hunits : in1.senior_units = in2.senior_units)
    (hpar : in1.senior_par_per_unit = in2.senior_par_per_unit)
    (hcn : in1.cap_rate_num = in2.cap_rate_num)
    (hcd : in1.cap_rate_den = in2.cap_rate_den)
    (hkn : in1.common_carveout_num = in2.common_carveout_num)
    (hkd : in1.common_carveout_den = in2.common_carveout_den)
    (harr : in1.senior_arrears_per_unit.val ≤ in2.senior_arrears_per_unit.val) :
    (a1.communized_earnings_value_per_unit.num.val : ℚ) /
      (a1.communized_earnings_value_per_unit.den.val : ℚ) =
    (a2.communized_earnings_value_per_unit.num.val : ℚ) /
      (a2.communized_earnings_value_per_unit.den.val : ℚ) ∧
    (a1.communized_cap_binding = true →
      a2.communized_cap_binding = true ∧
      (a1.max_senior_value_per_unit.num.val : ℚ) / (a1.max_senior_value_per_unit.den.val : ℚ) =
        (a2.max_senior_value_per_unit.num.val : ℚ) / (a2.max_senior_value_per_unit.den.val : ℚ) ∧
      (a1.net_senior_value_per_unit.num.val : ℚ) / (a1.net_senior_value_per_unit.den.val : ℚ) =
        (a2.net_senior_value_per_unit.num.val : ℚ) / (a2.net_senior_value_per_unit.den.val : ℚ) ∧
      (a2.unbacked_claim_illusion_per_unit.num.val : ℚ) /
        (a2.unbacked_claim_illusion_per_unit.den.val : ℚ) -
      (a1.unbacked_claim_illusion_per_unit.num.val : ℚ) /
        (a1.unbacked_claim_illusion_per_unit.den.val : ℚ) =
        (in2.senior_arrears_per_unit.val : ℚ) - (in1.senior_arrears_per_unit.val : ℚ)) := by
  have hs1 := evaluate_senior_maximum_valuation_spec in1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_senior_maximum_valuation_spec in2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨_, _, _, _, hkd1, _, hcl1, _, _, _, _, _, _, _, hcomm1,
    _, _, _, _, _, _, _, hmax1, _, hnet1_neg, hnet1_nn, _, hill1, _, _, hbind1, _⟩
  rcases hs2 with ⟨_, _, _, _, _, _, hcl2, _, _, _, _, _, _, _, hcomm2,
    _, _, _, _, _, _, _, hmax2, _, hnet2_neg, hnet2_nn, _, hill2, _, _, hbind2, _⟩
  have hcomm_eq :
      (a1.communized_earnings_value_per_unit.num.val : ℚ) /
        (a1.communized_earnings_value_per_unit.den.val : ℚ) =
      (a2.communized_earnings_value_per_unit.num.val : ℚ) /
        (a2.communized_earnings_value_per_unit.den.val : ℚ) := by
    rw [hcomm1, hcomm2, hep, hunits, hcn, hcd]
  refine ⟨hcomm_eq, fun hb1 => ?_⟩
  have hlt1 : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
      (a1.communized_earnings_value_per_unit.den.val : ℚ) < (a1.contractual_claim_per_unit.val : ℚ) :=
    hbind1.mp hb1
  have hcl_le : (a1.contractual_claim_per_unit.val : ℚ) ≤ (a2.contractual_claim_per_unit.val : ℚ) := by
    have : a1.contractual_claim_per_unit.val ≤ a2.contractual_claim_per_unit.val := by
      rw [hcl1, hcl2, hpar]; omega
    exact_mod_cast this
  have hlt2 : (a2.communized_earnings_value_per_unit.num.val : ℚ) /
      (a2.communized_earnings_value_per_unit.den.val : ℚ) < (a2.contractual_claim_per_unit.val : ℚ) := by
    rw [← hcomm_eq]; linarith
  have hcl_diff : (a2.contractual_claim_per_unit.val : ℚ) - (a1.contractual_claim_per_unit.val : ℚ) =
      (in2.senior_arrears_per_unit.val : ℚ) - (in1.senior_arrears_per_unit.val : ℚ) := by
    rw [hcl1, hcl2, hpar]; push_cast; ring
  refine ⟨hbind2.mpr hlt2, ?_, ?_, ?_⟩
  · rw [hmax1, hmax2, min_eq_right (le_of_lt hlt1), min_eq_right (le_of_lt hlt2), hcomm_eq]
  · rcases lt_or_ge in1.enterprise_earning_power.val 0 with hlt | hnn
    · rw [hnet1_neg hlt, hnet2_neg (by rw [← hep]; exact hlt), hcomm_eq]
    · rw [hnet1_nn hnn, hnet2_nn (by rw [← hep]; exact hnn), ← hcomm_eq, hkn, hkd]
      have hcomm1_nn : (0 : ℚ) ≤ (a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ) := by
        rw [hcomm1]
        exact div_nonneg (mul_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hfac_le :
          ((in2.common_carveout_den.val : ℚ) - (in2.common_carveout_num.val : ℚ)) /
            (in2.common_carveout_den.val : ℚ) ≤ 1 := by
        rw [div_le_iff₀ (by rw [← hkd]; exact Nat.cast_pos.mpr hkd1), one_mul]
        have : (0 : ℚ) ≤ (in2.common_carveout_num.val : ℚ) := Nat.cast_nonneg _
        linarith
      have hle1 : ((in2.common_carveout_den.val : ℚ) - (in2.common_carveout_num.val : ℚ)) /
            (in2.common_carveout_den.val : ℚ) *
            ((a1.communized_earnings_value_per_unit.num.val : ℚ) /
              (a1.communized_earnings_value_per_unit.den.val : ℚ)) ≤
            (a1.contractual_claim_per_unit.val : ℚ) := by
        have hm := mul_le_mul_of_nonneg_right hfac_le hcomm1_nn
        rw [one_mul] at hm
        exact le_trans hm (le_of_lt hlt1)
      rw [min_eq_right hle1, min_eq_right (le_trans hle1 hcl_le)]
  · rw [hill1, hill2, max_eq_right (by linarith), max_eq_right (by linarith), ← hcomm_eq]
    linarith

/-- Theorem 5 (Ch. 26, p. 333 American Zinc arrears-common anti-synergy law):
    Raising senior dividend arrears never increases `implied_common_residual_value`,
    and strictly reduces it whenever `a1` leaves strictly positive common residual
    value and arrears strictly increase. -/
theorem senior_max_val_arrears_common_antisynergy_law
    (in1 in2 : KernelSeniorMaxValInput) (a1 a2 : KernelSeniorMaxValAudit)
    (hok1 : senior_maximum_valuation.evaluate_senior_maximum_valuation in1 =
      ok (core.result.Result.Ok a1))
    (hok2 : senior_maximum_valuation.evaluate_senior_maximum_valuation in2 =
      ok (core.result.Result.Ok a2))
    (hep : in1.enterprise_earning_power = in2.enterprise_earning_power)
    (hunits : in1.senior_units = in2.senior_units)
    (hpar : in1.senior_par_per_unit = in2.senior_par_per_unit)
    (hcn : in1.cap_rate_num = in2.cap_rate_num)
    (hcd : in1.cap_rate_den = in2.cap_rate_den)
    (harr : in1.senior_arrears_per_unit.val ≤ in2.senior_arrears_per_unit.val) :
    (a2.implied_common_residual_value.num.val : ℚ) /
      (a2.implied_common_residual_value.den.val : ℚ) ≤
    (a1.implied_common_residual_value.num.val : ℚ) /
      (a1.implied_common_residual_value.den.val : ℚ) ∧
    (0 < (a1.implied_common_residual_value.num.val : ℚ) /
      (a1.implied_common_residual_value.den.val : ℚ) →
      in1.senior_arrears_per_unit.val < in2.senior_arrears_per_unit.val →
      (a2.implied_common_residual_value.num.val : ℚ) /
        (a2.implied_common_residual_value.den.val : ℚ) <
      (a1.implied_common_residual_value.num.val : ℚ) /
        (a1.implied_common_residual_value.den.val : ℚ)) := by
  have hs1 := evaluate_senior_maximum_valuation_spec in1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_senior_maximum_valuation_spec in2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hu1, _, _, _, _, _, hcl1, _, htot1, _, hev1, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hres1, _, _⟩
  rcases hs2 with ⟨_, _, _, _, _, _, hcl2, _, htot2, _, hev2, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hres2, _, _⟩
  have hev_eq : (a1.enterprise_capitalized_value.num.val : ℚ) /
      (a1.enterprise_capitalized_value.den.val : ℚ) =
      (a2.enterprise_capitalized_value.num.val : ℚ) /
      (a2.enterprise_capitalized_value.den.val : ℚ) := by
    rw [hev1, hev2, hep, hcn, hcd]
  have htot_le : (a1.total_contractual_claim.val : ℚ) ≤ (a2.total_contractual_claim.val : ℚ) := by
    have : a1.total_contractual_claim.val ≤ a2.total_contractual_claim.val := by
      rw [htot1, htot2, hcl1, hcl2, hunits, hpar]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  rw [hres1, hres2, ← hev_eq]
  constructor
  · exact max_le_max_left 0 (by linarith)
  · intro hpos hlt_arr
    have htot_lt : (a1.total_contractual_claim.val : ℚ) < (a2.total_contractual_claim.val : ℚ) := by
      have : a1.total_contractual_claim.val < a2.total_contractual_claim.val := by
        rw [htot1, htot2, hcl1, hcl2, hunits, hpar]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by rw [← hunits]; exact hu1)
      exact_mod_cast this
    rw [max_lt_iff]
    exact ⟨hpos, lt_max_of_lt_right (by linarith)⟩

/-- Theorem 6 (Ch. 26, p. 335 common-stock carveout dominance law):
    When `common_carveout_num = 0`, `net_senior_value_per_unit = max_senior_value_per_unit`;
    raising the junior common carveout fraction weakly lowers `net_senior_value_per_unit`
    and strictly lowers it whenever enterprise earnings are positive, the communized cap
    binds, and the carveout strictly increases. -/
theorem senior_max_val_common_carveout_dominance_law
    (in1 in2 : KernelSeniorMaxValInput) (a1 a2 : KernelSeniorMaxValAudit)
    (hok1 : senior_maximum_valuation.evaluate_senior_maximum_valuation in1 =
      ok (core.result.Result.Ok a1))
    (hok2 : senior_maximum_valuation.evaluate_senior_maximum_valuation in2 =
      ok (core.result.Result.Ok a2))
    (hep : in1.enterprise_earning_power = in2.enterprise_earning_power)
    (hunits : in1.senior_units = in2.senior_units)
    (hpar : in1.senior_par_per_unit = in2.senior_par_per_unit)
    (harr : in1.senior_arrears_per_unit = in2.senior_arrears_per_unit)
    (hcn : in1.cap_rate_num = in2.cap_rate_num)
    (hcd : in1.cap_rate_den = in2.cap_rate_den)
    (hcarve : (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) ≤
      (in2.common_carveout_num.val : ℚ) / (in2.common_carveout_den.val : ℚ)) :
    (in1.common_carveout_num.val = 0 →
      (a1.net_senior_value_per_unit.num.val : ℚ) / (a1.net_senior_value_per_unit.den.val : ℚ) =
      (a1.max_senior_value_per_unit.num.val : ℚ) / (a1.max_senior_value_per_unit.den.val : ℚ)) ∧
    (a2.net_senior_value_per_unit.num.val : ℚ) / (a2.net_senior_value_per_unit.den.val : ℚ) ≤
      (a1.net_senior_value_per_unit.num.val : ℚ) / (a1.net_senior_value_per_unit.den.val : ℚ) ∧
    (0 < in1.enterprise_earning_power.val → a1.communized_cap_binding = true →
      (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) <
        (in2.common_carveout_num.val : ℚ) / (in2.common_carveout_den.val : ℚ) →
      (a2.net_senior_value_per_unit.num.val : ℚ) / (a2.net_senior_value_per_unit.den.val : ℚ) <
        (a1.net_senior_value_per_unit.num.val : ℚ) / (a1.net_senior_value_per_unit.den.val : ℚ)) := by
  have hs1 := evaluate_senior_maximum_valuation_spec in1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_senior_maximum_valuation_spec in2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hu1, _, hcn1, hcd1, hkd1, _, hcl1, _, _, _, _, _, _, _, hcomm1,
    _, _, _, _, _, _, _, hmax1, _, hnet1_neg, hnet1_nn, _, _, _, _, hbind1, _⟩
  rcases hs2 with ⟨_, _, _, _, hkd2, _, hcl2, _, _, _, _, _, _, _, hcomm2,
    _, _, _, _, _, _, _, _, _, hnet2_neg, hnet2_nn, _, _, _, _, _, _⟩
  have hcomm_eq : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
      (a1.communized_earnings_value_per_unit.den.val : ℚ) =
      (a2.communized_earnings_value_per_unit.num.val : ℚ) /
      (a2.communized_earnings_value_per_unit.den.val : ℚ) := by
    rw [hcomm1, hcomm2, hep, hunits, hcn, hcd]
  have hcl_eq : a1.contractual_claim_per_unit.val = a2.contractual_claim_per_unit.val := by
    rw [hcl1, hcl2, hpar, harr]
  have hkd1_q : (in1.common_carveout_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkd1)
  have hkd2_q : (in2.common_carveout_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkd2)
  have hkeep1 : ((in1.common_carveout_den.val : ℚ) - (in1.common_carveout_num.val : ℚ)) /
      (in1.common_carveout_den.val : ℚ) =
      1 - (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) := by
    rw [sub_div, div_self hkd1_q]
  have hkeep2 : ((in2.common_carveout_den.val : ℚ) - (in2.common_carveout_num.val : ℚ)) /
      (in2.common_carveout_den.val : ℚ) =
      1 - (in2.common_carveout_num.val : ℚ) / (in2.common_carveout_den.val : ℚ) := by
    rw [sub_div, div_self hkd2_q]
  refine ⟨?_, ?_, ?_⟩
  · intro hc0
    rcases lt_or_ge in1.enterprise_earning_power.val 0 with hlt | hnn
    · rw [hnet1_neg hlt, hmax1]
      have hcomm_neg : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ) < 0 := by
        rw [hcomm1, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hcn1) (Nat.cast_pos.mpr hu1)), zero_mul]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) (Nat.cast_pos.mpr hcd1)
      have : (0 : ℚ) ≤ (a1.contractual_claim_per_unit.val : ℚ) := Nat.cast_nonneg _
      rw [min_eq_right (by linarith)]
    · rw [hnet1_nn hnn, hmax1, hkeep1, hc0]; simp
  · rcases lt_or_ge in1.enterprise_earning_power.val 0 with hlt | hnn
    · rw [hnet1_neg hlt, hnet2_neg (by rw [← hep]; exact hlt), hcomm_eq]
    · rw [hnet1_nn hnn, hnet2_nn (by rw [← hep]; exact hnn), hkeep1, hkeep2, ← hcomm_eq, hcl_eq]
      have hcomm_nn : (0 : ℚ) ≤ (a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ) := by
        rw [hcomm1]
        exact div_nonneg (mul_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hsub_le : 1 - (in2.common_carveout_num.val : ℚ) / (in2.common_carveout_den.val : ℚ) ≤
          1 - (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) :=
        sub_le_sub_left hcarve 1
      exact min_le_min_left _ (mul_le_mul_of_nonneg_right hsub_le hcomm_nn)
  · intro hep_pos hb1 hlt_c
    have hnn : 0 ≤ in1.enterprise_earning_power.val := le_of_lt hep_pos
    rw [hnet1_nn hnn, hnet2_nn (by rw [← hep]; exact hnn), hkeep1, hkeep2, ← hcomm_eq, hcl_eq]
    have hcomm_pos : (0 : ℚ) < (a1.communized_earnings_value_per_unit.num.val : ℚ) /
        (a1.communized_earnings_value_per_unit.den.val : ℚ) := by
      rw [hcomm1]
      exact div_pos (mul_pos (Int.cast_pos.mpr hep_pos) (Nat.cast_pos.mpr hcd1))
        (mul_pos (Nat.cast_pos.mpr hcn1) (Nat.cast_pos.mpr hu1))
    have hlt_cl : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
        (a1.communized_earnings_value_per_unit.den.val : ℚ) < (a2.contractual_claim_per_unit.val : ℚ) := by
      rw [← hcl_eq]; exact hbind1.mp hb1
    have hc1_nn : (0 : ℚ) ≤ (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (Nat.cast_pos.mpr hkd1))
    have hle1 : (1 - (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ)) *
        ((a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ)) ≤
        (a2.contractual_claim_per_unit.val : ℚ) := by
      have h1 : 1 - (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ) ≤ 1 := by
        linarith
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hcomm_pos)
      rw [one_mul] at hm
      exact le_trans hm (le_of_lt hlt_cl)
    have hlt12 : (1 - (in2.common_carveout_num.val : ℚ) / (in2.common_carveout_den.val : ℚ)) *
        ((a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ)) <
        (1 - (in1.common_carveout_num.val : ℚ) / (in1.common_carveout_den.val : ℚ)) *
        ((a1.communized_earnings_value_per_unit.num.val : ℚ) /
          (a1.communized_earnings_value_per_unit.den.val : ℚ)) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_left hlt_c 1) hcomm_pos
    rw [min_eq_right hle1, min_eq_right (le_of_lt (lt_of_lt_of_le hlt12 hle1))]
    exact hlt12

/-- Theorem 7 (Ch. 26, pp. 329-330 NCAV par-coverage floor):
    `ncav_covers_par_in_full = true` iff `1 <= ncav_to_par_coverage` and iff
    `senior_par_per_unit <= communized_ncav_per_unit`. -/
theorem senior_max_val_ncav_par_coverage_law
    (input : KernelSeniorMaxValInput) (audit : KernelSeniorMaxValAudit)
    (hok : senior_maximum_valuation.evaluate_senior_maximum_valuation input =
      ok (core.result.Result.Ok audit)) :
    (audit.ncav_covers_par_in_full = true ↔
      1 ≤ (audit.ncav_to_par_coverage.num.val : ℚ) / (audit.ncav_to_par_coverage.den.val : ℚ)) ∧
    (audit.ncav_covers_par_in_full = true ↔
      (input.senior_par_per_unit.val : ℚ) ≤
        (audit.communized_ncav_per_unit.num.val : ℚ) / (audit.communized_ncav_per_unit.den.val : ℚ)) := by
  have hspec := evaluate_senior_maximum_valuation_spec input
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨hunits, hpar, _, _, _, _, _, htp, _, _, _, _, _, _, _,
    _, _, _, hcncav, _, hncov, _, _, _, _, _, _, _, _, _, _, hflag⟩
  have htp_pos : 0 < audit.total_par_claim.val := by rw [htp]; exact Nat.mul_pos hunits hpar
  have htp_q : (0 : ℚ) < (audit.total_par_claim.val : ℚ) := Nat.cast_pos.mpr htp_pos
  have hu_q : (0 : ℚ) < (input.senior_units.val : ℚ) := Nat.cast_pos.mpr hunits
  have htp_mul : (audit.total_par_claim.val : ℚ) =
      (input.senior_units.val : ℚ) * (input.senior_par_per_unit.val : ℚ) := by
    exact_mod_cast htp
  constructor
  · rw [hflag, hncov, le_div_iff₀ htp_q, one_mul]
    exact_mod_cast Iff.rfl
  · rw [hflag, hcncav, le_div_iff₀ hu_q, mul_comm, ← htp_mul]
    exact_mod_cast Iff.rfl

/-- Theorem 8 (Earning-power and capitalization-rate monotonicity):
    For fixed senior capitalization and carveout, weakly higher non-negative
    enterprise earning power and a weakly lower capitalization rate yield
    weakly higher communized value, `max_senior_value_per_unit`,
    `net_senior_value_per_unit`, and `implied_common_residual_value`, and
    weakly lower `unbacked_claim_illusion_per_unit`. -/
theorem senior_max_val_earnings_and_cap_rate_monotonicity
    (in1 in2 : KernelSeniorMaxValInput) (a1 a2 : KernelSeniorMaxValAudit)
    (hok1 : senior_maximum_valuation.evaluate_senior_maximum_valuation in1 =
      ok (core.result.Result.Ok a1))
    (hok2 : senior_maximum_valuation.evaluate_senior_maximum_valuation in2 =
      ok (core.result.Result.Ok a2))
    (hunits : in1.senior_units = in2.senior_units)
    (hpar : in1.senior_par_per_unit = in2.senior_par_per_unit)
    (harr : in1.senior_arrears_per_unit = in2.senior_arrears_per_unit)
    (hkn : in1.common_carveout_num = in2.common_carveout_num)
    (hkd : in1.common_carveout_den = in2.common_carveout_den)
    (hep1_nn : 0 ≤ in1.enterprise_earning_power.val)
    (hep_le : in1.enterprise_earning_power.val ≤ in2.enterprise_earning_power.val)
    (hcap_le : (in2.cap_rate_num.val : ℚ) / (in2.cap_rate_den.val : ℚ) ≤
      (in1.cap_rate_num.val : ℚ) / (in1.cap_rate_den.val : ℚ)) :
    (a1.communized_earnings_value_per_unit.num.val : ℚ) /
      (a1.communized_earnings_value_per_unit.den.val : ℚ) ≤
    (a2.communized_earnings_value_per_unit.num.val : ℚ) /
      (a2.communized_earnings_value_per_unit.den.val : ℚ) ∧
    (a1.max_senior_value_per_unit.num.val : ℚ) / (a1.max_senior_value_per_unit.den.val : ℚ) ≤
      (a2.max_senior_value_per_unit.num.val : ℚ) / (a2.max_senior_value_per_unit.den.val : ℚ) ∧
    (a1.net_senior_value_per_unit.num.val : ℚ) / (a1.net_senior_value_per_unit.den.val : ℚ) ≤
      (a2.net_senior_value_per_unit.num.val : ℚ) / (a2.net_senior_value_per_unit.den.val : ℚ) ∧
    (a1.implied_common_residual_value.num.val : ℚ) /
      (a1.implied_common_residual_value.den.val : ℚ) ≤
    (a2.implied_common_residual_value.num.val : ℚ) /
      (a2.implied_common_residual_value.den.val : ℚ) ∧
    (a2.unbacked_claim_illusion_per_unit.num.val : ℚ) /
      (a2.unbacked_claim_illusion_per_unit.den.val : ℚ) ≤
    (a1.unbacked_claim_illusion_per_unit.num.val : ℚ) /
      (a1.unbacked_claim_illusion_per_unit.den.val : ℚ) := by
  have hs1 := evaluate_senior_maximum_valuation_spec in1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_senior_maximum_valuation_spec in2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hu1, _, hcn1, hcd1, hkd1, hklt1, hcl1, _, htot1, _, hev1, _, _, _, hcomm1,
    _, _, _, _, _, _, _, hmax1, _, _, hnet1_nn, _, hill1, _, hres1, _, _⟩
  rcases hs2 with ⟨_, _, hcn2, hcd2, _, _, hcl2, _, htot2, _, hev2, _, _, _, hcomm2,
    _, _, _, _, _, _, _, hmax2, _, _, hnet2_nn, _, hill2, _, hres2, _, _⟩
  have hep2_nn : 0 ≤ in2.enterprise_earning_power.val := le_trans hep1_nn hep_le
  have hmult_le : (in1.cap_rate_den.val : ℚ) / (in1.cap_rate_num.val : ℚ) ≤
      (in2.cap_rate_den.val : ℚ) / (in2.cap_rate_num.val : ℚ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcn1) (Nat.cast_pos.mpr hcn2)]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hcd2) (Nat.cast_pos.mpr hcd1)] at hcap_le
    linarith
  have hev_le : (a1.enterprise_capitalized_value.num.val : ℚ) /
      (a1.enterprise_capitalized_value.den.val : ℚ) ≤
      (a2.enterprise_capitalized_value.num.val : ℚ) /
      (a2.enterprise_capitalized_value.den.val : ℚ) := by
    rw [hev1, hev2, mul_div_assoc, mul_div_assoc]
    have he1_nn : (0 : ℚ) ≤ (in1.enterprise_earning_power.val : ℚ) := by exact_mod_cast hep1_nn
    have he_le : (in1.enterprise_earning_power.val : ℚ) ≤ (in2.enterprise_earning_power.val : ℚ) :=
      Int.cast_le.mpr hep_le
    have hm1_nn : (0 : ℚ) ≤ (in1.cap_rate_den.val : ℚ) / (in1.cap_rate_num.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (Nat.cast_pos.mpr hcn1))
    calc
      (in1.enterprise_earning_power.val : ℚ) * ((in1.cap_rate_den.val : ℚ) / (in1.cap_rate_num.val : ℚ))
        ≤ (in1.enterprise_earning_power.val : ℚ) * ((in2.cap_rate_den.val : ℚ) / (in2.cap_rate_num.val : ℚ)) :=
          mul_le_mul_of_nonneg_left hmult_le he1_nn
      _ ≤ (in2.enterprise_earning_power.val : ℚ) * ((in2.cap_rate_den.val : ℚ) / (in2.cap_rate_num.val : ℚ)) :=
          mul_le_mul_of_nonneg_right he_le (le_trans hm1_nn hmult_le)
  have hcomm_le : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
      (a1.communized_earnings_value_per_unit.den.val : ℚ) ≤
      (a2.communized_earnings_value_per_unit.num.val : ℚ) /
      (a2.communized_earnings_value_per_unit.den.val : ℚ) := by
    have h1 : (a1.communized_earnings_value_per_unit.num.val : ℚ) /
        (a1.communized_earnings_value_per_unit.den.val : ℚ) =
        ((a1.enterprise_capitalized_value.num.val : ℚ) /
          (a1.enterprise_capitalized_value.den.val : ℚ)) / (in1.senior_units.val : ℚ) := by
      rw [hcomm1, hev1]; ring
    have h2 : (a2.communized_earnings_value_per_unit.num.val : ℚ) /
        (a2.communized_earnings_value_per_unit.den.val : ℚ) =
        ((a2.enterprise_capitalized_value.num.val : ℚ) /
          (a2.enterprise_capitalized_value.den.val : ℚ)) / (in1.senior_units.val : ℚ) := by
      rw [hcomm2, hev2, hunits]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hev_le (le_of_lt (Nat.cast_pos.mpr hu1))
  have hcl_eq : a1.contractual_claim_per_unit.val = a2.contractual_claim_per_unit.val := by
    rw [hcl1, hcl2, hpar, harr]
  have htot_eq : a1.total_contractual_claim.val = a2.total_contractual_claim.val := by
    rw [htot1, htot2, hunits, hcl_eq]
  refine ⟨hcomm_le, ?_, ?_, ?_, ?_⟩
  · rw [hmax1, hmax2, hcl_eq]; exact min_le_min_left _ hcomm_le
  · rw [hnet1_nn hep1_nn, hnet2_nn hep2_nn, hcl_eq, hkn, hkd]
    have hkeep_nn : (0 : ℚ) ≤ ((in2.common_carveout_den.val : ℚ) - (in2.common_carveout_num.val : ℚ)) /
        (in2.common_carveout_den.val : ℚ) := by
      rw [← hkn, ← hkd]
      have : (in1.common_carveout_num.val : ℚ) < (in1.common_carveout_den.val : ℚ) := by
        exact_mod_cast hklt1
      exact div_nonneg (by linarith) (le_of_lt (Nat.cast_pos.mpr hkd1))
    exact min_le_min_left _ (mul_le_mul_of_nonneg_left hcomm_le hkeep_nn)
  · rw [hres1, hres2, htot_eq]; exact max_le_max_left 0 (by linarith)
  · rw [hill1, hill2, hcl_eq]; exact max_le_max_left 0 (by linarith)

end SecurityAnalysis
