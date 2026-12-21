/-
  Machine-checked proofs of Ch. 39 dual-class restricted common stock dilution
  (Trico Products Corporation / Montana Power): first-tier unrestricted dividend
  preference, participating management profit-sharing drag, exact three-column
  Trico ladder (Col C <= Col B <= Col A), preference threshold and excess
  participation equivalence, earnings-triggered release invariance and
  compression, zero-restricted and zero-preference collapse, and overhang and
  earnings monotonicity (Graham and Dodd, Security Analysis, Ch. 39, pp. 505-506).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.restricted_shares_dilution

namespace SecurityAnalysis

/-- Exact natural-number value of a 384-bit unsigned integer (`w2 * 2^256 + w1 * 2^128 + w0`). -/
def rsdU384Val (u : restricted_shares_dilution.U384) : ℕ :=
  u.w2.val * 2 ^ 256 + u.w1.val * 2 ^ 128 + u.w0.val

/-- Total shares scheduled across a list of restricted release tranches. -/
def rsdTrancheSharesSum : List KernelRestrictedReleaseTranche → ℕ
  | [] => 0
  | t :: ts => t.shares_released.val + rsdTrancheSharesSum ts

/-- Total shares triggered at a given `earnings_for_common` level. -/
def rsdTriggeredSharesSum (earnings : ℤ) : List KernelRestrictedReleaseTranche → ℕ
  | [] => 0
  | t :: ts =>
      (if 0 ≤ earnings ∧ (t.earnings_threshold.val : ℤ) ≤ earnings
        then t.shares_released.val else 0) + rsdTriggeredSharesSum earnings ts

/-- Well-formedness of a release-tranche schedule relative to `restricted_shares`. -/
def rsdValidTranches (l : List KernelRestrictedReleaseTranche) (restricted : ℕ) : Prop :=
  l.length ≤ 16 ∧
  (∀ k, (hk : k < l.length) → 0 < l[k].shares_released.val) ∧
  rsdTrancheSharesSum l ≤ restricted

private theorem rsd_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem rsd_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem rsd_u128_max_val : UScalar.max .U128 = 2 ^ 128 - 1 := by
  scalar_tac

private theorem rsd_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem rsd_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem rsd_u128_div_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a / b) ⦃ q => q.val = a.val / b.val ⦄ := by
  obtain ⟨q, hq_eq, hq_val⟩ := UScalar.div_spec (x := a) (y := b) (Nat.ne_of_gt hb)
  rw [hq_eq, WP.spec_ok]; exact hq_val

private theorem rsd_u128_rem_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a % b) ⦃ r => r.val = a.val % b.val ⦄ :=
  UScalar.rem_spec (x := a) (y := b) (Nat.ne_of_gt hb)

private theorem rsd_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem rsd_checked_sub_wp (a b : Std.U128) :
    lift (U128.checked_sub a b) ⦃ o =>
      match o with
      | none => True
      | some d => d.val + b.val = a.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some d => scalar_tac

private theorem rsd_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem rsd_ratio_ord_eq_wp (a b : RatioOrdering) :
    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases a <;> cases b <;> simp [wide.RatioOrdering.read_discriminant]

private theorem rsd_coprime_rat_i128_eq {a b : RationalI128}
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

private theorem rsd_tranche_sum_append (l1 l2 : List KernelRestrictedReleaseTranche) :
    rsdTrancheSharesSum (l1 ++ l2) = rsdTrancheSharesSum l1 + rsdTrancheSharesSum l2 := by
  induction l1 with
  | nil => simp [rsdTrancheSharesSum]
  | cons x xs ih => simp [rsdTrancheSharesSum, ih]; omega

private theorem rsd_tranche_sum_take_succ (l : List KernelRestrictedReleaseTranche)
    (k : ℕ) (hk : k < l.length) :
    rsdTrancheSharesSum (l.take (k + 1)) = rsdTrancheSharesSum (l.take k) + l[k].shares_released.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, rsd_tranche_sum_append]
  simp [rsdTrancheSharesSum]

private theorem rsd_tranche_sum_le_len_mul (l : List KernelRestrictedReleaseTranche) :
    rsdTrancheSharesSum l ≤ l.length * 2 ^ 128 := by
  induction l with
  | nil => simp [rsdTrancheSharesSum]
  | cons x xs ih =>
    simp only [rsdTrancheSharesSum, List.length_cons]
    have hx : x.shares_released.val < 2 ^ 128 := by scalar_tac
    have hmul : (xs.length + 1) * 2 ^ 128 = xs.length * 2 ^ 128 + 2 ^ 128 := by ring
    omega

private theorem rsd_triggered_sum_append (e : ℤ) (l1 l2 : List KernelRestrictedReleaseTranche) :
    rsdTriggeredSharesSum e (l1 ++ l2) =
      rsdTriggeredSharesSum e l1 + rsdTriggeredSharesSum e l2 := by
  induction l1 with
  | nil => simp [rsdTriggeredSharesSum]
  | cons x xs ih => simp [rsdTriggeredSharesSum, ih]; omega

private theorem rsd_triggered_sum_take_succ (e : ℤ) (l : List KernelRestrictedReleaseTranche)
    (k : ℕ) (hk : k < l.length) :
    rsdTriggeredSharesSum e (l.take (k + 1)) =
      rsdTriggeredSharesSum e (l.take k) +
        (if 0 ≤ e ∧ (l[k].earnings_threshold.val : ℤ) ≤ e then l[k].shares_released.val else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, rsd_triggered_sum_append]
  simp [rsdTriggeredSharesSum]

private theorem rsd_triggered_sum_zero_of_neg {e : ℤ} (hneg : e < 0)
    (l : List KernelRestrictedReleaseTranche) :
    rsdTriggeredSharesSum e l = 0 := by
  induction l with
  | nil => simp [rsdTriggeredSharesSum]
  | cons x xs ih =>
    simp only [rsdTriggeredSharesSum, ih, add_zero]
    have hnot : ¬(0 ≤ e ∧ (x.earnings_threshold.val : ℤ) ≤ e) := by omega
    simp [hnot]

private theorem rsd_triggered_sum_le_total (e : ℤ) (l : List KernelRestrictedReleaseTranche) :
    rsdTriggeredSharesSum e l ≤ rsdTrancheSharesSum l := by
  induction l with
  | nil => simp [rsdTriggeredSharesSum, rsdTrancheSharesSum]
  | cons x xs ih =>
    simp only [rsdTriggeredSharesSum, rsdTrancheSharesSum]
    split_ifs <;> omega

private theorem rsd_add_u128_with_carry_spec (a b : Std.U128) :
    restricted_shares_dilution.add_u128_with_carry a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.1.val + p.2.val * 2 ^ 128 = a.val + b.val ⦄ := by
  unfold restricted_shares_dilution.add_u128_with_carry
  have hmax : (core.num.U128.MAX : Std.U128).val = 2 ^ 128 - 1 := by decide
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  obtain ⟨headroom, hhead_eq, hhead⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := core.num.U128.MAX) (y := a) (by omega))
  rw [hhead_eq, bind_tc_ok]
  by_cases hle : b ≤ headroom
  · simp only [hle, ↓reduceIte]
    have hbv : b.val ≤ headroom.val := by scalar_tac
    have hsum_le : a.val + b.val ≤ UScalar.max .U128 := by rw [rsd_u128_max_val]; omega
    obtain ⟨s, hs_eq, hs⟩ := WP.spec_imp_exists (UScalar.add_spec (x := a) (y := b) hsum_le)
    rw [hs_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    have h0 : (0#u128 : Std.U128).val = 0 := by decide
    exact ⟨by rw [h0]; omega, by rw [h0, zero_mul, add_zero]; exact hs⟩
  · simp only [hle, ↓reduceIte]
    have hbv : headroom.val < b.val := by scalar_tac
    obtain ⟨d1, hd1_eq, hd1⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := b) (y := headroom) (by omega))
    rw [hd1_eq, bind_tc_ok]
    have h1 : (1#u128 : Std.U128).val = 1 := by decide
    obtain ⟨d2, hd2_eq, hd2⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := d1) (y := 1#u128) (by omega))
    rw [hd2_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    exact ⟨by rw [h1], by rw [h1, one_mul]; omega⟩

private theorem rsd_sub_u128_with_borrow_spec (a b : Std.U128) :
    restricted_shares_dilution.sub_u128_with_borrow a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.1.val + b.val = a.val + p.2.val * 2 ^ 128 ⦄ := by
  unfold restricted_shares_dilution.sub_u128_with_borrow
  have hmax : (core.num.U128.MAX : Std.U128).val = 2 ^ 128 - 1 := by decide
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  by_cases hge : a ≥ b
  · simp only [hge, ↓reduceIte]
    have hba : b.val ≤ a.val := by scalar_tac
    obtain ⟨d, hd_eq, hd⟩ := WP.spec_imp_exists (UScalar.sub_spec (x := a) (y := b) hba)
    rw [hd_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    have h0 : (0#u128 : Std.U128).val = 0 := by decide
    exact ⟨by omega, by omega⟩
  · simp only [hge, ↓reduceIte]
    have hab : a.val < b.val := by scalar_tac
    obtain ⟨diff, hdiff_eq, hdiff⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := b) (y := a) (by omega))
    rw [hdiff_eq, bind_tc_ok]
    obtain ⟨i, hi_eq, hi⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := core.num.U128.MAX) (y := diff) (by omega))
    rw [hi_eq, bind_tc_ok]
    have h1 : (1#u128 : Std.U128).val = 1 := by decide
    have hi_le : i.val + (1#u128 : Std.U128).val ≤ UScalar.max .U128 := by
      rw [rsd_u128_max_val]; omega
    obtain ⟨i1, hi1_eq, hi1⟩ := WP.spec_imp_exists (UScalar.add_spec (x := i) (y := 1#u128) hi_le)
    rw [hi1_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    exact ⟨by omega, by omega⟩

private theorem rsd_mul_u256_u128_spec (a : U256) (b : Std.U128) :
    restricted_shares_dilution.mul_u256_u128 a b ⦃ out =>
      rsdU384Val out = u256Val a * b.val ⦄ := by
  unfold restricted_shares_dilution.mul_u256_u128
  apply rsd_bind_wp (rsd_mul_u128_wide_wp a.lo b); intro lo_prod hlo
  apply rsd_bind_wp (rsd_mul_u128_wide_wp a.hi b); intro hi_prod hhi
  apply rsd_bind_wp (rsd_add_u128_with_carry_spec lo_prod.hi hi_prod.lo); intro p hp
  rcases p with ⟨w1, c1⟩
  rcases hp with ⟨hc1_le, hcarry⟩
  dsimp only at hc1_le hcarry
  have hhi_hi_lt : hi_prod.hi.val < 2 ^ 128 - 1 := by
    have ha_hi : a.hi.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hb_le : b.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hprod_le : u256Val hi_prod ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) := by
      rw [hhi]; exact Nat.mul_le_mul ha_hi hb_le
    unfold u256Val at hprod_le
    have h1 : hi_prod.hi.val * 2 ^ 128 ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) :=
      Nat.le_trans (Nat.le_add_right _ _) hprod_le
    by_contra hge
    have hge' : 2 ^ 128 - 1 ≤ hi_prod.hi.val := by omega
    have h2 : (2 ^ 128 - 1) * 2 ^ 128 ≤ hi_prod.hi.val * 2 ^ 128 := Nat.mul_le_mul_right _ hge'
    have h3 : (2 ^ 128 - 1) * (2 ^ 128 - 1) < (2 ^ 128 - 1) * 2 ^ 128 := by norm_num
    exact Nat.not_lt_of_ge (Nat.le_trans h2 h1) h3
  have hw2_le : hi_prod.hi.val + c1.val ≤ UScalar.max .U128 := by rw [rsd_u128_max_val]; omega
  apply rsd_bind_wp (UScalar.add_spec (x := hi_prod.hi) (y := c1) hw2_le); intro w2 hw2
  rw [WP.spec_ok]
  unfold rsdU384Val u256Val at *
  calc w2.val * 2 ^ 256 + w1.val * 2 ^ 128 + lo_prod.lo.val
      = (hi_prod.hi.val + c1.val) * 2 ^ 256 + w1.val * 2 ^ 128 + lo_prod.lo.val := by rw [hw2]
    _ = hi_prod.hi.val * 2 ^ 256 + (w1.val + c1.val * 2 ^ 128) * 2 ^ 128 + lo_prod.lo.val := by ring
    _ = hi_prod.hi.val * 2 ^ 256 + (lo_prod.hi.val + hi_prod.lo.val) * 2 ^ 128 + lo_prod.lo.val := by
          rw [hcarry]
    _ = (hi_prod.hi.val * 2 ^ 128 + hi_prod.lo.val) * 2 ^ 128 +
        (lo_prod.hi.val * 2 ^ 128 + lo_prod.lo.val) := by ring
    _ = (a.hi.val * b.val) * 2 ^ 128 + a.lo.val * b.val := by rw [hhi, hlo]
    _ = (a.hi.val * 2 ^ 128 + a.lo.val) * b.val := by ring

private theorem rsd_cmp_u384_spec (a b : restricted_shares_dilution.U384) :
    restricted_shares_dilution.cmp_u384 a b ⦃ res =>
      (res = RatioOrdering.Less ↔ rsdU384Val a < rsdU384Val b) ∧
      (res = RatioOrdering.Equal ↔ rsdU384Val a = rsdU384Val b) ∧
      (res = RatioOrdering.Greater ↔ rsdU384Val b < rsdU384Val a) ⦄ := by
  unfold restricted_shares_dilution.cmp_u384
  have ha0 : a.w0.val < 2 ^ 128 := by scalar_tac
  have ha1 : a.w1.val < 2 ^ 128 := by scalar_tac
  have hb0 : b.w0.val < 2 ^ 128 := by scalar_tac
  have hb1 : b.w1.val < 2 ^ 128 := by scalar_tac
  unfold rsdU384Val
  by_cases h2lt : a.w2 < b.w2
  · simp only [h2lt, ↓reduceIte, WP.spec_ok]
    have hlt : a.w2.val < b.w2.val := by scalar_tac
    refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
  · simp only [h2lt, ↓reduceIte]
    have h2ge : b.w2.val ≤ a.w2.val := by scalar_tac
    by_cases h2gt : a.w2 > b.w2
    · simp only [h2gt, ↓reduceIte, WP.spec_ok]
      have hgt : b.w2.val < a.w2.val := by scalar_tac
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
    · simp only [h2gt, ↓reduceIte]
      have h2eq : a.w2.val = b.w2.val := by
        have : a.w2.val ≤ b.w2.val := by scalar_tac
        omega
      by_cases h1lt : a.w1 < b.w1
      · simp only [h1lt, ↓reduceIte, WP.spec_ok]
        have hlt : a.w1.val < b.w1.val := by scalar_tac
        refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
      · simp only [h1lt, ↓reduceIte]
        have h1ge : b.w1.val ≤ a.w1.val := by scalar_tac
        by_cases h1gt : a.w1 > b.w1
        · simp only [h1gt, ↓reduceIte, WP.spec_ok]
          have hgt : b.w1.val < a.w1.val := by scalar_tac
          refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
        · simp only [h1gt, ↓reduceIte]
          have h1eq : a.w1.val = b.w1.val := by
            have : a.w1.val ≤ b.w1.val := by scalar_tac
            omega
          by_cases h0lt : a.w0 < b.w0
          · simp only [h0lt, ↓reduceIte, WP.spec_ok]
            have hlt : a.w0.val < b.w0.val := by scalar_tac
            refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
          · simp only [h0lt, ↓reduceIte]
            have h0ge : b.w0.val ≤ a.w0.val := by scalar_tac
            by_cases h0gt : a.w0 > b.w0
            · simp only [h0gt, ↓reduceIte, WP.spec_ok]
              have hgt : b.w0.val < a.w0.val := by scalar_tac
              refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
            · simp only [h0gt, ↓reduceIte, WP.spec_ok]
              have h0eq : a.w0.val = b.w0.val := by
                have : a.w0.val ≤ b.w0.val := by scalar_tac
                omega
              refine ⟨by simp; omega, by simp; omega, by simp; omega⟩

private theorem rsd_add_u384_spec (a b : restricted_shares_dilution.U384) :
    restricted_shares_dilution.add_u384 a b ⦃ o =>
      match o with
      | none => True
      | some out => rsdU384Val out = rsdU384Val a + rsdU384Val b ⦄ := by
  unfold restricted_shares_dilution.add_u384
  apply rsd_bind_wp (rsd_add_u128_with_carry_spec a.w0 b.w0); intro p0 ⟨hc0, hw0⟩
  rcases p0 with ⟨w0, c0⟩; dsimp only at hc0 hw0
  apply rsd_bind_wp (rsd_add_u128_with_carry_spec a.w1 b.w1); intro p1a ⟨hc1a, hs1⟩
  rcases p1a with ⟨s1, c1a⟩; dsimp only at hc1a hs1
  apply rsd_bind_wp (rsd_add_u128_with_carry_spec s1 c0); intro p1b ⟨hc1b, hw1⟩
  rcases p1b with ⟨w1, c1b⟩; dsimp only at hc1b hw1
  have hc1_le : c1a.val + c1b.val ≤ UScalar.max .U128 := by rw [rsd_u128_max_val]; omega
  apply rsd_bind_wp (UScalar.add_spec (x := c1a) (y := c1b) hc1_le); intro c1 hc1
  apply rsd_bind_wp (rsd_checked_add_wp a.w2 b.w2); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some s2 =>
    dsimp only at ho
    apply rsd_bind_wp (rsd_checked_add_wp s2 c1); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; trivial
    | some w2 =>
      dsimp only at ho1
      rw [WP.spec_ok]; unfold rsdU384Val
      calc w2.val * 2 ^ 256 + w1.val * 2 ^ 128 + w0.val
          = (a.w2.val + b.w2.val + (c1a.val + c1b.val)) * 2 ^ 256 +
              w1.val * 2 ^ 128 + w0.val := by rw [ho1, ho, hc1]
        _ = (a.w2.val + b.w2.val) * 2 ^ 256 + c1a.val * 2 ^ 256 +
              (w1.val + c1b.val * 2 ^ 128) * 2 ^ 128 + w0.val := by ring
        _ = (a.w2.val + b.w2.val) * 2 ^ 256 + (s1.val + c1a.val * 2 ^ 128) * 2 ^ 128 +
              (w0.val + c0.val * 2 ^ 128) := by rw [hw1]; ring
        _ = (a.w2.val + b.w2.val) * 2 ^ 256 + (a.w1.val + b.w1.val) * 2 ^ 128 +
              (a.w0.val + b.w0.val) := by rw [hs1, hw0]
        _ = (a.w2.val * 2 ^ 256 + a.w1.val * 2 ^ 128 + a.w0.val) +
              (b.w2.val * 2 ^ 256 + b.w1.val * 2 ^ 128 + b.w0.val) := by ring

private theorem rsd_sub_u384_ge_spec (a b : restricted_shares_dilution.U384) :
    restricted_shares_dilution.sub_u384_ge a b ⦃ o =>
      match o with
      | none => rsdU384Val a < rsdU384Val b
      | some out => rsdU384Val b ≤ rsdU384Val a ∧ rsdU384Val out + rsdU384Val b = rsdU384Val a ⦄ := by
  unfold restricted_shares_dilution.sub_u384_ge
  apply rsd_bind_wp (rsd_cmp_u384_spec a b); intro ro ⟨hlt, _, _⟩
  apply rsd_bind_wp (rsd_ratio_ord_eq_wp ro RatioOrdering.Less); intro b1 hb1
  cases b1 with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]; exact hlt.mp (hb1.mp rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hge : rsdU384Val b ≤ rsdU384Val a := by
      by_contra h
      exact Bool.false_ne_true (hb1.mpr (hlt.mpr (by omega)))
    apply rsd_bind_wp (rsd_sub_u128_with_borrow_spec a.w0 b.w0); intro p0 ⟨hb0, hw0⟩
    rcases p0 with ⟨w0, b0⟩; dsimp only at hb0 hw0
    apply rsd_bind_wp (rsd_sub_u128_with_borrow_spec a.w1 b.w1); intro p1a ⟨hb1a, hd1a⟩
    rcases p1a with ⟨d1a, b1a⟩; dsimp only at hb1a hd1a
    apply rsd_bind_wp (rsd_sub_u128_with_borrow_spec d1a b0); intro p1b ⟨hb1b, hw1⟩
    rcases p1b with ⟨w1, b1b⟩; dsimp only at hb1b hw1
    have hb11_le : b1a.val + b1b.val ≤ UScalar.max .U128 := by rw [rsd_u128_max_val]; omega
    apply rsd_bind_wp (UScalar.add_spec (x := b1a) (y := b1b) hb11_le); intro b11 hb11
    have ha0 : a.w0.val < 2 ^ 128 := by scalar_tac
    have ha1 : a.w1.val < 2 ^ 128 := by scalar_tac
    have hb0_lt : b.w0.val < 2 ^ 128 := by scalar_tac
    have hb1_lt : b.w1.val < 2 ^ 128 := by scalar_tac
    have hlow : w1.val * 2 ^ 128 + w0.val + (b.w1.val * 2 ^ 128 + b.w0.val) =
        (a.w1.val * 2 ^ 128 + a.w0.val) + b11.val * 2 ^ 256 := by
      calc w1.val * 2 ^ 128 + w0.val + (b.w1.val * 2 ^ 128 + b.w0.val)
          = (w1.val + b0.val) * 2 ^ 128 + b.w1.val * 2 ^ 128 + (w0.val + b.w0.val) -
              b0.val * 2 ^ 128 := by omega
        _ = (d1a.val + b1b.val * 2 ^ 128) * 2 ^ 128 + b.w1.val * 2 ^ 128 +
              (a.w0.val + b0.val * 2 ^ 128) - b0.val * 2 ^ 128 := by rw [hw1, hw0]
        _ = (d1a.val + b.w1.val) * 2 ^ 128 + a.w0.val + b1b.val * 2 ^ 256 := by omega
        _ = (a.w1.val + b1a.val * 2 ^ 128) * 2 ^ 128 + a.w0.val + b1b.val * 2 ^ 256 := by rw [hd1a]
        _ = (a.w1.val * 2 ^ 128 + a.w0.val) + (b1a.val + b1b.val) * 2 ^ 256 := by ring
        _ = (a.w1.val * 2 ^ 128 + a.w0.val) + b11.val * 2 ^ 256 := by rw [hb11]
    have hw2_ge : b.w2.val + b11.val ≤ a.w2.val := by
      unfold rsdU384Val at hge
      have hw0_lt : w0.val < 2 ^ 128 := by scalar_tac
      have hw1_lt : w1.val < 2 ^ 128 := by scalar_tac
      have hdiff_ge : (b.w2.val + b11.val) * 2 ^ 256 ≤ a.w2.val * 2 ^ 256 + (w1.val * 2 ^ 128 + w0.val) := by
        linarith
      have hlow_lt : w1.val * 2 ^ 128 + w0.val < 2 ^ 256 := by
        have : w1.val ≤ 2 ^ 128 - 1 := by omega
        have : w0.val ≤ 2 ^ 128 - 1 := by omega
        nlinarith
      by_contra hlt2
      have hge2 : a.w2.val + 1 ≤ b.w2.val + b11.val := by omega
      have hmul2 : (a.w2.val + 1) * 2 ^ 256 ≤ (b.w2.val + b11.val) * 2 ^ 256 :=
        Nat.mul_le_mul_right _ hge2
      linarith
    obtain ⟨i, hi_eq, hi⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := a.w2) (y := b.w2) (by omega))
    rw [hi_eq, bind_tc_ok]
    obtain ⟨w2, hw2_eq, hw2⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := i) (y := b11) (by omega))
    rw [hw2_eq, bind_tc_ok, WP.spec_ok]
    refine ⟨hge, ?_⟩
    unfold rsdU384Val
    have hw2_sum : w2.val + b.w2.val + b11.val = a.w2.val := by omega
    calc (w2.val * 2 ^ 256 + w1.val * 2 ^ 128 + w0.val) +
            (b.w2.val * 2 ^ 256 + b.w1.val * 2 ^ 128 + b.w0.val)
        = (w2.val + b.w2.val) * 2 ^ 256 +
            (w1.val * 2 ^ 128 + w0.val + (b.w1.val * 2 ^ 128 + b.w0.val)) := by ring
      _ = (w2.val + b.w2.val) * 2 ^ 256 +
            ((a.w1.val * 2 ^ 128 + a.w0.val) + b11.val * 2 ^ 256) := by rw [hlow]
      _ = (w2.val + b.w2.val + b11.val) * 2 ^ 256 + a.w1.val * 2 ^ 128 + a.w0.val := by ring
      _ = a.w2.val * 2 ^ 256 + a.w1.val * 2 ^ 128 + a.w0.val := by rw [hw2_sum]

private theorem rsd_div_rem_u384_by_u128_spec
    (n : restricted_shares_dilution.U384) (d : Std.U128) :
    restricted_shares_dilution.div_rem_u384_by_u128 n d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some (q, r) =>
          0 < d.val ∧ r.val < d.val ∧ rsdU384Val q * d.val + r.val = rsdU384Val n ⦄ := by
  unfold restricted_shares_dilution.div_rem_u384_by_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := rsd_u128_pos hd0
    apply rsd_bind_wp (rsd_u128_div_wp n.w2 d hd_pos); intro q2 hq2
    apply rsd_bind_wp (rsd_u128_rem_wp n.w2 d hd_pos); intro r2 hr2
    apply rsd_bind_wp (div_rem_u256_by_u128_spec { hi := r2, lo := n.w1 } d); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; exact ho1
    | some p1 =>
      rcases p1 with ⟨q1_u256, r1⟩
      rcases ho1 with ⟨_, hr1_lt, hq1_id⟩
      apply rsd_bind_wp (div_rem_u256_by_u128_spec { hi := r1, lo := n.w0 } d); intro o0 ho0
      cases o0 with
      | none => rw [WP.spec_ok]; exact ho0
      | some p0 =>
        rcases p0 with ⟨q0_u256, r0⟩
        rcases ho0 with ⟨_, hr0_lt, hq0_id⟩
        simp only []
        refine ⟨hd_pos, hr0_lt, ?_⟩
        have hr2_lt : r2.val < d.val := by rw [hr2]; exact Nat.mod_lt _ hd_pos
        have hw1_lt : n.w1.val < 2 ^ 128 := by scalar_tac
        have hw0_lt : n.w0.val < 2 ^ 128 := by scalar_tac
        have hq1_hi0 : q1_u256.hi.val = 0 := by
          unfold u256Val at hq1_id
          have : q1_u256.hi.val * 2 ^ 128 * d.val < 2 ^ 128 * d.val := by nlinarith
          have : q1_u256.hi.val < 1 := by nlinarith
          omega
        have hq0_hi0 : q0_u256.hi.val = 0 := by
          unfold u256Val at hq0_id
          have : q0_u256.hi.val * 2 ^ 128 * d.val < 2 ^ 128 * d.val := by nlinarith
          have : q0_u256.hi.val < 1 := by nlinarith
          omega
        have h2_id : q2.val * d.val + r2.val = n.w2.val := by
          rw [hq2, hr2]; exact Nat.div_add_mod' n.w2.val d.val
        have h1_id : q1_u256.lo.val * d.val + r1.val = r2.val * 2 ^ 128 + n.w1.val := by
          unfold u256Val at hq1_id; rw [hq1_hi0] at hq1_id; simpa using hq1_id
        have h0_id : q0_u256.lo.val * d.val + r0.val = r1.val * 2 ^ 128 + n.w0.val := by
          unfold u256Val at hq0_id; rw [hq0_hi0] at hq0_id; simpa using hq0_id
        unfold rsdU384Val
        nlinarith

private theorem rsd_gcd_u384_u128_spec (a : restricted_shares_dilution.U384) (d : Std.U128) :
    restricted_shares_dilution.gcd_u384_u128 a d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some g => 0 < d.val ∧ 0 < g.val ∧ g.val = Nat.gcd (rsdU384Val a) d.val ⦄ := by
  unfold restricted_shares_dilution.gcd_u384_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := rsd_u128_pos hd0
    apply rsd_bind_wp (rsd_div_rem_u384_by_u128_spec a d); intro od hod
    cases od with
    | none => rw [WP.spec_ok]; exact hod
    | some p =>
      rcases p with ⟨q, rem⟩
      rcases hod with ⟨_, hrem_lt, hdiv_id⟩
      apply rsd_bind_wp (gcd_u128_spec d rem); intro g hg
      rw [WP.spec_ok]
      have hrem_mod : rem.val = rsdU384Val a % d.val := by
        rw [← hdiv_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hg_eq : g.val = Nat.gcd (rsdU384Val a) d.val := by
        rw [hg, hrem_mod, Nat.gcd_comm, ← Nat.gcd_rec]
        exact Nat.gcd_comm _ _
      refine ⟨hd_pos, ?_, hg_eq⟩
      rw [hg_eq]; exact Nat.gcd_pos_of_pos_right _ hd_pos

private theorem rsd_reduce_u384_3_body
    (n : restricted_shares_dilution.U384) (d1 d2 d3 : Std.U128)
    (hd1 : 0 < d1.val) (hd2 : 0 < d2.val) (hd3 : 0 < d3.val) :
    (do
      let o ← restricted_shares_dilution.gcd_u384_u128 n d1
      match o with
      | none => ok none
      | some g1 =>
        let o1 ← restricted_shares_dilution.div_rem_u384_by_u128 n g1
        match o1 with
        | none => ok none
        | some p =>
          let (n1, _) := p
          let d1_red ← d1 / g1
          let o2 ← restricted_shares_dilution.gcd_u384_u128 n1 d2
          match o2 with
          | none => ok none
          | some g2 =>
            let o3 ← restricted_shares_dilution.div_rem_u384_by_u128 n1 g2
            match o3 with
            | none => ok none
            | some p1 =>
              let (n2, _) := p1
              let d2_red ← d2 / g2
              let o4 ← restricted_shares_dilution.gcd_u384_u128 n2 d3
              match o4 with
              | none => ok none
              | some g3 =>
                let o5 ← restricted_shares_dilution.div_rem_u384_by_u128 n2 g3
                match o5 with
                | none => ok none
                | some p2 =>
                  let (n3, _) := p2
                  let d3_red ← d3 / g3
                  if n3.w2 != 0#u128 then ok none
                  else if n3.w1 != 0#u128 then ok none
                  else
                    let o6 ← lift (U128.checked_mul d1_red d2_red)
                    match o6 with
                    | none => ok none
                    | some d12 =>
                      let o7 ← lift (U128.checked_mul d12 d3_red)
                      match o7 with
                      | none => ok none
                      | some den => ok (some ({ num := n3.w0, den } : RationalU128))) ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
          r.num.val * (d1.val * d2.val * d3.val) = rsdU384Val n * r.den.val ⦄ := by
  apply rsd_bind_wp (rsd_gcd_u384_u128_spec n d1); intro og1 hg1
  cases og1 with
  | none => rw [WP.spec_ok]; trivial
  | some g1 =>
    rcases hg1 with ⟨_, hg1_pos, hg1_eq⟩
    apply rsd_bind_wp (rsd_div_rem_u384_by_u128_spec n g1); intro on1 hn1
    cases on1 with
    | none => rw [WP.spec_ok]; trivial
    | some p =>
      rcases p with ⟨n1, r1⟩; rcases hn1 with ⟨_, hr1_lt, hn1_id⟩
      apply rsd_bind_wp (rsd_u128_div_wp d1 g1 hg1_pos); intro d1_red hd1_red
      apply rsd_bind_wp (rsd_gcd_u384_u128_spec n1 d2); intro og2 hg2
      cases og2 with
      | none => rw [WP.spec_ok]; trivial
      | some g2 =>
        rcases hg2 with ⟨_, hg2_pos, hg2_eq⟩
        apply rsd_bind_wp (rsd_div_rem_u384_by_u128_spec n1 g2); intro on2 hn2
        cases on2 with
        | none => rw [WP.spec_ok]; trivial
        | some p1 =>
          rcases p1 with ⟨n2, r2⟩; rcases hn2 with ⟨_, hr2_lt, hn2_id⟩
          apply rsd_bind_wp (rsd_u128_div_wp d2 g2 hg2_pos); intro d2_red hd2_red
          apply rsd_bind_wp (rsd_gcd_u384_u128_spec n2 d3); intro og3 hg3
          cases og3 with
          | none => rw [WP.spec_ok]; trivial
          | some g3 =>
            rcases hg3 with ⟨_, hg3_pos, hg3_eq⟩
            apply rsd_bind_wp (rsd_div_rem_u384_by_u128_spec n2 g3); intro on3 hn3
            cases on3 with
            | none => rw [WP.spec_ok]; trivial
            | some p2 =>
              rcases p2 with ⟨n3, r3⟩; rcases hn3 with ⟨_, hr3_lt, hn3_id⟩
              apply rsd_bind_wp (rsd_u128_div_wp d3 g3 hg3_pos); intro d3_red hd3_red
              by_cases hw2 : (n3.w2 != 0#u128) = true
              · simp only [hw2, ↓reduceIte, WP.spec_ok]
              · simp only [hw2, Bool.false_eq_true, ↓reduceIte]
                by_cases hw1 : (n3.w1 != 0#u128) = true
                · simp only [hw1, ↓reduceIte, WP.spec_ok]
                · simp only [hw1, Bool.false_eq_true, ↓reduceIte]
                  apply rsd_bind_wp (rsd_checked_mul_wp d1_red d2_red); intro o6 ho6
                  cases o6 with
                  | none => rw [WP.spec_ok]; trivial
                  | some d12 =>
                    dsimp only at ho6
                    apply rsd_bind_wp (rsd_checked_mul_wp d12 d3_red); intro o7 ho7
                    cases o7 with
                    | none => rw [WP.spec_ok]; trivial
                    | some den =>
                      dsimp only at ho7; rw [WP.spec_ok]
                      have hw2_0 : n3.w2.val = 0 := by
                        have : n3.w2 = 0#u128 := by
                          by_contra hne; apply hw2; simp [bne_iff_ne, hne]
                        rw [this]; decide
                      have hw1_0 : n3.w1.val = 0 := by
                        have : n3.w1 = 0#u128 := by
                          by_contra hne; apply hw1; simp [bne_iff_ne, hne]
                        rw [this]; decide
                      have hn3_val : rsdU384Val n3 = n3.w0.val := by
                        unfold rsdU384Val; rw [hw2_0, hw1_0]; simp
                      have hg1_n : g1.val ∣ rsdU384Val n := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
                      have hg1_d : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
                      have hr1_0 : r1.val = 0 := by
                        have : r1.val = rsdU384Val n % g1.val := by
                          rw [← hn1_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
                        rw [this, Nat.mod_eq_zero_of_dvd hg1_n]
                      have hn1_mul : rsdU384Val n1 * g1.val = rsdU384Val n := by
                        rw [hr1_0, add_zero] at hn1_id; exact hn1_id
                      have hd1_mul : d1_red.val * g1.val = d1.val := by
                        rw [hd1_red, Nat.div_mul_cancel hg1_d]
                      have hg2_n : g2.val ∣ rsdU384Val n1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
                      have hg2_d : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
                      have hr2_0 : r2.val = 0 := by
                        have : r2.val = rsdU384Val n1 % g2.val := by
                          rw [← hn2_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
                        rw [this, Nat.mod_eq_zero_of_dvd hg2_n]
                      have hn2_mul : rsdU384Val n2 * g2.val = rsdU384Val n1 := by
                        rw [hr2_0, add_zero] at hn2_id; exact hn2_id
                      have hd2_mul : d2_red.val * g2.val = d2.val := by
                        rw [hd2_red, Nat.div_mul_cancel hg2_d]
                      have hg3_n : g3.val ∣ rsdU384Val n2 := by rw [hg3_eq]; exact Nat.gcd_dvd_left _ _
                      have hg3_d : g3.val ∣ d3.val := by rw [hg3_eq]; exact Nat.gcd_dvd_right _ _
                      have hr3_0 : r3.val = 0 := by
                        have : r3.val = rsdU384Val n2 % g3.val := by
                          rw [← hn3_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr3_lt]
                        rw [this, Nat.mod_eq_zero_of_dvd hg3_n]
                      have hn3_mul : n3.w0.val * g3.val = rsdU384Val n2 := by
                        rw [hr3_0, add_zero, hn3_val] at hn3_id; exact hn3_id
                      have hd3_mul : d3_red.val * g3.val = d3.val := by
                        rw [hd3_red, Nat.div_mul_cancel hg3_d]
                      have hd1_pos' : 0 < d1_red.val := by
                        apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hd1_mul; omega
                      have hd2_pos' : 0 < d2_red.val := by
                        apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hd2_mul; omega
                      have hd3_pos' : 0 < d3_red.val := by
                        apply Nat.pos_of_ne_zero; intro h; rw [h, zero_mul] at hd3_mul; omega
                      have hcop1 : Nat.Coprime (rsdU384Val n1) d1_red.val := by
                        have hdiv : rsdU384Val n1 = rsdU384Val n / g1.val := by
                          rw [← hn1_mul, Nat.mul_div_cancel _ hg1_pos]
                        rw [hdiv, hd1_red, hg1_eq]
                        exact Nat.coprime_div_gcd_div_gcd (by rw [← hg1_eq]; exact hg1_pos)
                      have hcop2 : Nat.Coprime (rsdU384Val n2) d2_red.val := by
                        have hdiv : rsdU384Val n2 = rsdU384Val n1 / g2.val := by
                          rw [← hn2_mul, Nat.mul_div_cancel _ hg2_pos]
                        rw [hdiv, hd2_red, hg2_eq]
                        exact Nat.coprime_div_gcd_div_gcd (by rw [← hg2_eq]; exact hg2_pos)
                      have hcop3 : Nat.Coprime n3.w0.val d3_red.val := by
                        have hdiv : n3.w0.val = rsdU384Val n2 / g3.val := by
                          rw [← hn3_mul, Nat.mul_div_cancel _ hg3_pos]
                        rw [hdiv, hd3_red, hg3_eq]
                        exact Nat.coprime_div_gcd_div_gcd (by rw [← hg3_eq]; exact hg3_pos)
                      have hdvd_32 : n3.w0.val ∣ rsdU384Val n2 := ⟨g3.val, hn3_mul.symm⟩
                      have hdvd_21 : rsdU384Val n2 ∣ rsdU384Val n1 := ⟨g2.val, hn2_mul.symm⟩
                      have hc1' : Nat.Coprime n3.w0.val d1_red.val :=
                        Nat.Coprime.coprime_dvd_left (dvd_trans hdvd_32 hdvd_21) hcop1
                      have hc2' : Nat.Coprime n3.w0.val d2_red.val :=
                        Nat.Coprime.coprime_dvd_left hdvd_32 hcop2
                      have hcop : Nat.Coprime n3.w0.val den.val := by
                        rw [ho7, ho6]; exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hc1' hc2') hcop3
                      refine ⟨by rw [ho7, ho6]; exact Nat.mul_pos (Nat.mul_pos hd1_pos' hd2_pos') hd3_pos',
                        hcop, ?_⟩
                      calc n3.w0.val * (d1.val * d2.val * d3.val)
                          = n3.w0.val * ((d1_red.val * g1.val) * (d2_red.val * g2.val) *
                              (d3_red.val * g3.val)) := by rw [hd1_mul, hd2_mul, hd3_mul]
                        _ = (((n3.w0.val * g3.val) * g2.val) * g1.val) *
                              ((d1_red.val * d2_red.val) * d3_red.val) := by ring
                        _ = ((rsdU384Val n2 * g2.val) * g1.val) * den.val := by
                              rw [hn3_mul, ← ho6, ← ho7]
                        _ = (rsdU384Val n1 * g1.val) * den.val := by rw [hn2_mul]
                        _ = rsdU384Val n * den.val := by rw [hn1_mul]

private theorem rsd_reduce_u384_over_3_factors_spec
    (n : restricted_shares_dilution.U384) (d1 d2 d3 : Std.U128) :
    restricted_shares_dilution.reduce_u384_over_3_factors n d1 d2 d3 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
          r.num.val * (d1.val * d2.val * d3.val) = rsdU384Val n * r.den.val ⦄ := by
  unfold restricted_shares_dilution.reduce_u384_over_3_factors
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := rsd_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := rsd_u128_pos hd2
      by_cases hd3 : d3 = 0#u128
      · simp only [hd3, ↓reduceIte, WP.spec_ok]
      · simp only [hd3, ↓reduceIte]
        have hd3_pos : 0 < d3.val := rsd_u128_pos hd3
        have hbody := rsd_reduce_u384_3_body n d1 d2 d3 hd1_pos hd2_pos hd3_pos
        have hwrap : ∀ (opt : Option RationalU128),
            (match opt with
              | none => True
              | some r => 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
                  r.num.val * (d1.val * d2.val * d3.val) = rsdU384Val n * r.den.val) →
            (match opt with
              | none => True
              | some r => 0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧
                  Nat.Coprime r.num.val r.den.val ∧
                  r.num.val * (d1.val * d2.val * d3.val) = rsdU384Val n * r.den.val) := by
          intro opt ho; cases opt with
          | none => trivial
          | some r => exact ⟨hd1_pos, hd2_pos, hd3_pos, ho⟩
        by_cases hw2 : n.w2 = 0#u128
        · simp only [hw2, ↓reduceIte]
          by_cases hw1 : n.w1 = 0#u128
          · simp only [hw1, ↓reduceIte]
            by_cases hw0 : n.w0 = 0#u128
            · simp only [hw0, ↓reduceIte, WP.spec_ok]
              have hz : rsdU384Val n = 0 := by unfold rsdU384Val; rw [hw2, hw1, hw0]; decide
              refine ⟨hd1_pos, hd2_pos, hd3_pos, by decide, by simp, ?_⟩
              rw [hz]; simp
            · simp only [hw0, ↓reduceIte]
              exact rsd_mono_wp hbody hwrap
          · simp only [hw1, ↓reduceIte]
            exact rsd_mono_wp hbody hwrap
        · simp only [hw2, ↓reduceIte]
          exact rsd_mono_wp hbody hwrap

private theorem rsd_reduce_signed_u384_over_3_factors_spec
    (is_neg : Bool) (n : restricted_shares_dilution.U384) (d1 d2 d3 : Std.U128) :
    restricted_shares_dilution.reduce_signed_u384_over_3_factors is_neg n d1 d2 d3 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧
          Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) =
            (if is_neg then -(rsdU384Val n : ℤ) else (rsdU384Val n : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold restricted_shares_dilution.reduce_signed_u384_over_3_factors
  apply rsd_bind_wp (rsd_reduce_u384_over_3_factors_spec n d1 d2 d3); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some r =>
    dsimp only
    rcases ho with ⟨hd1, hd2, hd3, hr_den, hr_cop, hr_cross⟩
    have hr_cross_i : (r.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) =
        (rsdU384Val n : ℤ) * (r.den.val : ℤ) := by exact_mod_cast hr_cross
    by_cases hneg : is_neg = true
    · simp only [hneg, ↓reduceIte, bind_tc_ok]
      apply rsd_bind_wp
        (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 }
          { hi := 0#u128, lo := r.num } r.den)
      intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨num, den⟩
        rcases ho1 with ⟨_, hden_pos, hcop, hcross⟩
        simp only []
        refine ⟨hd1, hd2, hd3, hden_pos, hcop, ?_⟩
        have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
        have hrn : u256Val { hi := 0#u128, lo := r.num } = r.num.val := by
          unfold u256Val
          have h0 : (0#u128 : Std.U128).val = 0 := by decide
          rw [h0]; simp
        rw [hz, hrn] at hcross
        simp only [Nat.cast_zero, zero_sub] at hcross
        have hcross' : num.val * (r.den.val : ℤ) = -(r.num.val : ℤ) * (den.val : ℤ) := by linarith
        apply mul_right_cancel₀ (by positivity : (r.den.val : ℤ) ≠ 0)
        calc (num.val * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ))) * (r.den.val : ℤ)
            = (num.val * (r.den.val : ℤ)) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) := by ring
          _ = (-(r.num.val : ℤ) * (den.val : ℤ)) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) := by
                rw [hcross']
          _ = -((r.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ))) * (den.val : ℤ) := by
                ring
          _ = -((rsdU384Val n : ℤ) * (r.den.val : ℤ)) * (den.val : ℤ) := by rw [hr_cross_i]
          _ = (-(rsdU384Val n : ℤ) * (den.val : ℤ)) * (r.den.val : ℤ) := by ring
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
      apply rsd_bind_wp
        (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := r.num }
          { hi := 0#u128, lo := 0#u128 } r.den)
      intro o1 ho1
      cases o1 with
      | none => rw [WP.spec_ok]; trivial
      | some p =>
        rcases p with ⟨num, den⟩
        rcases ho1 with ⟨_, hden_pos, hcop, hcross⟩
        simp only []
        refine ⟨hd1, hd2, hd3, hden_pos, hcop, ?_⟩
        have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; decide
        have hrn : u256Val { hi := 0#u128, lo := r.num } = r.num.val := by
          unfold u256Val
          have h0 : (0#u128 : Std.U128).val = 0 := by decide
          rw [h0]; simp
        rw [hz, hrn] at hcross
        simp only [Nat.cast_zero, sub_zero] at hcross
        have hcross' : num.val * (r.den.val : ℤ) = (r.num.val : ℤ) * (den.val : ℤ) := by linarith
        apply mul_right_cancel₀ (by positivity : (r.den.val : ℤ) ≠ 0)
        calc (num.val * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ))) * (r.den.val : ℤ)
            = (num.val * (r.den.val : ℤ)) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) := by ring
          _ = ((r.num.val : ℤ) * (den.val : ℤ)) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) := by
                rw [hcross']
          _ = ((r.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ))) * (den.val : ℤ) := by
                ring
          _ = ((rsdU384Val n : ℤ) * (r.den.val : ℤ)) * (den.val : ℤ) := by rw [hr_cross_i]
          _ = ((rsdU384Val n : ℤ) * (den.val : ℤ)) * (r.den.val : ℤ) := by ring

private theorem rsd_div_rational_i128_by_u128_spec (value : RationalI128) (divisor : Std.U128) :
    restricted_shares_dilution.div_rational_i128_by_u128 value divisor ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < value.den.val ∧ 0 < divisor.val ∧ 0 < r.den.val ∧
          Nat.Coprime r.num.val.natAbs r.den.val ∧
          r.num.val * ((value.den.val : ℤ) * (divisor.val : ℤ)) = value.num.val * (r.den.val : ℤ) ⦄ := by
  unfold restricted_shares_dilution.div_rational_i128_by_u128
  by_cases hvd : value.den = 0#u128
  · simp only [hvd, ↓reduceIte, WP.spec_ok]
  · simp only [hvd, ↓reduceIte]
    by_cases hdiv : divisor = 0#u128
    · simp only [hdiv, ↓reduceIte, WP.spec_ok]
    · simp only [hdiv, ↓reduceIte]
      have h1u : (1#u128 : Std.U128).val = 1 := by decide
      apply rsd_bind_wp (non_negative_i128_to_u128_spec value.num); intro o ho
      cases o with
      | none =>
        dsimp only at ho
        apply rsd_bind_wp (negative_i128_magnitude_spec value.num); intro o1 ho1
        cases o1 with
        | none => rw [WP.spec_ok]; trivial
        | some mag =>
          rcases ho1 with ⟨_, hmag_eq⟩
          have hred := rsd_reduce_signed_u384_over_3_factors_spec true
            { w2 := 0#u128, w1 := 0#u128, w0 := mag } value.den divisor 1#u128
          apply rsd_mono_wp hred; intro opt hopt
          cases opt with
          | none => trivial
          | some r =>
            rcases hopt with ⟨hvd_p, hdiv_p, _, hr_d, hr_c, hr_id⟩
            refine ⟨hvd_p, hdiv_p, hr_d, hr_c, ?_⟩
            have hu : rsdU384Val { w2 := 0#u128, w1 := 0#u128, w0 := mag } = mag.val := by
              unfold rsdU384Val
              have h0 : (0#u128 : Std.U128).val = 0 := by decide
              rw [h0]; simp
            simp only [↓reduceIte, hu, h1u, Nat.cast_one, mul_one] at hr_id
            rw [hr_id, hmag_eq]; ring
      | some mag =>
        rcases ho with ⟨hmag_eq, _⟩
        have hred := rsd_reduce_signed_u384_over_3_factors_spec false
          { w2 := 0#u128, w1 := 0#u128, w0 := mag } value.den divisor 1#u128
        apply rsd_mono_wp hred; intro opt hopt
        cases opt with
        | none => trivial
        | some r =>
          rcases hopt with ⟨hvd_p, hdiv_p, _, hr_d, hr_c, hr_id⟩
          refine ⟨hvd_p, hdiv_p, hr_d, hr_c, ?_⟩
          have hu : rsdU384Val { w2 := 0#u128, w1 := 0#u128, w0 := mag } = mag.val := by
            unfold rsdU384Val
            have h0 : (0#u128 : Std.U128).val = 0 := by decide
            rw [h0]; simp
          simp only [Bool.false_eq_true, ↓reduceIte, hu, h1u, Nat.cast_one, mul_one] at hr_id
          rw [hr_id, hmag_eq]

private theorem rsd_validate_tranche_shares_positive_loop_aux :
    ∀ (rem : ℕ) (tranches : Slice KernelRestrictedReleaseTranche) (i : Std.Usize),
      (hsum : i.val + rem = tranches.val.length) →
      (∀ k, (hk : k < i.val) → 0 < (tranches.val[k]'(by omega)).shares_released.val) →
      restricted_shares_dilution.validate_tranche_shares_positive_loop tranches i ⦃ res =>
        match res with
        | core.result.Result.Ok _ =>
            ∀ k, (hk : k < tranches.val.length) → 0 < tranches.val[k].shares_released.val
        | core.result.Result.Err (RestrictedSharesKernelError.ZeroTrancheShares idx) =>
            ∃ (hidx : idx.val < tranches.val.length),
              (∀ k, (hk : k < idx.val) → 0 < (tranches.val[k]'(Nat.lt_trans hk hidx)).shares_released.val) ∧
              tranches.val[idx.val].shares_released.val = 0
        | core.result.Result.Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro tranches i hsum hpref
    unfold restricted_shares_dilution.validate_tranche_shares_positive_loop
    rw [loop]
    unfold restricted_shares_dilution.validate_tranche_shares_positive_loop.body
    have hnotlt : ¬(i < Slice.len tranches) := by
      have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    simp only [hnotlt, ↓reduceIte, WP.spec_ok]
    intro k hk; exact hpref k (by omega)
  | succ rem ih =>
    intro tranches i hsum hpref
    unfold restricted_shares_dilution.validate_tranche_shares_positive_loop
    rw [loop]
    unfold restricted_shares_dilution.validate_tranche_shares_positive_loop.body
    have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
    have hlt : i < Slice.len tranches := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hi_lt : i.val < tranches.val.length := by omega
    obtain ⟨t, ht_eq, ht_val⟩ :=
      WP.spec_imp_exists (Slice.index_usize_spec tranches i (by omega))
    rw [ht_eq, bind_tc_ok]
    by_cases hz : t.shares_released = 0#u128
    · simp only [hz, ↓reduceIte, WP.spec_ok]
      refine ⟨hi_lt, hpref, ?_⟩
      have : tranches.val[i.val] = t := by simpa using ht_val.symm
      rw [this, hz]; decide
    · simp only [hz, ↓reduceIte]
      have ht_pos : 0 < t.shares_released.val := rsd_u128_pos hz
      have hi1_le : i.val + 1 ≤ UScalar.max .Usize := by
        have : tranches.val.length ≤ UScalar.max .Usize := by scalar_tac
        omega
      obtain ⟨i2, hi2_eq, hi2⟩ :=
        WP.spec_imp_exists (UScalar.add_spec (x := i) (y := 1#usize) hi1_le)
      have h1z : (1#usize : Std.Usize).val = 1 := by decide
      rw [h1z] at hi2
      rw [hi2_eq, bind_tc_ok]
      dsimp only
      have hpref' : ∀ k, (hk : k < i2.val) → 0 < (tranches.val[k]'(by omega)).shares_released.val := by
        intro k hk
        by_cases hki : k < i.val
        · exact hpref k hki
        · have hkeq : k = i.val := by omega
          subst hkeq
          have : tranches.val[i.val] = t := by simpa using ht_val.symm
          rw [this]; exact ht_pos
      have hrec := ih tranches i2 (by omega) hpref'
      unfold restricted_shares_dilution.validate_tranche_shares_positive_loop at hrec
      exact hrec

private theorem rsd_validate_tranche_shares_positive_spec
    (tranches : Slice KernelRestrictedReleaseTranche) :
    restricted_shares_dilution.validate_tranche_shares_positive tranches ⦃ res =>
      match res with
      | core.result.Result.Ok _ =>
          ∀ k, (hk : k < tranches.val.length) → 0 < tranches.val[k].shares_released.val
      | core.result.Result.Err (RestrictedSharesKernelError.ZeroTrancheShares idx) =>
          ∃ (hidx : idx.val < tranches.val.length),
            (∀ k, (hk : k < idx.val) → 0 < (tranches.val[k]'(Nat.lt_trans hk hidx)).shares_released.val) ∧
            tranches.val[idx.val].shares_released.val = 0
      | core.result.Result.Err _ => False ⦄ := by
  unfold restricted_shares_dilution.validate_tranche_shares_positive
  have h0z : (0#usize : Std.Usize).val = 0 := by decide
  exact rsd_validate_tranche_shares_positive_loop_aux tranches.val.length tranches 0#usize
    (by omega) (fun k hk => by omega)

private theorem rsd_validate_tranche_sum_bounded_loop_aux :
    ∀ (rem : ℕ) (restricted_shares : Std.U128)
      (tranches : Slice KernelRestrictedReleaseTranche) (sum : U256) (j : Std.Usize),
      tranches.val.length ≤ 16 →
      j.val + rem = tranches.val.length →
      u256Val sum = rsdTrancheSharesSum (tranches.val.take j.val) →
      restricted_shares_dilution.validate_tranche_sum_bounded_loop restricted_shares tranches sum j ⦃ res =>
        match res with
        | core.result.Result.Ok _ => rsdTrancheSharesSum tranches.val ≤ restricted_shares.val
        | core.result.Result.Err RestrictedSharesKernelError.ReleaseSharesExceedRestricted =>
            restricted_shares.val < rsdTrancheSharesSum tranches.val
        | core.result.Result.Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro restricted_shares tranches sum j hlen16 hsum_j hacc
    unfold restricted_shares_dilution.validate_tranche_sum_bounded_loop
    rw [loop]; dsimp only
    have htake : tranches.val.take j.val = tranches.val := List.take_of_length_le (by omega)
    rw [htake] at hacc
    have hrest : u256Val { hi := 0#u128, lo := restricted_shares } = restricted_shares.val := by
      unfold u256Val
      have h0 : (0#u128 : Std.U128).val = 0 := by decide
      rw [h0]; simp
    have hbody : restricted_shares_dilution.validate_tranche_sum_bounded_loop.body
        restricted_shares tranches sum j ⦃ cf =>
          ∃ r, cf = done r ∧
          (match r with
            | core.result.Result.Ok _ => rsdTrancheSharesSum tranches.val ≤ restricted_shares.val
            | core.result.Result.Err RestrictedSharesKernelError.ReleaseSharesExceedRestricted =>
                restricted_shares.val < rsdTrancheSharesSum tranches.val
            | core.result.Result.Err _ => False) ⦄ := by
      unfold restricted_shares_dilution.validate_tranche_sum_bounded_loop.body
      have hnotlt : ¬(j < Slice.len tranches) := by
        have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      simp only [hnotlt, ↓reduceIte]
      apply rsd_bind_wp (cmp_u256_spec sum { hi := 0#u128, lo := restricted_shares })
      intro ro ⟨_, _, hgt⟩
      apply rsd_bind_wp (rsd_ratio_ord_eq_wp ro RatioOrdering.Greater); intro b hb
      cases b with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        refine ⟨_, rfl, ?_⟩
        have := hgt.mp (hb.mp rfl)
        unfold u256Val at hacc hrest; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨_, rfl, ?_⟩
        by_contra hnot
        have : ({ hi := 0#u128, lo := restricted_shares } : U256).hi.val * 2 ^ 128 +
            ({ hi := 0#u128, lo := restricted_shares } : U256).lo.val <
            sum.hi.val * 2 ^ 128 + sum.lo.val := by
          unfold u256Val at hacc hrest; omega
        exact Bool.false_ne_true (hb.mpr (hgt.mpr this))
    obtain ⟨cf, hcf_eq, r, rfl, hr⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]; rw [WP.spec_ok]; exact hr
  | succ rem ih =>
    intro restricted_shares tranches sum j hlen16 hsum_j hacc
    unfold restricted_shares_dilution.validate_tranche_sum_bounded_loop
    rw [loop]; dsimp only
    have hj_lt : j.val < tranches.val.length := by omega
    have hbody : restricted_shares_dilution.validate_tranche_sum_bounded_loop.body
        restricted_shares tranches sum j ⦃ cf =>
          ∃ next j1, cf = cont (next, j1) ∧ j1.val = j.val + 1 ∧
            u256Val next = rsdTrancheSharesSum (tranches.val.take j1.val) ⦄ := by
      unfold restricted_shares_dilution.validate_tranche_sum_bounded_loop.body
      have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      have hlt : j < Slice.len tranches := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hidx_wp : Slice.index_usize tranches j ⦃ t => t = tranches.val[j.val]'hj_lt ⦄ := by
        obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec tranches j (by scalar_tac))
        rw [hx_eq, WP.spec_ok]; simpa using hx_val
      apply rsd_bind_wp hidx_wp; intro t ht_val
      apply rsd_bind_wp (add_u256_u128_spec sum t.shares_released); intro o ho
      cases o with
      | none =>
        dsimp only at ho
        have hle_take := rsd_tranche_sum_le_len_mul (tranches.val.take j.val)
        have hlen_take : (tranches.val.take j.val).length = j.val :=
          List.length_take_of_le (by omega)
        rw [hlen_take] at hle_take
        have ht_lt : t.shares_released.val < 2 ^ 128 := by scalar_tac
        have hbound : u256Val sum + t.shares_released.val < 2 ^ 256 := by
          have h16 : (j.val + 1) * 2 ^ 128 ≤ 16 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
          have h16lt : 16 * 2 ^ 128 < 2 ^ 256 := by decide
          have hmul_eq : j.val * 2 ^ 128 + 2 ^ 128 = (j.val + 1) * 2 ^ 128 := by ring
          omega
        omega
      | some next =>
        dsimp only at ho
        have hj1_le : j.val + 1 ≤ UScalar.max .Usize := by
          have : tranches.val.length ≤ UScalar.max .Usize := by scalar_tac
          omega
        apply rsd_bind_wp (UScalar.add_spec (x := j) (y := 1#usize) hj1_le); intro j1 hj1
        have h1z : (1#usize : Std.Usize).val = 1 := by decide
        rw [h1z] at hj1
        rw [WP.spec_ok]
        have h1 : tranches.val[j.val]'hj_lt = t := ht_val.symm
        refine ⟨next, j1, rfl, hj1, ?_⟩
        rw [hj1, rsd_tranche_sum_take_succ tranches.val j.val hj_lt, h1, ← hacc, ho]
    obtain ⟨cf, hcf_eq, next, j1, rfl, hj1, hnext⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]; dsimp only
    have hrec := ih restricted_shares tranches next j1 hlen16 (by omega) hnext
    unfold restricted_shares_dilution.validate_tranche_sum_bounded_loop at hrec
    exact hrec

private theorem rsd_validate_tranche_sum_bounded_spec
    (restricted_shares : Std.U128) (tranches : Slice KernelRestrictedReleaseTranche)
    (hlen16 : tranches.val.length ≤ 16) :
    restricted_shares_dilution.validate_tranche_sum_bounded restricted_shares tranches ⦃ res =>
      match res with
      | core.result.Result.Ok _ => rsdTrancheSharesSum tranches.val ≤ restricted_shares.val
      | core.result.Result.Err RestrictedSharesKernelError.ReleaseSharesExceedRestricted =>
          restricted_shares.val < rsdTrancheSharesSum tranches.val
      | core.result.Result.Err _ => False ⦄ := by
  unfold restricted_shares_dilution.validate_tranche_sum_bounded
  have h0z : (0#usize : Std.Usize).val = 0 := by decide
  apply rsd_validate_tranche_sum_bounded_loop_aux tranches.val.length restricted_shares tranches
    { hi := 0#u128, lo := 0#u128 } 0#usize hlen16 (by omega)
  rw [h0z]; unfold u256Val; simp [rsdTrancheSharesSum]

private theorem rsd_sum_triggered_releases_loop_aux :
    ∀ (rem : ℕ) (tranches : Slice KernelRestrictedReleaseTranche) (e_u128 released : Std.U128)
      (i : Std.Usize),
      i.val + rem = tranches.val.length →
      released.val = rsdTriggeredSharesSum (e_u128.val : ℤ) (tranches.val.take i.val) →
      restricted_shares_dilution.sum_triggered_releases_loop tranches e_u128 released i ⦃ o =>
        match o with
        | none => True
        | some out => out.val = rsdTriggeredSharesSum (e_u128.val : ℤ) tranches.val ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro tranches e_u128 released i hsum hacc
    unfold restricted_shares_dilution.sum_triggered_releases_loop
    rw [loop]; dsimp only
    unfold restricted_shares_dilution.sum_triggered_releases_loop.body
    have hnotlt : ¬(i < Slice.len tranches) := by
      have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    simp only [hnotlt, ↓reduceIte, WP.spec_ok]
    have htake : tranches.val.take i.val = tranches.val := List.take_of_length_le (by omega)
    rw [htake] at hacc; exact hacc
  | succ rem ih =>
    intro tranches e_u128 released i hsum hacc
    unfold restricted_shares_dilution.sum_triggered_releases_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < tranches.val.length := by omega
    have hbody : restricted_shares_dilution.sum_triggered_releases_loop.body
        tranches e_u128 released i ⦃ cf =>
          match cf with
          | done none => True
          | done (some _) => False
          | cont (next, i2) =>
              i2.val = i.val + 1 ∧
              next.val = rsdTriggeredSharesSum (e_u128.val : ℤ) (tranches.val.take i2.val) ⦄ := by
      unfold restricted_shares_dilution.sum_triggered_releases_loop.body
      have hlen : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      have hlt : i < Slice.len tranches := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hidx_wp : Slice.index_usize tranches i ⦃ t => t = tranches.val[i.val]'hi_lt ⦄ := by
        obtain ⟨x, hx_eq, hx_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec tranches i (by scalar_tac))
        rw [hx_eq, WP.spec_ok]; simpa using hx_val
      apply rsd_bind_wp hidx_wp; intro t ht_val
      have hi1_le : i.val + 1 ≤ UScalar.max .Usize := by
        have : tranches.val.length ≤ UScalar.max .Usize := by scalar_tac
        omega
      have ht_eq' : tranches.val[i.val]'hi_lt = t := ht_val.symm
      by_cases hge : e_u128 ≥ t.earnings_threshold
      · simp only [hge, ↓reduceIte]
        have hge_v : t.earnings_threshold.val ≤ e_u128.val := by clear * - hge; scalar_tac
        apply rsd_bind_wp (rsd_checked_add_wp released t.shares_released); intro o ho
        cases o with
        | none => rw [WP.spec_ok]; trivial
        | some next =>
          dsimp only at ho
          apply rsd_bind_wp (UScalar.add_spec (x := i) (y := 1#usize) hi1_le); intro i2 hi2
          have h1z : (1#usize : Std.Usize).val = 1 := by decide
          rw [h1z] at hi2
          rw [WP.spec_ok]
          refine ⟨hi2, ?_⟩
          rw [hi2, rsd_triggered_sum_take_succ (e_u128.val : ℤ) tranches.val i.val hi_lt, ht_eq']
          have hcond : 0 ≤ (e_u128.val : ℤ) ∧ (t.earnings_threshold.val : ℤ) ≤ (e_u128.val : ℤ) := by
            omega
          rw [if_pos hcond]; omega
      · simp only [hge, ↓reduceIte]
        have hlt_v : e_u128.val < t.earnings_threshold.val := by clear * - hge; scalar_tac
        apply rsd_bind_wp (UScalar.add_spec (x := i) (y := 1#usize) hi1_le); intro i2 hi2
        have h1z : (1#usize : Std.Usize).val = 1 := by decide
        rw [h1z] at hi2
        rw [WP.spec_ok]
        refine ⟨hi2, ?_⟩
        rw [hi2, rsd_triggered_sum_take_succ (e_u128.val : ℤ) tranches.val i.val hi_lt, ht_eq']
        have hnot : ¬(0 ≤ (e_u128.val : ℤ) ∧ (t.earnings_threshold.val : ℤ) ≤ (e_u128.val : ℤ)) := by
          omega
        rw [if_neg hnot, add_zero]; exact hacc
    obtain ⟨cf, hcf_eq, hcf⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]
    cases cf with
    | done o =>
      cases o with
      | none => rw [WP.spec_ok]; trivial
      | some _ => exact False.elim hcf
    | cont p =>
      rcases p with ⟨next, i2⟩
      rcases hcf with ⟨hi2, hnext⟩
      dsimp only
      have hrec := ih tranches e_u128 next i2 (by omega) hnext
      unfold restricted_shares_dilution.sum_triggered_releases_loop at hrec
      exact hrec

private theorem rsd_sum_triggered_releases_spec
    (earnings_for_common : Std.I128) (tranches : Slice KernelRestrictedReleaseTranche) :
    restricted_shares_dilution.sum_triggered_releases earnings_for_common tranches ⦃ o =>
      match o with
      | none => True
      | some out => out.val = rsdTriggeredSharesSum earnings_for_common.val tranches.val ⦄ := by
  unfold restricted_shares_dilution.sum_triggered_releases
  apply rsd_bind_wp (non_negative_i128_to_u128_spec earnings_for_common); intro o ho
  cases o with
  | none =>
    dsimp only at ho; rw [WP.spec_ok]
    rw [rsd_triggered_sum_zero_of_neg ho tranches.val]; decide
  | some e_u128 =>
    rcases ho with ⟨he_eq, _⟩
    have h0z : (0#usize : Std.Usize).val = 0 := by decide
    have hloop := rsd_sum_triggered_releases_loop_aux tranches.val.length tranches e_u128 0#u128
      0#usize (by omega) (by rw [h0z]; simp [rsdTriggeredSharesSum])
    apply rsd_mono_wp hloop; intro opt hopt
    cases opt with
    | none => trivial
    | some out => rw [← he_eq]; exact hopt

/-- Exact relational specification of `compute_split_eps` for a given
    `(dist, unrestricted, restricted, total, pref_num, pref_den)` configuration. -/
def SplitEpsSpec (dist : RationalI128) (unrestricted restricted total pref_num pref_den : Std.U128)
    (out : SplitEpsOutputs) : Prop :=
  0 < out.col_a.den.val ∧
  Nat.Coprime out.col_a.num.val.natAbs out.col_a.den.val ∧
  out.col_a.num.val * ((dist.den.val : ℤ) * (unrestricted.val : ℤ)) =
    dist.num.val * (out.col_a.den.val : ℤ) ∧
  0 < out.col_b.den.val ∧
  Nat.Coprime out.col_b.num.val.natAbs out.col_b.den.val ∧
  0 < out.restricted_eps.den.val ∧
  Nat.Coprime out.restricted_eps.num.val out.restricted_eps.den.val ∧
  (out.excess_active = true ↔
    0 < restricted.val ∧
    (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) <
      dist.num.val * (pref_den.val : ℤ)) ∧
  (out.excess_active = true →
    (out.restricted_eps.num.val : ℤ) *
        ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (total.val : ℤ)) =
      (dist.num.val * (pref_den.val : ℤ) -
        (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ)) *
        (out.restricted_eps.den.val : ℤ) ∧
    out.col_b.num.val * ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (total.val : ℤ)) =
      (dist.num.val * (pref_den.val : ℤ) +
        (restricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ)) *
        (out.col_b.den.val : ℤ)) ∧
  (out.excess_active = false →
    out.col_b = out.col_a ∧
    out.restricted_eps.num.val = 0 ∧ out.restricted_eps.den.val = 1)

private theorem rsd_compute_split_eps_spec
    (dist : RationalI128) (unrestricted restricted total pref_num pref_den : Std.U128)
    (hdist_den : 0 < dist.den.val) (hunres : 0 < unrestricted.val)
    (_htot : total.val = unrestricted.val + restricted.val)
    (hpref_den : 0 < pref_den.val) :
    restricted_shares_dilution.compute_split_eps dist unrestricted restricted total pref_num
      pref_den ⦃ o =>
      match o with
      | none => True
      | some out => SplitEpsSpec dist unrestricted restricted total pref_num pref_den out ⦄ := by
  unfold restricted_shares_dilution.compute_split_eps
  apply rsd_bind_wp (rsd_div_rational_i128_by_u128_spec dist unrestricted); intro o ho
  cases o with
  | none => rw [WP.spec_ok]; trivial
  | some col_a =>
    rcases ho with ⟨_, _, ha_d, ha_c, ha_id⟩
    apply rsd_bind_wp (non_negative_i128_to_u128_spec dist.num); intro o1 ho1
    cases o1 with
    | none =>
      dsimp only at ho1; rw [WP.spec_ok]
      refine ⟨ha_d, ha_c, ha_id, ha_d, ha_c, by dsimp; decide, by dsimp; simp, ?_, ?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro ⟨_, hlt⟩
          have h1 : dist.num.val * (pref_den.val : ℤ) < 0 :=
            mul_neg_of_neg_of_pos ho1 (by positivity)
          have h2 : 0 ≤ (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) := by
            positivity
          linarith
      · intro h; cases h
      · intro _; exact ⟨rfl, by dsimp; decide, by dsimp; decide⟩
    | some d_mag =>
      rcases ho1 with ⟨hmag_eq, hdist_nn⟩
      have h1u : (1#u128 : Std.U128).val = 1 := by decide
      apply rsd_bind_wp (rsd_mul_u128_wide_wp d_mag pref_den); intro u hu
      apply rsd_bind_wp (rsd_mul_u256_u128_spec u 1#u128); intro lhs_384 hlhs
      apply rsd_bind_wp (rsd_mul_u128_wide_wp unrestricted pref_num); intro u1 hu1
      apply rsd_bind_wp (rsd_mul_u256_u128_spec u1 dist.den); intro rhs_384 hrhs
      have hlhs_v : rsdU384Val lhs_384 = d_mag.val * pref_den.val := by
        rw [hlhs, hu, h1u, mul_one]
      have hrhs_v : rsdU384Val rhs_384 = unrestricted.val * pref_num.val * dist.den.val := by
        rw [hrhs, hu1]
      by_cases hres_pos_b : restricted > 0#u128
      · simp only [hres_pos_b, ↓reduceIte]
        have hres_pos : 0 < restricted.val := by scalar_tac
        apply rsd_bind_wp (rsd_cmp_u384_spec lhs_384 rhs_384); intro ro ⟨_, _, hgt⟩
        apply rsd_bind_wp (rsd_ratio_ord_eq_wp ro RatioOrdering.Greater); intro b hb
        cases b with
        | true =>
          simp only [↓reduceIte]
          have hgt_nat : unrestricted.val * pref_num.val * dist.den.val < d_mag.val * pref_den.val := by
            have := hgt.mp (hb.mp rfl); omega
          have hgt_int : (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) <
              dist.num.val * (pref_den.val : ℤ) := by
            rw [← hmag_eq]; exact_mod_cast hgt_nat
          apply rsd_bind_wp (rsd_sub_u384_ge_spec lhs_384 rhs_384); intro o2 ho2
          cases o2 with
          | none => rw [WP.spec_ok]; trivial
          | some excess_384 =>
            rcases ho2 with ⟨_, hex_add⟩
            apply rsd_bind_wp
              (rsd_reduce_u384_over_3_factors_spec excess_384 dist.den pref_den total)
            intro o3 ho3
            cases o3 with
            | none => rw [WP.spec_ok]; trivial
            | some restricted_eps =>
              rcases ho3 with ⟨_, _, _, hre_d, hre_c, hre_id⟩
              apply rsd_bind_wp (rsd_mul_u128_wide_wp restricted pref_num); intro u2 hu2
              apply rsd_bind_wp (rsd_mul_u256_u128_spec u2 dist.den); intro res_pref_384 hres_pref
              apply rsd_bind_wp (rsd_add_u384_spec lhs_384 res_pref_384); intro o4 ho4
              cases o4 with
              | none => rw [WP.spec_ok]; trivial
              | some col_b_num_384 =>
                dsimp only at ho4
                apply rsd_bind_wp
                  (rsd_reduce_signed_u384_over_3_factors_spec false col_b_num_384
                    dist.den pref_den total)
                intro o5 ho5
                cases o5 with
                | none => rw [WP.spec_ok]; trivial
                | some col_b =>
                  rcases ho5 with ⟨_, _, _, hb_d, hb_c, hb_id⟩
                  rw [WP.spec_ok]
                  refine ⟨ha_d, ha_c, ha_id, hb_d, hb_c, hre_d, hre_c, ?_, ?_, ?_⟩
                  · exact ⟨fun _ => ⟨hres_pos, hgt_int⟩, fun _ => rfl⟩
                  · intro _
                    constructor
                    · have hex_i : (rsdU384Val excess_384 : ℤ) =
                          dist.num.val * (pref_den.val : ℤ) -
                            (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) := by
                        have hnat_i : (rsdU384Val excess_384 : ℤ) +
                            (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) =
                            (d_mag.val : ℤ) * (pref_den.val : ℤ) := by
                          rw [hlhs_v, hrhs_v] at hex_add; exact_mod_cast hex_add
                        rw [hmag_eq] at hnat_i; linarith
                      have hre_i : (restricted_eps.num.val : ℤ) *
                          ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (total.val : ℤ)) =
                          (rsdU384Val excess_384 : ℤ) * (restricted_eps.den.val : ℤ) := by
                        exact_mod_cast hre_id
                      rw [hex_i] at hre_i; exact hre_i
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hb_id
                      have hcb_i : (rsdU384Val col_b_num_384 : ℤ) =
                          dist.num.val * (pref_den.val : ℤ) +
                            (restricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) := by
                        rw [ho4, hlhs_v, hres_pref, hu2]
                        push_cast; rw [hmag_eq]
                      rw [hcb_i] at hb_id; exact hb_id
                  · intro h; cases h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          have hle_nat : d_mag.val * pref_den.val ≤ unrestricted.val * pref_num.val * dist.den.val := by
            by_contra h
            have : rsdU384Val rhs_384 < rsdU384Val lhs_384 := by omega
            exact Bool.false_ne_true (hb.mpr (hgt.mpr this))
          have hle_int : dist.num.val * (pref_den.val : ℤ) ≤
              (unrestricted.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) := by
            rw [← hmag_eq]; exact_mod_cast hle_nat
          refine ⟨ha_d, ha_c, ha_id, ha_d, ha_c, by dsimp; decide, by dsimp; simp, ?_, ?_, ?_⟩
          · constructor
            · intro h; cases h
            · intro ⟨_, hlt⟩; linarith
          · intro h; cases h
          · intro _; exact ⟨rfl, by dsimp; decide, by dsimp; decide⟩
      · simp only [hres_pos_b, ↓reduceIte, WP.spec_ok]
        have hres0 : restricted.val = 0 := by scalar_tac
        refine ⟨ha_d, ha_c, ha_id, ha_d, ha_c, by dsimp; decide, by dsimp; simp, ?_, ?_, ?_⟩
        · constructor
          · intro h; cases h
          · intro ⟨hpos, _⟩; omega
        · intro h; cases h
        · intro _; exact ⟨rfl, by dsimp; decide, by dsimp; decide⟩

/-- Exact relational specification of a `KernelRestrictedSharesAudit` output. -/
def RestrictedSharesAuditSpec (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit) : Prop :=
  0 < input.unrestricted_shares.val ∧
  0 < input.unrestricted_preference_den.val ∧
  0 < input.management_profit_share_den.val ∧
  input.management_profit_share_num.val < input.management_profit_share_den.val ∧
  rsdValidTranches tranches input.restricted_shares.val ∧
  a.total_common_shares.val = input.unrestricted_shares.val + input.restricted_shares.val ∧
  a.triggered_released_shares.val = rsdTriggeredSharesSum input.earnings_for_common.val tranches ∧
  a.post_trigger_unrestricted_shares.val =
    input.unrestricted_shares.val + a.triggered_released_shares.val ∧
  a.post_trigger_restricted_shares.val + a.triggered_released_shares.val =
    input.restricted_shares.val ∧
  0 < a.management_bonus.den.val ∧
  Nat.Coprime a.management_bonus.num.val a.management_bonus.den.val ∧
  0 < a.distributable_earnings.den.val ∧
  Nat.Coprime a.distributable_earnings.num.val.natAbs a.distributable_earnings.den.val ∧
  (0 ≤ input.earnings_for_common.val →
    (a.management_bonus.num.val : ℤ) * (input.management_profit_share_den.val : ℤ) =
      input.earnings_for_common.val * (input.management_profit_share_num.val : ℤ) *
        (a.management_bonus.den.val : ℤ) ∧
    a.distributable_earnings.num.val * (input.management_profit_share_den.val : ℤ) =
      input.earnings_for_common.val *
        ((input.management_profit_share_den.val : ℤ) -
          (input.management_profit_share_num.val : ℤ)) *
        (a.distributable_earnings.den.val : ℤ)) ∧
  (input.earnings_for_common.val < 0 →
    a.management_bonus.num.val = 0 ∧ a.management_bonus.den.val = 1 ∧
    a.distributable_earnings.num = input.earnings_for_common ∧
    a.distributable_earnings.den.val = 1) ∧
  0 < a.eps_full_release_total_capitalization.den.val ∧
  Nat.Coprime a.eps_full_release_total_capitalization.num.val.natAbs
    a.eps_full_release_total_capitalization.den.val ∧
  a.eps_full_release_total_capitalization.num.val *
      ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
    a.distributable_earnings.num.val * (a.eps_full_release_total_capitalization.den.val : ℤ) ∧
  SplitEpsSpec a.distributable_earnings input.unrestricted_shares input.restricted_shares
    a.total_common_shares input.unrestricted_preference_num input.unrestricted_preference_den
    { col_a := a.eps_ignoring_restricted,
      col_b := a.eps_max_unrestricted_distribution,
      restricted_eps := a.eps_restricted_current_share,
      excess_active := a.excess_participation_active } ∧
  SplitEpsSpec a.distributable_earnings a.post_trigger_unrestricted_shares
    a.post_trigger_restricted_shares a.total_common_shares
    input.unrestricted_preference_num input.unrestricted_preference_den
    { col_a := a.post_trigger_eps_ignoring_restricted,
      col_b := a.post_trigger_eps_max_unrestricted,
      restricted_eps := a.post_trigger_eps_restricted_share,
      excess_active := decide (0 < a.post_trigger_restricted_shares.val ∧
        (a.post_trigger_unrestricted_shares.val : ℤ) *
          (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) <
        a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) } ∧
  (a.release_tranches_triggered = true ↔ 0 < a.triggered_released_shares.val) ∧
  (a.all_restricted_released = true ↔ a.post_trigger_restricted_shares.val = 0)

/-- Theorem 1: Validation-precedence and output-correctness specification
    (`ZeroUnrestrictedShares` < `InvalidPreferenceRate` <
    `InvalidManagementProfitShare` < `TooManyReleaseTranches` <
    first-offending `ZeroTrancheShares idx` < `ReleaseSharesExceedRestricted` <
    `Overflow`) of `evaluate_restricted_shares_dilution`. -/
theorem evaluate_restricted_shares_dilution_spec
    (input : KernelRestrictedSharesInput)
    (tranches : Slice KernelRestrictedReleaseTranche) :
    evaluate_restricted_shares_dilution input tranches ⦃ res =>
      match res with
      | core.result.Result.Err RestrictedSharesKernelError.ZeroUnrestrictedShares =>
          input.unrestricted_shares.val = 0
      | core.result.Result.Err RestrictedSharesKernelError.InvalidPreferenceRate =>
          0 < input.unrestricted_shares.val ∧ input.unrestricted_preference_den.val = 0
      | core.result.Result.Err RestrictedSharesKernelError.InvalidManagementProfitShare =>
          0 < input.unrestricted_shares.val ∧ 0 < input.unrestricted_preference_den.val ∧
          (input.management_profit_share_den.val = 0 ∨
            input.management_profit_share_den.val ≤ input.management_profit_share_num.val)
      | core.result.Result.Err RestrictedSharesKernelError.TooManyReleaseTranches =>
          0 < input.unrestricted_shares.val ∧ 0 < input.unrestricted_preference_den.val ∧
          0 < input.management_profit_share_den.val ∧
          input.management_profit_share_num.val < input.management_profit_share_den.val ∧
          16 < tranches.val.length
      | core.result.Result.Err (RestrictedSharesKernelError.ZeroTrancheShares idx) =>
          0 < input.unrestricted_shares.val ∧ 0 < input.unrestricted_preference_den.val ∧
          0 < input.management_profit_share_den.val ∧
          input.management_profit_share_num.val < input.management_profit_share_den.val ∧
          tranches.val.length ≤ 16 ∧
          ∃ (hidx : idx.val < tranches.val.length),
            (∀ k, (hk : k < idx.val) → 0 < (tranches.val[k]'(Nat.lt_trans hk hidx)).shares_released.val) ∧
            tranches.val[idx.val].shares_released.val = 0
      | core.result.Result.Err RestrictedSharesKernelError.ReleaseSharesExceedRestricted =>
          0 < input.unrestricted_shares.val ∧ 0 < input.unrestricted_preference_den.val ∧
          0 < input.management_profit_share_den.val ∧
          input.management_profit_share_num.val < input.management_profit_share_den.val ∧
          tranches.val.length ≤ 16 ∧
          (∀ k, (hk : k < tranches.val.length) → 0 < tranches.val[k].shares_released.val) ∧
          input.restricted_shares.val < rsdTrancheSharesSum tranches.val
      | core.result.Result.Err RestrictedSharesKernelError.Overflow =>
          0 < input.unrestricted_shares.val ∧ 0 < input.unrestricted_preference_den.val ∧
          0 < input.management_profit_share_den.val ∧
          input.management_profit_share_num.val < input.management_profit_share_den.val ∧
          rsdValidTranches tranches.val input.restricted_shares.val
      | core.result.Result.Ok a => RestrictedSharesAuditSpec input tranches.val a ⦄ := by
  unfold evaluate_restricted_shares_dilution
  by_cases hun : input.unrestricted_shares = 0#u128
  · simp only [hun, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hun, ↓reduceIte]
    have hun_pos : 0 < input.unrestricted_shares.val := rsd_u128_pos hun
    by_cases hpd : input.unrestricted_preference_den = 0#u128
    · simp only [hpd, ↓reduceIte, WP.spec_ok]; exact ⟨hun_pos, by decide⟩
    · simp only [hpd, ↓reduceIte]
      have hpd_pos : 0 < input.unrestricted_preference_den.val := rsd_u128_pos hpd
      by_cases hmd : input.management_profit_share_den = 0#u128
      · simp only [hmd, ↓reduceIte, WP.spec_ok]
        exact ⟨hun_pos, hpd_pos, Or.inl (by decide)⟩
      · simp only [hmd, ↓reduceIte]
        have hmd_pos : 0 < input.management_profit_share_den.val := rsd_u128_pos hmd
        by_cases hmge : input.management_profit_share_num ≥ input.management_profit_share_den
        · simp only [hmge, ↓reduceIte, WP.spec_ok]
          exact ⟨hun_pos, hpd_pos, Or.inr (by scalar_tac)⟩
        · simp only [hmge, ↓reduceIte]
          have hmlt : input.management_profit_share_num.val < input.management_profit_share_den.val := by
            scalar_tac
          have hmax16 : (MAX_RELEASE_TRANCHES : Std.Usize).val = 16 := by
            unfold MAX_RELEASE_TRANCHES; decide
          by_cases htm : Slice.len tranches > MAX_RELEASE_TRANCHES
          · simp only [htm, ↓reduceIte, WP.spec_ok]
            have hgt16 : 16 < tranches.val.length := by
              have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
              scalar_tac
            exact ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hgt16⟩
          · simp only [htm, ↓reduceIte]
            have hle16 : tranches.val.length ≤ 16 := by
              have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
              scalar_tac
            apply rsd_bind_wp (rsd_validate_tranche_shares_positive_spec tranches); intro r hr
            cases r with
            | Err e =>
              cases e with
              | ZeroTrancheShares idx =>
                rcases hr with ⟨hidx_lt, hpref, hidx0⟩
                unfold core.result.Result.Insts.CoreOpsTry.branch
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  core.convert.FromSame core.convert.FromSame.from
                simp only [bind_tc_ok, WP.spec_ok]
                exact ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hle16, ⟨hidx_lt, hpref, hidx0⟩⟩
              | _ => exact False.elim hr
            | Ok u =>
              unfold core.result.Result.Insts.CoreOpsTry.branch
              simp only [bind_tc_ok]
              apply rsd_bind_wp
                (rsd_validate_tranche_sum_bounded_spec input.restricted_shares tranches hle16)
              intro r1 hr1
              cases r1 with
              | Err e1 =>
                cases e1 with
                | ReleaseSharesExceedRestricted =>
                  unfold core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    core.convert.FromSame core.convert.FromSame.from
                  simp only [bind_tc_ok, WP.spec_ok]
                  exact ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hle16, hr, hr1⟩
                | _ => exact False.elim hr1
              | Ok u1 =>
                simp only [bind_tc_ok]
                have hvalid_tr : rsdValidTranches tranches.val input.restricted_shares.val :=
                  ⟨hle16, hr, hr1⟩
                have hov_ok : 0 < input.unrestricted_shares.val ∧
                    0 < input.unrestricted_preference_den.val ∧
                    0 < input.management_profit_share_den.val ∧
                    input.management_profit_share_num.val < input.management_profit_share_den.val ∧
                    rsdValidTranches tranches.val input.restricted_shares.val :=
                  ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hvalid_tr⟩
                apply rsd_bind_wp
                  (rsd_checked_add_wp input.unrestricted_shares input.restricted_shares)
                intro o ho; cases o with
                | none => rw [WP.spec_ok]; exact hov_ok
                | some total_common_shares =>
                  dsimp only at ho
                  apply rsd_bind_wp
                    (rsd_sum_triggered_releases_spec input.earnings_for_common tranches)
                  intro o1 ho1; cases o1 with
                  | none => rw [WP.spec_ok]; exact hov_ok
                  | some triggered_released_shares =>
                    dsimp only at ho1
                    apply rsd_bind_wp
                      (rsd_checked_add_wp input.unrestricted_shares triggered_released_shares)
                    intro o2 ho2; cases o2 with
                    | none => rw [WP.spec_ok]; exact hov_ok
                    | some post_unres =>
                      dsimp only at ho2
                      apply rsd_bind_wp
                        (rsd_checked_sub_wp input.restricted_shares triggered_released_shares)
                      intro o3 ho3; cases o3 with
                      | none => rw [WP.spec_ok]; exact hov_ok
                      | some post_res =>
                        dsimp only at ho3
                        have hpost_tot : total_common_shares.val = post_unres.val + post_res.val := by
                          omega
                        have hpost_unres_pos : 0 < post_unres.val := by omega
                        have htrig_iff : decide (triggered_released_shares > 0#u128) = true ↔
                            0 < triggered_released_shares.val := by
                          simp only [decide_eq_true_eq]
                          constructor <;> intro h <;> scalar_tac
                        have hall_iff : decide (post_res = 0#u128) = true ↔ post_res.val = 0 := by
                          simp only [decide_eq_true_eq]
                          constructor
                          · intro h; rw [h]; decide
                          · intro h; scalar_tac
                        have hpost_split_adapt : ∀ (dist : RationalI128) (post : SplitEpsOutputs),
                            SplitEpsSpec dist post_unres post_res total_common_shares
                              input.unrestricted_preference_num input.unrestricted_preference_den post →
                            SplitEpsSpec dist post_unres post_res total_common_shares
                              input.unrestricted_preference_num input.unrestricted_preference_den
                              { col_a := post.col_a, col_b := post.col_b,
                                restricted_eps := post.restricted_eps,
                                excess_active := decide (0 < post_res.val ∧
                                  (post_unres.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
                                    (dist.den.val : ℤ) <
                                  dist.num.val * (input.unrestricted_preference_den.val : ℤ)) } := by
                          intro dist post hps
                          have heq_b : post.excess_active = decide (0 < post_res.val ∧
                              (post_unres.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
                                (dist.den.val : ℤ) <
                              dist.num.val * (input.unrestricted_preference_den.val : ℤ)) := by
                            apply Bool.eq_iff_iff.mpr
                            rw [hps.2.2.2.2.2.2.2.1, decide_eq_true_eq]
                          rw [← heq_b]
                          exact hps
                        apply rsd_bind_wp (non_negative_i128_to_u128_spec input.earnings_for_common)
                        intro o4 ho4
                        cases o4 with
                        | none =>
                          dsimp only at ho4
                          have h1u : (1#u128 : Std.U128).val = 1 := by decide
                          apply rsd_bind_wp
                            (rsd_div_rational_i128_by_u128_spec
                              { num := input.earnings_for_common, den := 1#u128 }
                              total_common_shares)
                          intro o5 ho5; cases o5 with
                          | none => rw [WP.spec_ok]; exact hov_ok
                          | some col_c =>
                            rcases ho5 with ⟨_, _, hc_d, hc_c, hc_id⟩
                            apply rsd_bind_wp
                              (rsd_compute_split_eps_spec
                                { num := input.earnings_for_common, den := 1#u128 }
                                input.unrestricted_shares input.restricted_shares total_common_shares
                                input.unrestricted_preference_num input.unrestricted_preference_den
                                (by dsimp; omega) hun_pos ho hpd_pos)
                            intro o6 ho6; cases o6 with
                            | none => rw [WP.spec_ok]; exact hov_ok
                            | some curr =>
                              dsimp only at ho6
                              apply rsd_bind_wp
                                (rsd_compute_split_eps_spec
                                  { num := input.earnings_for_common, den := 1#u128 }
                                  post_unres post_res total_common_shares
                                  input.unrestricted_preference_num input.unrestricted_preference_den
                                  (by dsimp; omega) hpost_unres_pos hpost_tot hpd_pos)
                              intro o7 ho7; cases o7 with
                              | none => rw [WP.spec_ok]; exact hov_ok
                              | some post =>
                                dsimp only at ho7; rw [WP.spec_ok]
                                have h0u : (0#u128 : Std.U128).val = 0 := by decide
                                refine ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hvalid_tr, ho, ho1, ho2, ho3,
                                  by dsimp; omega, by dsimp; rw [h0u, h1u]; simp,
                                  by dsimp; omega, by dsimp; rw [h1u]; simp,
                                  fun hge => by omega,
                                  fun _ => ⟨h0u, h1u, rfl, h1u⟩,
                                  hc_d, hc_c, hc_id, ho6,
                                  hpost_split_adapt _ post ho7, htrig_iff, hall_iff⟩
                        | some e_u128 =>
                          rcases ho4 with ⟨he_eq, he_nn⟩
                          apply rsd_bind_wp
                            (rsd_mul_u128_wide_wp e_u128 input.management_profit_share_num)
                          intro bonus_w hbonus_w
                          apply rsd_bind_wp
                            (reduce_u256_over_u128_spec bonus_w input.management_profit_share_den)
                          intro o5 ho5; cases o5 with
                          | none => rw [WP.spec_ok]; exact hov_ok
                          | some bp =>
                            rcases bp with ⟨b_num, b_den⟩
                            rcases ho5 with ⟨_, hb_d, hb_c, hb_id⟩
                            apply rsd_bind_wp
                              (UScalar.sub_spec
                                (x := input.management_profit_share_den)
                                (y := input.management_profit_share_num) (by omega))
                            intro keep_num hkeep
                            apply rsd_bind_wp (rsd_mul_u128_wide_wp e_u128 keep_num)
                            intro dist_w hdist_w
                            apply rsd_bind_wp
                              (reduce_signed_u256_over_u128_spec dist_w
                                { hi := 0#u128, lo := 0#u128 } input.management_profit_share_den)
                            intro o6 ho6; cases o6 with
                            | none => rw [WP.spec_ok]; exact hov_ok
                            | some dp =>
                              rcases dp with ⟨d_num, d_den⟩
                              rcases ho6 with ⟨_, hd_d, hd_c, hd_id⟩
                              apply rsd_bind_wp
                                (rsd_div_rational_i128_by_u128_spec
                                  { num := d_num, den := d_den } total_common_shares)
                              intro o7 ho7; cases o7 with
                              | none => rw [WP.spec_ok]; exact hov_ok
                              | some col_c =>
                                rcases ho7 with ⟨_, _, hc_d, hc_c, hc_id⟩
                                apply rsd_bind_wp
                                  (rsd_compute_split_eps_spec
                                    { num := d_num, den := d_den }
                                    input.unrestricted_shares input.restricted_shares
                                    total_common_shares input.unrestricted_preference_num
                                    input.unrestricted_preference_den hd_d hun_pos ho hpd_pos)
                                intro o8 ho8; cases o8 with
                                | none => rw [WP.spec_ok]; exact hov_ok
                                | some curr =>
                                  dsimp only at ho8
                                  apply rsd_bind_wp
                                    (rsd_compute_split_eps_spec
                                      { num := d_num, den := d_den }
                                      post_unres post_res total_common_shares
                                      input.unrestricted_preference_num
                                      input.unrestricted_preference_den
                                      hd_d hpost_unres_pos hpost_tot hpd_pos)
                                  intro o9 ho9; cases o9 with
                                  | none => rw [WP.spec_ok]; exact hov_ok
                                  | some post =>
                                    dsimp only at ho9; rw [WP.spec_ok]
                                    have hbonus_i :
                                        (b_num.val : ℤ) * (input.management_profit_share_den.val : ℤ) =
                                        input.earnings_for_common.val *
                                          (input.management_profit_share_num.val : ℤ) *
                                          (b_den.val : ℤ) := by
                                      rw [hbonus_w] at hb_id
                                      have h1 : (b_num.val : ℤ) * (input.management_profit_share_den.val : ℤ) =
                                          (e_u128.val : ℤ) * (input.management_profit_share_num.val : ℤ) *
                                            (b_den.val : ℤ) := by exact_mod_cast hb_id
                                      rw [he_eq] at h1; exact h1
                                    have hdist_i :
                                        d_num.val * (input.management_profit_share_den.val : ℤ) =
                                        input.earnings_for_common.val *
                                          ((input.management_profit_share_den.val : ℤ) -
                                            (input.management_profit_share_num.val : ℤ)) *
                                          (d_den.val : ℤ) := by
                                      have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
                                        unfold u256Val; decide
                                      rw [hz, hdist_w] at hd_id
                                      have hk_i : (keep_num.val : ℤ) =
                                          (input.management_profit_share_den.val : ℤ) -
                                            (input.management_profit_share_num.val : ℤ) := by omega
                                      push_cast at hd_id
                                      rw [he_eq, hk_i] at hd_id
                                      linarith
                                    refine ⟨hun_pos, hpd_pos, hmd_pos, hmlt, hvalid_tr, ho, ho1, ho2, ho3,
                                      hb_d, hb_c, hd_d, hd_c,
                                      fun _ => ⟨hbonus_i, hdist_i⟩, fun hlt => by omega,
                                      hc_d, hc_c, hc_id, ho8,
                                      hpost_split_adapt _ post ho9, htrig_iff, hall_iff⟩

private theorem rsd_split_conservation
    {dist : RationalI128} {unres res tot pref_num pref_den : Std.U128} {out : SplitEpsOutputs}
    (hspec : SplitEpsSpec dist unres res tot pref_num pref_den out)
    (_hdist_den : 0 < dist.den.val) (htot : tot.val = unres.val + res.val)
    (hpref_den : 0 < pref_den.val) (hunres : 0 < unres.val) :
    ((unres.val : ℤ) * out.col_b.num.val * (out.restricted_eps.den.val : ℤ) +
      (res.val : ℤ) * (out.restricted_eps.num.val : ℤ) * (out.col_b.den.val : ℤ)) *
        (dist.den.val : ℤ) =
      dist.num.val * ((out.col_b.den.val : ℤ) * (out.restricted_eps.den.val : ℤ)) := by
  rcases hspec with ⟨_, _, ha_id, hb_d, _, hre_d, _, _, hact_t, hact_f⟩
  cases hact : out.excess_active with
  | true =>
    rcases hact_t hact with ⟨hre_id, hb_id⟩
    have hK_pos : (0 : ℤ) < (pref_den.val : ℤ) * (tot.val : ℤ) := by
      have : 0 < tot.val := by omega
      positivity
    apply mul_right_cancel₀ (ne_of_gt hK_pos)
    have hL :
        (((unres.val : ℤ) * out.col_b.num.val * (out.restricted_eps.den.val : ℤ) +
          (res.val : ℤ) * (out.restricted_eps.num.val : ℤ) * (out.col_b.den.val : ℤ)) *
          (dist.den.val : ℤ)) * ((pref_den.val : ℤ) * (tot.val : ℤ)) =
        (unres.val : ℤ) * (out.col_b.num.val *
            ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ))) *
          (out.restricted_eps.den.val : ℤ) +
        (res.val : ℤ) * ((out.restricted_eps.num.val : ℤ) *
            ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ))) *
          (out.col_b.den.val : ℤ) := by ring
    rw [hL, hb_id, hre_id]
    have htot_i : (tot.val : ℤ) = (unres.val : ℤ) + (res.val : ℤ) := by exact_mod_cast htot
    rw [htot_i]; ring
  | false =>
    rcases hact_f hact with ⟨hba, hre0, hre1⟩
    rw [hba, hre0, hre1]
    simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, mul_one]
    calc ((unres.val : ℤ) * out.col_a.num.val) * (dist.den.val : ℤ)
        = out.col_a.num.val * ((dist.den.val : ℤ) * (unres.val : ℤ)) := by ring
      _ = dist.num.val * (out.col_a.den.val : ℤ) := ha_id

/-- Theorem 2 (Share, Management-Pool, and Split-Distribution Conservation):
    (1) `unrestricted + restricted = total_common_shares = post_unrestricted + post_restricted`;
    (2) `management_bonus + distributable_earnings = earnings_for_common`;
    (3) `unrestricted * Col B + restricted * restricted_eps = distributable_earnings`
    for both the current share split and the post-trigger share split. -/
theorem restricted_shares_pool_and_share_conservation
    (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit)
    (hspec : RestrictedSharesAuditSpec input tranches a) :
    a.total_common_shares.val = input.unrestricted_shares.val + input.restricted_shares.val ∧
    a.post_trigger_unrestricted_shares.val + a.post_trigger_restricted_shares.val =
      a.total_common_shares.val ∧
    (a.management_bonus.num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) +
      a.distributable_earnings.num.val * (a.management_bonus.den.val : ℤ) =
      input.earnings_for_common.val *
        ((a.management_bonus.den.val : ℤ) * (a.distributable_earnings.den.val : ℤ)) ∧
    ((input.unrestricted_shares.val : ℤ) * a.eps_max_unrestricted_distribution.num.val *
        (a.eps_restricted_current_share.den.val : ℤ) +
      (input.restricted_shares.val : ℤ) * (a.eps_restricted_current_share.num.val : ℤ) *
        (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
        (a.distributable_earnings.den.val : ℤ) =
      a.distributable_earnings.num.val *
        ((a.eps_max_unrestricted_distribution.den.val : ℤ) *
          (a.eps_restricted_current_share.den.val : ℤ)) ∧
    ((a.post_trigger_unrestricted_shares.val : ℤ) * a.post_trigger_eps_max_unrestricted.num.val *
        (a.post_trigger_eps_restricted_share.den.val : ℤ) +
      (a.post_trigger_restricted_shares.val : ℤ) * (a.post_trigger_eps_restricted_share.num.val : ℤ) *
        (a.post_trigger_eps_max_unrestricted.den.val : ℤ)) *
        (a.distributable_earnings.den.val : ℤ) =
      a.distributable_earnings.num.val *
        ((a.post_trigger_eps_max_unrestricted.den.val : ℤ) *
          (a.post_trigger_eps_restricted_share.den.val : ℤ)) := by
  rcases hspec with ⟨hun, hpd, hmd, hmlt, _, htot, _, hpu, hpr,
    hb_d, _, hd_d, _, he_nn, he_neg, _, _, _, hcurr, hpost, _⟩
  refine ⟨htot, by omega, ?_, ?_, ?_⟩
  · by_cases hge : 0 ≤ input.earnings_for_common.val
    · rcases he_nn hge with ⟨hb_id, hd_id⟩
      apply mul_right_cancel₀ (by positivity : (input.management_profit_share_den.val : ℤ) ≠ 0)
      have hL :
          ((a.management_bonus.num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) +
            a.distributable_earnings.num.val * (a.management_bonus.den.val : ℤ)) *
            (input.management_profit_share_den.val : ℤ) =
          ((a.management_bonus.num.val : ℤ) * (input.management_profit_share_den.val : ℤ)) *
            (a.distributable_earnings.den.val : ℤ) +
          (a.distributable_earnings.num.val * (input.management_profit_share_den.val : ℤ)) *
            (a.management_bonus.den.val : ℤ) := by ring
      rw [hL, hb_id, hd_id]; ring
    · rcases he_neg (by omega) with ⟨hb0, hb1, hd_num, hd1⟩
      rw [hb0, hb1, hd_num, hd1]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one]
  · simpa only [] using rsd_split_conservation hcurr hd_d htot hpd hun
  · simpa only [] using rsd_split_conservation hpost hd_d (by omega) hpd (by omega)

private theorem rsd_dist_nonneg_of_earnings_nonneg
    {input : KernelRestrictedSharesInput} {tranches : List KernelRestrictedReleaseTranche}
    {a : KernelRestrictedSharesAudit} (hspec : RestrictedSharesAuditSpec input tranches a)
    (he_nn : 0 ≤ input.earnings_for_common.val) :
    0 ≤ a.distributable_earnings.num.val := by
  rcases hspec with ⟨_, _, hmd, hmlt, _, _, _, _, _, _, _, hd_d, _, hnn, _⟩
  have hd_id := (hnn he_nn).2
  have hrhs : 0 ≤ input.earnings_for_common.val *
      ((input.management_profit_share_den.val : ℤ) - (input.management_profit_share_num.val : ℤ)) *
      (a.distributable_earnings.den.val : ℤ) := by
    have hdiff : (0 : ℤ) < (input.management_profit_share_den.val : ℤ) -
        (input.management_profit_share_num.val : ℤ) := by omega
    exact mul_nonneg (mul_nonneg he_nn (le_of_lt hdiff)) (by positivity)
  rw [← hd_id] at hrhs
  exact nonneg_of_mul_nonneg_left hrhs (by positivity)

private theorem rsd_split_ladder
    {dist : RationalI128} {unres res tot pref_num pref_den : Std.U128}
    {col_c : RationalI128} {out : SplitEpsOutputs}
    (hspec : SplitEpsSpec dist unres res tot pref_num pref_den out)
    (hdist_den : 0 < dist.den.val) (hdist_nn : 0 ≤ dist.num.val)
    (hunres : 0 < unres.val) (htot : tot.val = unres.val + res.val)
    (hpref_den : 0 < pref_den.val)
    (hc_d : 0 < col_c.den.val)
    (hc_id : col_c.num.val * ((dist.den.val : ℤ) * (tot.val : ℤ)) = dist.num.val * (col_c.den.val : ℤ)) :
    col_c.num.val * (out.col_b.den.val : ℤ) ≤ out.col_b.num.val * (col_c.den.val : ℤ) ∧
    out.col_b.num.val * (out.col_a.den.val : ℤ) ≤ out.col_a.num.val * (out.col_b.den.val : ℤ) ∧
    (0 < res.val → 0 < pref_num.val →
      (unres.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) <
        dist.num.val * (pref_den.val : ℤ) →
      col_c.num.val * (out.col_b.den.val : ℤ) < out.col_b.num.val * (col_c.den.val : ℤ) ∧
      out.col_b.num.val * (out.col_a.den.val : ℤ) < out.col_a.num.val * (out.col_b.den.val : ℤ)) := by
  rcases hspec with ⟨ha_d, _, ha_id, hb_d, _, _, _, hact_iff, hact_t, hact_f⟩
  have htot_pos : (0 : ℤ) < (tot.val : ℤ) := by omega
  have htot_i : (tot.val : ℤ) = (unres.val : ℤ) + (res.val : ℤ) := by exact_mod_cast htot
  cases hact : out.excess_active with
  | true =>
    rcases hact_t hact with ⟨_, hb_id⟩
    rcases hact_iff.mp hact with ⟨hres_pos, hgt⟩
    have hK_cb : (0 : ℤ) < (dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ) := by positivity
    have hcb_le : col_c.num.val * (out.col_b.den.val : ℤ) ≤ out.col_b.num.val * (col_c.den.val : ℤ) := by
      apply le_of_mul_le_mul_right _ hK_cb
      have hL : (col_c.num.val * (out.col_b.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ)) =
          (col_c.num.val * ((dist.den.val : ℤ) * (tot.val : ℤ))) *
            ((pref_den.val : ℤ) * (out.col_b.den.val : ℤ)) := by ring
      have hR : (out.col_b.num.val * (col_c.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ)) =
          (out.col_b.num.val * ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ))) *
            (col_c.den.val : ℤ) := by ring
      rw [hL, hR, hc_id, hb_id]
      have hnn : 0 ≤ (res.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) *
          (out.col_b.den.val : ℤ) * (col_c.den.val : ℤ) := by positivity
      linarith
    have hK_ba : (0 : ℤ) <
        (dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ) := by positivity
    have hba_lt : out.col_b.num.val * (out.col_a.den.val : ℤ) < out.col_a.num.val * (out.col_b.den.val : ℤ) := by
      apply lt_of_mul_lt_mul_right _ (le_of_lt hK_ba)
      have hL : (out.col_b.num.val * (out.col_a.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ)) =
          (out.col_b.num.val * ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ))) *
            ((unres.val : ℤ) * (out.col_a.den.val : ℤ)) := by ring
      have hR : (out.col_a.num.val * (out.col_b.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ)) =
          (out.col_a.num.val * ((dist.den.val : ℤ) * (unres.val : ℤ))) *
            ((pref_den.val : ℤ) * (tot.val : ℤ) * (out.col_b.den.val : ℤ)) := by ring
      rw [hL, hR, hb_id, ha_id, htot_i]
      have hdiff_pos : 0 < (res.val : ℤ) *
          (dist.num.val * (pref_den.val : ℤ) -
            (unres.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ)) *
          ((out.col_a.den.val : ℤ) * (out.col_b.den.val : ℤ)) := by
        have h1 : 0 < dist.num.val * (pref_den.val : ℤ) -
            (unres.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) := by linarith
        exact mul_pos (mul_pos (by positivity) h1) (by positivity)
      linarith
    refine ⟨hcb_le, le_of_lt hba_lt, ?_⟩
    intro _ hpref_pos _
    refine ⟨?_, hba_lt⟩
    apply lt_of_mul_lt_mul_right _ (le_of_lt hK_cb)
    have hL : (col_c.num.val * (out.col_b.den.val : ℤ)) *
        ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ)) =
        (col_c.num.val * ((dist.den.val : ℤ) * (tot.val : ℤ))) *
          ((pref_den.val : ℤ) * (out.col_b.den.val : ℤ)) := by ring
    have hR : (out.col_b.num.val * (col_c.den.val : ℤ)) *
        ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ)) =
        (out.col_b.num.val * ((dist.den.val : ℤ) * (pref_den.val : ℤ) * (tot.val : ℤ))) *
          (col_c.den.val : ℤ) := by ring
    rw [hL, hR, hc_id, hb_id]
    have hpos : 0 < (res.val : ℤ) * (pref_num.val : ℤ) * (dist.den.val : ℤ) *
        (out.col_b.den.val : ℤ) * (col_c.den.val : ℤ) := by positivity
    linarith
  | false =>
    rcases hact_f hact with ⟨hba, _, _⟩
    rw [hba]
    have hK : (0 : ℤ) < (dist.den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ) := by positivity
    have hca : col_c.num.val * (out.col_a.den.val : ℤ) ≤ out.col_a.num.val * (col_c.den.val : ℤ) := by
      apply le_of_mul_le_mul_right _ hK
      have hL : (col_c.num.val * (out.col_a.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ)) =
          (col_c.num.val * ((dist.den.val : ℤ) * (tot.val : ℤ))) *
            ((unres.val : ℤ) * (out.col_a.den.val : ℤ)) := by ring
      have hR : (out.col_a.num.val * (col_c.den.val : ℤ)) *
          ((dist.den.val : ℤ) * (tot.val : ℤ) * (unres.val : ℤ)) =
          (out.col_a.num.val * ((dist.den.val : ℤ) * (unres.val : ℤ))) *
            ((tot.val : ℤ) * (col_c.den.val : ℤ)) := by ring
      rw [hL, hR, hc_id, ha_id, htot_i]
      have hnn : 0 ≤ dist.num.val * (res.val : ℤ) * ((col_c.den.val : ℤ) * (out.col_a.den.val : ℤ)) :=
        mul_nonneg (mul_nonneg hdist_nn (by positivity)) (by positivity)
      linarith
    refine ⟨hca, le_rfl, ?_⟩
    intro hres_pos _ hgt
    have := hact_iff.mpr ⟨hres_pos, hgt⟩
    rw [hact] at this; cases this

/-- Theorem 3 (Trico Three-Column Ladder): for all non-negative earnings,
    `Col C ≤ Col B ≤ Col A` (`eps_full_release_total_capitalization ≤
    eps_max_unrestricted_distribution ≤ eps_ignoring_restricted`), with strict
    ordering `Col C < Col B < Col A` whenever `restricted_shares > 0`,
    `unrestricted_preference_num > 0`, and distributable earnings exceed the
    first-tier preference pool. -/
theorem restricted_shares_trico_three_column_ladder
    (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit)
    (hspec : RestrictedSharesAuditSpec input tranches a)
    (he_nn : 0 ≤ input.earnings_for_common.val) :
    a.eps_full_release_total_capitalization.num.val *
        (a.eps_max_unrestricted_distribution.den.val : ℤ) ≤
      a.eps_max_unrestricted_distribution.num.val *
        (a.eps_full_release_total_capitalization.den.val : ℤ) ∧
    a.eps_max_unrestricted_distribution.num.val * (a.eps_ignoring_restricted.den.val : ℤ) ≤
      a.eps_ignoring_restricted.num.val * (a.eps_max_unrestricted_distribution.den.val : ℤ) ∧
    (0 < input.restricted_shares.val → 0 < input.unrestricted_preference_num.val →
      (input.unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
          (a.distributable_earnings.den.val : ℤ) <
        a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) →
      a.eps_full_release_total_capitalization.num.val *
          (a.eps_max_unrestricted_distribution.den.val : ℤ) <
        a.eps_max_unrestricted_distribution.num.val *
          (a.eps_full_release_total_capitalization.den.val : ℤ) ∧
      a.eps_max_unrestricted_distribution.num.val * (a.eps_ignoring_restricted.den.val : ℤ) <
        a.eps_ignoring_restricted.num.val * (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by
  have hd_nn := rsd_dist_nonneg_of_earnings_nonneg hspec he_nn
  rcases hspec with ⟨hun, hpd, _, _, _, htot, _, _, _, _, _, hd_d, _, _, _, hc_d, _, hc_id, hcurr, _⟩
  exact rsd_split_ladder hcurr hd_d hd_nn hun htot hpd hc_d hc_id

/-- Theorem 4 (Preference Threshold and Excess Participation Equivalence):
    `excess_participation_active = true` iff both `restricted_shares > 0` and
    distributable earnings strictly exceed the unrestricted first-tier
    preference pool, iff `Col B < Col A` strictly; when false, `Col B = Col A`
    and `eps_restricted_current_share = 0/1`. -/
theorem restricted_shares_preference_threshold_and_excess_law
    (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit)
    (hspec : RestrictedSharesAuditSpec input tranches a) :
    (a.excess_participation_active = true ↔
      0 < input.restricted_shares.val ∧
      (input.unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
          (a.distributable_earnings.den.val : ℤ) <
        a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) ∧
    (a.excess_participation_active = true ↔
      a.eps_max_unrestricted_distribution.num.val * (a.eps_ignoring_restricted.den.val : ℤ) <
        a.eps_ignoring_restricted.num.val * (a.eps_max_unrestricted_distribution.den.val : ℤ)) ∧
    (a.excess_participation_active = false →
      a.eps_max_unrestricted_distribution = a.eps_ignoring_restricted ∧
      a.eps_restricted_current_share.num.val = 0 ∧
      a.eps_restricted_current_share.den.val = 1) := by
  rcases hspec with ⟨hun, hpd, _, _, _, htot, _, _, _, _, _, hd_d, _, _, _, _, _, _, hcurr, _⟩
  dsimp only [SplitEpsSpec] at hcurr
  rcases hcurr with ⟨ha_d, _, ha_id, hb_d, _, _, _, hact_iff, hact_t, hact_f⟩
  refine ⟨hact_iff, ?_, hact_f⟩
  constructor
  · intro htrue
    rcases hact_iff.mp htrue with ⟨hres_pos, hgt⟩
    rcases hact_t htrue with ⟨_, hb_id⟩
    have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
        (input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) *
        (input.unrestricted_shares.val : ℤ) := by
      have : 0 < a.total_common_shares.val := by omega
      positivity
    apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
    have hL : (a.eps_max_unrestricted_distribution.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
          (a.total_common_shares.val : ℤ) * (input.unrestricted_shares.val : ℤ)) =
        (a.eps_max_unrestricted_distribution.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
              (a.total_common_shares.val : ℤ))) *
          ((input.unrestricted_shares.val : ℤ) * (a.eps_ignoring_restricted.den.val : ℤ)) := by ring
    have hR : (a.eps_ignoring_restricted.num.val * (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
          (a.total_common_shares.val : ℤ) * (input.unrestricted_shares.val : ℤ)) =
        (a.eps_ignoring_restricted.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_shares.val : ℤ))) *
          ((input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) *
            (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
    have htot_i : (a.total_common_shares.val : ℤ) =
        (input.unrestricted_shares.val : ℤ) + (input.restricted_shares.val : ℤ) := by
      exact_mod_cast htot
    rw [hL, hR, hb_id, ha_id, htot_i]
    have hdiff_pos : 0 < (input.restricted_shares.val : ℤ) *
        (a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) -
          (input.unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
            (a.distributable_earnings.den.val : ℤ)) *
        ((a.eps_ignoring_restricted.den.val : ℤ) * (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by
      have h1 : 0 < a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) -
          (input.unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
            (a.distributable_earnings.den.val : ℤ) := by linarith
      exact mul_pos (mul_pos (by positivity) h1) (by positivity)
    linarith
  · intro hlt
    cases hact : a.excess_participation_active with
    | true => rfl
    | false =>
      have hba := (hact_f hact).1
      rw [hba] at hlt
      exact False.elim (lt_irrefl _ hlt)

/-- Theorem 5 (Release-Trigger Invariance and Dilution Compression):
    for non-negative earnings, triggered releases preserve `total_common_shares`
    and `Col C` while compressing both `Col A` and `Col B`
    (`Col C ≤ post_Col B ≤ Col B` and `Col C ≤ post_Col A ≤ Col A`); when
    `all_restricted_released = true`, the three post-trigger columns collapse
    identically (`post_Col A = post_Col B = Col C` and `post_restricted_eps = 0/1`). -/
theorem restricted_shares_release_invariance_and_compression_law
    (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit)
    (hspec : RestrictedSharesAuditSpec input tranches a)
    (he_nn : 0 ≤ input.earnings_for_common.val) :
    a.post_trigger_unrestricted_shares.val + a.post_trigger_restricted_shares.val =
      a.total_common_shares.val ∧
    a.eps_full_release_total_capitalization.num.val *
        (a.post_trigger_eps_max_unrestricted.den.val : ℤ) ≤
      a.post_trigger_eps_max_unrestricted.num.val *
        (a.eps_full_release_total_capitalization.den.val : ℤ) ∧
    a.eps_full_release_total_capitalization.num.val *
        (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) ≤
      a.post_trigger_eps_ignoring_restricted.num.val *
        (a.eps_full_release_total_capitalization.den.val : ℤ) ∧
    a.post_trigger_eps_ignoring_restricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ) ≤
      a.eps_ignoring_restricted.num.val * (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) ∧
    a.post_trigger_eps_max_unrestricted.num.val *
        (a.eps_max_unrestricted_distribution.den.val : ℤ) ≤
      a.eps_max_unrestricted_distribution.num.val *
        (a.post_trigger_eps_max_unrestricted.den.val : ℤ) ∧
    (a.all_restricted_released = true →
      a.post_trigger_eps_ignoring_restricted = a.eps_full_release_total_capitalization ∧
      a.post_trigger_eps_max_unrestricted = a.eps_full_release_total_capitalization ∧
      a.post_trigger_eps_restricted_share.num.val = 0 ∧
      a.post_trigger_eps_restricted_share.den.val = 1) := by
  have hd_nn := rsd_dist_nonneg_of_earnings_nonneg hspec he_nn
  rcases hspec with ⟨hun, hpd, _, _, _, htot, _, hpu, hpr,
    _, _, hd_d, _, _, _, hc_d, hc_c, hc_id, hcurr, hpost, _, hall_iff⟩
  have hpost_tot : a.total_common_shares.val =
      a.post_trigger_unrestricted_shares.val + a.post_trigger_restricted_shares.val := by omega
  have hpost_unres_pos : 0 < a.post_trigger_unrestricted_shares.val := by omega
  have hpost_lad := rsd_split_ladder hpost hd_d hd_nn hpost_unres_pos hpost_tot hpd hc_d hc_id
  dsimp only at hpost_lad
  dsimp only [SplitEpsSpec] at hcurr hpost
  rcases hcurr with ⟨ha_d, _, ha_id, hb_d, _, _, _, hact_c_iff, hact_c_t, hact_c_f⟩
  rcases hpost with ⟨hpa_d, hpa_c, hpa_id, hpb_d, hpb_c, _, _, hact_p_iff, hact_p_t, hact_p_f⟩
  have hpa_le_a :
      a.post_trigger_eps_ignoring_restricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ) ≤
        a.eps_ignoring_restricted.num.val * (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) := by
    have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
        (a.post_trigger_unrestricted_shares.val : ℤ) * (input.unrestricted_shares.val : ℤ) := by
      positivity
    apply le_of_mul_le_mul_right _ hK
    have hL : (a.post_trigger_eps_ignoring_restricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ) *
          (input.unrestricted_shares.val : ℤ)) =
        (a.post_trigger_eps_ignoring_restricted.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ))) *
          ((input.unrestricted_shares.val : ℤ) * (a.eps_ignoring_restricted.den.val : ℤ)) := by ring
    have hR : (a.eps_ignoring_restricted.num.val * (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ) *
          (input.unrestricted_shares.val : ℤ)) =
        (a.eps_ignoring_restricted.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_shares.val : ℤ))) *
          ((a.post_trigger_unrestricted_shares.val : ℤ) *
            (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) := by ring
    rw [hL, hR, hpa_id, ha_id]
    have hpu_i : (a.post_trigger_unrestricted_shares.val : ℤ) =
        (input.unrestricted_shares.val : ℤ) + (a.triggered_released_shares.val : ℤ) := by
      exact_mod_cast hpu
    rw [hpu_i]
    have hnn : 0 ≤ a.distributable_earnings.num.val * (a.triggered_released_shares.val : ℤ) *
        ((a.post_trigger_eps_ignoring_restricted.den.val : ℤ) *
          (a.eps_ignoring_restricted.den.val : ℤ)) :=
      mul_nonneg (mul_nonneg hd_nn (by positivity)) (by positivity)
    linarith
  have hpb_le_b :
      a.post_trigger_eps_max_unrestricted.num.val *
          (a.eps_max_unrestricted_distribution.den.val : ℤ) ≤
        a.eps_max_unrestricted_distribution.num.val *
          (a.post_trigger_eps_max_unrestricted.den.val : ℤ) := by
    cases hpc : a.excess_participation_active with
    | false =>
      have hba := (hact_c_f hpc).1
      rw [hba]
      -- post_Col B <= post_Col A <= Col A = Col B
      have h1 := hpost_lad.2.1
      have hmul : (a.post_trigger_eps_max_unrestricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
          (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) ≤
          (a.eps_ignoring_restricted.num.val * (a.post_trigger_eps_max_unrestricted.den.val : ℤ)) *
            (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) := by
        calc (a.post_trigger_eps_max_unrestricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
              (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)
            = (a.post_trigger_eps_max_unrestricted.num.val *
                (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
              (a.eps_ignoring_restricted.den.val : ℤ) := by ring
          _ ≤ (a.post_trigger_eps_ignoring_restricted.num.val *
                (a.post_trigger_eps_max_unrestricted.den.val : ℤ)) *
              (a.eps_ignoring_restricted.den.val : ℤ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (a.post_trigger_eps_ignoring_restricted.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
              (a.post_trigger_eps_max_unrestricted.den.val : ℤ) := by ring
          _ ≤ (a.eps_ignoring_restricted.num.val *
                (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
              (a.post_trigger_eps_max_unrestricted.den.val : ℤ) :=
                mul_le_mul_of_nonneg_right hpa_le_a (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right hmul (by positivity)
    | true =>
      rcases hact_c_t hpc with ⟨_, hb_id⟩
      by_cases hpp : decide (0 < a.post_trigger_restricted_shares.val ∧
          (a.post_trigger_unrestricted_shares.val : ℤ) *
            (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) <
          a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) = true
      · rcases hact_p_t hpp with ⟨_, hpb_id⟩
        have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
            (input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
          have : 0 < a.total_common_shares.val := by omega
          positivity
        apply le_of_mul_le_mul_right _ hK
        have hL : (a.post_trigger_eps_max_unrestricted.num.val *
              (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
              (a.total_common_shares.val : ℤ)) =
            (a.post_trigger_eps_max_unrestricted.num.val *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ))) *
              (a.eps_max_unrestricted_distribution.den.val : ℤ) := by ring
        have hR : (a.eps_max_unrestricted_distribution.num.val *
              (a.post_trigger_eps_max_unrestricted.den.val : ℤ)) *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
              (a.total_common_shares.val : ℤ)) =
            (a.eps_max_unrestricted_distribution.num.val *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ))) *
              (a.post_trigger_eps_max_unrestricted.den.val : ℤ) := by ring
        rw [hL, hR, hpb_id, hb_id]
        have hpr_i : (input.restricted_shares.val : ℤ) =
            (a.post_trigger_restricted_shares.val : ℤ) +
              (a.triggered_released_shares.val : ℤ) := by
          exact_mod_cast hpr.symm
        rw [hpr_i]
        have hnn : 0 ≤ (a.triggered_released_shares.val : ℤ) *
            (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) *
            ((a.post_trigger_eps_max_unrestricted.den.val : ℤ) *
              (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by positivity
        linarith [hnn]
      · have hpp_f : decide (0 < a.post_trigger_restricted_shares.val ∧
            (a.post_trigger_unrestricted_shares.val : ℤ) *
              (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) <
            a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) = false := by
          cases h : decide (0 < a.post_trigger_restricted_shares.val ∧
              (a.post_trigger_unrestricted_shares.val : ℤ) *
                (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) <
              a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) with
          | false => rfl
          | true => exact False.elim (hpp h)
        have hpba := (hact_p_f hpp_f).1
        rw [hpba]
        -- When post_excess is false: either post_res = 0 (so post_unres = total, post_Col A = Col C <= Col B)
        -- or dist <= post_unres * pref (so post_Col A = dist / post_unres <= pref <= (dist + res * pref) / total = Col B!).
        by_cases hpr0 : a.post_trigger_restricted_shares.val = 0
        · have hpu_tot : a.post_trigger_unrestricted_shares.val = a.total_common_shares.val := by omega
          have hpa_eq_c : a.post_trigger_eps_ignoring_restricted =
              a.eps_full_release_total_capitalization := by
            apply rsd_coprime_rat_i128_eq hpa_d hc_d hpa_c hc_c
            have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
              have : 0 < a.total_common_shares.val := by omega
              positivity
            apply mul_right_cancel₀ (ne_of_gt hK)
            have hL : (a.post_trigger_eps_ignoring_restricted.num.val *
                (a.eps_full_release_total_capitalization.den.val : ℤ)) *
                ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
                (a.post_trigger_eps_ignoring_restricted.num.val *
                  ((a.distributable_earnings.den.val : ℤ) *
                    (a.post_trigger_unrestricted_shares.val : ℤ))) *
                  (a.eps_full_release_total_capitalization.den.val : ℤ) := by rw [hpu_tot]; ring
            have hR : (a.eps_full_release_total_capitalization.num.val *
                (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
                ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
                (a.eps_full_release_total_capitalization.num.val *
                  ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
                  (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) := by ring
            rw [hL, hR, hpa_id, hc_id]; ring
          rw [hpa_eq_c]
          -- Col C <= Col B
          have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
              (input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
            have : 0 < a.total_common_shares.val := by omega
            positivity
          apply le_of_mul_le_mul_right _ hK
          have hL : (a.eps_full_release_total_capitalization.num.val *
                (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ)) =
              (a.eps_full_release_total_capitalization.num.val *
                ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
                ((input.unrestricted_preference_den.val : ℤ) *
                  (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
          have hR : (a.eps_max_unrestricted_distribution.num.val *
                (a.eps_full_release_total_capitalization.den.val : ℤ)) *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ)) =
              (a.eps_max_unrestricted_distribution.num.val *
                ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                  (a.total_common_shares.val : ℤ))) *
                (a.eps_full_release_total_capitalization.den.val : ℤ) := by ring
          rw [hL, hR, hc_id, hb_id]
          have hnn : 0 ≤ (input.restricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
              (a.distributable_earnings.den.val : ℤ) *
              ((a.eps_max_unrestricted_distribution.den.val : ℤ) *
                (a.eps_full_release_total_capitalization.den.val : ℤ)) := by positivity
          linarith
        · have hpr_pos : 0 < a.post_trigger_restricted_shares.val := by omega
          have hle_pref : a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) ≤
              (a.post_trigger_unrestricted_shares.val : ℤ) *
                (input.unrestricted_preference_num.val : ℤ) *
                (a.distributable_earnings.den.val : ℤ) := by
            by_contra hlt
            have : decide (0 < a.post_trigger_restricted_shares.val ∧
                (a.post_trigger_unrestricted_shares.val : ℤ) *
                  (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) <
                a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) = true :=
              decide_eq_true ⟨hpr_pos, by linarith⟩
            rw [hpp_f] at this; cases this
          -- dist * total <= (dist + res * pref) * post_unres because
          -- dist * post_res <= post_unres * pref * post_res <= post_unres * pref * res!
          have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
              (input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) *
              (a.post_trigger_unrestricted_shares.val : ℤ) := by
            have : 0 < a.total_common_shares.val := by omega
            positivity
          apply le_of_mul_le_mul_right _ hK
          have hL : (a.post_trigger_eps_ignoring_restricted.num.val *
                (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ)) =
              (a.post_trigger_eps_ignoring_restricted.num.val *
                ((a.distributable_earnings.den.val : ℤ) *
                  (a.post_trigger_unrestricted_shares.val : ℤ))) *
                ((input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) *
                  (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
          have hR : (a.eps_max_unrestricted_distribution.num.val *
                (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                (a.total_common_shares.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ)) =
              (a.eps_max_unrestricted_distribution.num.val *
                ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
                  (a.total_common_shares.val : ℤ))) *
                ((a.post_trigger_unrestricted_shares.val : ℤ) *
                  (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) := by ring
          rw [hL, hR, hpa_id, hb_id]
          have hpt_i : (a.total_common_shares.val : ℤ) =
              (a.post_trigger_unrestricted_shares.val : ℤ) +
                (a.post_trigger_restricted_shares.val : ℤ) := by exact_mod_cast hpost_tot
          have hpr_le_res : (a.post_trigger_restricted_shares.val : ℤ) ≤
              (input.restricted_shares.val : ℤ) := by omega
          have hstep1 : a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) *
              (a.post_trigger_restricted_shares.val : ℤ) ≤
              (a.post_trigger_unrestricted_shares.val : ℤ) *
                (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) *
                (a.post_trigger_restricted_shares.val : ℤ) :=
            mul_le_mul_of_nonneg_right hle_pref (by positivity)
          have hstep2 : (a.post_trigger_unrestricted_shares.val : ℤ) *
              (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) *
              (a.post_trigger_restricted_shares.val : ℤ) ≤
              (a.post_trigger_unrestricted_shares.val : ℤ) *
                (input.unrestricted_preference_num.val : ℤ) * (a.distributable_earnings.den.val : ℤ) *
                (input.restricted_shares.val : ℤ) :=
            mul_le_mul_of_nonneg_left hpr_le_res (by positivity)
          have hcore : a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) *
              (a.total_common_shares.val : ℤ) ≤
              (a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) +
                (input.restricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
                  (a.distributable_earnings.den.val : ℤ)) *
                (a.post_trigger_unrestricted_shares.val : ℤ) := by
            rw [hpt_i]; linarith
          have hmul := mul_le_mul_of_nonneg_right hcore (by positivity :
            (0 : ℤ) ≤ (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) *
              (a.eps_max_unrestricted_distribution.den.val : ℤ))
          linarith
  have hc_le_pa :
      a.eps_full_release_total_capitalization.num.val *
          (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) ≤
        a.post_trigger_eps_ignoring_restricted.num.val *
          (a.eps_full_release_total_capitalization.den.val : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right hpost_lad.1
      (by positivity : (0 : ℤ) ≤ (a.post_trigger_eps_ignoring_restricted.den.val : ℤ))
    have h2 := mul_le_mul_of_nonneg_right hpost_lad.2.1
      (by positivity : (0 : ℤ) ≤ (a.eps_full_release_total_capitalization.den.val : ℤ))
    exact le_of_mul_le_mul_right (by linarith [h1, h2])
      (by positivity : (0 : ℤ) < (a.post_trigger_eps_max_unrestricted.den.val : ℤ))
  refine ⟨by omega, hpost_lad.1, hc_le_pa, hpa_le_a, hpb_le_b, ?_⟩
  intro hall
  have hpr0 : a.post_trigger_restricted_shares.val = 0 := hall_iff.mp hall
  have hpu_tot : a.post_trigger_unrestricted_shares.val = a.total_common_shares.val := by omega
  have hpa_eq_c : a.post_trigger_eps_ignoring_restricted = a.eps_full_release_total_capitalization := by
    apply rsd_coprime_rat_i128_eq hpa_d hc_d hpa_c hc_c
    have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
      have : 0 < a.total_common_shares.val := by omega
      positivity
    apply mul_right_cancel₀ (ne_of_gt hK)
    have hL : (a.post_trigger_eps_ignoring_restricted.num.val *
        (a.eps_full_release_total_capitalization.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
        (a.post_trigger_eps_ignoring_restricted.num.val *
          ((a.distributable_earnings.den.val : ℤ) * (a.post_trigger_unrestricted_shares.val : ℤ))) *
          (a.eps_full_release_total_capitalization.den.val : ℤ) := by rw [hpu_tot]; ring
    have hR : (a.eps_full_release_total_capitalization.num.val *
        (a.post_trigger_eps_ignoring_restricted.den.val : ℤ)) *
        ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
        (a.eps_full_release_total_capitalization.num.val *
          ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
          (a.post_trigger_eps_ignoring_restricted.den.val : ℤ) := by ring
    rw [hL, hR, hpa_id, hc_id]; ring
  have hpf : decide (0 < a.post_trigger_restricted_shares.val ∧
      (a.post_trigger_unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
        (a.distributable_earnings.den.val : ℤ) <
      a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ)) = false := by
    simp [hpr0]
  rcases hact_p_f hpf with ⟨hpba, hpre0, hpre1⟩
  exact ⟨hpa_eq_c, by rw [hpba, hpa_eq_c], hpre0, hpre1⟩

/-- Theorem 6 (Zero-Restricted and Zero-Preference Collapse):
    (A) if `restricted_shares = 0`, then `Col A = Col B = Col C`,
    `eps_restricted_current_share = 0/1`, and `excess_participation_active = false`;
    (B) if `unrestricted_preference_num = 0` and `0 ≤ earnings_for_common`, then
    `Col B = Col C`. -/
theorem restricted_shares_zero_restricted_and_zero_preference_collapse
    (input : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a : KernelRestrictedSharesAudit)
    (hspec : RestrictedSharesAuditSpec input tranches a) :
    (input.restricted_shares.val = 0 →
      a.eps_ignoring_restricted = a.eps_full_release_total_capitalization ∧
      a.eps_max_unrestricted_distribution = a.eps_full_release_total_capitalization ∧
      a.eps_restricted_current_share.num.val = 0 ∧
      a.eps_restricted_current_share.den.val = 1 ∧
      a.excess_participation_active = false) ∧
    (input.unrestricted_preference_num.val = 0 → 0 ≤ input.earnings_for_common.val →
      a.eps_max_unrestricted_distribution = a.eps_full_release_total_capitalization) := by
  have hd_nn_fn := rsd_dist_nonneg_of_earnings_nonneg hspec
  rcases hspec with ⟨hun, hpd, _, _, _, htot, _, _, _, _, _, hd_d, _, _, _, hc_d, hc_c, hc_id, hcurr, _⟩
  dsimp only [SplitEpsSpec] at hcurr
  rcases hcurr with ⟨ha_d, ha_c, ha_id, hb_d, hb_c, _, _, hact_iff, hact_t, hact_f⟩
  constructor
  · intro hres0
    have hact_f' : a.excess_participation_active = false := by
      cases h : a.excess_participation_active with
      | false => rfl
      | true => have := (hact_iff.mp h).1; omega
    rcases hact_f hact_f' with ⟨hba, hre0, hre1⟩
    have htot_eq : a.total_common_shares.val = input.unrestricted_shares.val := by omega
    have ha_eq_c : a.eps_ignoring_restricted = a.eps_full_release_total_capitalization := by
      apply rsd_coprime_rat_i128_eq ha_d hc_d ha_c hc_c
      have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
        have : 0 < a.total_common_shares.val := by omega
        positivity
      apply mul_right_cancel₀ (ne_of_gt hK)
      have hL : (a.eps_ignoring_restricted.num.val * (a.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
          (a.eps_ignoring_restricted.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_shares.val : ℤ))) *
            (a.eps_full_release_total_capitalization.den.val : ℤ) := by rw [htot_eq]; ring
      have hR : (a.eps_full_release_total_capitalization.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
          ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
          (a.eps_full_release_total_capitalization.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
            (a.eps_ignoring_restricted.den.val : ℤ) := by ring
      rw [hL, hR, ha_id, hc_id]; ring
    exact ⟨ha_eq_c, by rw [hba, ha_eq_c], hre0, hre1, hact_f'⟩
  · intro hpref0 he_nn
    have hd_nn := hd_nn_fn he_nn
    apply rsd_coprime_rat_i128_eq hb_d hc_d hb_c hc_c
    cases hact : a.excess_participation_active with
    | true =>
      rcases hact_t hact with ⟨_, hb_id⟩
      have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) *
          (input.unrestricted_preference_den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
        have : 0 < a.total_common_shares.val := by omega
        positivity
      apply mul_right_cancel₀ (ne_of_gt hK)
      have hL : (a.eps_max_unrestricted_distribution.num.val *
            (a.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
            (a.total_common_shares.val : ℤ)) =
          (a.eps_max_unrestricted_distribution.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
              (a.total_common_shares.val : ℤ))) *
            (a.eps_full_release_total_capitalization.den.val : ℤ) := by ring
      have hR : (a.eps_full_release_total_capitalization.num.val *
            (a.eps_max_unrestricted_distribution.den.val : ℤ)) *
          ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_preference_den.val : ℤ) *
            (a.total_common_shares.val : ℤ)) =
          (a.eps_full_release_total_capitalization.num.val *
            ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
            ((input.unrestricted_preference_den.val : ℤ) *
              (a.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
      rw [hL, hR, hb_id, hc_id, hpref0]; ring
    | false =>
      have hba := (hact_f hact).1
      rw [hba]
      by_cases hres0 : input.restricted_shares.val = 0
      · have htot_eq : a.total_common_shares.val = input.unrestricted_shares.val := by omega
        have hK : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
          have : 0 < a.total_common_shares.val := by omega
          positivity
        apply mul_right_cancel₀ (ne_of_gt hK)
        have hL : (a.eps_ignoring_restricted.num.val * (a.eps_full_release_total_capitalization.den.val : ℤ)) *
            ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
            (a.eps_ignoring_restricted.num.val *
              ((a.distributable_earnings.den.val : ℤ) * (input.unrestricted_shares.val : ℤ))) *
              (a.eps_full_release_total_capitalization.den.val : ℤ) := by rw [htot_eq]; ring
        have hR : (a.eps_full_release_total_capitalization.num.val * (a.eps_ignoring_restricted.den.val : ℤ)) *
            ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ)) =
            (a.eps_full_release_total_capitalization.num.val *
              ((a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ))) *
              (a.eps_ignoring_restricted.den.val : ℤ) := by ring
        rw [hL, hR, ha_id, hc_id]; ring
      · -- restricted > 0, pref_num = 0, excess_active = false implies dist.num <= 0, hence dist.num = 0!
        have hd0 : a.distributable_earnings.num.val = 0 := by
          by_contra hne
          have hd_pos : 0 < a.distributable_earnings.num.val := by omega
          have hgt : (input.unrestricted_shares.val : ℤ) * (input.unrestricted_preference_num.val : ℤ) *
              (a.distributable_earnings.den.val : ℤ) <
              a.distributable_earnings.num.val * (input.unrestricted_preference_den.val : ℤ) := by
            rw [hpref0]; simp; exact mul_pos hd_pos (by positivity)
          have htr := hact_iff.mpr ⟨by omega, hgt⟩
          rw [hact] at htr; cases htr
        have ha0 : a.eps_ignoring_restricted.num.val = 0 := by
          rw [hd0, zero_mul] at ha_id
          rcases mul_eq_zero.mp ha_id with h | h
          · exact h
          · have : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (input.unrestricted_shares.val : ℤ) := by
              positivity
            omega
        have hc0 : a.eps_full_release_total_capitalization.num.val = 0 := by
          rw [hd0, zero_mul] at hc_id
          rcases mul_eq_zero.mp hc_id with h | h
          · exact h
          · have : (0 : ℤ) < (a.distributable_earnings.den.val : ℤ) * (a.total_common_shares.val : ℤ) := by
              have : 0 < a.total_common_shares.val := by omega
              positivity
            omega
        rw [ha0, hc0]; ring

/-- Theorem 7 (Management Profit-Sharing Drag Law): introducing a positive
    participating management profit share (`mgmt_num > 0` vs `mgmt_num = 0`)
    strictly reduces `distributable_earnings`, `Col A`, `Col B`, and `Col C` on
    positive earnings while leaving deficit/zero periods completely unchanged
    with zero management bonus. -/
theorem restricted_shares_management_profit_share_drag_law
    (input1 input2 : KernelRestrictedSharesInput)
    (tranches : List KernelRestrictedReleaseTranche)
    (a1 a2 : KernelRestrictedSharesAudit)
    (h1 : RestrictedSharesAuditSpec input1 tranches a1)
    (h2 : RestrictedSharesAuditSpec input2 tranches a2)
    (hmgmt1 : input1.management_profit_share_num.val = 0)
    (hmgmt2 : 0 < input2.management_profit_share_num.val)
    (hsame :
      input1.unrestricted_shares = input2.unrestricted_shares ∧
      input1.restricted_shares = input2.restricted_shares ∧
      input1.earnings_for_common = input2.earnings_for_common ∧
      input1.unrestricted_preference_num = input2.unrestricted_preference_num ∧
      input1.unrestricted_preference_den = input2.unrestricted_preference_den) :
    (0 < input1.earnings_for_common.val →
      0 < a2.management_bonus.num.val ∧
      a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ) <
        a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ) ∧
      a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ) <
        a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ) ∧
      a2.eps_max_unrestricted_distribution.num.val *
          (a1.eps_max_unrestricted_distribution.den.val : ℤ) <
        a1.eps_max_unrestricted_distribution.num.val *
          (a2.eps_max_unrestricted_distribution.den.val : ℤ) ∧
      a2.eps_full_release_total_capitalization.num.val *
          (a1.eps_full_release_total_capitalization.den.val : ℤ) <
        a1.eps_full_release_total_capitalization.num.val *
          (a2.eps_full_release_total_capitalization.den.val : ℤ)) ∧
    (input1.earnings_for_common.val ≤ 0 →
      a2.management_bonus.num.val = 0 ∧
      a2.distributable_earnings = a1.distributable_earnings ∧
      a2.eps_ignoring_restricted = a1.eps_ignoring_restricted ∧
      a2.eps_max_unrestricted_distribution = a1.eps_max_unrestricted_distribution ∧
      a2.eps_full_release_total_capitalization = a1.eps_full_release_total_capitalization) := by
  rcases hsame with ⟨hun_eq, hres_eq, hearn_eq, hpn_eq, hpd_eq⟩
  rcases h1 with ⟨hun1, hpd1, hmd1, hmlt1, _, htot1, _, _, _,
    hb_d1, hb_c1, hd_d1, hd_c1, he_nn1, he_neg1, hc_d1, hc_c1, hc_id1, hcurr1, _⟩
  rcases h2 with ⟨hun2, hpd2, hmd2, hmlt2, _, htot2, _, _, _,
    hb_d2, hb_c2, hd_d2, hd_c2, he_nn2, he_neg2, hc_d2, hc_c2, hc_id2, hcurr2, _⟩
  have hcurr2_orig := hcurr2
  dsimp only [SplitEpsSpec] at hcurr1 hcurr2
  rcases hcurr1 with ⟨ha_d1, ha_c1, ha_id1, hb_d1', hb_c1', _, _, hact_iff1, hact_t1, hact_f1⟩
  rcases hcurr2 with ⟨ha_d2, ha_c2, ha_id2, hb_d2', hb_c2', _, _, hact_iff2, hact_t2, hact_f2⟩
  have htot_eq : a1.total_common_shares.val = a2.total_common_shares.val := by
    rw [htot1, htot2, hun_eq, hres_eq]
  constructor
  · intro he_pos
    have he_nn1' : 0 ≤ input1.earnings_for_common.val := le_of_lt he_pos
    have he_nn2' : 0 ≤ input2.earnings_for_common.val := by rw [← hearn_eq]; exact he_nn1'
    rcases he_nn1 he_nn1' with ⟨_, hd_id1⟩
    rcases he_nn2 he_nn2' with ⟨hb_id2, hd_id2⟩
    have hb2_pos : 0 < a2.management_bonus.num.val := by
      have hrhs : (0 : ℤ) < input2.earnings_for_common.val *
          (input2.management_profit_share_num.val : ℤ) * (a2.management_bonus.den.val : ℤ) := by
        rw [← hearn_eq]; positivity
      rw [← hb_id2] at hrhs
      have : (0 : ℤ) < (a2.management_bonus.num.val : ℤ) :=
        pos_of_mul_pos_left hrhs (by positivity)
      exact_mod_cast this
    have hdist_lt :
        a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ) <
          a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ) := by
      have hK : (0 : ℤ) < (input1.management_profit_share_den.val : ℤ) *
          (input2.management_profit_share_den.val : ℤ) := by positivity
      apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
      have hL : (a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ)) *
          ((input1.management_profit_share_den.val : ℤ) *
            (input2.management_profit_share_den.val : ℤ)) =
          (a2.distributable_earnings.num.val * (input2.management_profit_share_den.val : ℤ)) *
            ((input1.management_profit_share_den.val : ℤ) * (a1.distributable_earnings.den.val : ℤ)) := by
        ring
      have hR : (a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ)) *
          ((input1.management_profit_share_den.val : ℤ) *
            (input2.management_profit_share_den.val : ℤ)) =
          (a1.distributable_earnings.num.val * (input1.management_profit_share_den.val : ℤ)) *
            ((input2.management_profit_share_den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ)) := by
        ring
      rw [hL, hR, hd_id2, hd_id1, hmgmt1, ← hearn_eq]
      have hpos_drag : 0 < input1.earnings_for_common.val *
          (input2.management_profit_share_num.val : ℤ) *
          (input1.management_profit_share_den.val : ℤ) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ)) := by
        positivity
      simp only [Nat.cast_zero, sub_zero]
      linarith [hpos_drag]
    have ha_lt :
        a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ) <
          a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ) := by
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
          (a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) := by
        positivity
      apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
      have hL : (a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ)) =
          (a2.eps_ignoring_restricted.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_shares.val : ℤ))) *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.eps_ignoring_restricted.den.val : ℤ)) := by
        rw [← hun_eq]; ring
      have hR : (a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ)) =
          (a1.eps_ignoring_restricted.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))) *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.eps_ignoring_restricted.den.val : ℤ)) := by
        ring
      rw [hL, hR, ha_id2, ha_id1]
      have hmul := mul_lt_mul_of_pos_right hdist_lt (by positivity :
        (0 : ℤ) < (a1.eps_ignoring_restricted.den.val : ℤ) * (a2.eps_ignoring_restricted.den.val : ℤ))
      linarith
    have hc_lt :
        a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ) <
          a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ) := by
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
          (a2.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ) := by
        have : 0 < a1.total_common_shares.val := by omega
        positivity
      apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
      have hL : (a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (a1.total_common_shares.val : ℤ)) =
          (a2.eps_full_release_total_capitalization.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.total_common_shares.val : ℤ))) *
            ((a1.distributable_earnings.den.val : ℤ) *
              (a1.eps_full_release_total_capitalization.den.val : ℤ)) := by rw [htot_eq]; ring
      have hR : (a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (a1.total_common_shares.val : ℤ)) =
          (a1.eps_full_release_total_capitalization.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))) *
            ((a2.distributable_earnings.den.val : ℤ) *
              (a2.eps_full_release_total_capitalization.den.val : ℤ)) := by ring
      rw [hL, hR, hc_id2, hc_id1]
      have hmul := mul_lt_mul_of_pos_right hdist_lt (by positivity :
        (0 : ℤ) < (a1.eps_full_release_total_capitalization.den.val : ℤ) *
          (a2.eps_full_release_total_capitalization.den.val : ℤ))
      linarith
    have hb_lt :
        a2.eps_max_unrestricted_distribution.num.val *
            (a1.eps_max_unrestricted_distribution.den.val : ℤ) <
          a1.eps_max_unrestricted_distribution.num.val *
            (a2.eps_max_unrestricted_distribution.den.val : ℤ) := by
      cases hact1 : a1.excess_participation_active <;> cases hact2 : a2.excess_participation_active
      · rw [(hact_f1 hact1).1, (hact_f2 hact2).1]; exact ha_lt
      · -- Impossible: dist2 < dist1, so if excess2 is true then excess1 must be true!
        rcases hact_iff2.mp hact2 with ⟨hres2, hgt2⟩
        have hgt1 : (input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
            (a1.distributable_earnings.den.val : ℤ) <
            a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) := by
          have h1m := mul_lt_mul_of_pos_right hgt2 (by positivity :
            (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ))
          have h2m := mul_lt_mul_of_pos_right hdist_lt (by positivity :
            (0 : ℤ) < (input1.unrestricted_preference_den.val : ℤ))
          rw [← hun_eq, ← hpn_eq, ← hpd_eq] at h1m
          have hmul :
              ((input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a1.distributable_earnings.den.val : ℤ)) * (a2.distributable_earnings.den.val : ℤ) <
              (a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ)) *
                (a2.distributable_earnings.den.val : ℤ) := by linarith
          exact lt_of_mul_lt_mul_right hmul (by positivity)
        have htr := hact_iff1.mpr ⟨by rw [hres_eq]; exact hres2, hgt1⟩
        rw [hact1] at htr; cases htr
      · -- excess1 = true, excess2 = false: Col B2 = Col A2 = dist2 / unres <= pref < (dist1 + res * pref) / tot = Col B1!
        rw [(hact_f2 hact2).1]
        rcases hact_iff1.mp hact1 with ⟨hres1, hgt1⟩
        rcases hact_t1 hact1 with ⟨_, hb_id1⟩
        have hle2 : a2.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) ≤
            (input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
              (a2.distributable_earnings.den.val : ℤ) := by
          by_contra hlt2
          have htr := hact_iff2.mpr ⟨by rw [← hres_eq]; exact hres1, by
            rw [← hun_eq, ← hpn_eq, ← hpd_eq]; linarith⟩
          rw [hact2] at htr; cases htr
        have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
            (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ) := by
          have : 0 < a1.total_common_shares.val := by omega
          positivity
        apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
        have hL : (a2.eps_ignoring_restricted.num.val * (a1.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
              (input1.unrestricted_shares.val : ℤ)) =
            (a2.eps_ignoring_restricted.num.val *
              ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_shares.val : ℤ))) *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ) * (a1.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          rw [← hun_eq]; ring
        have hR : (a1.eps_max_unrestricted_distribution.num.val * (a2.eps_ignoring_restricted.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
              (input1.unrestricted_shares.val : ℤ)) =
            (a1.eps_max_unrestricted_distribution.num.val *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ))) *
              ((a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) *
                (a2.eps_ignoring_restricted.den.val : ℤ)) := by ring
        rw [hL, hR, ha_id2, hb_id1]
        have htot_i : (a1.total_common_shares.val : ℤ) =
            (input1.unrestricted_shares.val : ℤ) + (input1.restricted_shares.val : ℤ) := by
          exact_mod_cast htot1
        have hstep1 := mul_le_mul_of_nonneg_right hle2 (by positivity :
          (0 : ℤ) ≤ (a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))
        have hstep2 := mul_lt_mul_of_pos_right hgt1 (by positivity :
          (0 : ℤ) < (a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))
        have hcore : a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) <
            (a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) +
              (input1.restricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a1.distributable_earnings.den.val : ℤ)) *
              ((a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) := by
          rw [htot_i] at hstep1 ⊢
          linarith
        have hmul := mul_lt_mul_of_pos_right hcore (by positivity :
          (0 : ℤ) < (a1.eps_max_unrestricted_distribution.den.val : ℤ) *
            (a2.eps_ignoring_restricted.den.val : ℤ))
        linarith
      · -- Both excess = true: Col B = (dist + res * pref) / tot, strictly increasing in dist!
        rcases hact_t1 hact1 with ⟨_, hb_id1⟩
        rcases hact_t2 hact2 with ⟨_, hb_id2⟩
        have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
            (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) := by
          have : 0 < a1.total_common_shares.val := by omega
          positivity
        apply lt_of_mul_lt_mul_right _ (le_of_lt hK)
        have hL : (a2.eps_max_unrestricted_distribution.num.val *
              (a1.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
            (a2.eps_max_unrestricted_distribution.num.val *
              ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_preference_den.val : ℤ) *
                (a2.total_common_shares.val : ℤ))) *
              ((a1.distributable_earnings.den.val : ℤ) *
                (a1.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          rw [← hpd_eq, htot_eq]; ring
        have hR : (a1.eps_max_unrestricted_distribution.num.val *
              (a2.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
            (a1.eps_max_unrestricted_distribution.num.val *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ))) *
              ((a2.distributable_earnings.den.val : ℤ) *
                (a2.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
        rw [hL, hR, hb_id2, hb_id1, ← hres_eq, ← hpn_eq, ← hpd_eq]
        have hmul := mul_lt_mul_of_pos_right hdist_lt (by positivity :
          (0 : ℤ) < (input1.unrestricted_preference_den.val : ℤ) *
            (a1.eps_max_unrestricted_distribution.den.val : ℤ) *
            (a2.eps_max_unrestricted_distribution.den.val : ℤ))
        linarith
    exact ⟨hb2_pos, hdist_lt, ha_lt, hb_lt, hc_lt⟩
  · intro he_le0
    have hbonus2_0 : a2.management_bonus.num.val = 0 := by
      by_cases hlt : input1.earnings_for_common.val < 0
      · exact (he_neg2 (by rw [← hearn_eq]; exact hlt)).1
      · have he0 : input2.earnings_for_common.val = 0 := by rw [← hearn_eq]; omega
        have hb_id2 := (he_nn2 (by omega)).1
        rw [he0, zero_mul, zero_mul] at hb_id2
        rcases mul_eq_zero.mp hb_id2 with h | h
        · exact_mod_cast h
        · omega
    have hdist_eq : a2.distributable_earnings = a1.distributable_earnings := by
      apply rsd_coprime_rat_i128_eq hd_d2 hd_d1 hd_c2 hd_c1
      by_cases hlt : input1.earnings_for_common.val < 0
      · rcases he_neg1 hlt with ⟨_, _, hdn1, hdd1⟩
        rcases he_neg2 (by rw [← hearn_eq]; exact hlt) with ⟨_, _, hdn2, hdd2⟩
        rw [hdn1, hdn2, hdd1, hdd2, hearn_eq]
      · have he0 : input1.earnings_for_common.val = 0 := by omega
        have hd1_id := (he_nn1 (by omega)).2
        have hd2_id := (he_nn2 (by rw [← hearn_eq]; omega)).2
        rw [he0, zero_mul, zero_mul] at hd1_id
        rw [← hearn_eq, he0, zero_mul, zero_mul] at hd2_id
        have hn1 : a1.distributable_earnings.num.val = 0 := by
          rcases mul_eq_zero.mp hd1_id with h | h; exact h; omega
        have hn2 : a2.distributable_earnings.num.val = 0 := by
          rcases mul_eq_zero.mp hd2_id with h | h; exact h; omega
        rw [hn1, hn2]; ring
    have ha_eq : a2.eps_ignoring_restricted = a1.eps_ignoring_restricted := by
      apply rsd_coprime_rat_i128_eq ha_d2 ha_d1 ha_c2 ha_c1
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) := by
        positivity
      apply mul_right_cancel₀ (ne_of_gt hK)
      have hL : (a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) =
          (a2.eps_ignoring_restricted.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_shares.val : ℤ))) *
            (a1.eps_ignoring_restricted.den.val : ℤ) := by rw [hdist_eq, hun_eq]; ring
      have hR : (a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) =
          (a1.eps_ignoring_restricted.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))) *
            (a2.eps_ignoring_restricted.den.val : ℤ) := by ring
      rw [hL, hR, ha_id2, ha_id1, hdist_eq]; ring
    have hc_eq : a2.eps_full_release_total_capitalization = a1.eps_full_release_total_capitalization := by
      apply rsd_coprime_rat_i128_eq hc_d2 hc_d1 hc_c2 hc_c1
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ) := by
        have : 0 < a1.total_common_shares.val := by omega
        positivity
      apply mul_right_cancel₀ (ne_of_gt hK)
      have hL : (a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
          (a2.eps_full_release_total_capitalization.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.total_common_shares.val : ℤ))) *
            (a1.eps_full_release_total_capitalization.den.val : ℤ) := by
        rw [hdist_eq, htot_eq]; ring
      have hR : (a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
          (a1.eps_full_release_total_capitalization.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))) *
            (a2.eps_full_release_total_capitalization.den.val : ℤ) := by ring
      rw [hL, hR, hc_id2, hc_id1, hdist_eq]; ring
    -- Since earnings <= 0, dist.num <= 0, so excess_participation_active = false in both!
    have hd1_le0 : a1.distributable_earnings.num.val ≤ 0 := by
      by_cases hlt : input1.earnings_for_common.val < 0
      · rcases he_neg1 hlt with ⟨_, _, hdn1, _⟩; rw [hdn1]; omega
      · have he0 : input1.earnings_for_common.val = 0 := by omega
        have hd1_id := (he_nn1 (by omega)).2
        rw [he0, zero_mul, zero_mul] at hd1_id
        rcases mul_eq_zero.mp hd1_id with h | h; omega; omega
    have hact1_f : a1.excess_participation_active = false := by
      cases h : a1.excess_participation_active with
      | false => rfl
      | true =>
        have hgt := (hact_iff1.mp h).2
        have h1 : a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hd1_le0 (by positivity)
        have h2 : 0 ≤ (input1.unrestricted_shares.val : ℤ) *
            (input1.unrestricted_preference_num.val : ℤ) * (a1.distributable_earnings.den.val : ℤ) := by
          positivity
        linarith
    have hact2_f : a2.excess_participation_active = false := by
      cases h : a2.excess_participation_active with
      | false => rfl
      | true =>
        have hgt := (hact_iff2.mp h).2
        rw [hdist_eq] at hgt
        have h1 : a1.distributable_earnings.num.val * (input2.unrestricted_preference_den.val : ℤ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hd1_le0 (by positivity)
        have h2 : 0 ≤ (input2.unrestricted_shares.val : ℤ) *
            (input2.unrestricted_preference_num.val : ℤ) * (a1.distributable_earnings.den.val : ℤ) := by
          positivity
        linarith
    have hb_eq : a2.eps_max_unrestricted_distribution = a1.eps_max_unrestricted_distribution := by
      rw [(hact_f1 hact1_f).1, (hact_f2 hact2_f).1, ha_eq]
    exact ⟨hbonus2_0, hdist_eq, ha_eq, hb_eq, hc_eq⟩

/-- Theorem 8 (Overhang and Earnings Monotonicity):
    (A) at fixed unrestricted shares, preference, management share, and
    non-negative earnings, increasing `restricted_shares` leaves `Col A`
    invariant while weakly lowering both `Col B` and `Col C`;
    (B) at fixed share split, preference, and management share, increasing
    `earnings_for_common` weakly increases `distributable_earnings`, `Col A`,
    `Col B`, and `Col C`. -/
theorem restricted_shares_overhang_and_earnings_monotonicity
    (input1 input2 : KernelRestrictedSharesInput)
    (tranches1 tranches2 : List KernelRestrictedReleaseTranche)
    (a1 a2 : KernelRestrictedSharesAudit)
    (h1 : RestrictedSharesAuditSpec input1 tranches1 a1)
    (h2 : RestrictedSharesAuditSpec input2 tranches2 a2)
    (hfixed :
      input1.unrestricted_shares = input2.unrestricted_shares ∧
      input1.unrestricted_preference_num = input2.unrestricted_preference_num ∧
      input1.unrestricted_preference_den = input2.unrestricted_preference_den ∧
      input1.management_profit_share_num = input2.management_profit_share_num ∧
      input1.management_profit_share_den = input2.management_profit_share_den) :
    -- Part A: higher restricted overhang at fixed non-negative earnings
    (input1.earnings_for_common = input2.earnings_for_common →
      0 ≤ input1.earnings_for_common.val →
      input1.restricted_shares.val ≤ input2.restricted_shares.val →
      a1.eps_ignoring_restricted = a2.eps_ignoring_restricted ∧
      a2.eps_max_unrestricted_distribution.num.val *
          (a1.eps_max_unrestricted_distribution.den.val : ℤ) ≤
        a1.eps_max_unrestricted_distribution.num.val *
          (a2.eps_max_unrestricted_distribution.den.val : ℤ) ∧
      a2.eps_full_release_total_capitalization.num.val *
          (a1.eps_full_release_total_capitalization.den.val : ℤ) ≤
        a1.eps_full_release_total_capitalization.num.val *
          (a2.eps_full_release_total_capitalization.den.val : ℤ)) ∧
    -- Part B: higher earnings at fixed share split
    (input1.restricted_shares = input2.restricted_shares →
      input1.earnings_for_common.val ≤ input2.earnings_for_common.val →
      a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ) ≤
        a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ) ∧
      a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ) ≤
        a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ) ∧
      a1.eps_max_unrestricted_distribution.num.val *
          (a2.eps_max_unrestricted_distribution.den.val : ℤ) ≤
        a2.eps_max_unrestricted_distribution.num.val *
          (a1.eps_max_unrestricted_distribution.den.val : ℤ) ∧
      a1.eps_full_release_total_capitalization.num.val *
          (a2.eps_full_release_total_capitalization.den.val : ℤ) ≤
        a2.eps_full_release_total_capitalization.num.val *
          (a1.eps_full_release_total_capitalization.den.val : ℤ)) := by
  have hd_nn1_fn := rsd_dist_nonneg_of_earnings_nonneg h1
  have hd_nn2_fn := rsd_dist_nonneg_of_earnings_nonneg h2
  rcases hfixed with ⟨hun_eq, hpn_eq, hpd_eq, hmn_eq, hmd_eq⟩
  rcases h1 with ⟨hun1, hpd1, hmd1, hmlt1, _, htot1, _, _, _,
    _, _, hd_d1, hd_c1, he_nn1, he_neg1, hc_d1, hc_c1, hc_id1, hcurr1, _⟩
  rcases h2 with ⟨hun2, hpd2, hmd2, hmlt2, _, htot2, _, _, _,
    _, _, hd_d2, hd_c2, he_nn2, he_neg2, hc_d2, hc_c2, hc_id2, hcurr2, _⟩
  have hcurr2_orig := hcurr2
  dsimp only [SplitEpsSpec] at hcurr1 hcurr2
  rcases hcurr1 with ⟨ha_d1, ha_c1, ha_id1, hb_d1, hb_c1, _, _, hact_iff1, hact_t1, hact_f1⟩
  rcases hcurr2 with ⟨ha_d2, ha_c2, ha_id2, hb_d2, hb_c2, _, _, hact_iff2, hact_t2, hact_f2⟩
  constructor
  · intro hearn_eq he_nn hres_le
    have hd_nn1 := hd_nn1_fn he_nn
    have hdist_eq : a1.distributable_earnings = a2.distributable_earnings := by
      apply rsd_coprime_rat_i128_eq hd_d1 hd_d2 hd_c1 hd_c2
      have hd1_id := (he_nn1 he_nn).2
      have hd2_id := (he_nn2 (by rw [← hearn_eq]; exact he_nn)).2
      apply mul_right_cancel₀ (by positivity : (input1.management_profit_share_den.val : ℤ) ≠ 0)
      have hL : (a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ)) *
          (input1.management_profit_share_den.val : ℤ) =
          (a1.distributable_earnings.num.val * (input1.management_profit_share_den.val : ℤ)) *
            (a2.distributable_earnings.den.val : ℤ) := by ring
      have hR : (a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ)) *
          (input1.management_profit_share_den.val : ℤ) =
          (a2.distributable_earnings.num.val * (input2.management_profit_share_den.val : ℤ)) *
            (a1.distributable_earnings.den.val : ℤ) := by rw [← hmd_eq]; ring
      rw [hL, hR, hd1_id, hd2_id, hearn_eq, hmn_eq, hmd_eq]; ring
    have ha_eq : a1.eps_ignoring_restricted = a2.eps_ignoring_restricted := by
      apply rsd_coprime_rat_i128_eq ha_d1 ha_d2 ha_c1 ha_c2
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) := by
        positivity
      apply mul_right_cancel₀ (ne_of_gt hK)
      have hL : (a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) =
          (a1.eps_ignoring_restricted.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))) *
            (a2.eps_ignoring_restricted.den.val : ℤ) := by ring
      have hR : (a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) =
          (a2.eps_ignoring_restricted.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_shares.val : ℤ))) *
            (a1.eps_ignoring_restricted.den.val : ℤ) := by rw [← hdist_eq, ← hun_eq]; ring
      rw [hL, hR, ha_id1, ha_id2, ← hdist_eq]; ring
    have hc_le :
        a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ) ≤
          a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ) := by
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
          (a1.total_common_shares.val : ℤ) * (a2.total_common_shares.val : ℤ) := by
        have : 0 < a1.total_common_shares.val := by omega
        have : 0 < a2.total_common_shares.val := by omega
        positivity
      apply le_of_mul_le_mul_right _ hK
      have hL : (a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
            (a2.total_common_shares.val : ℤ)) =
          (a2.eps_full_release_total_capitalization.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.total_common_shares.val : ℤ))) *
            ((a1.total_common_shares.val : ℤ) * (a1.eps_full_release_total_capitalization.den.val : ℤ)) := by
        rw [← hdist_eq]; ring
      have hR : (a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
            (a2.total_common_shares.val : ℤ)) =
          (a1.eps_full_release_total_capitalization.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))) *
            ((a2.total_common_shares.val : ℤ) * (a2.eps_full_release_total_capitalization.den.val : ℤ)) := by
        ring
      rw [hL, hR, hc_id2, hc_id1, ← hdist_eq]
      have htot_le : (a1.total_common_shares.val : ℤ) ≤ (a2.total_common_shares.val : ℤ) := by
        rw [htot1, htot2, ← hun_eq]; omega
      have hcore : a1.distributable_earnings.num.val * (a1.total_common_shares.val : ℤ) ≤
          a1.distributable_earnings.num.val * (a2.total_common_shares.val : ℤ) :=
        mul_le_mul_of_nonneg_left htot_le hd_nn1
      have hmul := mul_le_mul_of_nonneg_right hcore (by positivity :
        (0 : ℤ) ≤ (a1.eps_full_release_total_capitalization.den.val : ℤ) *
          (a2.eps_full_release_total_capitalization.den.val : ℤ))
      linarith
    have hb_le :
        a2.eps_max_unrestricted_distribution.num.val *
            (a1.eps_max_unrestricted_distribution.den.val : ℤ) ≤
          a1.eps_max_unrestricted_distribution.num.val *
            (a2.eps_max_unrestricted_distribution.den.val : ℤ) := by
      cases hact1 : a1.excess_participation_active <;> cases hact2 : a2.excess_participation_active
      · rw [(hact_f1 hact1).1, (hact_f2 hact2).1, ha_eq]
      · -- excess1 = false, excess2 = true: Col B2 <= Col A2 = Col A1 = Col B1!
        rw [(hact_f1 hact1).1, ha_eq]
        have hlad2 := rsd_split_ladder hcurr2_orig hd_d2 (by rw [← hdist_eq]; exact hd_nn1) hun2
          htot2 hpd2 hc_d2 hc_id2
        exact hlad2.2.1
      · -- Impossible: res1 <= res2 and same dist/unres/pref, so excess1 = true => excess2 = true!
        rcases hact_iff1.mp hact1 with ⟨hres1, hgt1⟩
        have htr := hact_iff2.mpr ⟨by omega, by rw [← hun_eq, ← hpn_eq, ← hpd_eq, ← hdist_eq]; exact hgt1⟩
        rw [hact2] at htr; cases htr
      · -- Both excess = true: Col B(r) = (dist + r * pref) / (U + r), whose difference
        -- Col B(r1) - Col B(r2) has numerator (r2 - r1) * (dist - U * pref) >= 0!
        rcases hact_iff1.mp hact1 with ⟨_, hgt1⟩
        rcases hact_t1 hact1 with ⟨_, hb_id1⟩
        rcases hact_t2 hact2 with ⟨_, hb_id2⟩
        have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) *
            (a1.total_common_shares.val : ℤ) * (a2.total_common_shares.val : ℤ) := by
          have : 0 < a1.total_common_shares.val := by omega
          have : 0 < a2.total_common_shares.val := by omega
          positivity
        apply le_of_mul_le_mul_right _ hK
        have hL : (a2.eps_max_unrestricted_distribution.num.val *
              (a1.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
              (a1.total_common_shares.val : ℤ) * (a2.total_common_shares.val : ℤ)) =
            (a2.eps_max_unrestricted_distribution.num.val *
              ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_preference_den.val : ℤ) *
                (a2.total_common_shares.val : ℤ))) *
              ((a1.total_common_shares.val : ℤ) * (a1.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          rw [← hdist_eq, ← hpd_eq]; ring
        have hR : (a1.eps_max_unrestricted_distribution.num.val *
              (a2.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
              (a1.total_common_shares.val : ℤ) * (a2.total_common_shares.val : ℤ)) =
            (a1.eps_max_unrestricted_distribution.num.val *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ))) *
              ((a2.total_common_shares.val : ℤ) * (a2.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          ring
        rw [hL, hR, hb_id2, hb_id1, ← hdist_eq, ← hpn_eq, ← hpd_eq]
        have ht1_i : (a1.total_common_shares.val : ℤ) =
            (input1.unrestricted_shares.val : ℤ) + (input1.restricted_shares.val : ℤ) := by
          exact_mod_cast htot1
        have ht2_i : (a2.total_common_shares.val : ℤ) =
            (input1.unrestricted_shares.val : ℤ) + (input2.restricted_shares.val : ℤ) := by
          rw [hun_eq]; exact_mod_cast htot2
        rw [ht1_i, ht2_i]
        have hnn : 0 ≤ ((input2.restricted_shares.val : ℤ) - (input1.restricted_shares.val : ℤ)) *
            (a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) -
              (input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a1.distributable_earnings.den.val : ℤ)) *
            ((a1.eps_max_unrestricted_distribution.den.val : ℤ) *
              (a2.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          have hr_diff : 0 ≤ (input2.restricted_shares.val : ℤ) - (input1.restricted_shares.val : ℤ) := by
            omega
          have hgt_nn : 0 ≤ a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) -
              (input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a1.distributable_earnings.den.val : ℤ) := by linarith [hgt1]
          exact mul_nonneg (mul_nonneg hr_diff hgt_nn) (by positivity)
        linarith
    exact ⟨ha_eq, hb_le, hc_le⟩
  · intro hres_eq hearn_le
    have htot_eq : a1.total_common_shares.val = a2.total_common_shares.val := by
      rw [htot1, htot2, hun_eq, hres_eq]
    have hdist_le :
        a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ) ≤
          a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ) := by
      by_cases h1n : input1.earnings_for_common.val < 0
      · rcases he_neg1 h1n with ⟨_, _, hdn1, hdd1⟩
        rw [hdn1, hdd1, Nat.cast_one, mul_one]
        by_cases h2n : input2.earnings_for_common.val < 0
        · rcases he_neg2 h2n with ⟨_, _, hdn2, hdd2⟩
          rw [hdn2, hdd2, Nat.cast_one, mul_one]; exact hearn_le
        · have hd2_nn : 0 ≤ a2.distributable_earnings.num.val := hd_nn2_fn (by omega)
          have hL : input1.earnings_for_common.val * (a2.distributable_earnings.den.val : ℤ) < 0 :=
            mul_neg_of_neg_of_pos h1n (by positivity)
          linarith
      · have h1_nn : 0 ≤ input1.earnings_for_common.val := by omega
        have h2_nn : 0 ≤ input2.earnings_for_common.val := by omega
        have hd1_id := (he_nn1 h1_nn).2
        have hd2_id := (he_nn2 h2_nn).2
        apply le_of_mul_le_mul_right _ (by positivity : (0 : ℤ) < (input1.management_profit_share_den.val : ℤ))
        have hL : (a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ)) *
            (input1.management_profit_share_den.val : ℤ) =
            (a1.distributable_earnings.num.val * (input1.management_profit_share_den.val : ℤ)) *
              (a2.distributable_earnings.den.val : ℤ) := by ring
        have hR : (a2.distributable_earnings.num.val * (a1.distributable_earnings.den.val : ℤ)) *
            (input1.management_profit_share_den.val : ℤ) =
            (a2.distributable_earnings.num.val * (input2.management_profit_share_den.val : ℤ)) *
              (a1.distributable_earnings.den.val : ℤ) := by rw [← hmd_eq]; ring
        rw [hL, hR, hd1_id, hd2_id, ← hmd_eq, ← hmn_eq]
        have hkeep_pos : (0 : ℤ) < (input1.management_profit_share_den.val : ℤ) -
            (input1.management_profit_share_num.val : ℤ) := by omega
        have hmul := mul_le_mul_of_nonneg_right hearn_le (by positivity :
          (0 : ℤ) ≤ ((input1.management_profit_share_den.val : ℤ) -
              (input1.management_profit_share_num.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ)))
        linarith
    have ha_le :
        a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ) ≤
          a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ) := by
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
          (a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) := by
        positivity
      apply le_of_mul_le_mul_right _ hK
      have hL : (a1.eps_ignoring_restricted.num.val * (a2.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ)) =
          (a1.eps_ignoring_restricted.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))) *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.eps_ignoring_restricted.den.val : ℤ)) := by
        ring
      have hR : (a2.eps_ignoring_restricted.num.val * (a1.eps_ignoring_restricted.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ)) =
          (a2.eps_ignoring_restricted.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_shares.val : ℤ))) *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.eps_ignoring_restricted.den.val : ℤ)) := by
        rw [← hun_eq]; ring
      rw [hL, hR, ha_id1, ha_id2]
      have hmul := mul_le_mul_of_nonneg_right hdist_le (by positivity :
        (0 : ℤ) ≤ (a1.eps_ignoring_restricted.den.val : ℤ) * (a2.eps_ignoring_restricted.den.val : ℤ))
      linarith
    have hc_le :
        a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ) ≤
          a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ) := by
      have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
          (a2.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ) := by
        have : 0 < a1.total_common_shares.val := by omega
        positivity
      apply le_of_mul_le_mul_right _ hK
      have hL : (a1.eps_full_release_total_capitalization.num.val *
            (a2.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (a1.total_common_shares.val : ℤ)) =
          (a1.eps_full_release_total_capitalization.num.val *
            ((a1.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))) *
            ((a2.distributable_earnings.den.val : ℤ) *
              (a2.eps_full_release_total_capitalization.den.val : ℤ)) := by ring
      have hR : (a2.eps_full_release_total_capitalization.num.val *
            (a1.eps_full_release_total_capitalization.den.val : ℤ)) *
          ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
            (a1.total_common_shares.val : ℤ)) =
          (a2.eps_full_release_total_capitalization.num.val *
            ((a2.distributable_earnings.den.val : ℤ) * (a2.total_common_shares.val : ℤ))) *
            ((a1.distributable_earnings.den.val : ℤ) *
              (a1.eps_full_release_total_capitalization.den.val : ℤ)) := by rw [htot_eq]; ring
      rw [hL, hR, hc_id1, hc_id2]
      have hmul := mul_le_mul_of_nonneg_right hdist_le (by positivity :
        (0 : ℤ) ≤ (a1.eps_full_release_total_capitalization.den.val : ℤ) *
          (a2.eps_full_release_total_capitalization.den.val : ℤ))
      linarith
    have hb_le :
        a1.eps_max_unrestricted_distribution.num.val *
            (a2.eps_max_unrestricted_distribution.den.val : ℤ) ≤
          a2.eps_max_unrestricted_distribution.num.val *
            (a1.eps_max_unrestricted_distribution.den.val : ℤ) := by
      cases hact1 : a1.excess_participation_active <;> cases hact2 : a2.excess_participation_active
      · rw [(hact_f1 hact1).1, (hact_f2 hact2).1]; exact ha_le
      · -- excess1 = false, excess2 = true: Col B1 = dist1 / unres <= pref < (dist2 + res * pref) / tot = Col B2!
        rw [(hact_f1 hact1).1]
        rcases hact_iff2.mp hact2 with ⟨hres2, hgt2⟩
        rcases hact_t2 hact2 with ⟨_, hb_id2⟩
        have hle1 : a1.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) ≤
            (input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
              (a1.distributable_earnings.den.val : ℤ) := by
          by_contra hlt1
          have htr := hact_iff1.mpr ⟨by rw [hres_eq]; exact hres2, by linarith⟩
          rw [hact1] at htr; cases htr
        have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
            (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
            (input1.unrestricted_shares.val : ℤ) := by
          have : 0 < a1.total_common_shares.val := by omega
          positivity
        apply le_of_mul_le_mul_right _ hK
        have hL : (a1.eps_ignoring_restricted.num.val * (a2.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
              (input1.unrestricted_shares.val : ℤ)) =
            (a1.eps_ignoring_restricted.num.val *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))) *
              ((a2.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ) * (a2.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          ring
        have hR : (a2.eps_max_unrestricted_distribution.num.val * (a1.eps_ignoring_restricted.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) *
              (input1.unrestricted_shares.val : ℤ)) =
            (a2.eps_max_unrestricted_distribution.num.val *
              ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_preference_den.val : ℤ) *
                (a2.total_common_shares.val : ℤ))) *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ) *
                (a1.eps_ignoring_restricted.den.val : ℤ)) := by
          rw [← hpd_eq, htot_eq]; ring
        rw [hL, hR, ha_id1, hb_id2, ← hres_eq, ← hpn_eq, ← hpd_eq]
        have htot_i : (a1.total_common_shares.val : ℤ) =
            (input1.unrestricted_shares.val : ℤ) + (input1.restricted_shares.val : ℤ) := by
          exact_mod_cast htot1
        rw [← hun_eq, ← hpn_eq, ← hpd_eq] at hgt2
        have hstep1 := mul_le_mul_of_nonneg_right hle1 (by positivity :
          (0 : ℤ) ≤ (a2.distributable_earnings.den.val : ℤ) * (a1.total_common_shares.val : ℤ))
        have hstep2 := mul_le_mul_of_nonneg_right (le_of_lt hgt2) (by positivity :
          (0 : ℤ) ≤ (a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ))
        have hcore : a1.distributable_earnings.num.val * (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) ≤
            (a2.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ) +
              (input1.restricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a2.distributable_earnings.den.val : ℤ)) *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_shares.val : ℤ)) := by
          rw [htot_i] at hstep1 ⊢
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcore (by positivity :
          (0 : ℤ) ≤ (a2.eps_max_unrestricted_distribution.den.val : ℤ) *
            (a1.eps_ignoring_restricted.den.val : ℤ))
        linarith
      · -- Impossible: dist1 <= dist2, so excess1 = true => excess2 = true!
        rcases hact_iff1.mp hact1 with ⟨hres1, hgt1⟩
        have hgt2 : (input2.unrestricted_shares.val : ℤ) * (input2.unrestricted_preference_num.val : ℤ) *
            (a2.distributable_earnings.den.val : ℤ) <
            a2.distributable_earnings.num.val * (input2.unrestricted_preference_den.val : ℤ) := by
          rw [← hun_eq, ← hpn_eq, ← hpd_eq]
          have h1m := mul_lt_mul_of_pos_right hgt1 (by positivity :
            (0 : ℤ) < (a2.distributable_earnings.den.val : ℤ))
          have h2m := mul_le_mul_of_nonneg_right hdist_le (by positivity :
            (0 : ℤ) ≤ (input1.unrestricted_preference_den.val : ℤ))
          have hmul :
              ((input1.unrestricted_shares.val : ℤ) * (input1.unrestricted_preference_num.val : ℤ) *
                (a2.distributable_earnings.den.val : ℤ)) * (a1.distributable_earnings.den.val : ℤ) <
              (a2.distributable_earnings.num.val * (input1.unrestricted_preference_den.val : ℤ)) *
                (a1.distributable_earnings.den.val : ℤ) := by linarith
          exact lt_of_mul_lt_mul_right hmul (by positivity)
        have htr := hact_iff2.mpr ⟨by rw [← hres_eq]; exact hres1, hgt2⟩
        rw [hact2] at htr; cases htr
      · rcases hact_t1 hact1 with ⟨_, hb_id1⟩
        rcases hact_t2 hact2 with ⟨_, hb_id2⟩
        have hK : (0 : ℤ) < (a1.distributable_earnings.den.val : ℤ) *
            (a2.distributable_earnings.den.val : ℤ) *
            (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ) := by
          have : 0 < a1.total_common_shares.val := by omega
          positivity
        apply le_of_mul_le_mul_right _ hK
        have hL : (a1.eps_max_unrestricted_distribution.num.val *
              (a2.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
            (a1.eps_max_unrestricted_distribution.num.val *
              ((a1.distributable_earnings.den.val : ℤ) * (input1.unrestricted_preference_den.val : ℤ) *
                (a1.total_common_shares.val : ℤ))) *
              ((a2.distributable_earnings.den.val : ℤ) *
                (a2.eps_max_unrestricted_distribution.den.val : ℤ)) := by ring
        have hR : (a2.eps_max_unrestricted_distribution.num.val *
              (a1.eps_max_unrestricted_distribution.den.val : ℤ)) *
            ((a1.distributable_earnings.den.val : ℤ) * (a2.distributable_earnings.den.val : ℤ) *
              (input1.unrestricted_preference_den.val : ℤ) * (a1.total_common_shares.val : ℤ)) =
            (a2.eps_max_unrestricted_distribution.num.val *
              ((a2.distributable_earnings.den.val : ℤ) * (input2.unrestricted_preference_den.val : ℤ) *
                (a2.total_common_shares.val : ℤ))) *
              ((a1.distributable_earnings.den.val : ℤ) *
                (a1.eps_max_unrestricted_distribution.den.val : ℤ)) := by
          rw [← hpd_eq, htot_eq]; ring
        rw [hL, hR, hb_id1, hb_id2, ← hres_eq, ← hpn_eq, ← hpd_eq]
        have hmul := mul_le_mul_of_nonneg_right hdist_le (by positivity :
          (0 : ℤ) ≤ (input1.unrestricted_preference_den.val : ℤ) *
            (a1.eps_max_unrestricted_distribution.den.val : ℤ) *
            (a2.eps_max_unrestricted_distribution.den.val : ℤ))
        linarith
    exact ⟨hdist_le, ha_le, hb_le, hc_le⟩

end SecurityAnalysis
