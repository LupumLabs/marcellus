/-
  Machine-checked proofs of Ch. 47 new-issue financing cost, three-way public
  investor dilution, promoter book-value windfall, and in-the-money warrant
  siphon (Graham and Dodd, Security Analysis, Ch. 47, pp. 633-641: Petroleum
  Corp. of America, American Bantam Car Corp., and Aeronautical Corp. of
  America).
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
open SecurityAnalysis.Generated.financing_cost

namespace SecurityAnalysis

private theorem fc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem fc_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem fc_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem fc_zero_u128_val : (0#u128 : Std.U128).val = 0 := by decide

private theorem fc_one_u128_pos : 0 < (1#u128 : Std.U128).val := by decide

private theorem fc_u256_lt_u128_hi_zero (a : U256) (b : Std.U128)
    (hlt : u256Val a < b.val) : a.hi.val = 0 := by
  have hb : b.val < 2 ^ 128 := by scalar_tac
  unfold u256Val at hlt
  by_contra hne
  have hge1 : 1 ≤ a.hi.val := Nat.pos_of_ne_zero hne
  have h1 : 2 ^ 128 ≤ a.hi.val * 2 ^ 128 := by
    have := Nat.mul_le_mul_right (2 ^ 128) hge1
    rwa [Nat.one_mul] at this
  have h2 : 2 ^ 128 ≤ a.hi.val * 2 ^ 128 + a.lo.val := Nat.le_trans h1 (Nat.le_add_right _ _)
  exact Nat.not_lt.mpr h2 (Nat.lt_trans hlt hb)

private theorem fc_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem fc_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem fc_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem fc_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem fc_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem fc_cmp_u256_spec (a b : U256) :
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

private theorem fc_ratU128_eq_iff {r : RationalU128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) :
    ((r.num.val : ℚ) / (r.den.val : ℚ) = n / d) ↔
      ((r.num.val : ℚ) * d = n * (r.den.val : ℚ)) := by
  have hr : (r.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  exact div_eq_div_iff hr hdq

private theorem fc_ratI128_eq_iff {r : RationalI128} (hd : 0 < r.den.val)
    {n d : ℚ} (hdq : d ≠ 0) :
    ((r.num.val : ℚ) / (r.den.val : ℚ) = n / d) ↔
      ((r.num.val : ℚ) * d = n * (r.den.val : ℚ)) := by
  have hr : (r.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  exact div_eq_div_iff hr hdq

private theorem fc_reduce_product_ratio_u128_spec (n0 n1 d0 d1 : Std.U128) :
    financing_cost.reduce_product_ratio_u128 n0 n1 d0 d1 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d0.val ∧ 0 < d1.val ∧ 0 < r.den.val ∧
          r.num.val * (d0.val * d1.val) = (n0.val * n1.val) * r.den.val ⦄ := by
  unfold financing_cost.reduce_product_ratio_u128
  by_cases hd0 : d0 = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hd0_pos : 0 < d0.val := fc_u128_pos hd0
    by_cases hd1 : d1 = 0#u128
    · simp only [hd1, ↓reduceIte, WP.spec_ok]
    · simp only [hd1, ↓reduceIte]
      have hd1_pos : 0 < d1.val := fc_u128_pos hd1
      by_cases hn0 : n0 = 0#u128
      · simp only [hn0, ↓reduceIte, WP.spec_ok]
        exact ⟨hd0_pos, hd1_pos, by decide, by simp⟩
      · simp only [hn0, ↓reduceIte]
        by_cases hn1 : n1 = 0#u128
        · simp only [hn1, ↓reduceIte, WP.spec_ok]
          exact ⟨hd0_pos, hd1_pos, by decide, by simp⟩
        · simp only [hn1, ↓reduceIte]
          apply fc_bind_wp (gcd_u128_spec n0 d0); intro g00 hg00
          have hg00_pos : 0 < g00.val := by
            rw [hg00]; exact Nat.gcd_pos_of_pos_right n0.val hd0_pos
          have hg00_dvd_n0 : g00.val ∣ n0.val := by rw [hg00]; exact Nat.gcd_dvd_left _ _
          have hg00_dvd_d0 : g00.val ∣ d0.val := by rw [hg00]; exact Nat.gcd_dvd_right _ _
          apply fc_bind_wp (fc_u128_div_wp n0 g00 (Nat.ne_of_gt hg00_pos)); intro n0_a hn0_a_val
          apply fc_bind_wp (fc_u128_div_wp d0 g00 (Nat.ne_of_gt hg00_pos)); intro d0_a hd0_a_val
          have hd0_a_pos : 0 < d0_a.val := by
            rw [hd0_a_val]; exact Nat.div_pos (Nat.le_of_dvd hd0_pos hg00_dvd_d0) hg00_pos
          apply fc_bind_wp (gcd_u128_spec n0_a d1); intro g01 hg01
          have hg01_pos : 0 < g01.val := by
            rw [hg01]; exact Nat.gcd_pos_of_pos_right n0_a.val hd1_pos
          have hg01_dvd_n0a : g01.val ∣ n0_a.val := by rw [hg01]; exact Nat.gcd_dvd_left _ _
          have hg01_dvd_d1 : g01.val ∣ d1.val := by rw [hg01]; exact Nat.gcd_dvd_right _ _
          apply fc_bind_wp (fc_u128_div_wp n0_a g01 (Nat.ne_of_gt hg01_pos)); intro n0_b hn0_b_val
          apply fc_bind_wp (fc_u128_div_wp d1 g01 (Nat.ne_of_gt hg01_pos)); intro d1_a hd1_a_val
          have hd1_a_pos : 0 < d1_a.val := by
            rw [hd1_a_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg01_dvd_d1) hg01_pos
          apply fc_bind_wp (gcd_u128_spec n1 d0_a); intro g10 hg10
          have hg10_pos : 0 < g10.val := by
            rw [hg10]; exact Nat.gcd_pos_of_pos_right n1.val hd0_a_pos
          have hg10_dvd_n1 : g10.val ∣ n1.val := by rw [hg10]; exact Nat.gcd_dvd_left _ _
          have hg10_dvd_d0a : g10.val ∣ d0_a.val := by rw [hg10]; exact Nat.gcd_dvd_right _ _
          apply fc_bind_wp (fc_u128_div_wp n1 g10 (Nat.ne_of_gt hg10_pos)); intro n1_a hn1_a_val
          apply fc_bind_wp (fc_u128_div_wp d0_a g10 (Nat.ne_of_gt hg10_pos)); intro d0_b hd0_b_val
          have hd0_b_pos : 0 < d0_b.val := by
            rw [hd0_b_val]; exact Nat.div_pos (Nat.le_of_dvd hd0_a_pos hg10_dvd_d0a) hg10_pos
          apply fc_bind_wp (gcd_u128_spec n1_a d1_a); intro g11 hg11
          have hg11_pos : 0 < g11.val := by
            rw [hg11]; exact Nat.gcd_pos_of_pos_right n1_a.val hd1_a_pos
          have hg11_dvd_n1a : g11.val ∣ n1_a.val := by rw [hg11]; exact Nat.gcd_dvd_left _ _
          have hg11_dvd_d1a : g11.val ∣ d1_a.val := by rw [hg11]; exact Nat.gcd_dvd_right _ _
          apply fc_bind_wp (fc_u128_div_wp n1_a g11 (Nat.ne_of_gt hg11_pos)); intro n1_b hn1_b_val
          apply fc_bind_wp (fc_u128_div_wp d1_a g11 (Nat.ne_of_gt hg11_pos)); intro d1_b hd1_b_val
          have hd1_b_pos : 0 < d1_b.val := by
            rw [hd1_b_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_a_pos hg11_dvd_d1a) hg11_pos
          apply fc_bind_wp (fc_checked_mul_wp n0_b n1_b); intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some num =>
            dsimp only at ho
            apply fc_bind_wp (fc_checked_mul_wp d0_b d1_b); intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some den =>
              dsimp only at ho1
              simp only [WP.spec_ok]
              refine ⟨hd0_pos, hd1_pos, ?_, ?_⟩
              · rw [ho1]; exact Nat.mul_pos hd0_b_pos hd1_b_pos
              · have e1 : n0_a.val * g00.val = n0.val := by
                  rw [hn0_a_val]; exact Nat.div_mul_cancel hg00_dvd_n0
                have e2 : d0_a.val * g00.val = d0.val := by
                  rw [hd0_a_val]; exact Nat.div_mul_cancel hg00_dvd_d0
                have e3 : n0_b.val * g01.val = n0_a.val := by
                  rw [hn0_b_val]; exact Nat.div_mul_cancel hg01_dvd_n0a
                have e4 : d1_a.val * g01.val = d1.val := by
                  rw [hd1_a_val]; exact Nat.div_mul_cancel hg01_dvd_d1
                have e5 : n1_a.val * g10.val = n1.val := by
                  rw [hn1_a_val]; exact Nat.div_mul_cancel hg10_dvd_n1
                have e6 : d0_b.val * g10.val = d0_a.val := by
                  rw [hd0_b_val]; exact Nat.div_mul_cancel hg10_dvd_d0a
                have e7 : n1_b.val * g11.val = n1_a.val := by
                  rw [hn1_b_val]; exact Nat.div_mul_cancel hg11_dvd_n1a
                have e8 : d1_b.val * g11.val = d1_a.val := by
                  rw [hd1_b_val]; exact Nat.div_mul_cancel hg11_dvd_d1a
                rw [ho, ho1]
                calc n0_b.val * n1_b.val * (d0.val * d1.val)
                    = n0_b.val * n1_b.val *
                        ((d0_b.val * g10.val * g00.val) * (d1_b.val * g11.val * g01.val)) := by
                      rw [← e2, ← e6, ← e4, ← e8]
                  _ = ((n0_b.val * g01.val * g00.val) * (n1_b.val * g11.val * g10.val)) *
                        (d0_b.val * d1_b.val) := by
                      ring
                  _ = n0.val * n1.val * (d0_b.val * d1_b.val) := by
                      rw [e3, e1, e7, e5]

private theorem fc_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    financing_cost.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold financing_cost.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := fc_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := fc_u128_pos hd2
      apply fc_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_mag : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply fc_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩
          dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hr1_zero : r1.val = 0 := by
            have hmod : u256Val mag % g1.val = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_mag
            have hrem : u256Val mag % g1.val = r1.val := by
              rw [← hdiv1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
            linarith
          have hm1_eq : u256Val m1 * g1.val = u256Val mag := by linarith
          apply fc_bind_wp (fc_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red_val
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red_val]; exact Nat.div_mul_cancel hg1_dvd_d1
          apply fc_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply fc_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩
              dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hr2_zero : r2.val = 0 := by
                have hmod : u256Val m1 % g2.val = 0 := Nat.mod_eq_zero_of_dvd hg2_dvd_m1
                have hrem : u256Val m1 % g2.val = r2.val := by
                  rw [← hdiv2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
                linarith
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 := by linarith
              apply fc_bind_wp (fc_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red_val
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red_val]; exact Nat.div_mul_cancel hg2_dvd_d2
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_hi0 : m2.hi.val = 0 := by simpa using hhi
                have hm2_lo : u256Val m2 = m2.lo.val := by
                  unfold u256Val; rw [hm2_hi0]; simp
                apply fc_bind_wp (fc_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  dsimp only at ho4
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hm2_lo]
                    calc u256Val m2 * (d1.val * d2.val)
                        = u256Val m2 * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                          rw [← hd1_mul, ← hd2_mul]
                      _ = (u256Val m2 * g2.val * g1.val) * (d1_red.val * d2_red.val) := by ring
                      _ = u256Val mag * (d1_red.val * d2_red.val) := by rw [hm2_eq, hm1_eq]

private theorem fc_reduce_signed_u256_over_product_spec (pos neg : U256) (d1 d2 : Std.U128) :
    financing_cost.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold financing_cost.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := fc_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := fc_u128_pos hd2
      apply fc_bind_wp (fc_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        apply fc_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply fc_bind_wp (fc_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            apply fc_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, ho1.2.2.1, ?_⟩
              have hmag : (u256Val m : ℤ) = (u256Val neg : ℤ) - (u256Val pos : ℤ) := by
                have hz : (u256Val m : ℤ) + (u256Val pos : ℤ) = (u256Val neg : ℤ) := by
                  exact_mod_cast ho
                linarith
              have hred : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val m : ℤ) * (red.den.val : ℤ) := by
                exact_mod_cast ho1.2.2.2
              rw [ho2, hmag] at *; linarith
      | Equal =>
        simp only [WP.spec_ok]
        refine ⟨hd1_pos, hd2_pos, by decide, ?_⟩
        have hpe : (u256Val pos : ℤ) = (u256Val neg : ℤ) := by exact_mod_cast hord
        simp [hpe]
      | Greater =>
        apply fc_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply fc_bind_wp (fc_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1
            apply fc_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some n =>
              dsimp only at ho2
              simp only [WP.spec_ok]
              refine ⟨hd1_pos, hd2_pos, ho1.2.2.1, ?_⟩
              have hmag : (u256Val m : ℤ) = (u256Val pos : ℤ) - (u256Val neg : ℤ) := by
                have hz : (u256Val m : ℤ) + (u256Val neg : ℤ) = (u256Val pos : ℤ) := by
                  exact_mod_cast ho
                linarith
              have hred : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                  (u256Val m : ℤ) * (red.den.val : ℤ) := by
                exact_mod_cast ho1.2.2.2
              rw [ho2.1, hmag] at *; linarith

private theorem fc_scale_i128_wide_spec (value : Std.I128) (factor : Std.U128) :
    financing_cost.scale_i128_wide value factor ⦃ out =>
      accVal out = value.val * (factor.val : ℤ) ⦄ := by
  unfold financing_cost.scale_i128_wide
  apply fc_bind_wp (abs_i128_to_u128_spec value); intro mag hmag
  by_cases hge : value >= 0#i128
  · simp only [hge, ↓reduceIte]
    apply fc_bind_wp (fc_mul_u128_wide_spec mag factor); intro u hu
    simp only [WP.spec_ok]
    have hv_nn : 0 ≤ value.val := by scalar_tac
    have hmag_eq : (mag.val : ℤ) = value.val := by
      have : (mag.val : ℤ) = |value.val| := by rw [hmag]; exact Int.natCast_natAbs value.val
      rw [this, abs_of_nonneg hv_nn]
    have hu_z : (u256Val u : ℤ) = (mag.val : ℤ) * (factor.val : ℤ) := by exact_mod_cast hu
    unfold accVal; dsimp only
    have h0 : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; simp
    rw [h0, hu_z, hmag_eq]; ring
  · simp only [hge, ↓reduceIte]
    apply fc_bind_wp (fc_mul_u128_wide_spec mag factor); intro u hu
    simp only [WP.spec_ok]
    have hv_lt : value.val < 0 := by scalar_tac
    have hmag_eq : (mag.val : ℤ) = -value.val := by
      have : (mag.val : ℤ) = |value.val| := by rw [hmag]; exact Int.natCast_natAbs value.val
      rw [this, abs_of_neg hv_lt]
    have hu_z : (u256Val u : ℤ) = (mag.val : ℤ) * (factor.val : ℤ) := by exact_mod_cast hu
    unfold accVal; dsimp only
    have h0 : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by unfold u256Val; simp
    rw [h0, hu_z, hmag_eq]; ring

private structure PostBasicsOk (input : KernelFinancingCostInput) (net_cash : Std.U128)
    (b : PostOfferingBasics) : Prop where
  basic_eq : b.post_offering_basic_shares.val =
    input.promoter_shares.val + input.public_shares.val + input.underwriter_bonus_shares.val
  dil_eq : b.post_offering_fully_diluted_shares.val =
    b.post_offering_basic_shares.val + input.warrant_shares.val
  assets_eq : b.post_offering_tangible_assets.val =
    input.prior_net_tangible_assets.val + (net_cash.val : ℤ)
  pre_bvps : match b.pre_offering_bvps with
    | none => input.promoter_shares.val = 0
    | some bv =>
        0 < input.promoter_shares.val ∧ 0 < bv.den.val ∧
        bv.num.val * (input.promoter_shares.val : ℤ) =
          input.prior_net_tangible_assets.val * (bv.den.val : ℤ)
  own_basic_den : 0 < b.public_ownership_share_basic.den.val
  own_basic_eq : b.public_ownership_share_basic.num.val * b.post_offering_basic_shares.val =
    input.public_shares.val * b.public_ownership_share_basic.den.val
  own_dil_den : 0 < b.public_ownership_share_diluted.den.val
  own_dil_eq : b.public_ownership_share_diluted.num.val * b.post_offering_fully_diluted_shares.val =
    input.public_shares.val * b.public_ownership_share_diluted.den.val

private theorem fc_post_basics_tail
    (input : KernelFinancingCostInput) (net_cash_proceeds : Std.U128)
    (pre_opt : Option RationalI128)
    (hpre : match pre_opt with
      | none => input.promoter_shares.val = 0
      | some bv =>
          0 < input.promoter_shares.val ∧ 0 < bv.den.val ∧
          bv.num.val * (input.promoter_shares.val : ℤ) =
            input.prior_net_tangible_assets.val * (bv.den.val : ℤ)) :
    (do
      let o ← lift (U128.checked_add input.promoter_shares input.public_shares)
      match o with
      | none => ok none
      | some s01 =>
        let o1 ← lift (U128.checked_add s01 input.underwriter_bonus_shares)
        match o1 with
        | none => ok none
        | some post_offering_basic_shares =>
          let o2 ← lift (U128.checked_add post_offering_basic_shares input.warrant_shares)
          match o2 with
          | none => ok none
          | some post_offering_fully_diluted_shares =>
            let o3 ← wide.acc_add_i128 wide.SignedAcc256.ZERO input.prior_net_tangible_assets
            match o3 with
            | none => ok none
            | some acc0 =>
              let o4 ← wide.add_u256_u128 acc0.pos net_cash_proceeds
              match o4 with
              | none => ok none
              | some post_pos =>
                let o5 ← wide.acc_to_i128 { acc0 with pos := post_pos }
                match o5 with
                | none => ok none
                | some post_offering_tangible_assets =>
                  let r ← antidilution.reduce_rational_u128 input.public_shares post_offering_basic_shares
                  match r with
                  | core.result.Result.Ok public_ownership_share_basic =>
                    let r1 ← antidilution.reduce_rational_u128 input.public_shares post_offering_fully_diluted_shares
                    match r1 with
                    | core.result.Result.Ok public_ownership_share_diluted =>
                      ok (some
                        ({ pre_offering_bvps := pre_opt,
                           post_offering_basic_shares,
                           post_offering_fully_diluted_shares,
                           post_offering_tangible_assets,
                           public_ownership_share_basic,
                           public_ownership_share_diluted } : PostOfferingBasics))
                    | core.result.Result.Err _ => ok none
                  | core.result.Result.Err _ => ok none) ⦃ opt =>
      match opt with
      | none => True
      | some b => PostBasicsOk input net_cash_proceeds b ⦄ := by
  apply fc_bind_wp (fc_checked_add_wp input.promoter_shares input.public_shares); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some s01 =>
    dsimp only at ho
    apply fc_bind_wp (fc_checked_add_wp s01 input.underwriter_bonus_shares); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some basic =>
      dsimp only at ho1
      apply fc_bind_wp (fc_checked_add_wp basic input.warrant_shares); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some dil =>
        dsimp only at ho2
        apply fc_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO input.prior_net_tangible_assets)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some acc0 =>
          dsimp only at ho3
          have hacc0 : accVal acc0 = input.prior_net_tangible_assets.val := by
            have hzero : accVal wide.SignedAcc256.ZERO = 0 := by
              simp [accVal, wide.SignedAcc256.ZERO, u256Val]
            linarith
          apply fc_bind_wp (add_u256_u128_spec acc0.pos net_cash_proceeds)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some post_pos =>
            dsimp only at ho4
            apply fc_bind_wp (acc_to_i128_spec { acc0 with pos := post_pos })
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some post_assets =>
              dsimp only at ho5
              have hpa : post_assets.val =
                  input.prior_net_tangible_assets.val + (net_cash_proceeds.val : ℤ) := by
                have hval : accVal { acc0 with pos := post_pos } =
                    accVal acc0 + (net_cash_proceeds.val : ℤ) := by
                  unfold accVal; dsimp only
                  have hpp_z : (u256Val post_pos : ℤ) = (u256Val acc0.pos : ℤ) + (net_cash_proceeds.val : ℤ) := by
                    exact_mod_cast ho4
                  linarith
                linarith
              apply fc_bind_wp (reduce_rational_u128_spec input.public_shares basic)
              intro r hr
              cases r with
              | Err _ => simp only [WP.spec_ok]
              | Ok own_b =>
                dsimp only at hr
                apply fc_bind_wp (reduce_rational_u128_spec input.public_shares dil)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok own_d =>
                  dsimp only at hr1
                  simp only [WP.spec_ok]
                  exact ⟨by rw [ho1, ho], ho2, hpa, hpre, hr.2.1, hr.2.2.1, hr1.2.1, hr1.2.2.1⟩

private theorem fc_compute_post_offering_basics_spec
    (input : KernelFinancingCostInput) (net_cash_proceeds : Std.U128) :
    financing_cost.compute_post_offering_basics input net_cash_proceeds ⦃ opt =>
      match opt with
      | none => True
      | some b => PostBasicsOk input net_cash_proceeds b ⦄ := by
  unfold financing_cost.compute_post_offering_basics
  by_cases hprom : input.promoter_shares = 0#u128
  · rw [if_pos hprom]
    exact fc_post_basics_tail input net_cash_proceeds none (fc_u128_val_zero hprom)
  · rw [if_neg hprom]
    have hprom_pos : 0 < input.promoter_shares.val := fc_u128_pos hprom
    apply fc_bind_wp (reduce_rational_i128_spec input.prior_net_tangible_assets input.promoter_shares)
    intro r hr
    cases r with
    | Err _ => simp only [WP.spec_ok]
    | Ok bvps =>
      dsimp only at hr
      exact fc_post_basics_tail input net_cash_proceeds (some bvps) ⟨hprom_pos, hr.2.1, hr.2.2.1⟩

private structure BookDilutionOk (input : KernelFinancingCostInput) (gross basic : Std.U128)
    (post_assets : Std.I128) (bd : BookDilutionOutputs) : Prop where
  bvps_den : 0 < bd.post_offering_bvps.den.val
  bvps_eq : bd.post_offering_bvps.num.val * (basic.val : ℤ) =
    post_assets.val * (bd.post_offering_bvps.den.val : ℤ)
  dil_den : 0 < bd.public_immediate_dilution_per_share.den.val
  dil_eq : bd.public_immediate_dilution_per_share.num.val * (basic.val : ℤ) =
    ((input.offering_price_per_share.val : ℤ) * (basic.val : ℤ) - post_assets.val) *
      (bd.public_immediate_dilution_per_share.den.val : ℤ)
  loss_den : 0 < bd.public_immediate_book_loss.den.val
  loss_eq : bd.public_immediate_book_loss.num.val * (basic.val : ℤ) =
    ((gross.val : ℤ) * (basic.val : ℤ) - (input.public_shares.val : ℤ) * post_assets.val) *
      (bd.public_immediate_book_loss.den.val : ℤ)
  gain_den : 0 < bd.promoter_book_value_gain.den.val
  gain_eq : bd.promoter_book_value_gain.num.val * (basic.val : ℤ) =
    ((input.promoter_shares.val : ℤ) * post_assets.val -
      input.prior_net_tangible_assets.val * (basic.val : ℤ)) *
      (bd.promoter_book_value_gain.den.val : ℤ)
  bonus_den : 0 < bd.underwriter_bonus_book_value.den.val
  bonus_eq : bd.underwriter_bonus_book_value.num.val * (basic.val : ℤ) =
    ((input.underwriter_bonus_shares.val : ℤ) * post_assets.val) *
      (bd.underwriter_bonus_book_value.den.val : ℤ)

private theorem fc_compute_book_dilution_outputs_spec
    (input : KernelFinancingCostInput) (gross basic : Std.U128) (post_assets : Std.I128) :
    financing_cost.compute_book_dilution_outputs input gross basic post_assets ⦃ opt =>
      match opt with
      | none => True
      | some bd => BookDilutionOk input gross basic post_assets bd ⦄ := by
  unfold financing_cost.compute_book_dilution_outputs
  apply fc_bind_wp (reduce_rational_i128_spec post_assets basic); intro r hr
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok bvps =>
    dsimp only at hr
    apply fc_bind_wp (fc_mul_u128_wide_spec input.offering_price_per_share basic); intro off_s hoff_s
    apply fc_bind_wp (fc_scale_i128_wide_spec post_assets 1#u128); intro post_acc hpost_acc
    apply fc_bind_wp (add_u256_spec off_s post_acc.neg); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some dil_pos =>
      dsimp only at ho
      apply fc_bind_wp (reduce_signed_u256_over_u128_spec dil_pos post_acc.pos basic); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨dil_n, dil_d⟩
        dsimp only at ho1
        have hdil_eq : dil_n.val * (basic.val : ℤ) =
            ((input.offering_price_per_share.val : ℤ) * (basic.val : ℤ) - post_assets.val) *
              (dil_d.val : ℤ) := by
          have h1 : (u256Val dil_pos : ℤ) - (u256Val post_acc.pos : ℤ) =
              (input.offering_price_per_share.val : ℤ) * (basic.val : ℤ) - post_assets.val := by
            have ha : (u256Val off_s : ℤ) = (input.offering_price_per_share.val : ℤ) * (basic.val : ℤ) := by
              exact_mod_cast hoff_s
            have hb : (u256Val dil_pos : ℤ) = (u256Val off_s : ℤ) + (u256Val post_acc.neg : ℤ) := by
              exact_mod_cast ho
            have hc : (u256Val post_acc.pos : ℤ) - (u256Val post_acc.neg : ℤ) = post_assets.val := by
              unfold accVal at hpost_acc; simpa using hpost_acc
            linarith
          rw [← h1]; exact ho1.2.2.2
        apply fc_bind_wp (fc_mul_u128_wide_spec gross basic); intro gross_s hgross_s
        apply fc_bind_wp (fc_scale_i128_wide_spec post_assets input.public_shares); intro pub_post hpub_post
        apply fc_bind_wp (add_u256_spec gross_s pub_post.neg); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some loss_pos =>
          dsimp only at ho2
          apply fc_bind_wp (reduce_signed_u256_over_u128_spec loss_pos pub_post.pos basic); intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨loss_n, loss_d⟩
            dsimp only at ho3
            have hloss_eq : loss_n.val * (basic.val : ℤ) =
                ((gross.val : ℤ) * (basic.val : ℤ) - (input.public_shares.val : ℤ) * post_assets.val) *
                  (loss_d.val : ℤ) := by
              have h1 : (u256Val loss_pos : ℤ) - (u256Val pub_post.pos : ℤ) =
                  (gross.val : ℤ) * (basic.val : ℤ) - (input.public_shares.val : ℤ) * post_assets.val := by
                have ha : (u256Val gross_s : ℤ) = (gross.val : ℤ) * (basic.val : ℤ) := by
                  exact_mod_cast hgross_s
                have hb : (u256Val loss_pos : ℤ) = (u256Val gross_s : ℤ) + (u256Val pub_post.neg : ℤ) := by
                  exact_mod_cast ho2
                have hc : (u256Val pub_post.pos : ℤ) - (u256Val pub_post.neg : ℤ) =
                    post_assets.val * (input.public_shares.val : ℤ) := by
                  unfold accVal at hpub_post; exact hpub_post
                linarith
              rw [← h1]; exact ho3.2.2.2
            apply fc_bind_wp (fc_scale_i128_wide_spec post_assets input.promoter_shares); intro prom_post hprom_post
            apply fc_bind_wp (fc_scale_i128_wide_spec input.prior_net_tangible_assets basic); intro prior_s hprior_s
            apply fc_bind_wp (add_u256_spec prom_post.pos prior_s.neg); intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some gain_pos =>
              dsimp only at ho4
              apply fc_bind_wp (add_u256_spec prom_post.neg prior_s.pos); intro o5 ho5
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some gain_neg =>
                dsimp only at ho5
                apply fc_bind_wp (reduce_signed_u256_over_u128_spec gain_pos gain_neg basic); intro o6 ho6
                cases o6 with
                | none => simp only [WP.spec_ok]
                | some p2 =>
                  rcases p2 with ⟨gain_n, gain_d⟩
                  dsimp only at ho6
                  have hgain_eq : gain_n.val * (basic.val : ℤ) =
                      ((input.promoter_shares.val : ℤ) * post_assets.val -
                        input.prior_net_tangible_assets.val * (basic.val : ℤ)) *
                        (gain_d.val : ℤ) := by
                    have h1 : (u256Val gain_pos : ℤ) - (u256Val gain_neg : ℤ) =
                        (input.promoter_shares.val : ℤ) * post_assets.val -
                          input.prior_net_tangible_assets.val * (basic.val : ℤ) := by
                      have ha : (u256Val gain_pos : ℤ) = (u256Val prom_post.pos : ℤ) + (u256Val prior_s.neg : ℤ) := by
                        exact_mod_cast ho4
                      have hb : (u256Val gain_neg : ℤ) = (u256Val prom_post.neg : ℤ) + (u256Val prior_s.pos : ℤ) := by
                        exact_mod_cast ho5
                      unfold accVal at hprom_post hprior_s
                      linarith
                    rw [← h1]; exact ho6.2.2.2
                  apply fc_bind_wp (fc_scale_i128_wide_spec post_assets input.underwriter_bonus_shares)
                  intro bonus_post hbonus_post
                  apply fc_bind_wp (reduce_signed_u256_over_u128_spec bonus_post.pos bonus_post.neg basic)
                  intro o7 ho7
                  cases o7 with
                  | none => simp only [WP.spec_ok]
                  | some p3 =>
                    rcases p3 with ⟨bonus_n, bonus_d⟩
                    dsimp only at ho7
                    have hbonus_eq : bonus_n.val * (basic.val : ℤ) =
                        ((input.underwriter_bonus_shares.val : ℤ) * post_assets.val) *
                          (bonus_d.val : ℤ) := by
                      have h1 : (u256Val bonus_post.pos : ℤ) - (u256Val bonus_post.neg : ℤ) =
                          (input.underwriter_bonus_shares.val : ℤ) * post_assets.val := by
                        unfold accVal at hbonus_post; linarith
                      rw [← h1]; exact ho7.2.2.2
                    exact ⟨hr.2.1, hr.2.2.1, ho1.2.1, hdil_eq, ho3.2.1, hloss_eq,
                      ho6.2.1, hgain_eq, ho7.2.1, hbonus_eq⟩

/-- Exact postcondition on the warrant-siphon outputs of `compute_warrant_siphon_outputs`. -/
def WarrantSiphonOk (input : KernelFinancingCostInput) (basic dil : Std.U128)
    (post_assets : Std.I128) (w : WarrantSiphonOutputs) : Prop :=
  if post_assets.val ≤ 0 then
    w.pre_warrant_success_value_per_share = none ∧
    w.post_warrant_success_value_per_share = none ∧
    w.warrant_siphon_per_share = none ∧
    w.warrants_dilutive_at_success_value = false
  else
    ∃ pre post siphon,
      w.pre_warrant_success_value_per_share = some pre ∧
      w.post_warrant_success_value_per_share = some post ∧
      w.warrant_siphon_per_share = some siphon ∧
      0 < pre.den.val ∧ 0 < post.den.val ∧ 0 < siphon.den.val ∧
      (pre.num.val : ℚ) / (pre.den.val : ℚ) =
        ((post_assets.val : ℚ) * (input.success_value_multiple_num.val : ℚ)) /
          ((input.success_value_multiple_den.val : ℚ) * (basic.val : ℚ)) ∧
      if 0 < input.warrant_shares.val ∧
          (input.warrant_strike_per_share.val : ℚ) < (pre.num.val : ℚ) / (pre.den.val : ℚ) then
        w.warrants_dilutive_at_success_value = true ∧
        (siphon.num.val : ℚ) / (siphon.den.val : ℚ) =
          ((input.warrant_shares.val : ℚ) / (dil.val : ℚ)) *
            ((pre.num.val : ℚ) / (pre.den.val : ℚ) - (input.warrant_strike_per_share.val : ℚ)) ∧
        (post.num.val : ℚ) / (post.den.val : ℚ) =
          (pre.num.val : ℚ) / (pre.den.val : ℚ) - (siphon.num.val : ℚ) / (siphon.den.val : ℚ)
      else
        w.warrants_dilutive_at_success_value = false ∧
        (siphon.num.val : ℚ) / (siphon.den.val : ℚ) = 0 ∧
        (post.num.val : ℚ) / (post.den.val : ℚ) = (pre.num.val : ℚ) / (pre.den.val : ℚ)

private theorem fc_post_warrant_algebra
    {p_num p_den s_num s_den g_den q_s sd_s : ℕ} {post_num : ℤ} {post_den : ℕ}
    (hp_den : 0 < p_den) (hs_den : 0 < s_den) (hg : 0 < g_den)
    (hq_s : 0 < q_s) (hpost_den : 0 < post_den)
    (hqs_mul : q_s * g_den = s_den) (hsds_mul : sd_s * g_den = p_den)
    (hcross : post_num * ((p_den : ℤ) * (q_s : ℤ)) =
      (((p_num * q_s : ℕ) : ℤ) - ((s_num * sd_s : ℕ) : ℤ)) * (post_den : ℤ)) :
    (post_num : ℚ) / (post_den : ℚ) = (p_num : ℚ) / (p_den : ℚ) - (s_num : ℚ) / (s_den : ℚ) := by
  have hp_q : (p_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_den)
  have hs_q : (s_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_den)
  have hg_q : (g_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
  have hq_q : (q_s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_s)
  have hpd_q : (post_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpost_den)
  have hcross_q : (post_num : ℚ) * ((p_den : ℚ) * (q_s : ℚ)) =
      ((p_num : ℚ) * (q_s : ℚ) - (s_num : ℚ) * (sd_s : ℚ)) * (post_den : ℚ) := by
    exact_mod_cast hcross
  have h1 : (q_s : ℚ) * (g_den : ℚ) = (s_den : ℚ) := by exact_mod_cast hqs_mul
  have h2 : (sd_s : ℚ) * (g_den : ℚ) = (p_den : ℚ) := by exact_mod_cast hsds_mul
  have hcross2 : (sd_s : ℚ) * (s_den : ℚ) = (q_s : ℚ) * (p_den : ℚ) := by
    apply mul_right_cancel₀ hg_q
    calc (sd_s : ℚ) * (s_den : ℚ) * (g_den : ℚ)
        = (sd_s : ℚ) * (g_den : ℚ) * (s_den : ℚ) := by ring
      _ = (p_den : ℚ) * ((q_s : ℚ) * (g_den : ℚ)) := by rw [h2, ← h1]
      _ = (q_s : ℚ) * (p_den : ℚ) * (g_den : ℚ) := by ring
  rw [div_sub_div _ _ hp_q hs_q, div_eq_div_iff hpd_q (mul_ne_zero hp_q hs_q)]
  apply mul_right_cancel₀ hq_q
  calc (post_num : ℚ) * ((p_den : ℚ) * (s_den : ℚ)) * (q_s : ℚ)
      = ((post_num : ℚ) * ((p_den : ℚ) * (q_s : ℚ))) * (s_den : ℚ) := by ring
    _ = ((p_num : ℚ) * (q_s : ℚ) - (s_num : ℚ) * (sd_s : ℚ)) * (post_den : ℚ) * (s_den : ℚ) := by
        rw [hcross_q]
    _ = ((p_num : ℚ) * (s_den : ℚ) * (q_s : ℚ) - (s_num : ℚ) * ((sd_s : ℚ) * (s_den : ℚ))) *
          (post_den : ℚ) := by ring
    _ = ((p_num : ℚ) * (s_den : ℚ) * (q_s : ℚ) - (s_num : ℚ) * ((q_s : ℚ) * (p_den : ℚ))) *
          (post_den : ℚ) := by rw [hcross2]
    _ = ((p_num : ℚ) * (s_den : ℚ) - (p_den : ℚ) * (s_num : ℚ)) * (post_den : ℚ) * (q_s : ℚ) := by
        ring

private theorem fc_compute_warrant_siphon_outputs_spec
    (input : KernelFinancingCostInput) (basic dil : Std.U128) (post_assets : Std.I128)
    (hbasic : 0 < basic.val) (hmul_den : 0 < input.success_value_multiple_den.val) :
    financing_cost.compute_warrant_siphon_outputs input basic dil post_assets ⦃ opt =>
      match opt with
      | none => True
      | some w => WarrantSiphonOk input basic dil post_assets w ⦄ := by
  unfold financing_cost.compute_warrant_siphon_outputs
  by_cases hle : post_assets <= 0#i128
  · rw [if_pos hle, WP.spec_ok]
    have hle_z : post_assets.val ≤ 0 := by scalar_tac
    dsimp only; unfold WarrantSiphonOk; rw [if_pos hle_z]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg hle]
    have hpos_z : 0 < post_assets.val := by scalar_tac
    have hnotle : ¬(post_assets.val ≤ 0) := by omega
    apply fc_bind_wp (abs_i128_to_u128_spec post_assets); intro assets_u hassets_u
    have hassets_eq : (assets_u.val : ℤ) = post_assets.val := by
      have : (assets_u.val : ℤ) = |post_assets.val| := by
        rw [hassets_u]; exact Int.natCast_natAbs post_assets.val
      rw [this, abs_of_pos hpos_z]
    apply fc_bind_wp (fc_reduce_product_ratio_u128_spec assets_u
      input.success_value_multiple_num input.success_value_multiple_den basic)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some pre_u =>
      dsimp only at ho
      obtain ⟨_, _, hpre_den_pos, hpre_cross⟩ := ho
      apply fc_bind_wp (u128_to_non_negative_i128_spec pre_u.num); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some pre_num_i =>
        dsimp only at ho1
        have hpre_num_eq : pre_num_i.val = (pre_u.num.val : ℤ) := ho1.1
        have hpre_den_q : (pre_u.den.val : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpre_den_pos)
        have hmd_basic_q :
            (input.success_value_multiple_den.val : ℚ) * (basic.val : ℚ) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmul_den))
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbasic))
        have hpre_q :
            (pre_num_i.val : ℚ) / (pre_u.den.val : ℚ) =
              ((post_assets.val : ℚ) * (input.success_value_multiple_num.val : ℚ)) /
                ((input.success_value_multiple_den.val : ℚ) * (basic.val : ℚ)) := by
          rw [div_eq_div_iff hpre_den_q hmd_basic_q]
          have hcross_q : (pre_u.num.val : ℚ) * ((input.success_value_multiple_den.val : ℚ) * (basic.val : ℚ)) =
              ((assets_u.val : ℚ) * (input.success_value_multiple_num.val : ℚ)) * (pre_u.den.val : ℚ) := by
            exact_mod_cast hpre_cross
          have hpa_q : (assets_u.val : ℚ) = (post_assets.val : ℚ) := by exact_mod_cast hassets_eq
          have hpn_q : (pre_num_i.val : ℚ) = (pre_u.num.val : ℚ) := by exact_mod_cast hpre_num_eq
          rw [hpn_q, ← hpa_q]; exact hcross_q
        dsimp only
        by_cases hw0 : input.warrant_shares = 0#u128
        · rw [if_pos hw0, WP.spec_ok]
          have hw_val0 : input.warrant_shares.val = 0 := fc_u128_val_zero hw0
          dsimp only; unfold WarrantSiphonOk; rw [if_neg hnotle]
          refine ⟨{ num := pre_num_i, den := pre_u.den }, { num := pre_num_i, den := pre_u.den },
            { num := 0#u128, den := 1#u128 }, rfl, rfl, rfl, hpre_den_pos, hpre_den_pos, fc_one_u128_pos,
            hpre_q, ?_⟩
          rw [if_neg (by intro h; have := h.1; omega)]
          exact ⟨rfl, by rw [fc_zero_u128_val]; simp, rfl⟩
        · rw [if_neg hw0]
          have hw_pos : 0 < input.warrant_shares.val := fc_u128_pos hw0
          apply fc_bind_wp (fc_mul_u128_wide_spec input.warrant_strike_per_share pre_u.den)
          intro strike_s hstrike_s
          apply fc_bind_wp (fc_cmp_u256_spec strike_s { hi := 0#u128, lo := pre_u.num })
          intro ro hro
          have hpre_wide : u256Val { hi := 0#u128, lo := pre_u.num } = pre_u.num.val := by
            unfold u256Val; simp
          have hlt_iff :
              ((input.warrant_strike_per_share.val : ℚ) < (pre_num_i.val : ℚ) / (pre_u.den.val : ℚ)) ↔
                u256Val strike_s < pre_u.num.val := by
            have hden_pos_q : (0 : ℚ) < (pre_u.den.val : ℚ) := Nat.cast_pos.mpr hpre_den_pos
            rw [lt_div_iff₀ hden_pos_q]
            have hpn_q : (pre_num_i.val : ℚ) = (pre_u.num.val : ℚ) := by exact_mod_cast hpre_num_eq
            have hst_q : (u256Val strike_s : ℚ) =
                (input.warrant_strike_per_share.val : ℚ) * (pre_u.den.val : ℚ) := by
              exact_mod_cast hstrike_s
            rw [hpn_q, ← hst_q]
            exact_mod_cast Iff.rfl
          have hitm_spec : (match ro with
              | RatioOrdering.Less => ok true
              | RatioOrdering.Equal => ok false
              | RatioOrdering.Greater => ok false) ⦃ is_itm =>
                if is_itm = true then u256Val strike_s < pre_u.num.val
                else ¬(u256Val strike_s < pre_u.num.val) ⦄ := by
            cases ro with
            | Less =>
              dsimp only at hro; rw [WP.spec_ok, if_pos rfl]; rwa [← hpre_wide]
            | Equal =>
              dsimp only at hro; rw [WP.spec_ok, if_neg Bool.false_ne_true]
              rw [hpre_wide] at hro; exact Nat.not_lt.mpr (Nat.le_of_eq hro.symm)
            | Greater =>
              dsimp only at hro; rw [WP.spec_ok, if_neg Bool.false_ne_true]
              rw [hpre_wide] at hro; exact Nat.not_lt.mpr (Nat.le_of_lt hro)
          apply fc_bind_wp hitm_spec; intro is_itm his_itm
          cases is_itm with
          | true =>
            rw [if_pos rfl] at his_itm ⊢
            have hlt_q : (input.warrant_strike_per_share.val : ℚ) <
                (pre_num_i.val : ℚ) / (pre_u.den.val : ℚ) := hlt_iff.mpr his_itm
            have hhi0 : strike_s.hi.val = 0 := fc_u256_lt_u128_hi_zero strike_s pre_u.num his_itm
            have hlo_eq : u256Val strike_s = strike_s.lo.val := by
              unfold u256Val; rw [hhi0]; simp
            have hlo_lt : strike_s.lo.val < pre_u.num.val := by rwa [← hlo_eq]
            apply fc_bind_wp (fc_u128_sub_wp pre_u.num strike_s.lo (Nat.le_of_lt hlo_lt))
            intro spread hspread_val
            apply fc_bind_wp (fc_reduce_product_ratio_u128_spec input.warrant_shares spread pre_u.den dil)
            intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some siphon =>
              dsimp only at ho2
              obtain ⟨_, hdil_pos, hsiph_den_pos, hsiph_cross⟩ := ho2
              have hsiph_den_q : (siphon.den.val : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsiph_den_pos)
              have hdil_q : (dil.val : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdil_pos)
              have hsiph_q :
                  (siphon.num.val : ℚ) / (siphon.den.val : ℚ) =
                    ((input.warrant_shares.val : ℚ) / (dil.val : ℚ)) *
                      ((pre_num_i.val : ℚ) / (pre_u.den.val : ℚ) -
                        (input.warrant_strike_per_share.val : ℚ)) := by
                have hst_eq : strike_s.lo.val = input.warrant_strike_per_share.val * pre_u.den.val := by
                  rw [← hlo_eq, hstrike_s]
                have hsp_q : (spread.val : ℚ) =
                    (pre_num_i.val : ℚ) - (input.warrant_strike_per_share.val : ℚ) * (pre_u.den.val : ℚ) := by
                  have hle_st : strike_s.lo.val ≤ pre_u.num.val := Nat.le_of_lt hlo_lt
                  have hsub_q : (spread.val : ℚ) = (pre_u.num.val : ℚ) - (strike_s.lo.val : ℚ) := by
                    rw [hspread_val, Nat.cast_sub hle_st]
                  have hpn_q : (pre_num_i.val : ℚ) = (pre_u.num.val : ℚ) := by exact_mod_cast hpre_num_eq
                  have hst_q : (strike_s.lo.val : ℚ) =
                      (input.warrant_strike_per_share.val : ℚ) * (pre_u.den.val : ℚ) := by
                    exact_mod_cast hst_eq
                  linarith
                have hcross_q : (siphon.num.val : ℚ) * ((pre_u.den.val : ℚ) * (dil.val : ℚ)) =
                    ((input.warrant_shares.val : ℚ) * (spread.val : ℚ)) * (siphon.den.val : ℚ) := by
                  exact_mod_cast hsiph_cross
                rw [hsp_q] at hcross_q
                field_simp [hsiph_den_q, hdil_q, hpre_den_q]
                linarith
              apply fc_bind_wp (gcd_u128_spec pre_u.den siphon.den); intro g_den hg_den
              have hg_pos : 0 < g_den.val := by
                rw [hg_den]; exact Nat.gcd_pos_of_pos_left _ hpre_den_pos
              have hg_dvd_p : g_den.val ∣ pre_u.den.val := by rw [hg_den]; exact Nat.gcd_dvd_left _ _
              have hg_dvd_s : g_den.val ∣ siphon.den.val := by rw [hg_den]; exact Nat.gcd_dvd_right _ _
              apply fc_bind_wp (fc_u128_div_wp siphon.den g_den (Nat.ne_of_gt hg_pos)); intro q_s hqs_val
              apply fc_bind_wp (fc_u128_div_wp pre_u.den g_den (Nat.ne_of_gt hg_pos)); intro sd_s hsds_val
              apply fc_bind_wp (fc_mul_u128_wide_spec pre_u.num q_s); intro lhs hlhs
              apply fc_bind_wp (fc_mul_u128_wide_spec siphon.num sd_s); intro rhs hrhs
              apply fc_bind_wp (fc_reduce_signed_u256_over_product_spec lhs rhs pre_u.den q_s)
              intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some post =>
                dsimp only at ho3
                simp only [WP.spec_ok]
                obtain ⟨_, hqs_pos, hpost_den_pos, hpost_cross⟩ := ho3
                have hpost_q :
                    (post.num.val : ℚ) / (post.den.val : ℚ) =
                      (pre_num_i.val : ℚ) / (pre_u.den.val : ℚ) -
                        (siphon.num.val : ℚ) / (siphon.den.val : ℚ) := by
                  have hpn_q : (pre_num_i.val : ℚ) = (pre_u.num.val : ℚ) := by
                    exact_mod_cast hpre_num_eq
                  rw [hpn_q]
                  rw [hlhs, hrhs] at hpost_cross
                  exact fc_post_warrant_algebra hpre_den_pos hsiph_den_pos hg_pos hqs_pos
                    hpost_den_pos
                    (by rw [hqs_val]; exact Nat.div_mul_cancel hg_dvd_s)
                    (by rw [hsds_val]; exact Nat.div_mul_cancel hg_dvd_p)
                    hpost_cross
                unfold WarrantSiphonOk; rw [if_neg hnotle]
                refine ⟨{ num := pre_num_i, den := pre_u.den }, post, siphon,
                  rfl, rfl, rfl, hpre_den_pos, hpost_den_pos, hsiph_den_pos, hpre_q, ?_⟩
                rw [if_pos ⟨hw_pos, hlt_q⟩]
                exact ⟨rfl, hsiph_q, hpost_q⟩
          | false =>
            rw [if_neg Bool.false_ne_true] at his_itm ⊢
            rw [WP.spec_ok]
            have hnot_lt : ¬((input.warrant_strike_per_share.val : ℚ) <
                (pre_num_i.val : ℚ) / (pre_u.den.val : ℚ)) := by
              rw [hlt_iff]; exact his_itm
            dsimp only; unfold WarrantSiphonOk; rw [if_neg hnotle]
            refine ⟨{ num := pre_num_i, den := pre_u.den }, { num := pre_num_i, den := pre_u.den },
              { num := 0#u128, den := 1#u128 }, rfl, rfl, rfl, hpre_den_pos, hpre_den_pos, fc_one_u128_pos,
              hpre_q, ?_⟩
            rw [if_neg (fun h => hnot_lt h.2)]
            exact ⟨rfl, by rw [fc_zero_u128_val]; simp, rfl⟩

/-- Complete exact specification of a succeeded `evaluate_financing_cost` audit. -/
structure FinancingCostOk (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit) : Prop where
  pub_pos : 0 < input.public_shares.val
  off_pos : 0 < input.offering_price_per_share.val
  mult_num_pos : 0 < input.success_value_multiple_num.val
  mult_den_pos : 0 < input.success_value_multiple_den.val
  comm_le_gross : input.cash_commission_total.val ≤
    input.public_shares.val * input.offering_price_per_share.val
  gross_eq : a.gross_public_proceeds.val =
    input.public_shares.val * input.offering_price_per_share.val
  net_eq : a.net_cash_proceeds.val =
    a.gross_public_proceeds.val - input.cash_commission_total.val
  comm_rate_den : 0 < a.cash_commission_rate.den.val
  comm_rate_eq : (a.cash_commission_rate.num.val : ℚ) / (a.cash_commission_rate.den.val : ℚ) =
    (input.cash_commission_total.val : ℚ) / (a.gross_public_proceeds.val : ℚ)
  pre_bvps : match a.pre_offering_bvps with
    | none => input.promoter_shares.val = 0
    | some bv =>
        0 < input.promoter_shares.val ∧ 0 < bv.den.val ∧
        (bv.num.val : ℚ) / (bv.den.val : ℚ) =
          (input.prior_net_tangible_assets.val : ℚ) / (input.promoter_shares.val : ℚ)
  basic_eq : a.post_offering_basic_shares.val =
    input.promoter_shares.val + input.public_shares.val + input.underwriter_bonus_shares.val
  dil_eq : a.post_offering_fully_diluted_shares.val =
    a.post_offering_basic_shares.val + input.warrant_shares.val
  assets_eq : a.post_offering_tangible_assets.val =
    input.prior_net_tangible_assets.val + (a.net_cash_proceeds.val : ℤ)
  post_bvps_den : 0 < a.post_offering_bvps.den.val
  post_bvps_eq : (a.post_offering_bvps.num.val : ℚ) / (a.post_offering_bvps.den.val : ℚ) =
    (a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ)
  dil_ps_den : 0 < a.public_immediate_dilution_per_share.den.val
  dil_ps_eq : (a.public_immediate_dilution_per_share.num.val : ℚ) /
      (a.public_immediate_dilution_per_share.den.val : ℚ) =
    (input.offering_price_per_share.val : ℚ) -
      (a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ)
  book_loss_den : 0 < a.public_immediate_book_loss.den.val
  book_loss_eq : (a.public_immediate_book_loss.num.val : ℚ) / (a.public_immediate_book_loss.den.val : ℚ) =
    (a.gross_public_proceeds.val : ℚ) -
      (input.public_shares.val : ℚ) *
        ((a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ))
  prom_gain_den : 0 < a.promoter_book_value_gain.den.val
  prom_gain_eq : (a.promoter_book_value_gain.num.val : ℚ) / (a.promoter_book_value_gain.den.val : ℚ) =
    (input.promoter_shares.val : ℚ) *
        ((a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ)) -
      (input.prior_net_tangible_assets.val : ℚ)
  bonus_den : 0 < a.underwriter_bonus_book_value.den.val
  bonus_eq : (a.underwriter_bonus_book_value.num.val : ℚ) / (a.underwriter_bonus_book_value.den.val : ℚ) =
    (input.underwriter_bonus_shares.val : ℚ) *
      ((a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ))
  own_basic_den : 0 < a.public_ownership_share_basic.den.val
  own_basic_eq : (a.public_ownership_share_basic.num.val : ℚ) / (a.public_ownership_share_basic.den.val : ℚ) =
    (input.public_shares.val : ℚ) / (a.post_offering_basic_shares.val : ℚ)
  own_dil_den : 0 < a.public_ownership_share_diluted.den.val
  own_dil_eq : (a.public_ownership_share_diluted.num.val : ℚ) / (a.public_ownership_share_diluted.den.val : ℚ) =
    (input.public_shares.val : ℚ) / (a.post_offering_fully_diluted_shares.val : ℚ)
  warrants_ok : WarrantSiphonOk input a.post_offering_basic_shares a.post_offering_fully_diluted_shares
    a.post_offering_tangible_assets
    { pre_warrant_success_value_per_share := a.pre_warrant_success_value_per_share,
      post_warrant_success_value_per_share := a.post_warrant_success_value_per_share,
      warrant_siphon_per_share := a.warrant_siphon_per_share,
      warrants_dilutive_at_success_value := a.warrants_dilutive_at_success_value }

/-- Full functional and validation-precedence specification of `evaluate_financing_cost`. -/
theorem evaluate_financing_cost_spec (input : KernelFinancingCostInput) :
    financing_cost.evaluate_financing_cost input ⦃ res =>
      match res with
      | core.result.Result.Err FinancingCostKernelError.ZeroPublicShares =>
          input.public_shares.val = 0
      | core.result.Result.Err FinancingCostKernelError.ZeroOfferingPrice =>
          0 < input.public_shares.val ∧ input.offering_price_per_share.val = 0
      | core.result.Result.Err FinancingCostKernelError.ZeroSuccessMultiple =>
          0 < input.public_shares.val ∧ 0 < input.offering_price_per_share.val ∧
          (input.success_value_multiple_num.val = 0 ∨ input.success_value_multiple_den.val = 0)
      | core.result.Result.Err FinancingCostKernelError.CommissionExceedsProceeds =>
          0 < input.public_shares.val ∧ 0 < input.offering_price_per_share.val ∧
          0 < input.success_value_multiple_num.val ∧ 0 < input.success_value_multiple_den.val ∧
          input.public_shares.val * input.offering_price_per_share.val <
            input.cash_commission_total.val
      | core.result.Result.Err FinancingCostKernelError.Overflow =>
          0 < input.public_shares.val ∧ 0 < input.offering_price_per_share.val ∧
          0 < input.success_value_multiple_num.val ∧ 0 < input.success_value_multiple_den.val ∧
          input.cash_commission_total.val ≤
            input.public_shares.val * input.offering_price_per_share.val
      | core.result.Result.Ok a => FinancingCostOk input a ⦄ := by
  unfold financing_cost.evaluate_financing_cost
  by_cases hpub : input.public_shares = 0#u128
  · rw [if_pos hpub, WP.spec_ok]
    exact fc_u128_val_zero hpub
  · rw [if_neg hpub]
    have hpub_pos : 0 < input.public_shares.val := fc_u128_pos hpub
    by_cases hoff : input.offering_price_per_share = 0#u128
    · rw [if_pos hoff, WP.spec_ok]
      exact ⟨hpub_pos, fc_u128_val_zero hoff⟩
    · rw [if_neg hoff]
      have hoff_pos : 0 < input.offering_price_per_share.val := fc_u128_pos hoff
      by_cases hmn : input.success_value_multiple_num = 0#u128
      · rw [if_pos hmn, WP.spec_ok]
        exact ⟨hpub_pos, hoff_pos, Or.inl (fc_u128_val_zero hmn)⟩
      · rw [if_neg hmn]
        have hmn_pos : 0 < input.success_value_multiple_num.val := fc_u128_pos hmn
        by_cases hmd : input.success_value_multiple_den = 0#u128
        · rw [if_pos hmd, WP.spec_ok]
          exact ⟨hpub_pos, hoff_pos, Or.inr (fc_u128_val_zero hmd)⟩
        · rw [if_neg hmd]
          have hmd_pos : 0 < input.success_value_multiple_den.val := fc_u128_pos hmd
          apply fc_bind_wp (fc_mul_u128_wide_spec input.public_shares input.offering_price_per_share)
          intro gross_wide hgross_wide
          apply fc_bind_wp (fc_cmp_u256_spec gross_wide { hi := 0#u128, lo := input.cash_commission_total })
          intro ro hro
          have hcomm_wide : u256Val { hi := 0#u128, lo := input.cash_commission_total } =
              input.cash_commission_total.val := by unfold u256Val; simp
          have hb_spec : (match ro with
              | RatioOrdering.Less => ok true
              | RatioOrdering.Equal => ok false
              | RatioOrdering.Greater => ok false) ⦃ b =>
                if b = true then
                  input.public_shares.val * input.offering_price_per_share.val <
                    input.cash_commission_total.val
                else
                  input.cash_commission_total.val ≤
                    input.public_shares.val * input.offering_price_per_share.val ⦄ := by
            cases ro with
            | Less =>
              dsimp only at hro; simp only [↓reduceIte, WP.spec_ok]
              rw [hgross_wide, hcomm_wide] at hro; exact hro
            | Equal =>
              dsimp only at hro; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              rw [hgross_wide, hcomm_wide] at hro; exact Nat.le_of_eq hro.symm
            | Greater =>
              dsimp only at hro; simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              rw [hgross_wide, hcomm_wide] at hro; exact Nat.le_of_lt hro
          apply fc_bind_wp hb_spec; intro b hb
          cases b with
          | true =>
            simp only [↓reduceIte, WP.spec_ok]
            exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
            by_cases hhi : (gross_wide.hi != 0#u128) = true
            · simp only [hhi, ↓reduceIte, WP.spec_ok]
              exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
            · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
              have hhi0 : gross_wide.hi.val = 0 := by simpa using hhi
              have hgross_lo : gross_wide.lo.val =
                  input.public_shares.val * input.offering_price_per_share.val := by
                have hlo_eq : u256Val gross_wide = gross_wide.lo.val := by
                  unfold u256Val; rw [hhi0]; simp
                rw [← hlo_eq, hgross_wide]
              apply fc_bind_wp (fc_u128_sub_wp gross_wide.lo input.cash_commission_total
                (by rw [hgross_lo]; exact hb))
              intro net_cash hnet_val
              apply fc_bind_wp (reduce_rational_u128_spec input.cash_commission_total gross_wide.lo)
              intro r hr
              cases r with
              | Err _ =>
                simp only [WP.spec_ok]
                exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
              | Ok comm_rate =>
                dsimp only at hr
                apply fc_bind_wp (fc_compute_post_offering_basics_spec input net_cash)
                intro o ho
                cases o with
                | none =>
                  simp only [WP.spec_ok]
                  exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
                | some basics =>
                  dsimp only at ho
                  have hbasic_pos : 0 < basics.post_offering_basic_shares.val := by
                    have := ho.basic_eq; omega
                  apply fc_bind_wp (fc_compute_book_dilution_outputs_spec input gross_wide.lo
                    basics.post_offering_basic_shares basics.post_offering_tangible_assets)
                  intro o1 ho1
                  cases o1 with
                  | none =>
                    simp only [WP.spec_ok]
                    exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
                  | some book =>
                    dsimp only at ho1
                    apply fc_bind_wp (fc_compute_warrant_siphon_outputs_spec input
                      basics.post_offering_basic_shares basics.post_offering_fully_diluted_shares
                      basics.post_offering_tangible_assets hbasic_pos hmd_pos)
                    intro o2 ho2
                    cases o2 with
                    | none =>
                      simp only [WP.spec_ok]
                      exact ⟨hpub_pos, hoff_pos, hmn_pos, hmd_pos, hb⟩
                    | some warrants =>
                      dsimp only at ho2
                      simp only [WP.spec_ok]
                      have hgross_pos_q : (gross_wide.lo.val : ℚ) ≠ 0 :=
                        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by
                          rw [hgross_lo]; exact Nat.mul_pos hpub_pos hoff_pos))
                      have hbasic_q : (basics.post_offering_basic_shares.val : ℚ) ≠ 0 :=
                        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbasic_pos)
                      have hdil_q : (basics.post_offering_fully_diluted_shares.val : ℚ) ≠ 0 :=
                        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := ho.dil_eq; omega))
                      refine
                        { pub_pos := hpub_pos,
                          off_pos := hoff_pos,
                          mult_num_pos := hmn_pos,
                          mult_den_pos := hmd_pos,
                          comm_le_gross := hb,
                          gross_eq := hgross_lo,
                          net_eq := hnet_val,
                          comm_rate_den := hr.2.1,
                          comm_rate_eq := ?_,
                          pre_bvps := ?_,
                          basic_eq := ho.basic_eq,
                          dil_eq := ho.dil_eq,
                          assets_eq := ho.assets_eq,
                          post_bvps_den := ho1.bvps_den,
                          post_bvps_eq := ?_,
                          dil_ps_den := ho1.dil_den,
                          dil_ps_eq := ?_,
                          book_loss_den := ho1.loss_den,
                          book_loss_eq := ?_,
                          prom_gain_den := ho1.gain_den,
                          prom_gain_eq := ?_,
                          bonus_den := ho1.bonus_den,
                          bonus_eq := ?_,
                          own_basic_den := ho.own_basic_den,
                          own_basic_eq := ?_,
                          own_dil_den := ho.own_dil_den,
                          own_dil_eq := ?_,
                          warrants_ok := ho2 }
                      · rw [fc_ratU128_eq_iff hr.2.1 hgross_pos_q]; exact_mod_cast hr.2.2.1
                      · have hp := ho.pre_bvps
                        cases hpb : basics.pre_offering_bvps with
                        | none => rw [hpb] at hp; exact hp
                        | some bv =>
                          rw [hpb] at hp
                          refine ⟨hp.1, hp.2.1, ?_⟩
                          rw [fc_ratI128_eq_iff hp.2.1 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.1))]
                          exact_mod_cast hp.2.2
                      · rw [fc_ratI128_eq_iff ho1.bvps_den hbasic_q]; exact_mod_cast ho1.bvps_eq
                      · have hd_q : (book.public_immediate_dilution_per_share.den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt ho1.dil_den)
                        have hc : (book.public_immediate_dilution_per_share.num.val : ℚ) *
                            (basics.post_offering_basic_shares.val : ℚ) =
                            ((input.offering_price_per_share.val : ℚ) *
                              (basics.post_offering_basic_shares.val : ℚ) -
                              (basics.post_offering_tangible_assets.val : ℚ)) *
                              (book.public_immediate_dilution_per_share.den.val : ℚ) := by
                          exact_mod_cast ho1.dil_eq
                        field_simp [hd_q, hbasic_q]; linarith
                      · have hd_q : (book.public_immediate_book_loss.den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt ho1.loss_den)
                        have hc : (book.public_immediate_book_loss.num.val : ℚ) *
                            (basics.post_offering_basic_shares.val : ℚ) =
                            ((gross_wide.lo.val : ℚ) * (basics.post_offering_basic_shares.val : ℚ) -
                              (input.public_shares.val : ℚ) * (basics.post_offering_tangible_assets.val : ℚ)) *
                              (book.public_immediate_book_loss.den.val : ℚ) := by
                          exact_mod_cast ho1.loss_eq
                        field_simp [hd_q, hbasic_q]; linarith
                      · have hd_q : (book.promoter_book_value_gain.den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt ho1.gain_den)
                        have hc : (book.promoter_book_value_gain.num.val : ℚ) *
                            (basics.post_offering_basic_shares.val : ℚ) =
                            ((input.promoter_shares.val : ℚ) * (basics.post_offering_tangible_assets.val : ℚ) -
                              (input.prior_net_tangible_assets.val : ℚ) *
                                (basics.post_offering_basic_shares.val : ℚ)) *
                              (book.promoter_book_value_gain.den.val : ℚ) := by
                          exact_mod_cast ho1.gain_eq
                        field_simp [hd_q, hbasic_q]; linarith
                      · have hd_q : (book.underwriter_bonus_book_value.den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt ho1.bonus_den)
                        have hc : (book.underwriter_bonus_book_value.num.val : ℚ) *
                            (basics.post_offering_basic_shares.val : ℚ) =
                            ((input.underwriter_bonus_shares.val : ℚ) *
                              (basics.post_offering_tangible_assets.val : ℚ)) *
                              (book.underwriter_bonus_book_value.den.val : ℚ) := by
                          exact_mod_cast ho1.bonus_eq
                        field_simp [hd_q, hbasic_q]; linarith
                      · rw [fc_ratU128_eq_iff ho.own_basic_den hbasic_q]
                        exact_mod_cast ho.own_basic_eq
                      · rw [fc_ratU128_eq_iff ho.own_dil_den hdil_q]
                        exact_mod_cast ho.own_dil_eq

/-- Exact zero-leak dollar conservation: every dollar of immediate book-value loss
    suffered by public subscribers equals cash underwriting commission plus
    promoter book-value windfall plus underwriter bonus-share book value, and
    also equals `public_shares * public_immediate_dilution_per_share`. -/
theorem financing_cost_dollar_conservation
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a) :
    (a.public_immediate_book_loss.num.val : ℚ) / (a.public_immediate_book_loss.den.val : ℚ) =
      (input.cash_commission_total.val : ℚ) +
        (a.promoter_book_value_gain.num.val : ℚ) / (a.promoter_book_value_gain.den.val : ℚ) +
        (a.underwriter_bonus_book_value.num.val : ℚ) / (a.underwriter_bonus_book_value.den.val : ℚ) ∧
    (a.public_immediate_book_loss.num.val : ℚ) / (a.public_immediate_book_loss.den.val : ℚ) =
      (input.public_shares.val : ℚ) *
        ((a.public_immediate_dilution_per_share.num.val : ℚ) /
          (a.public_immediate_dilution_per_share.den.val : ℚ)) := by
  have hbasic_pos : 0 < a.post_offering_basic_shares.val := by
    have := hok.pub_pos; have := hok.basic_eq; omega
  have hbasic_q : (a.post_offering_basic_shares.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbasic_pos)
  have hgross_q : (a.gross_public_proceeds.val : ℚ) =
      (input.public_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
    exact_mod_cast hok.gross_eq
  have hnet_q : (a.net_cash_proceeds.val : ℚ) =
      (a.gross_public_proceeds.val : ℚ) - (input.cash_commission_total.val : ℚ) := by
    rw [hok.net_eq, Nat.cast_sub (by rw [hok.gross_eq]; exact hok.comm_le_gross)]
  have hbasic_sum : (a.post_offering_basic_shares.val : ℚ) =
      (input.promoter_shares.val : ℚ) + (input.public_shares.val : ℚ) +
        (input.underwriter_bonus_shares.val : ℚ) := by exact_mod_cast hok.basic_eq
  have hpa_q : (a.post_offering_tangible_assets.val : ℚ) =
      (input.prior_net_tangible_assets.val : ℚ) + (a.net_cash_proceeds.val : ℚ) := by
    exact_mod_cast hok.assets_eq
  constructor
  · rw [hok.book_loss_eq, hok.prom_gain_eq, hok.bonus_eq]
    have hsplit : ((input.promoter_shares.val : ℚ) + (input.public_shares.val : ℚ) +
        (input.underwriter_bonus_shares.val : ℚ)) *
        ((a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ)) =
        (a.post_offering_tangible_assets.val : ℚ) := by
      rw [← hbasic_sum]; field_simp [hbasic_q]
    linarith
  · rw [hok.book_loss_eq, hok.dil_ps_eq, hgross_q]; ring

/-- Aeronca three-way public dilution law (Ch. 47, pp. 639-641): when post-offering
    tangible assets are positive and `prior_net_tangible_assets ≤ promoter_shares *
    offering_price_per_share` (which reduces to `prior_net_tangible_assets ≤ 0` when
    `promoter_shares = 0`), both `underwriter_bonus_book_value` and
    `public_immediate_dilution_per_share` are non-negative, and strictly positive
    immediate public dilution per share occurs whenever any of the three dilution
    channels is active: positive cash commission, positive underwriter bonus shares,
    or `prior_net_tangible_assets < promoter_shares * offering_price_per_share`. -/
theorem financing_cost_aeronca_three_way_dilution_law
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a)
    (hpa_pos : 0 < a.post_offering_tangible_assets.val)
    (hprior_le : (input.prior_net_tangible_assets.val : ℚ) ≤
      (input.promoter_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ)) :
    0 ≤ (a.underwriter_bonus_book_value.num.val : ℚ) / (a.underwriter_bonus_book_value.den.val : ℚ) ∧
    0 ≤ (a.public_immediate_dilution_per_share.num.val : ℚ) /
          (a.public_immediate_dilution_per_share.den.val : ℚ) ∧
    ((0 < input.cash_commission_total.val ∨ 0 < input.underwriter_bonus_shares.val ∨
        (input.prior_net_tangible_assets.val : ℚ) <
          (input.promoter_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ)) →
      0 < (a.public_immediate_dilution_per_share.num.val : ℚ) /
            (a.public_immediate_dilution_per_share.den.val : ℚ)) := by
  have hbasic_pos : 0 < a.post_offering_basic_shares.val := by
    have := hok.pub_pos; have := hok.basic_eq; omega
  have hbasic_q_pos : (0 : ℚ) < (a.post_offering_basic_shares.val : ℚ) :=
    Nat.cast_pos.mpr hbasic_pos
  have hpa_q_pos : (0 : ℚ) < (a.post_offering_tangible_assets.val : ℚ) :=
    Int.cast_pos.mpr hpa_pos
  have hgross_q : (a.gross_public_proceeds.val : ℚ) =
      (input.public_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
    exact_mod_cast hok.gross_eq
  have hnet_q : (a.net_cash_proceeds.val : ℚ) =
      (a.gross_public_proceeds.val : ℚ) - (input.cash_commission_total.val : ℚ) := by
    rw [hok.net_eq, Nat.cast_sub (by rw [hok.gross_eq]; exact hok.comm_le_gross)]
  have hbasic_sum : (a.post_offering_basic_shares.val : ℚ) =
      (input.promoter_shares.val : ℚ) + (input.public_shares.val : ℚ) +
        (input.underwriter_bonus_shares.val : ℚ) := by exact_mod_cast hok.basic_eq
  have hpa_q : (a.post_offering_tangible_assets.val : ℚ) =
      (input.prior_net_tangible_assets.val : ℚ) + (a.net_cash_proceeds.val : ℚ) := by
    exact_mod_cast hok.assets_eq
  have hoff_q_pos : (0 : ℚ) < (input.offering_price_per_share.val : ℚ) :=
    Nat.cast_pos.mpr hok.off_pos
  have hdiff :
      (input.offering_price_per_share.val : ℚ) * (a.post_offering_basic_shares.val : ℚ) -
        (a.post_offering_tangible_assets.val : ℚ) =
      (input.cash_commission_total.val : ℚ) +
        (input.underwriter_bonus_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) +
        ((input.promoter_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) -
          (input.prior_net_tangible_assets.val : ℚ)) := by
    rw [hbasic_sum, hpa_q, hnet_q, hgross_q]; ring
  have hdil_rew :
      (a.public_immediate_dilution_per_share.num.val : ℚ) /
          (a.public_immediate_dilution_per_share.den.val : ℚ) =
      ((input.offering_price_per_share.val : ℚ) * (a.post_offering_basic_shares.val : ℚ) -
        (a.post_offering_tangible_assets.val : ℚ)) /
        (a.post_offering_basic_shares.val : ℚ) := by
    rw [hok.dil_ps_eq]; field_simp [ne_of_gt hbasic_q_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hok.bonus_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (le_of_lt hpa_q_pos) (le_of_lt hbasic_q_pos))
  · rw [hdil_rew, hdiff]
    apply div_nonneg _ (le_of_lt hbasic_q_pos)
    have h1 : (0 : ℚ) ≤ (input.cash_commission_total.val : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ (input.underwriter_bonus_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hoff_q_pos)
    linarith
  · intro hstr
    rw [hdil_rew, hdiff]
    apply div_pos _ hbasic_q_pos
    have h1 : (0 : ℚ) ≤ (input.cash_commission_total.val : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ (input.underwriter_bonus_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hoff_q_pos)
    rcases hstr with hc | hb | hp
    · have : (0 : ℚ) < (input.cash_commission_total.val : ℚ) := Nat.cast_pos.mpr hc
      linarith
    · have : (0 : ℚ) < (input.underwriter_bonus_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) :=
        mul_pos (Nat.cast_pos.mpr hb) hoff_q_pos
      linarith
    · linarith

/-- Promoter windfall law (American Bantam Car / Aeronca): for any offering with
    existing promoter shares (`promoter_shares > 0`), the promoter's aggregate
    book-value gain equals `promoter_shares * (post_offering_bvps - pre_offering_bvps)`
    and is strictly positive iff the public offering raises book value per share. -/
theorem financing_cost_promoter_windfall_law
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a) (bv : RationalI128)
    (hbv : a.pre_offering_bvps = some bv) :
    (a.promoter_book_value_gain.num.val : ℚ) / (a.promoter_book_value_gain.den.val : ℚ) =
      (input.promoter_shares.val : ℚ) *
        ((a.post_offering_bvps.num.val : ℚ) / (a.post_offering_bvps.den.val : ℚ) -
          (bv.num.val : ℚ) / (bv.den.val : ℚ)) ∧
    (0 < (a.promoter_book_value_gain.num.val : ℚ) / (a.promoter_book_value_gain.den.val : ℚ) ↔
      (bv.num.val : ℚ) / (bv.den.val : ℚ) <
        (a.post_offering_bvps.num.val : ℚ) / (a.post_offering_bvps.den.val : ℚ)) := by
  have hpre := hok.pre_bvps
  rw [hbv] at hpre
  obtain ⟨hprom_pos, _, hpre_q⟩ := hpre
  have hprom_q_pos : (0 : ℚ) < (input.promoter_shares.val : ℚ) := Nat.cast_pos.mpr hprom_pos
  have heq : (a.promoter_book_value_gain.num.val : ℚ) / (a.promoter_book_value_gain.den.val : ℚ) =
      (input.promoter_shares.val : ℚ) *
        ((a.post_offering_bvps.num.val : ℚ) / (a.post_offering_bvps.den.val : ℚ) -
          (bv.num.val : ℚ) / (bv.den.val : ℚ)) := by
    rw [hok.prom_gain_eq, hok.post_bvps_eq, hpre_q]
    field_simp [ne_of_gt hprom_q_pos]
  refine ⟨heq, ?_⟩
  rw [heq, mul_pos_iff_of_pos_left hprom_q_pos]
  exact sub_pos

/-- Warrant siphon law (Ch. 47, pp. 640-641): whenever post-offering tangible
    assets are positive, warrants are dilutive at fundamental success value iff
    `warrant_shares > 0` and `warrant_strike < pre_warrant_success_value_per_share`;
    in all cases `pre - post = siphon ≥ 0`, and when in the money the siphon is
    strictly positive and equals `(warrant_shares / fully_diluted_shares) * (pre - strike)`. -/
theorem financing_cost_warrant_siphon_law
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a) (hpa_pos : 0 < a.post_offering_tangible_assets.val) :
    ∃ pre post siphon,
      a.pre_warrant_success_value_per_share = some pre ∧
      a.post_warrant_success_value_per_share = some post ∧
      a.warrant_siphon_per_share = some siphon ∧
      (pre.num.val : ℚ) / (pre.den.val : ℚ) - (post.num.val : ℚ) / (post.den.val : ℚ) =
        (siphon.num.val : ℚ) / (siphon.den.val : ℚ) ∧
      0 ≤ (siphon.num.val : ℚ) / (siphon.den.val : ℚ) ∧
      (a.warrants_dilutive_at_success_value = true ↔
        0 < input.warrant_shares.val ∧
          (input.warrant_strike_per_share.val : ℚ) < (pre.num.val : ℚ) / (pre.den.val : ℚ)) ∧
      (a.warrants_dilutive_at_success_value = true →
        0 < (siphon.num.val : ℚ) / (siphon.den.val : ℚ) ∧
        (post.num.val : ℚ) / (post.den.val : ℚ) < (pre.num.val : ℚ) / (pre.den.val : ℚ)) := by
  have hw := hok.warrants_ok
  unfold WarrantSiphonOk at hw
  have hnotle : ¬(a.post_offering_tangible_assets.val ≤ 0) := by omega
  simp only [hnotle, ↓reduceIte] at hw
  rcases hw with ⟨pre, post, siphon, hpre, hpost, hsiph, _, _, _, _, hcond⟩
  have hdil_pos_n : 0 < a.post_offering_fully_diluted_shares.val := by
    have := hok.pub_pos; have := hok.basic_eq; have := hok.dil_eq; omega
  refine ⟨pre, post, siphon, hpre, hpost, hsiph, ?_, ?_, ?_, ?_⟩
  · split_ifs at hcond with hitm
    · linarith [hcond.2.2]
    · linarith [hcond.2.1, hcond.2.2]
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · split_ifs at hcond with hitm
    · simp [hcond.1, hitm]
    · simp [hcond.1, hitm]
  · intro htrue
    split_ifs at hcond with hitm
    · have hdil_pos : (0 : ℚ) < (a.post_offering_fully_diluted_shares.val : ℚ) :=
        Nat.cast_pos.mpr hdil_pos_n
      have hsiph_pos : 0 < (siphon.num.val : ℚ) / (siphon.den.val : ℚ) := by
        rw [hcond.2.1]
        exact mul_pos (div_pos (Nat.cast_pos.mpr hitm.1) hdil_pos) (sub_pos.mpr hitm.2)
      exact ⟨hsiph_pos, by linarith [hcond.2.2]⟩
    · rw [hcond.1] at htrue; exact Bool.noConfusion htrue

/-- Public ownership share bounds: `0 < diluted_share ≤ basic_share ≤ 1`, with
    strictly lower diluted ownership whenever warrants exist and strictly lower
    basic ownership whenever promoter or underwriter bonus shares exist. -/
theorem financing_cost_public_ownership_bound
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a) :
    0 < (a.public_ownership_share_diluted.num.val : ℚ) /
          (a.public_ownership_share_diluted.den.val : ℚ) ∧
    (a.public_ownership_share_diluted.num.val : ℚ) /
          (a.public_ownership_share_diluted.den.val : ℚ) ≤
      (a.public_ownership_share_basic.num.val : ℚ) /
          (a.public_ownership_share_basic.den.val : ℚ) ∧
    (a.public_ownership_share_basic.num.val : ℚ) /
          (a.public_ownership_share_basic.den.val : ℚ) ≤ 1 ∧
    (0 < input.warrant_shares.val →
      (a.public_ownership_share_diluted.num.val : ℚ) /
            (a.public_ownership_share_diluted.den.val : ℚ) <
        (a.public_ownership_share_basic.num.val : ℚ) /
            (a.public_ownership_share_basic.den.val : ℚ)) ∧
    (0 < input.promoter_shares.val + input.underwriter_bonus_shares.val →
      (a.public_ownership_share_basic.num.val : ℚ) /
            (a.public_ownership_share_basic.den.val : ℚ) < 1) := by
  have hpub_q : (0 : ℚ) < (input.public_shares.val : ℚ) := Nat.cast_pos.mpr hok.pub_pos
  have hbasic_n : 0 < a.post_offering_basic_shares.val := by
    have := hok.pub_pos; have := hok.basic_eq; omega
  have hdil_n : 0 < a.post_offering_fully_diluted_shares.val := by
    have := hok.dil_eq; omega
  have hbasic_q : (0 : ℚ) < (a.post_offering_basic_shares.val : ℚ) := Nat.cast_pos.mpr hbasic_n
  have hdil_q : (0 : ℚ) < (a.post_offering_fully_diluted_shares.val : ℚ) := Nat.cast_pos.mpr hdil_n
  rw [hok.own_basic_eq, hok.own_dil_eq]
  refine ⟨div_pos hpub_q hdil_q, ?_, ?_, ?_, ?_⟩
  · have hle : (a.post_offering_basic_shares.val : ℚ) ≤ (a.post_offering_fully_diluted_shares.val : ℚ) := by
      exact_mod_cast (show a.post_offering_basic_shares.val ≤ a.post_offering_fully_diluted_shares.val by
        have := hok.dil_eq; omega)
    exact div_le_div_of_nonneg_left (le_of_lt hpub_q) hbasic_q hle
  · rw [div_le_iff₀ hbasic_q, one_mul]
    exact_mod_cast (show input.public_shares.val ≤ a.post_offering_basic_shares.val by
      have := hok.basic_eq; omega)
  · intro hw
    have hlt : (a.post_offering_basic_shares.val : ℚ) < (a.post_offering_fully_diluted_shares.val : ℚ) := by
      exact_mod_cast (show a.post_offering_basic_shares.val < a.post_offering_fully_diluted_shares.val by
        have := hok.dil_eq; omega)
    exact div_lt_div_of_pos_left hpub_q hbasic_q hlt
  · intro hpb
    rw [div_lt_iff₀ hbasic_q, one_mul]
    exact_mod_cast (show input.public_shares.val < a.post_offering_basic_shares.val by
      have := hok.basic_eq; omega)

/-- Fair par offering identity: with zero cash commission, zero underwriter bonus
    shares, zero warrants, and prior tangible assets matching the offering price
    per promoter share, post-offering BVPS equals the offering price, all three
    dilution channels vanish, and warrants are non-dilutive. -/
theorem financing_cost_fair_par_offering_identity
    (input : KernelFinancingCostInput) (a : KernelFinancingCostAudit)
    (hok : FinancingCostOk input a)
    (hcomm0 : input.cash_commission_total.val = 0)
    (hbonus0 : input.underwriter_bonus_shares.val = 0)
    (hwar0 : input.warrant_shares.val = 0)
    (hfair : input.prior_net_tangible_assets.val =
      (input.promoter_shares.val : ℤ) * (input.offering_price_per_share.val : ℤ)) :
    (a.post_offering_bvps.num.val : ℚ) / (a.post_offering_bvps.den.val : ℚ) =
      (input.offering_price_per_share.val : ℚ) ∧
    (a.public_immediate_dilution_per_share.num.val : ℚ) /
      (a.public_immediate_dilution_per_share.den.val : ℚ) = 0 ∧
    (a.public_immediate_book_loss.num.val : ℚ) /
      (a.public_immediate_book_loss.den.val : ℚ) = 0 ∧
    (a.promoter_book_value_gain.num.val : ℚ) /
      (a.promoter_book_value_gain.den.val : ℚ) = 0 ∧
    (a.underwriter_bonus_book_value.num.val : ℚ) /
      (a.underwriter_bonus_book_value.den.val : ℚ) = 0 ∧
    a.warrants_dilutive_at_success_value = false := by
  have hbasic_q : (a.post_offering_basic_shares.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (by have := hok.pub_pos; have := hok.basic_eq; omega))
  have hpa_eq : (a.post_offering_tangible_assets.val : ℚ) =
      (a.post_offering_basic_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
    have h1 : (a.post_offering_tangible_assets.val : ℚ) =
        (input.prior_net_tangible_assets.val : ℚ) + (a.net_cash_proceeds.val : ℚ) := by
      exact_mod_cast hok.assets_eq
    have h2 : (a.net_cash_proceeds.val : ℚ) =
        (input.public_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
      rw [hok.net_eq, hcomm0, Nat.sub_zero, hok.gross_eq]; push_cast; rfl
    have h3 : (input.prior_net_tangible_assets.val : ℚ) =
        (input.promoter_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
      exact_mod_cast hfair
    have h4 : (a.post_offering_basic_shares.val : ℚ) =
        (input.promoter_shares.val : ℚ) + (input.public_shares.val : ℚ) := by
      have : a.post_offering_basic_shares.val = input.promoter_shares.val + input.public_shares.val := by
        have := hok.basic_eq; omega
      exact_mod_cast this
    rw [h1, h2, h3, h4]; ring
  have hbvps_eq : (a.post_offering_tangible_assets.val : ℚ) / (a.post_offering_basic_shares.val : ℚ) =
      (input.offering_price_per_share.val : ℚ) := by
    rw [hpa_eq]; field_simp [hbasic_q]
  have hgross_q : (a.gross_public_proceeds.val : ℚ) =
      (input.public_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
    exact_mod_cast hok.gross_eq
  have hfair_q : (input.prior_net_tangible_assets.val : ℚ) =
      (input.promoter_shares.val : ℚ) * (input.offering_price_per_share.val : ℚ) := by
    exact_mod_cast hfair
  refine ⟨by rw [hok.post_bvps_eq, hbvps_eq], by rw [hok.dil_ps_eq, hbvps_eq, sub_self],
    by rw [hok.book_loss_eq, hbvps_eq, hgross_q, sub_self],
    by rw [hok.prom_gain_eq, hbvps_eq, hfair_q, sub_self],
    by rw [hok.bonus_eq, hbonus0]; simp, ?_⟩
  have hw := hok.warrants_ok
  unfold WarrantSiphonOk at hw
  split_ifs at hw with hle
  · exact hw.2.2.2
  · rcases hw with ⟨_, _, _, _, _, _, _, _, _, _, hcond⟩
    simp [hwar0] at hcond
    exact hcond.1

/-- Monotonicity in cash commission and warrant strike: raising cash underwriting
    commission (holding all other inputs fixed) lowers net cash proceeds and
    post-offering BVPS while increasing immediate public dilution per share and
    aggregate public book loss; lowering the strike price of in-the-money warrants
    (holding other inputs fixed) strictly increases the per-share warrant siphon
    and lowers post-warrant fundamental success value per share. -/
theorem financing_cost_commission_and_warrant_monotonicity
    (in1 in2 : KernelFinancingCostInput) (a1 a2 : KernelFinancingCostAudit)
    (hok1 : FinancingCostOk in1 a1) (hok2 : FinancingCostOk in2 a2)
    (hprior : in1.prior_net_tangible_assets = in2.prior_net_tangible_assets)
    (hprom : in1.promoter_shares = in2.promoter_shares)
    (hpub : in1.public_shares = in2.public_shares)
    (hoff : in1.offering_price_per_share = in2.offering_price_per_share)
    (hbonus : in1.underwriter_bonus_shares = in2.underwriter_bonus_shares)
    (hwar : in1.warrant_shares = in2.warrant_shares)
    (hmn : in1.success_value_multiple_num = in2.success_value_multiple_num)
    (hmd : in1.success_value_multiple_den = in2.success_value_multiple_den) :
    (in1.cash_commission_total.val ≤ in2.cash_commission_total.val →
      a2.net_cash_proceeds.val ≤ a1.net_cash_proceeds.val ∧
      (a2.post_offering_bvps.num.val : ℚ) / (a2.post_offering_bvps.den.val : ℚ) ≤
        (a1.post_offering_bvps.num.val : ℚ) / (a1.post_offering_bvps.den.val : ℚ) ∧
      (a1.public_immediate_dilution_per_share.num.val : ℚ) /
          (a1.public_immediate_dilution_per_share.den.val : ℚ) ≤
        (a2.public_immediate_dilution_per_share.num.val : ℚ) /
          (a2.public_immediate_dilution_per_share.den.val : ℚ) ∧
      (a1.public_immediate_book_loss.num.val : ℚ) / (a1.public_immediate_book_loss.den.val : ℚ) ≤
        (a2.public_immediate_book_loss.num.val : ℚ) / (a2.public_immediate_book_loss.den.val : ℚ)) ∧
    (in1.cash_commission_total = in2.cash_commission_total →
      0 < a1.post_offering_tangible_assets.val →
      a1.warrants_dilutive_at_success_value = true →
      in2.warrant_strike_per_share.val < in1.warrant_strike_per_share.val →
      ∃ s1 s2 p1 p2,
        a1.warrant_siphon_per_share = some s1 ∧
        a2.warrant_siphon_per_share = some s2 ∧
        a1.post_warrant_success_value_per_share = some p1 ∧
        a2.post_warrant_success_value_per_share = some p2 ∧
        (s1.num.val : ℚ) / (s1.den.val : ℚ) < (s2.num.val : ℚ) / (s2.den.val : ℚ) ∧
        (p2.num.val : ℚ) / (p2.den.val : ℚ) < (p1.num.val : ℚ) / (p1.den.val : ℚ)) := by
  have hbasic_eq : a1.post_offering_basic_shares.val = a2.post_offering_basic_shares.val := by
    rw [hok1.basic_eq, hok2.basic_eq, hprom, hpub, hbonus]
  have hdil_eq : a1.post_offering_fully_diluted_shares.val = a2.post_offering_fully_diluted_shares.val := by
    rw [hok1.dil_eq, hok2.dil_eq, hbasic_eq, hwar]
  have hgross_eq : a1.gross_public_proceeds.val = a2.gross_public_proceeds.val := by
    rw [hok1.gross_eq, hok2.gross_eq, hpub, hoff]
  have hbasic_pos : 0 < a1.post_offering_basic_shares.val := by
    have := hok1.pub_pos; have := hok1.basic_eq; omega
  have hdil2_pos : 0 < a2.post_offering_fully_diluted_shares.val := by
    have := hok2.dil_eq; omega
  have hbasic_q_pos : (0 : ℚ) < (a1.post_offering_basic_shares.val : ℚ) :=
    Nat.cast_pos.mpr hbasic_pos
  constructor
  · intro hcomm_le
    have hnet_le : a2.net_cash_proceeds.val ≤ a1.net_cash_proceeds.val := by
      have h1 := hok1.net_eq; have h2 := hok2.net_eq; omega
    have hpa_le : a2.post_offering_tangible_assets.val ≤ a1.post_offering_tangible_assets.val := by
      have h1 := hok1.assets_eq; have h2 := hok2.assets_eq; rw [hprior] at h1; omega
    have hbvps_le :
        (a2.post_offering_tangible_assets.val : ℚ) / (a2.post_offering_basic_shares.val : ℚ) ≤
          (a1.post_offering_tangible_assets.val : ℚ) / (a1.post_offering_basic_shares.val : ℚ) := by
      rw [← hbasic_eq]
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr hpa_le) (le_of_lt hbasic_q_pos)
    refine ⟨hnet_le, ?_, ?_, ?_⟩
    · rw [hok1.post_bvps_eq, hok2.post_bvps_eq]; exact hbvps_le
    · rw [hok1.dil_ps_eq, hok2.dil_ps_eq, hoff]; linarith
    · rw [hok1.book_loss_eq, hok2.book_loss_eq, hgross_eq, hpub]
      have hpub_nn : (0 : ℚ) ≤ (in2.public_shares.val : ℚ) := Nat.cast_nonneg _
      nlinarith
  · intro hcomm_eq hpa1_pos hitm1 hstrike_lt
    have hnet_eq : a1.net_cash_proceeds.val = a2.net_cash_proceeds.val := by
      rw [hok1.net_eq, hok2.net_eq, hgross_eq, hcomm_eq]
    have hpa_eq : a1.post_offering_tangible_assets.val = a2.post_offering_tangible_assets.val := by
      rw [hok1.assets_eq, hok2.assets_eq, hprior, hnet_eq]
    have hnotle1 : ¬(a1.post_offering_tangible_assets.val ≤ 0) := by omega
    have hnotle2 : ¬(a2.post_offering_tangible_assets.val ≤ 0) := by omega
    have hw1 := hok1.warrants_ok
    have hw2 := hok2.warrants_ok
    unfold WarrantSiphonOk at hw1 hw2
    simp only [hnotle1, hnotle2, ↓reduceIte] at hw1 hw2
    rcases hw1 with ⟨pre1, p1, s1, _, hp1, hs1, _, _, _, hpre1_q, hcond1⟩
    rcases hw2 with ⟨pre2, p2, s2, _, hp2, hs2, _, _, _, hpre2_q, hcond2⟩
    have hpre_eq : (pre1.num.val : ℚ) / (pre1.den.val : ℚ) =
        (pre2.num.val : ℚ) / (pre2.den.val : ℚ) := by
      rw [hpre1_q, hpre2_q, hpa_eq, hmn, hmd, hbasic_eq]
    split_ifs at hcond1 with h1
    · have h2 : 0 < in2.warrant_shares.val ∧
          (in2.warrant_strike_per_share.val : ℚ) < (pre2.num.val : ℚ) / (pre2.den.val : ℚ) := by
        refine ⟨by rw [← hwar]; exact h1.1, ?_⟩
        have hst_q : (in2.warrant_strike_per_share.val : ℚ) < (in1.warrant_strike_per_share.val : ℚ) :=
          Nat.cast_lt.mpr hstrike_lt
        linarith
      rw [if_pos h2] at hcond2
      have hfrac_pos : (0 : ℚ) < (in2.warrant_shares.val : ℚ) /
          (a2.post_offering_fully_diluted_shares.val : ℚ) :=
        div_pos (Nat.cast_pos.mpr h2.1) (Nat.cast_pos.mpr hdil2_pos)
      have hst_q : (in2.warrant_strike_per_share.val : ℚ) < (in1.warrant_strike_per_share.val : ℚ) :=
        Nat.cast_lt.mpr hstrike_lt
      have hs_lt : (s1.num.val : ℚ) / (s1.den.val : ℚ) < (s2.num.val : ℚ) / (s2.den.val : ℚ) := by
        rw [hcond1.2.1, hcond2.2.1, hwar, hdil_eq, hpre_eq]
        exact mul_lt_mul_of_pos_left (by linarith) hfrac_pos
      refine ⟨s1, s2, p1, p2, hs1, hs2, hp1, hp2, hs_lt, ?_⟩
      rw [hcond1.2.2, hcond2.2.2, hpre_eq]
      linarith
    · rw [hcond1.1] at hitm1; exact Bool.noConfusion hitm1

end SecurityAnalysis
