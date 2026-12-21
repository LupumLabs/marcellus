/-
  Machine-checked proofs of Ch. 42 effective par value of low-par and no-par
  preferred stock, nominal equity illusion, call-price cap dominance, and
  multi-tier senior preferred waterfalls (Graham and Dodd, Security Analysis,
  Ch. 42, pp. 550-553: Island Creek Coal Co. and Tubize Chatillon Corp.).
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
open SecurityAnalysis.Generated.effective_par

namespace SecurityAnalysis

private theorem ep_ite_ok_wp {α : Type} {P : Prop} [Decidable P] {a b : α} {Q : α → Prop}
    (ha : P → Q a) (hb : ¬P → Q b) :
    (if P then ok a else ok b) ⦃ Q ⦄ := by
  by_cases h : P
  · rw [if_pos h, WP.spec_ok]; exact ha h
  · rw [if_neg h, WP.spec_ok]; exact hb h

private theorem ep_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem ep_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem ep_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem ep_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem ep_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ep_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem ep_usize_add1_wp (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    (a + 1#usize) ⦃ z => z.val = a.val + 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := by decide
  have hmax : UScalar.max UScalarTy.Usize = Usize.max := by scalar_tac
  have hspec := UScalar.add_spec (x := a) (y := 1#usize) (by omega)
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; rw [h1] at hz_val; exact hz_val

private theorem ep_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem ep_cmp_u256_spec (a b : U256) :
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

private theorem ep_slice_index (tiers : Slice KernelPreferredTier) (idx : Std.Usize)
    (hlt : idx.val < tiers.length) :
    Slice.index_usize tiers idx ⦃ t => tiers.val[idx.val]? = some t ⦄ := by
  have hspec := Slice.index_usize_spec tiers idx hlt
  obtain ⟨t, ht_eq, ht_val⟩ := WP.spec_imp_exists hspec
  rw [ht_eq, WP.spec_ok]
  have hlen : idx.val < tiers.val.length := hlt
  rw [List.getElem?_eq_getElem hlen]
  exact congrArg some ht_val.symm

private theorem ep_try_ok_wp {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Continue v ⦄ := by
  rfl

private theorem ep_try_err_wp {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err e : core.result.Result T E)
      ⦃ cf => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e) ⦄ := by
  rfl

private theorem ep_i128_le_zero_iff (x : Std.I128) : x ≤ 0#i128 ↔ x.val ≤ 0 := by
  constructor <;> intro h <;> scalar_tac

private theorem ep_i128_gt_zero_iff (x : Std.I128) : x > 0#i128 ↔ 0 < x.val := by
  constructor <;> intro h <;> scalar_tac

private theorem ep_u256_zero : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; simp

/-! ### Domain definitions for preferred tiers and prefixes -/

/-- Default zero preferred tier for total out-of-bounds indexing. -/
def epZeroTier : KernelPreferredTier :=
  { shares := 0#u128, stated_par_per_share := 0#u128,
    annual_dividend_per_share := 0#u128, call_price_per_share := none,
    cumulative_arrears_per_share := 0#u128 }

/-- Preferred tier at index `k` (or `epZeroTier` if out of bounds). -/
def epTierAt (tiers : Slice KernelPreferredTier) (k : ℕ) : KernelPreferredTier :=
  (tiers.val[k]?).getD epZeroTier

/-- Scaled effective-par base `min(call * cn, div * cd)` (or `div * cd` if non-callable). -/
def epTierBaseScaled (t : KernelPreferredTier) (cn cd : ℕ) : ℕ :=
  match t.call_price_per_share with
  | none => t.annual_dividend_per_share.val * cd
  | some c => min (c.val * cn) (t.annual_dividend_per_share.val * cd)

/-- Whether a tier's contractual call price strictly undercuts capitalized dividend value. -/
def epTierCallCapBinding (t : KernelPreferredTier) (cn cd : ℕ) : Bool :=
  match t.call_price_per_share with
  | none => false
  | some c => decide (c.val * cn < t.annual_dividend_per_share.val * cd)

/-- Scaled per-share effective par `base_scaled + arrears * cn`. -/
def epTierEffParScaled (t : KernelPreferredTier) (cn cd : ℕ) : ℕ :=
  epTierBaseScaled t cn cd + t.cumulative_arrears_per_share.val * cn

/-- Exact rational per-share effective par for one preferred tier. -/
def epTierEffParQ (t : KernelPreferredTier) (cn cd : ℕ) : ℚ :=
  (epTierEffParScaled t cn cd : ℚ) / (cn : ℚ)

/-- Exact scaled aggregate effective-par claim for one preferred tier. -/
def epTierEffClaimScaled (t : KernelPreferredTier) (cn cd : ℕ) : ℕ :=
  epTierEffParScaled t cn cd * t.shares.val

/-- Exact rational aggregate effective-par claim for one preferred tier. -/
def epTierEffClaimQ (t : KernelPreferredTier) (cn cd : ℕ) : ℚ :=
  (epTierEffClaimScaled t cn cd : ℚ) / (cn : ℚ)

/-- Prefix sum of stated-par preferred claims over the first `k` tiers. -/
def epStatedSum (tiers : Slice KernelPreferredTier) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      epStatedSum tiers k +
        (epTierAt tiers k).shares.val * (epTierAt tiers k).stated_par_per_share.val

/-- Prefix sum of scaled effective-par claims over the first `k` tiers. -/
def epEffClaimScaledSum (tiers : Slice KernelPreferredTier) (cn cd : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      epEffClaimScaledSum tiers cn cd k + epTierEffClaimScaled (epTierAt tiers k) cn cd

/-- Prefix sum of exact rational effective-par claims over the first `k` tiers. -/
def epEffClaimSumQ (tiers : Slice KernelPreferredTier) (cn cd : ℕ) (k : ℕ) : ℚ :=
  (epEffClaimScaledSum tiers cn cd k : ℚ) / (cn : ℚ)

private theorem epEffClaimSumQ_succ (tiers : Slice KernelPreferredTier) (cn cd k : ℕ) :
    epEffClaimSumQ tiers cn cd (k + 1) =
      epEffClaimSumQ tiers cn cd k + epTierEffClaimQ (epTierAt tiers k) cn cd := by
  simp only [epEffClaimSumQ, epEffClaimScaledSum, epTierEffClaimQ]
  push_cast; rw [add_div]

/-! ### Low-level arithmetic helper specs -/

private theorem ep_reduce_signed_u256_over_product_spec (pos neg : U256) (d1 d2 : Std.U128) :
    effective_par.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold effective_par.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := ep_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := ep_u128_pos hd2
      apply ep_bind_wp (ep_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        apply ep_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply ep_bind_wp (gcd_u256_u128_spec m d1); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some g1 =>
            dsimp only at ho1
            obtain ⟨_, hg1_pos, hg1_eq⟩ := ho1
            have hg1_dvd_m : g1.val ∣ u256Val m := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
            have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
            apply ep_bind_wp (div_rem_u256_by_u128_spec m g1); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some p =>
              rcases p with ⟨m1, r1⟩; dsimp only at ho2
              obtain ⟨_, hr1_lt, hdiv1⟩ := ho2
              have hr1_0 : r1.val = 0 := by
                have hm : u256Val m % g1.val = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_m
                have hr : u256Val m % g1.val = r1.val := by
                  rw [← hdiv1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
                linarith
              have hm1_eq : u256Val m1 * g1.val = u256Val m := by linarith
              apply ep_bind_wp (ep_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
              have hd1_red_pos : 0 < d1_red.val := by
                rw [hd1_red]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
              have hd1_mul : d1_red.val * g1.val = d1.val := by
                rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
              apply ep_bind_wp (gcd_u256_u128_spec m1 d2); intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some g2 =>
                dsimp only at ho3
                obtain ⟨_, hg2_pos, hg2_eq⟩ := ho3
                have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
                have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
                apply ep_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some p1 =>
                  rcases p1 with ⟨m2, r2⟩; dsimp only at ho4
                  obtain ⟨_, hr2_lt, hdiv2⟩ := ho4
                  have hr2_0 : r2.val = 0 := by
                    have hm : u256Val m1 % g2.val = 0 := Nat.mod_eq_zero_of_dvd hg2_dvd_m1
                    have hr : u256Val m1 % g2.val = r2.val := by
                      rw [← hdiv2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
                    linarith
                  have hm2_eq : u256Val m2 * g2.val = u256Val m1 := by linarith
                  apply ep_bind_wp (ep_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
                  have hd2_red_pos : 0 < d2_red.val := by
                    rw [hd2_red]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
                  have hd2_mul : d2_red.val * g2.val = d2.val := by
                    rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
                  by_cases hhi : (m2.hi != 0#u128) = true
                  · simp only [hhi, ↓reduceIte, WP.spec_ok]
                  · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                    have hm2_hi0 : m2.hi.val = 0 := by simpa using hhi
                    have hm2_lo : u256Val m2 = m2.lo.val := by unfold u256Val; rw [hm2_hi0]; simp
                    apply ep_bind_wp (ep_checked_mul_wp d1_red d2_red); intro o5 ho5
                    cases o5 with
                    | none => simp only [WP.spec_ok]
                    | some den =>
                      dsimp only at ho5
                      apply ep_bind_wp (negate_u128_to_i128_spec m2.lo); intro o6 ho6
                      cases o6 with
                      | none => simp only [WP.spec_ok]
                      | some n =>
                        dsimp only at ho6; simp only [WP.spec_ok]
                        refine ⟨hd1_pos, hd2_pos, by rw [ho5]; exact Nat.mul_pos hd1_red_pos hd2_red_pos, ?_⟩
                        have hnat : m2.lo.val * (d1.val * d2.val) = u256Val m * den.val := by
                          rw [ho5, ← hm2_lo]
                          calc u256Val m2 * (d1.val * d2.val)
                              = u256Val m2 * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                                rw [← hd1_mul, ← hd2_mul]
                            _ = (u256Val m2 * g2.val * g1.val) * (d1_red.val * d2_red.val) := by ring
                            _ = u256Val m * (d1_red.val * d2_red.val) := by rw [hm2_eq, hm1_eq]
                        have hnat_z : (m2.lo.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                            (u256Val m : ℤ) * (den.val : ℤ) := by exact_mod_cast hnat
                        have hm_z : (u256Val m : ℤ) = (u256Val neg : ℤ) - (u256Val pos : ℤ) := by
                          have hz : (u256Val m : ℤ) + (u256Val pos : ℤ) = (u256Val neg : ℤ) := by
                            exact_mod_cast ho
                          linarith
                        rw [hm_z] at hnat_z; rw [ho6]; linarith
      | Equal =>
        simp only [WP.spec_ok]
        refine ⟨hd1_pos, hd2_pos, by decide, ?_⟩
        have hpe : (u256Val pos : ℤ) = (u256Val neg : ℤ) := by exact_mod_cast hord
        simp [hpe]
      | Greater =>
        apply ep_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho
          apply ep_bind_wp (gcd_u256_u128_spec m d1); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some g1 =>
            dsimp only at ho1
            obtain ⟨_, hg1_pos, hg1_eq⟩ := ho1
            have hg1_dvd_m : g1.val ∣ u256Val m := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
            have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
            apply ep_bind_wp (div_rem_u256_by_u128_spec m g1); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some p =>
              rcases p with ⟨m1, r1⟩; dsimp only at ho2
              obtain ⟨_, hr1_lt, hdiv1⟩ := ho2
              have hr1_0 : r1.val = 0 := by
                have hm : u256Val m % g1.val = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_m
                have hr : u256Val m % g1.val = r1.val := by
                  rw [← hdiv1, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
                linarith
              have hm1_eq : u256Val m1 * g1.val = u256Val m := by linarith
              apply ep_bind_wp (ep_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
              have hd1_red_pos : 0 < d1_red.val := by
                rw [hd1_red]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
              have hd1_mul : d1_red.val * g1.val = d1.val := by
                rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d1
              apply ep_bind_wp (gcd_u256_u128_spec m1 d2); intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some g2 =>
                dsimp only at ho3
                obtain ⟨_, hg2_pos, hg2_eq⟩ := ho3
                have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
                have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
                apply ep_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some p1 =>
                  rcases p1 with ⟨m2, r2⟩; dsimp only at ho4
                  obtain ⟨_, hr2_lt, hdiv2⟩ := ho4
                  have hr2_0 : r2.val = 0 := by
                    have hm : u256Val m1 % g2.val = 0 := Nat.mod_eq_zero_of_dvd hg2_dvd_m1
                    have hr : u256Val m1 % g2.val = r2.val := by
                      rw [← hdiv2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
                    linarith
                  have hm2_eq : u256Val m2 * g2.val = u256Val m1 := by linarith
                  apply ep_bind_wp (ep_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
                  have hd2_red_pos : 0 < d2_red.val := by
                    rw [hd2_red]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
                  have hd2_mul : d2_red.val * g2.val = d2.val := by
                    rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d2
                  by_cases hhi : (m2.hi != 0#u128) = true
                  · simp only [hhi, ↓reduceIte, WP.spec_ok]
                  · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                    have hm2_hi0 : m2.hi.val = 0 := by simpa using hhi
                    have hm2_lo : u256Val m2 = m2.lo.val := by unfold u256Val; rw [hm2_hi0]; simp
                    apply ep_bind_wp (ep_checked_mul_wp d1_red d2_red); intro o5 ho5
                    cases o5 with
                    | none => simp only [WP.spec_ok]
                    | some den =>
                      dsimp only at ho5
                      apply ep_bind_wp (u128_to_non_negative_i128_spec m2.lo); intro o6 ho6
                      cases o6 with
                      | none => simp only [WP.spec_ok]
                      | some n =>
                        dsimp only at ho6; simp only [WP.spec_ok]
                        refine ⟨hd1_pos, hd2_pos, by rw [ho5]; exact Nat.mul_pos hd1_red_pos hd2_red_pos, ?_⟩
                        have hnat : m2.lo.val * (d1.val * d2.val) = u256Val m * den.val := by
                          rw [ho5, ← hm2_lo]
                          calc u256Val m2 * (d1.val * d2.val)
                              = u256Val m2 * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                                rw [← hd1_mul, ← hd2_mul]
                            _ = (u256Val m2 * g2.val * g1.val) * (d1_red.val * d2_red.val) := by ring
                            _ = u256Val m * (d1_red.val * d2_red.val) := by rw [hm2_eq, hm1_eq]
                        have hnat_z : (m2.lo.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ)) =
                            (u256Val m : ℤ) * (den.val : ℤ) := by exact_mod_cast hnat
                        have hm_z : (u256Val m : ℤ) = (u256Val pos : ℤ) - (u256Val neg : ℤ) := by
                          have hz : (u256Val m : ℤ) + (u256Val neg : ℤ) = (u256Val pos : ℤ) := by
                            exact_mod_cast ho
                          linarith
                        rw [hm_z] at hnat_z; rw [ho6.1]; linarith

private theorem ep_scale_i128_to_signed_acc_spec (value : Std.I128) (factor : Std.U128) :
    effective_par.scale_i128_to_signed_acc value factor ⦃ out =>
      accVal out = value.val * (factor.val : ℤ) ⦄ := by
  unfold effective_par.scale_i128_to_signed_acc
  apply ep_bind_wp (abs_i128_to_u128_spec value); intro mag hmag
  by_cases hge : value >= 0#i128
  · simp only [hge, ↓reduceIte]
    apply ep_bind_wp (ep_mul_u128_wide_spec mag factor); intro u hu
    simp only [WP.spec_ok]
    have hv_nn : 0 ≤ value.val := by scalar_tac
    have hmag_eq : (mag.val : ℤ) = value.val := by
      have : (mag.val : ℤ) = |value.val| := by rw [hmag]; exact Int.natCast_natAbs value.val
      rw [this, abs_of_nonneg hv_nn]
    have hu_z : (u256Val u : ℤ) = (mag.val : ℤ) * (factor.val : ℤ) := by exact_mod_cast hu
    unfold accVal; dsimp only; rw [ep_u256_zero, hu_z, hmag_eq]; ring
  · simp only [hge, ↓reduceIte]
    apply ep_bind_wp (ep_mul_u128_wide_spec mag factor); intro u hu
    simp only [WP.spec_ok]
    have hv_lt : value.val < 0 := by scalar_tac
    have hmag_eq : (mag.val : ℤ) = -value.val := by
      have : (mag.val : ℤ) = |value.val| := by rw [hmag]; exact Int.natCast_natAbs value.val
      rw [this, abs_of_neg hv_lt]
    have hu_z : (u256Val u : ℤ) = (mag.val : ℤ) * (factor.val : ℤ) := by exact_mod_cast hu
    unfold accVal; dsimp only; rw [ep_u256_zero, hu_z, hmag_eq]; ring

private theorem ep_mul_u256_by_u128_spec (a : U256) (b : Std.U128) :
    effective_par.mul_u256_by_u128 a b ⦃ opt =>
      match opt with
      | none => True
      | some u => u256Val u = u256Val a * b.val ⦄ := by
  unfold effective_par.mul_u256_by_u128
  apply ep_bind_wp (ep_mul_u128_wide_spec a.lo b); intro lo_prod hlo
  apply ep_bind_wp (ep_mul_u128_wide_spec a.hi b); intro hi_prod hhi_prod
  by_cases hhi : (hi_prod.hi != 0#u128) = true
  · simp only [hhi, ↓reduceIte, WP.spec_ok]
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
    have hhi0 : hi_prod.hi.val = 0 := by simpa using hhi
    have hhi_lo : hi_prod.lo.val = a.hi.val * b.val := by
      have : u256Val hi_prod = hi_prod.lo.val := by unfold u256Val; rw [hhi0]; simp
      rw [← this, hhi_prod]
    apply ep_bind_wp (ep_checked_add_wp hi_prod.lo lo_prod.hi); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some hi =>
      dsimp only at ho; simp only [WP.spec_ok]
      unfold u256Val at hlo ⊢
      dsimp only
      rw [ho, hhi_lo]
      generalize (2 ^ 128 : ℕ) = B at hlo ⊢
      calc (a.hi.val * b.val + lo_prod.hi.val) * B + lo_prod.lo.val
          = a.hi.val * b.val * B + (lo_prod.hi.val * B + lo_prod.lo.val) := by ring
        _ = a.hi.val * b.val * B + a.lo.val * b.val := by rw [hlo]
        _ = (a.hi.val * B + a.lo.val) * b.val := by ring

private theorem ep_validate_preferred_tiers_loop_aux
    (tiers : Slice KernelPreferredTier) (hlen : tiers.length ≤ 16) :
    ∀ (rem : ℕ) (i : Std.Usize),
      i.val + rem = tiers.length →
      (∀ j < i.val, 0 < (epTierAt tiers j).shares.val) →
      effective_par.validate_preferred_tiers_loop tiers i ⦃ res =>
        match res with
        | core.result.Result.Ok () => ∀ j < tiers.length, 0 < (epTierAt tiers j).shares.val
        | core.result.Result.Err (EffectiveParKernelError.ZeroTierShares idx) =>
            idx.val < tiers.length ∧
            (epTierAt tiers idx.val).shares.val = 0 ∧
            ∀ j < idx.val, 0 < (epTierAt tiers j).shares.val
        | core.result.Result.Err _ => False ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum hprev
    unfold effective_par.validate_preferred_tiers_loop; rw [loop]
    have hnot : ¬(i < Slice.len tiers) := by
      have : (Slice.len tiers).val = tiers.length := by scalar_tac
      scalar_tac
    have hbody : effective_par.validate_preferred_tiers_loop.body tiers i =
        ok (done (core.result.Result.Ok ())) := by
      unfold effective_par.validate_preferred_tiers_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    intro j hj; exact hprev j (by omega)
  | succ rem ih =>
    intro i hsum hprev
    unfold effective_par.validate_preferred_tiers_loop; rw [loop]
    have hlt_len : i.val < tiers.length := by omega
    have hlt : i < Slice.len tiers := by
      have : (Slice.len tiers).val = tiers.length := by scalar_tac
      scalar_tac
    have husize : 32 ≤ Usize.max := by scalar_tac
    have hbody_spec : effective_par.validate_preferred_tiers_loop.body tiers i ⦃ cf =>
        match cf with
        | done (core.result.Result.Err (EffectiveParKernelError.ZeroTierShares idx)) =>
            idx.val < tiers.length ∧
            (epTierAt tiers idx.val).shares.val = 0 ∧
            ∀ j < idx.val, 0 < (epTierAt tiers j).shares.val
        | done _ => False
        | cont i2 =>
            i2.val = i.val + 1 ∧
            ∀ j < i2.val, 0 < (epTierAt tiers j).shares.val ⦄ := by
      unfold effective_par.validate_preferred_tiers_loop.body; simp only [hlt, ↓reduceIte]
      apply ep_bind_wp (ep_slice_index tiers i hlt_len); intro t ht_mem
      have ht_at : epTierAt tiers i.val = t := by unfold epTierAt; rw [ht_mem]; rfl
      by_cases hz : t.shares = 0#u128
      · simp only [hz, ↓reduceIte, WP.spec_ok]
        exact ⟨hlt_len, by rw [ht_at]; exact ep_u128_val_zero hz, hprev⟩
      · simp only [hz, ↓reduceIte]
        have ht_pos : 0 < t.shares.val := ep_u128_pos hz
        apply ep_bind_wp (ep_usize_add1_wp i (by omega)); intro i2 hi2
        simp only [WP.spec_ok]
        refine ⟨hi2, ?_⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hprev j hji
        · have hjeq : j = i.val := by omega
          rw [hjeq, ht_at]; exact ht_pos
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | ZeroTierShares idx => exact hcf
        | EmptyTiers => exact False.elim hcf
        | TooManyTiers => exact False.elim hcf
        | ZeroCapRate => exact False.elim hcf
        | ZeroCommonShares => exact False.elim hcf
        | Overflow => exact False.elim hcf
    | cont i2 =>
      dsimp only
      have hrec := ih i2 (by omega) hcf.2
      unfold effective_par.validate_preferred_tiers_loop at hrec
      exact hrec

private theorem ep_compute_tier_effective_par_spec
    (tier : KernelPreferredTier) (cn cd : Std.U128) (hcn : 0 < cn.val) :
    effective_par.compute_tier_effective_par tier cn cd ⦃ opt =>
      match opt with
      | none => True
      | some (eff_par_scaled, eff_par_ps, call_cap_binding) =>
          u256Val eff_par_scaled = epTierEffParScaled tier cn.val cd.val ∧
          call_cap_binding = epTierCallCapBinding tier cn.val cd.val ∧
          0 < eff_par_ps.den.val ∧
          (eff_par_ps.num.val : ℚ) / (eff_par_ps.den.val : ℚ) =
            epTierEffParQ tier cn.val cd.val ⦄ := by
  unfold effective_par.compute_tier_effective_par
  apply ep_bind_wp (ep_mul_u128_wide_spec tier.annual_dividend_per_share cd)
  intro div_scaled hdiv_s
  have hbase_spec :
      (match tier.call_price_per_share with
       | none => ok (div_scaled, false)
       | some call_price => do
           let call_scaled ← wide.mul_u128_wide call_price cn
           let ro ← wide.cmp_u256 call_scaled div_scaled
           match ro with
           | RatioOrdering.Less => ok (call_scaled, true)
           | RatioOrdering.Equal => ok (div_scaled, false)
           | RatioOrdering.Greater => ok (div_scaled, false)) ⦃ p =>
        u256Val p.1 = epTierBaseScaled tier cn.val cd.val ∧
        p.2 = epTierCallCapBinding tier cn.val cd.val ⦄ := by
    cases hcall : tier.call_price_per_share with
    | none =>
      simp only [WP.spec_ok, epTierBaseScaled, epTierCallCapBinding, hcall]
      exact ⟨hdiv_s, trivial⟩
    | some c =>
      apply ep_bind_wp (ep_mul_u128_wide_spec c cn); intro call_s hcall_s
      apply ep_bind_wp (ep_cmp_u256_spec call_s div_scaled); intro ro hro
      cases ro with
      | Less =>
        dsimp only at hro; simp only [WP.spec_ok, epTierBaseScaled, epTierCallCapBinding, hcall]
        rw [hcall_s, hdiv_s] at hro
        exact ⟨by rw [hcall_s, min_eq_left (Nat.le_of_lt hro)], by simp [hro]⟩
      | Equal =>
        dsimp only at hro; simp only [WP.spec_ok, epTierBaseScaled, epTierCallCapBinding, hcall]
        rw [hcall_s, hdiv_s] at hro
        exact ⟨by rw [hdiv_s, min_eq_right (Nat.le_of_eq hro.symm)],
          by simp [Nat.not_lt.mpr (Nat.le_of_eq hro.symm)]⟩
      | Greater =>
        dsimp only at hro; simp only [WP.spec_ok, epTierBaseScaled, epTierCallCapBinding, hcall]
        rw [hcall_s, hdiv_s] at hro
        exact ⟨by rw [hdiv_s, min_eq_right (Nat.le_of_lt hro)],
          by simp [Nat.not_lt.mpr (Nat.le_of_lt hro)]⟩
  apply ep_bind_wp hbase_spec; intro p hp
  rcases p with ⟨base_scaled, call_cap_binding⟩
  rcases hp with ⟨hbase_val, hccb_eq⟩
  apply ep_bind_wp (ep_mul_u128_wide_spec tier.cumulative_arrears_per_share cn)
  intro arr_scaled harr_s
  apply ep_bind_wp (add_u256_spec base_scaled arr_scaled); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some eff_par_scaled =>
    dsimp only at ho
    have heff_val : u256Val eff_par_scaled = epTierEffParScaled tier cn.val cd.val := by
      unfold epTierEffParScaled; rw [ho, hbase_val, harr_s]
    apply ep_bind_wp (reduce_u256_over_u128_spec eff_par_scaled cn); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some p1 =>
      rcases p1 with ⟨num, den⟩; dsimp only at ho1
      obtain ⟨_, hden_pos, _, hcross⟩ := ho1
      have hden_q : (den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
      have hcn_q : (cn.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
      refine ⟨heff_val, hccb_eq, hden_pos, ?_⟩
      unfold epTierEffParQ
      rw [div_eq_div_iff hden_q hcn_q]
      have hcross' : num.val * cn.val = epTierEffParScaled tier cn.val cd.val * den.val := by
        rw [← heff_val]; exact hcross
      exact_mod_cast hcross'

/-! ### Per-tier and audit exact postconditions -/

/-- Exact postcondition for a single preferred tier valuation at index `j`. -/
structure TierValuationOk (input : KernelEffectiveParInput)
    (tiers : Slice KernelPreferredTier) (j : ℕ) (v : KernelPreferredTierValuation) : Prop where
  eff_par_den : 0 < v.effective_par_per_share.den.val
  eff_par_eq : (v.effective_par_per_share.num.val : ℚ) / (v.effective_par_per_share.den.val : ℚ) =
    epTierEffParQ (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val
  call_cap_eq : v.call_cap_binding =
    epTierCallCapBinding (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val
  stated_claim_eq : v.stated_par_claim.val =
    (epTierAt tiers j).shares.val * (epTierAt tiers j).stated_par_per_share.val
  eff_claim_den : 0 < v.effective_par_claim.den.val
  eff_claim_eq : (v.effective_par_claim.num.val : ℚ) / (v.effective_par_claim.den.val : ℚ) =
    epTierEffClaimQ (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val
  residual_den : 0 < v.tier_residual_tangible_equity.den.val
  residual_eq : (v.tier_residual_tangible_equity.num.val : ℚ) /
      (v.tier_residual_tangible_equity.den.val : ℚ) =
    (input.net_tangible_assets_before_preferred.val : ℚ) -
      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val j
  bvps_den : 0 < v.tier_book_value_per_share.den.val
  bvps_eq : (v.tier_book_value_per_share.num.val : ℚ) / (v.tier_book_value_per_share.den.val : ℚ) =
    ((input.net_tangible_assets_before_preferred.val : ℚ) -
      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val j) /
      ((epTierAt tiers j).shares.val : ℚ)

private structure EpAccInv (input : KernelEffectiveParInput)
    (tiers : Slice KernelPreferredTier) (k : ℕ) (acc : EffectiveParAcc) : Prop where
  stated_eq : acc.total_stated_par.val = epStatedSum tiers k
  eff_scaled_eq : u256Val acc.total_eff_scaled =
    epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k
  res_eq : accVal acc.scaled_residual =
    input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
      (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℤ)
  val_len : acc.valuations.length = k
  val_ok : ∀ j, j < k →
    match acc.valuations.val[j]? with
    | none => False
    | some v => TierValuationOk input tiers j v

private theorem ep_step_preferred_tier_spec
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier) (k : ℕ)
    (acc : EffectiveParAcc) (tier : KernelPreferredTier)
    (hcn : 0 < input.cap_rate_num.val)
    (hk_len : k < tiers.length) (htier_len : tiers.length ≤ 16)
    (htier_eq : epTierAt tiers k = tier)
    (htier_shares : 0 < tier.shares.val)
    (hinv : EpAccInv input tiers k acc) :
    effective_par.step_preferred_tier acc tier input.cap_rate_num input.cap_rate_den ⦃ res =>
      match res with
      | core.result.Result.Err EffectiveParKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok next_acc => EpAccInv input tiers (k + 1) next_acc ⦄ := by
  unfold effective_par.step_preferred_tier
  apply ep_bind_wp (ep_compute_tier_effective_par_spec tier input.cap_rate_num input.cap_rate_den hcn)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some t =>
    rcases t with ⟨eff_par_scaled, eff_par_ps, call_cap_binding⟩
    rcases ho with ⟨heff_par_val, hccb_eq, heff_par_den, heff_par_q⟩
    apply ep_bind_wp (ep_checked_mul_wp tier.shares tier.stated_par_per_share); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some stated_par_claim =>
      dsimp only at ho1
      apply ep_bind_wp (ep_mul_u256_by_u128_spec eff_par_scaled tier.shares); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some eff_claim_scaled =>
        dsimp only at ho2
        have heff_claim_val : u256Val eff_claim_scaled =
            epTierEffClaimScaled tier input.cap_rate_num.val input.cap_rate_den.val := by
          unfold epTierEffClaimScaled; rw [ho2, heff_par_val]
        apply ep_bind_wp (reduce_u256_over_u128_spec eff_claim_scaled input.cap_rate_num)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨eff_claim_num, eff_claim_den⟩; dsimp only at ho3
          obtain ⟨_, hec_den_pos, _, hec_cross⟩ := ho3
          apply ep_bind_wp (reduce_signed_u256_over_u128_spec acc.scaled_residual.pos
            acc.scaled_residual.neg input.cap_rate_num)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨res_num, res_den⟩; dsimp only at ho4
            obtain ⟨_, hres_den_pos, _, hres_cross⟩ := ho4
            apply ep_bind_wp (ep_reduce_signed_u256_over_product_spec acc.scaled_residual.pos
              acc.scaled_residual.neg input.cap_rate_num tier.shares)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some tier_bvps =>
              dsimp only at ho5
              obtain ⟨_, _, hbvps_den_pos, hbvps_cross⟩ := ho5
              apply ep_bind_wp (ep_checked_add_wp acc.total_stated_par stated_par_claim)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some next_stated =>
                dsimp only at ho6
                apply ep_bind_wp (add_u256_spec acc.total_eff_scaled eff_claim_scaled)
                intro o7 ho7
                cases o7 with
                | none => simp only [WP.spec_ok]
                | some next_eff_scaled =>
                  dsimp only at ho7
                  apply ep_bind_wp (add_u256_spec acc.scaled_residual.neg eff_claim_scaled)
                  intro o8 ho8
                  cases o8 with
                  | none => simp only [WP.spec_ok]
                  | some next_res_neg =>
                    dsimp only at ho8
                    have husize : 32 ≤ Usize.max := by scalar_tac
                    have hval_lt : acc.valuations.length < Usize.max := by
                      have := hinv.val_len; omega
                    let new_v : KernelPreferredTierValuation :=
                      { effective_par_per_share := eff_par_ps,
                        call_cap_binding := call_cap_binding,
                        stated_par_claim := stated_par_claim,
                        effective_par_claim := { num := eff_claim_num, den := eff_claim_den },
                        tier_residual_tangible_equity := { num := res_num, den := res_den },
                        tier_book_value_per_share := tier_bvps }
                    apply ep_bind_wp (alloc.vec.Vec.push_spec acc.valuations new_v hval_lt)
                    intro v hv_eq
                    simp only [WP.spec_ok]
                    have hcn_q : (input.cap_rate_num.val : ℚ) ≠ 0 :=
                      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
                    have hsh_q : (tier.shares.val : ℚ) ≠ 0 :=
                      Nat.cast_ne_zero.mpr (Nat.ne_of_gt htier_shares)
                    have hnew_ok : TierValuationOk input tiers k new_v := by
                      refine
                        { eff_par_den := heff_par_den,
                          eff_par_eq := by rw [htier_eq]; exact heff_par_q,
                          call_cap_eq := by rw [htier_eq]; exact hccb_eq,
                          stated_claim_eq := by rw [htier_eq]; exact ho1,
                          eff_claim_den := hec_den_pos,
                          eff_claim_eq := ?_,
                          residual_den := hres_den_pos,
                          residual_eq := ?_,
                          bvps_den := hbvps_den_pos,
                          bvps_eq := ?_ }
                      · rw [htier_eq]; unfold epTierEffClaimQ
                        have hd_q : (eff_claim_den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hec_den_pos)
                        rw [div_eq_div_iff hd_q hcn_q]
                        have hcross' : eff_claim_num.val * input.cap_rate_num.val =
                            epTierEffClaimScaled tier input.cap_rate_num.val input.cap_rate_den.val *
                              eff_claim_den.val := by
                          rw [← heff_claim_val]; exact hec_cross
                        exact_mod_cast hcross'
                      · have hd_q : (res_den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hres_den_pos)
                        have hres_z : (u256Val acc.scaled_residual.pos : ℤ) -
                            (u256Val acc.scaled_residual.neg : ℤ) =
                            input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
                              (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℤ) :=
                          hinv.res_eq
                        rw [hres_z] at hres_cross
                        have hcross_q : (res_num.val : ℚ) * (input.cap_rate_num.val : ℚ) =
                            ((input.net_tangible_assets_before_preferred.val : ℚ) *
                              (input.cap_rate_num.val : ℚ) -
                              (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℚ)) *
                              (res_den.val : ℚ) := by
                          exact_mod_cast hres_cross
                        unfold epEffClaimSumQ
                        dsimp only [new_v]
                        field_simp [hd_q, hcn_q]; linarith
                      · rw [htier_eq]
                        have hd_q : (tier_bvps.den.val : ℚ) ≠ 0 :=
                          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hbvps_den_pos)
                        have hres_z : (u256Val acc.scaled_residual.pos : ℤ) -
                            (u256Val acc.scaled_residual.neg : ℤ) =
                            input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
                              (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℤ) :=
                          hinv.res_eq
                        rw [hres_z] at hbvps_cross
                        have hcross_q : (tier_bvps.num.val : ℚ) *
                            ((input.cap_rate_num.val : ℚ) * (tier.shares.val : ℚ)) =
                            ((input.net_tangible_assets_before_preferred.val : ℚ) *
                              (input.cap_rate_num.val : ℚ) -
                              (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℚ)) *
                              (tier_bvps.den.val : ℚ) := by
                          exact_mod_cast hbvps_cross
                        unfold epEffClaimSumQ
                        dsimp only [new_v]
                        field_simp [hd_q, hcn_q, hsh_q]; linarith
                    refine
                      { stated_eq := by
                          unfold epStatedSum; rw [htier_eq, ho6, hinv.stated_eq, ho1],
                        eff_scaled_eq := by
                          unfold epEffClaimScaledSum; rw [htier_eq, ho7, hinv.eff_scaled_eq, heff_claim_val],
                        res_eq := by
                          unfold accVal epEffClaimScaledSum; dsimp only
                          rw [htier_eq]
                          have hneg_z : (u256Val next_res_neg : ℤ) =
                              (u256Val acc.scaled_residual.neg : ℤ) +
                                (epTierEffClaimScaled tier input.cap_rate_num.val input.cap_rate_den.val : ℤ) := by
                            rw [← heff_claim_val]; exact_mod_cast ho8
                          have hres_old : (u256Val acc.scaled_residual.pos : ℤ) -
                              (u256Val acc.scaled_residual.neg : ℤ) =
                              input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
                                (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val k : ℤ) :=
                            hinv.res_eq
                          push_cast; linarith,
                        val_len := by
                          change v.val.length = k + 1
                          rw [hv_eq]; simp [hinv.val_len],
                        val_ok := ?_ }
                    intro j hj
                    rw [hv_eq]
                    have hlen_old : acc.valuations.val.length = k := hinv.val_len
                    by_cases hjk : j < k
                    · rw [List.getElem?_append_left (by omega)]
                      exact hinv.val_ok j hjk
                    · have hjeq : j = k := by omega
                      subst hjeq
                      rw [List.getElem?_append_right (by omega), hlen_old, Nat.sub_self]
                      simpa using hnew_ok

private theorem ep_accumulate_preferred_tiers_loop_aux
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (hcn : 0 < input.cap_rate_num.val) (htier_len : tiers.length ≤ 16)
    (hall_shares : ∀ j < tiers.length, 0 < (epTierAt tiers j).shares.val) :
    ∀ (rem : ℕ) (acc : EffectiveParAcc) (i : Std.Usize),
      i.val + rem = tiers.length →
      EpAccInv input tiers i.val acc →
      effective_par.accumulate_preferred_tiers_loop input.cap_rate_num input.cap_rate_den
        tiers acc i ⦃ res =>
          match res with
          | core.result.Result.Err EffectiveParKernelError.Overflow => True
          | core.result.Result.Err _ => False
          | core.result.Result.Ok final_acc => EpAccInv input tiers tiers.length final_acc ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro acc i hsum hinv
    unfold effective_par.accumulate_preferred_tiers_loop; rw [loop]; dsimp only
    have hnot : ¬(i < Slice.len tiers) := by
      have : (Slice.len tiers).val = tiers.length := by scalar_tac
      scalar_tac
    have hbody : effective_par.accumulate_preferred_tiers_loop.body input.cap_rate_num
        input.cap_rate_den tiers acc i = ok (done (core.result.Result.Ok acc)) := by
      unfold effective_par.accumulate_preferred_tiers_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody, WP.spec_ok]
    have hieq : i.val = tiers.length := by omega
    rwa [← hieq]
  | succ rem ih =>
    intro acc i hsum hinv
    unfold effective_par.accumulate_preferred_tiers_loop; rw [loop]; dsimp only
    have hlt_len : i.val < tiers.length := by omega
    have hlt : i < Slice.len tiers := by
      have : (Slice.len tiers).val = tiers.length := by scalar_tac
      scalar_tac
    have husize : 32 ≤ Usize.max := by scalar_tac
    have hbody_spec : effective_par.accumulate_preferred_tiers_loop.body input.cap_rate_num
        input.cap_rate_den tiers acc i ⦃ cf =>
          match cf with
          | done (core.result.Result.Err EffectiveParKernelError.Overflow) => True
          | done _ => False
          | cont (next_acc, i2) =>
              i2.val = i.val + 1 ∧ EpAccInv input tiers i2.val next_acc ⦄ := by
      unfold effective_par.accumulate_preferred_tiers_loop.body; simp only [hlt, ↓reduceIte]
      apply ep_bind_wp (ep_slice_index tiers i hlt_len); intro t ht_mem
      have ht_at : epTierAt tiers i.val = t := by unfold epTierAt; rw [ht_mem]; rfl
      have ht_sh : 0 < t.shares.val := by rw [← ht_at]; exact hall_shares i.val hlt_len
      apply ep_bind_wp (ep_step_preferred_tier_spec input tiers i.val acc t hcn hlt_len
        htier_len ht_at ht_sh hinv)
      intro r hr
      cases r with
      | Err err =>
        cases err with
        | Overflow =>
          apply ep_bind_wp (ep_try_err_wp EffectiveParKernelError.Overflow); intro cf hcf; rw [hcf]
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
        | EmptyTiers => exact False.elim hr
        | TooManyTiers => exact False.elim hr
        | ZeroCapRate => exact False.elim hr
        | ZeroCommonShares => exact False.elim hr
        | ZeroTierShares _ => exact False.elim hr
      | Ok next_acc =>
        apply ep_bind_wp (ep_try_ok_wp next_acc); intro cf hcf; rw [hcf]
        apply ep_bind_wp (ep_usize_add1_wp i (by omega)); intro i2 hi2
        simp only [WP.spec_ok]
        exact ⟨hi2, by rw [hi2]; exact hr⟩
    obtain ⟨cf, hbody_eq, hcf⟩ := WP.spec_imp_exists hbody_spec
    rw [hbody_eq]
    cases cf with
    | done r =>
      simp only [WP.spec_ok]
      cases r with
      | Ok _ => exact False.elim hcf
      | Err err =>
        cases err with
        | Overflow => trivial
        | EmptyTiers => exact False.elim hcf
        | TooManyTiers => exact False.elim hcf
        | ZeroCapRate => exact False.elim hcf
        | ZeroCommonShares => exact False.elim hcf
        | ZeroTierShares _ => exact False.elim hcf
    | cont st =>
      rcases st with ⟨next_acc, i2⟩; dsimp only
      have hrec := ih next_acc i2 (by omega) hcf.2
      unfold effective_par.accumulate_preferred_tiers_loop at hrec
      exact hrec

/-- Complete exact specification of a succeeded `evaluate_effective_par` audit. -/
structure EffectiveParOk (input : KernelEffectiveParInput)
    (tiers : Slice KernelPreferredTier) (a : KernelEffectiveParAudit) : Prop where
  tiers_pos : 0 < tiers.length
  tiers_bound : tiers.length ≤ 16
  cap_num_pos : 0 < input.cap_rate_num.val
  cap_den_pos : 0 < input.cap_rate_den.val
  common_pos : 0 < input.common_shares.val
  all_tier_shares_pos : ∀ j < tiers.length, 0 < (epTierAt tiers j).shares.val
  total_stated_eq : a.total_stated_par_claims.val = epStatedSum tiers tiers.length
  total_eff_den : 0 < a.total_effective_par_claims.den.val
  total_eff_eq : (a.total_effective_par_claims.num.val : ℚ) /
      (a.total_effective_par_claims.den.val : ℚ) =
    epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length
  stated_common_eq : a.stated_par_common_equity.val =
    input.net_tangible_assets_before_preferred.val - (a.total_stated_par_claims.val : ℤ)
  stated_bvps_den : 0 < a.stated_par_common_bvps.den.val
  stated_bvps_eq : (a.stated_par_common_bvps.num.val : ℚ) / (a.stated_par_common_bvps.den.val : ℚ) =
    (a.stated_par_common_equity.val : ℚ) / (input.common_shares.val : ℚ)
  eff_common_den : 0 < a.effective_par_common_equity.den.val
  eff_common_eq : (a.effective_par_common_equity.num.val : ℚ) /
      (a.effective_par_common_equity.den.val : ℚ) =
    (input.net_tangible_assets_before_preferred.val : ℚ) -
      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length
  eff_bvps_den : 0 < a.effective_par_common_bvps.den.val
  eff_bvps_eq : (a.effective_par_common_bvps.num.val : ℚ) / (a.effective_par_common_bvps.den.val : ℚ) =
    ((input.net_tangible_assets_before_preferred.val : ℚ) -
      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length) /
      (input.common_shares.val : ℚ)
  overstatement_den : 0 < a.common_equity_overstatement.den.val
  overstatement_eq : (a.common_equity_overstatement.num.val : ℚ) /
      (a.common_equity_overstatement.den.val : ℚ) =
    epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length -
      (a.total_stated_par_claims.val : ℚ)
  illusion_iff : a.nominal_equity_illusion = true ↔
    0 < a.stated_par_common_equity.val ∧
      (a.effective_par_common_equity.num.val : ℚ) /
        (a.effective_par_common_equity.den.val : ℚ) ≤ 0
  tiers_len : a.tiers.length = tiers.length
  tiers_ok : ∀ j < tiers.length,
    match a.tiers.val[j]? with
    | none => False
    | some v => TierValuationOk input tiers j v

private theorem ep_rat_sub_scaled_q {n a : ℤ} {d cn b : ℕ}
    (hd : 0 < d) (hcn : 0 < cn)
    (hcross : n * (cn : ℤ) = (a * (cn : ℤ) - (b : ℤ)) * (d : ℤ)) :
    (n : ℚ) / (d : ℚ) = (a : ℚ) - (b : ℚ) / (cn : ℚ) := by
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hcn_q : (cn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
  have hc : (n : ℚ) * (cn : ℚ) = ((a : ℚ) * (cn : ℚ) - (b : ℚ)) * (d : ℚ) := by exact_mod_cast hcross
  rw [eq_sub_iff_add_eq, div_add_div _ _ hd_q hcn_q, div_eq_iff (mul_ne_zero hd_q hcn_q)]
  linarith

private theorem ep_rat_sub_scaled_div_q {n a : ℤ} {d cn cs b : ℕ}
    (hd : 0 < d) (hcn : 0 < cn) (hcs : 0 < cs)
    (hcross : n * ((cn : ℤ) * (cs : ℤ)) = (a * (cn : ℤ) - (b : ℤ)) * (d : ℤ)) :
    (n : ℚ) / (d : ℚ) = ((a : ℚ) - (b : ℚ) / (cn : ℚ)) / (cs : ℚ) := by
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hcn_q : (cn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
  have hcs_q : (cs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcs)
  have hc : (n : ℚ) * ((cn : ℚ) * (cs : ℚ)) = ((a : ℚ) * (cn : ℚ) - (b : ℚ)) * (d : ℚ) := by
    exact_mod_cast hcross
  field_simp [hd_q, hcn_q, hcs_q]
  linarith

private theorem ep_rat_overstatement_q {n : ℤ} {d cn b s : ℕ}
    (hd : 0 < d) (hcn : 0 < cn)
    (hcross : n * (cn : ℤ) = ((b : ℤ) - (s : ℤ) * (cn : ℤ)) * (d : ℤ)) :
    (n : ℚ) / (d : ℚ) = (b : ℚ) / (cn : ℚ) - (s : ℚ) := by
  have hd_q : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hcn_q : (cn : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
  have hc : (n : ℚ) * (cn : ℚ) = ((b : ℚ) - (s : ℚ) * (cn : ℚ)) * (d : ℚ) := by exact_mod_cast hcross
  rw [eq_sub_iff_add_eq, div_add' _ _ _ hd_q, div_eq_div_iff hd_q hcn_q]
  linarith

private theorem ep_finalize_effective_par_audit_spec
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (acc : EffectiveParAcc)
    (htpos : 0 < tiers.length) (htbound : tiers.length ≤ 16)
    (hcn : 0 < input.cap_rate_num.val) (hcd : 0 < input.cap_rate_den.val)
    (hcs : 0 < input.common_shares.val)
    (hall_sh : ∀ j < tiers.length, 0 < (epTierAt tiers j).shares.val)
    (hinv : EpAccInv input tiers tiers.length acc) :
    effective_par.finalize_effective_par_audit input acc ⦃ res =>
      match res with
      | core.result.Result.Err EffectiveParKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok a => EffectiveParOk input tiers a ⦄ := by
  unfold effective_par.finalize_effective_par_audit
  have hcn_q : (input.cap_rate_num.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn)
  have hcs_q : (input.common_shares.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcs)
  apply ep_bind_wp (reduce_u256_over_u128_spec acc.total_eff_scaled input.cap_rate_num)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some p =>
    rcases p with ⟨tot_eff_num, tot_eff_den⟩; dsimp only at ho
    obtain ⟨_, hte_den_pos, _, hte_cross⟩ := ho
    apply ep_bind_wp (acc_add_i128_spec wide.SignedAcc256.ZERO
      input.net_tangible_assets_before_preferred)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some stated_acc0 =>
      dsimp only at ho1
      have hacc0 : accVal stated_acc0 = input.net_tangible_assets_before_preferred.val := by
        have hzero : accVal wide.SignedAcc256.ZERO = 0 := by
          simp [accVal, wide.SignedAcc256.ZERO, u256Val]
        linarith
      apply ep_bind_wp (add_u256_spec stated_acc0.neg { hi := 0#u128, lo := acc.total_stated_par })
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some stated_neg =>
        dsimp only at ho2
        have hst_diff : (u256Val stated_acc0.pos : ℤ) - (u256Val stated_neg : ℤ) =
            input.net_tangible_assets_before_preferred.val - (acc.total_stated_par.val : ℤ) := by
          have hlo : u256Val { hi := 0#u128, lo := acc.total_stated_par } = acc.total_stated_par.val := by
            unfold u256Val; simp
          have hneg_z : (u256Val stated_neg : ℤ) =
              (u256Val stated_acc0.neg : ℤ) + (acc.total_stated_par.val : ℤ) := by
            rw [← hlo]; exact_mod_cast ho2
          unfold accVal at hacc0; linarith
        apply ep_bind_wp (acc_to_i128_spec { stated_acc0 with neg := stated_neg })
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some stated_common =>
          dsimp only at ho3
          have hst_common_eq : stated_common.val =
              input.net_tangible_assets_before_preferred.val - (acc.total_stated_par.val : ℤ) := by
            unfold accVal at ho3; dsimp only at ho3; linarith
          apply ep_bind_wp (reduce_signed_u256_over_u128_spec stated_acc0.pos stated_neg
            input.common_shares)
          intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨st_bvps_n, st_bvps_d⟩; dsimp only at ho4
            obtain ⟨_, hsb_den_pos, _, hsb_cross⟩ := ho4
            apply ep_bind_wp (reduce_signed_u256_over_u128_spec acc.scaled_residual.pos
              acc.scaled_residual.neg input.cap_rate_num)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨eff_eq_n, eff_eq_d⟩; dsimp only at ho5
              obtain ⟨_, hee_den_pos, _, hee_cross⟩ := ho5
              apply ep_bind_wp (ep_reduce_signed_u256_over_product_spec acc.scaled_residual.pos
                acc.scaled_residual.neg input.cap_rate_num input.common_shares)
              intro o6 ho6
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some eff_bvps =>
                dsimp only at ho6
                obtain ⟨_, _, heb_den_pos, heb_cross⟩ := ho6
                apply ep_bind_wp (ep_mul_u128_wide_spec acc.total_stated_par input.cap_rate_num)
                intro tot_st_scaled htot_st_s
                apply ep_bind_wp (reduce_signed_u256_over_u128_spec acc.total_eff_scaled
                  tot_st_scaled input.cap_rate_num)
                intro o7 ho7
                cases o7 with
                | none => simp only [WP.spec_ok]
                | some p3 =>
                  rcases p3 with ⟨over_n, over_d⟩; dsimp only at ho7
                  obtain ⟨_, hov_den_pos, _, hov_cross⟩ := ho7
                  have hte_q : (tot_eff_num.val : ℚ) / (tot_eff_den.val : ℚ) =
                      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length := by
                    have hd_q : (tot_eff_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hte_den_pos)
                    unfold epEffClaimSumQ; rw [div_eq_div_iff hd_q hcn_q]
                    rw [hinv.eff_scaled_eq] at hte_cross; exact_mod_cast hte_cross
                  have hsb_q : (st_bvps_n.val : ℚ) / (st_bvps_d.val : ℚ) =
                      (stated_common.val : ℚ) / (input.common_shares.val : ℚ) := by
                    have hd_q : (st_bvps_d.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsb_den_pos)
                    rw [div_eq_div_iff hd_q hcs_q]
                    rw [hst_diff, ← hst_common_eq] at hsb_cross; exact_mod_cast hsb_cross
                  have hee_q : (eff_eq_n.val : ℚ) / (eff_eq_d.val : ℚ) =
                      (input.net_tangible_assets_before_preferred.val : ℚ) -
                        epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length := by
                    have hres_z : (u256Val acc.scaled_residual.pos : ℤ) - (u256Val acc.scaled_residual.neg : ℤ) =
                        input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
                          (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length : ℤ) :=
                      hinv.res_eq
                    rw [hres_z] at hee_cross
                    unfold epEffClaimSumQ
                    exact ep_rat_sub_scaled_q hee_den_pos hcn hee_cross
                  have heb_q : (eff_bvps.num.val : ℚ) / (eff_bvps.den.val : ℚ) =
                      ((input.net_tangible_assets_before_preferred.val : ℚ) -
                        epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length) /
                        (input.common_shares.val : ℚ) := by
                    have hres_z : (u256Val acc.scaled_residual.pos : ℤ) - (u256Val acc.scaled_residual.neg : ℤ) =
                        input.net_tangible_assets_before_preferred.val * (input.cap_rate_num.val : ℤ) -
                          (epEffClaimScaledSum tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length : ℤ) :=
                      hinv.res_eq
                    rw [hres_z] at heb_cross
                    unfold epEffClaimSumQ
                    exact ep_rat_sub_scaled_div_q heb_den_pos hcn hcs heb_cross
                  have hov_q : (over_n.val : ℚ) / (over_d.val : ℚ) =
                      epEffClaimSumQ tiers input.cap_rate_num.val input.cap_rate_den.val tiers.length -
                        (acc.total_stated_par.val : ℚ) := by
                    rw [hinv.eff_scaled_eq, htot_st_s] at hov_cross
                    push_cast at hov_cross
                    unfold epEffClaimSumQ
                    exact ep_rat_overstatement_q hov_den_pos hcn hov_cross
                  have hee_le0_iff : decide (eff_eq_n ≤ 0#i128) = true ↔
                      (eff_eq_n.val : ℚ) / (eff_eq_d.val : ℚ) ≤ 0 := by
                    have hd_pos_q : (0 : ℚ) < (eff_eq_d.val : ℚ) := Nat.cast_pos.mpr hee_den_pos
                    rw [decide_eq_true_eq, ep_i128_le_zero_iff, div_le_iff₀ hd_pos_q, zero_mul]
                    exact_mod_cast Iff.rfl
                  apply ep_ite_ok_wp
                  · intro hgt
                    dsimp only
                    have hgt_z : 0 < stated_common.val := (ep_i128_gt_zero_iff _).mp hgt
                    exact EffectiveParOk.mk
                      htpos htbound hcn hcd hcs hall_sh hinv.stated_eq
                      hte_den_pos hte_q hst_common_eq hsb_den_pos hsb_q
                      hee_den_pos hee_q heb_den_pos heb_q hov_den_pos hov_q
                      (by dsimp only; rw [hee_le0_iff]; exact ⟨fun h => ⟨hgt_z, h⟩, fun h => h.2⟩)
                      hinv.val_len hinv.val_ok
                  · intro hgt
                    dsimp only
                    have hle_z : stated_common.val ≤ 0 :=
                      Int.not_lt.mp (mt (ep_i128_gt_zero_iff stated_common).mpr hgt)
                    exact EffectiveParOk.mk
                      htpos htbound hcn hcd hcs hall_sh hinv.stated_eq
                      hte_den_pos hte_q hst_common_eq hsb_den_pos hsb_q
                      hee_den_pos hee_q heb_den_pos heb_q hov_den_pos hov_q
                      (by dsimp only; exact ⟨fun h => Bool.noConfusion h,
                        fun h => absurd h.1 (Int.not_lt.mpr hle_z)⟩)
                      hinv.val_len hinv.val_ok

/-! ### Top-level theorems -/

/-- Full functional and validation-precedence specification of `evaluate_effective_par`. -/
theorem evaluate_effective_par_spec
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier) :
    effective_par.evaluate_effective_par input tiers ⦃ res =>
      match res with
      | core.result.Result.Err EffectiveParKernelError.EmptyTiers =>
          tiers.length = 0
      | core.result.Result.Err EffectiveParKernelError.TooManyTiers =>
          16 < tiers.length
      | core.result.Result.Err EffectiveParKernelError.ZeroCapRate =>
          0 < tiers.length ∧ tiers.length ≤ 16 ∧
          (input.cap_rate_num.val = 0 ∨ input.cap_rate_den.val = 0)
      | core.result.Result.Err EffectiveParKernelError.ZeroCommonShares =>
          0 < tiers.length ∧ tiers.length ≤ 16 ∧
          0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
          input.common_shares.val = 0
      | core.result.Result.Err (EffectiveParKernelError.ZeroTierShares idx) =>
          0 < tiers.length ∧ tiers.length ≤ 16 ∧
          0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
          0 < input.common_shares.val ∧
          idx.val < tiers.length ∧
          (epTierAt tiers idx.val).shares.val = 0 ∧
          ∀ j < idx.val, 0 < (epTierAt tiers j).shares.val
      | core.result.Result.Err EffectiveParKernelError.Overflow =>
          0 < tiers.length ∧ tiers.length ≤ 16 ∧
          0 < input.cap_rate_num.val ∧ 0 < input.cap_rate_den.val ∧
          0 < input.common_shares.val ∧
          ∀ j < tiers.length, 0 < (epTierAt tiers j).shares.val
      | core.result.Result.Ok a => EffectiveParOk input tiers a ⦄ := by
  unfold effective_par.evaluate_effective_par
  have his_empty : core.slice.Slice.is_empty tiers ⦃ b => b = true ↔ tiers.length = 0 ⦄ := by
    step as ⟨b, hb⟩; simpa using hb
  apply ep_bind_wp his_empty; intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte, WP.spec_ok]
    exact hb.mp rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htpos : 0 < tiers.length := by
      have hne : tiers.length ≠ 0 := by intro h; exact Bool.noConfusion (hb.mpr h)
      omega
    have hmax_val : (effective_par.MAX_PREFERRED_TIERS : Std.Usize).val = 16 := by
      unfold effective_par.MAX_PREFERRED_TIERS; decide
    by_cases htoo : Slice.len tiers > effective_par.MAX_PREFERRED_TIERS
    · simp only [htoo, ↓reduceIte, WP.spec_ok]
      have hlen_eq : (Slice.len tiers).val = tiers.length := by scalar_tac
      have hgt : (effective_par.MAX_PREFERRED_TIERS : Std.Usize).val < (Slice.len tiers).val := by
        scalar_tac
      omega
    · simp only [htoo, ↓reduceIte]
      have htbound : tiers.length ≤ 16 := by
        have hlen_eq : (Slice.len tiers).val = tiers.length := by scalar_tac
        have hle : (Slice.len tiers).val ≤ (effective_par.MAX_PREFERRED_TIERS : Std.Usize).val := by
          scalar_tac
        omega
      by_cases hcn0 : input.cap_rate_num = 0#u128
      · rw [if_pos hcn0, WP.spec_ok]
        exact ⟨htpos, htbound, Or.inl (ep_u128_val_zero hcn0)⟩
      · rw [if_neg hcn0]
        have hcn : 0 < input.cap_rate_num.val := ep_u128_pos hcn0
        by_cases hcd0 : input.cap_rate_den = 0#u128
        · rw [if_pos hcd0, WP.spec_ok]
          exact ⟨htpos, htbound, Or.inr (ep_u128_val_zero hcd0)⟩
        · rw [if_neg hcd0]
          have hcd : 0 < input.cap_rate_den.val := ep_u128_pos hcd0
          by_cases hcs0 : input.common_shares = 0#u128
          · rw [if_pos hcs0, WP.spec_ok]
            exact ⟨htpos, htbound, hcn, hcd, ep_u128_val_zero hcs0⟩
          · rw [if_neg hcs0]
            have hcs : 0 < input.common_shares.val := ep_u128_pos hcs0
            have h0z : (0#usize : Std.Usize).val = 0 := by decide
            have hval_spec := ep_validate_preferred_tiers_loop_aux tiers htbound tiers.length
              0#usize (by omega) (by intro j hj; omega)
            apply ep_bind_wp hval_spec; intro r hr
            cases r with
            | Err err =>
              cases err with
              | ZeroTierShares idx =>
                apply ep_bind_wp (ep_try_err_wp (EffectiveParKernelError.ZeroTierShares idx))
                intro cf hcf; rw [hcf]
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                exact ⟨htpos, htbound, hcn, hcd, hcs, hr.1, hr.2.1, hr.2.2⟩
              | EmptyTiers => exact False.elim hr
              | TooManyTiers => exact False.elim hr
              | ZeroCapRate => exact False.elim hr
              | ZeroCommonShares => exact False.elim hr
              | Overflow => exact False.elim hr
            | Ok _ =>
              apply ep_bind_wp (ep_try_ok_wp ()); intro cf hcf; rw [hcf]
              have hacc_spec : effective_par.accumulate_preferred_tiers input tiers ⦃ r1 =>
                  match r1 with
                  | core.result.Result.Err EffectiveParKernelError.Overflow => True
                  | core.result.Result.Err _ => False
                  | core.result.Result.Ok final_acc =>
                      EpAccInv input tiers tiers.length final_acc ⦄ := by
                unfold effective_par.accumulate_preferred_tiers
                apply ep_bind_wp (ep_scale_i128_to_signed_acc_spec
                  input.net_tangible_assets_before_preferred input.cap_rate_num)
                intro sa hsa
                have h0z : (0#usize : Std.Usize).val = 0 := by decide
                have hinit : EpAccInv input tiers (0#usize : Std.Usize).val
                    { total_stated_par := 0#u128,
                      total_eff_scaled := { hi := 0#u128, lo := 0#u128 },
                      scaled_residual := sa,
                      valuations := alloc.vec.Vec.new KernelPreferredTierValuation } := by
                  rw [h0z]
                  refine
                    { stated_eq := by unfold epStatedSum; dsimp only; decide,
                      eff_scaled_eq := by unfold epEffClaimScaledSum; exact ep_u256_zero,
                      res_eq := by unfold epEffClaimScaledSum; simp [hsa],
                      val_len := rfl,
                      val_ok := by intro j hj; omega }
                exact ep_accumulate_preferred_tiers_loop_aux input tiers hcn htbound hr
                  tiers.length _ 0#usize (by omega) hinit
              apply ep_bind_wp hacc_spec; intro r1 hr1
              cases r1 with
              | Err err =>
                cases err with
                | Overflow =>
                  apply ep_bind_wp (ep_try_err_wp EffectiveParKernelError.Overflow)
                  intro cf1 hcf1; rw [hcf1]
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                  exact ⟨htpos, htbound, hcn, hcd, hcs, hr⟩
                | EmptyTiers => exact False.elim hr1
                | TooManyTiers => exact False.elim hr1
                | ZeroCapRate => exact False.elim hr1
                | ZeroCommonShares => exact False.elim hr1
                | ZeroTierShares _ => exact False.elim hr1
              | Ok final_acc =>
                apply ep_bind_wp (ep_try_ok_wp final_acc); intro cf1 hcf1; rw [hcf1]
                have hfin := ep_finalize_effective_par_audit_spec input tiers final_acc
                  htpos htbound hcn hcd hcs hr hr1
                obtain ⟨res, hres_eq, hres_prop⟩ := WP.spec_imp_exists hfin
                dsimp only; rw [hres_eq, WP.spec_ok]
                cases res with
                | Ok a => exact hres_prop
                | Err err =>
                  cases err with
                  | Overflow => exact ⟨htpos, htbound, hcn, hcd, hcs, hr⟩
                  | EmptyTiers => exact False.elim hres_prop
                  | TooManyTiers => exact False.elim hres_prop
                  | ZeroCapRate => exact False.elim hres_prop
                  | ZeroCommonShares => exact False.elim hres_prop
                  | ZeroTierShares _ => exact False.elim hres_prop

/-- Exact equity conservation: replacing stated-par preferred claims with effective-par
    claims preserves net tangible assets before preferred, and the reduction in common
    equity equals the exact excess of effective-par claims over stated-par claims. -/
theorem effective_par_equity_conservation
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a) :
    (a.stated_par_common_equity.val : ℚ) -
        (a.effective_par_common_equity.num.val : ℚ) / (a.effective_par_common_equity.den.val : ℚ) =
      (a.common_equity_overstatement.num.val : ℚ) / (a.common_equity_overstatement.den.val : ℚ) ∧
    (a.common_equity_overstatement.num.val : ℚ) / (a.common_equity_overstatement.den.val : ℚ) =
      (a.total_effective_par_claims.num.val : ℚ) / (a.total_effective_par_claims.den.val : ℚ) -
        (a.total_stated_par_claims.val : ℚ) ∧
    (a.effective_par_common_equity.num.val : ℚ) / (a.effective_par_common_equity.den.val : ℚ) +
        (a.total_effective_par_claims.num.val : ℚ) / (a.total_effective_par_claims.den.val : ℚ) =
      (input.net_tangible_assets_before_preferred.val : ℚ) := by
  have hst_q : (a.stated_par_common_equity.val : ℚ) =
      (input.net_tangible_assets_before_preferred.val : ℚ) - (a.total_stated_par_claims.val : ℚ) := by
    exact_mod_cast hok.stated_common_eq
  rw [hst_q, hok.eff_common_eq, hok.overstatement_eq, hok.total_eff_eq]
  refine ⟨by ring, rfl, by ring⟩

private theorem epEffClaimSumQ_mono (tiers : Slice KernelPreferredTier) (cn cd : ℕ) :
    ∀ k1 k2, k1 ≤ k2 → epEffClaimSumQ tiers cn cd k1 ≤ epEffClaimSumQ tiers cn cd k2 := by
  intro k1 k2 hle
  induction hle with
  | refl => exact le_refl _
  | @step m _ ih =>
    rw [epEffClaimSumQ_succ]
    have hnn : (0 : ℚ) ≤ epTierEffClaimQ (epTierAt tiers m) cn cd := by
      unfold epTierEffClaimQ; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith

/-- Senior preferred waterfall monotonicity: tier `0` sees full net tangible assets before
    preferred, each successive tier's residual tangible equity drops by exactly the prior
    tier's effective-par claim (and therefore never increases), and effective-par common
    equity is bounded above by every tier's residual tangible equity. -/
theorem effective_par_tier_waterfall_monotonicity
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a) :
    (∀ v0, a.tiers.val[0]? = some v0 →
      (v0.tier_residual_tangible_equity.num.val : ℚ) /
          (v0.tier_residual_tangible_equity.den.val : ℚ) =
        (input.net_tangible_assets_before_preferred.val : ℚ)) ∧
    (∀ j v1 v2, j + 1 < tiers.length →
      a.tiers.val[j]? = some v1 → a.tiers.val[j + 1]? = some v2 →
      (v2.tier_residual_tangible_equity.num.val : ℚ) /
          (v2.tier_residual_tangible_equity.den.val : ℚ) =
        (v1.tier_residual_tangible_equity.num.val : ℚ) /
            (v1.tier_residual_tangible_equity.den.val : ℚ) -
          (v1.effective_par_claim.num.val : ℚ) / (v1.effective_par_claim.den.val : ℚ) ∧
      (v2.tier_residual_tangible_equity.num.val : ℚ) /
          (v2.tier_residual_tangible_equity.den.val : ℚ) ≤
        (v1.tier_residual_tangible_equity.num.val : ℚ) /
            (v1.tier_residual_tangible_equity.den.val : ℚ)) ∧
    (∀ j v, j < tiers.length → a.tiers.val[j]? = some v →
      (a.effective_par_common_equity.num.val : ℚ) / (a.effective_par_common_equity.den.val : ℚ) ≤
        (v.tier_residual_tangible_equity.num.val : ℚ) /
            (v.tier_residual_tangible_equity.den.val : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v0 hv0
    have h0 := hok.tiers_ok 0 hok.tiers_pos
    rw [hv0] at h0
    rw [h0.residual_eq]
    unfold epEffClaimSumQ epEffClaimScaledSum
    simp
  · intro j v1 v2 hlt hv1 hv2
    have h1 := hok.tiers_ok j (by omega)
    have h2 := hok.tiers_ok (j + 1) hlt
    rw [hv1] at h1; rw [hv2] at h2
    have hstep : (v2.tier_residual_tangible_equity.num.val : ℚ) /
        (v2.tier_residual_tangible_equity.den.val : ℚ) =
        (v1.tier_residual_tangible_equity.num.val : ℚ) /
          (v1.tier_residual_tangible_equity.den.val : ℚ) -
        (v1.effective_par_claim.num.val : ℚ) / (v1.effective_par_claim.den.val : ℚ) := by
      rw [h1.residual_eq, h2.residual_eq, h1.eff_claim_eq, epEffClaimSumQ_succ]; ring
    have hnn : (0 : ℚ) ≤ (v1.effective_par_claim.num.val : ℚ) / (v1.effective_par_claim.den.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact ⟨hstep, by linarith⟩
  · intro j v hj hv
    have hj_ok := hok.tiers_ok j hj
    rw [hv] at hj_ok
    rw [hok.eff_common_eq, hj_ok.residual_eq]
    have hmono := epEffClaimSumQ_mono tiers input.cap_rate_num.val input.cap_rate_den.val
      j tiers.length (Nat.le_of_lt hj)
    linarith

private theorem ep_overstatement_prefix_nonneg (tiers : Slice KernelPreferredTier) (cn cd : ℕ) :
    ∀ k, (∀ j < k, ((epTierAt tiers j).stated_par_per_share.val : ℚ) ≤
        epTierEffParQ (epTierAt tiers j) cn cd) →
      (epStatedSum tiers k : ℚ) ≤ epEffClaimSumQ tiers cn cd k := by
  intro k
  induction k with
  | zero =>
    intro _; unfold epStatedSum epEffClaimSumQ epEffClaimScaledSum; simp
  | succ k ih =>
    intro hall
    have hprev := ih (fun j hj => hall j (by omega))
    have hcur := hall k (Nat.lt_succ_self k)
    have hsh_nn : (0 : ℚ) ≤ ((epTierAt tiers k).shares.val : ℚ) := Nat.cast_nonneg _
    have hclaim_le : ((epTierAt tiers k).shares.val : ℚ) *
        ((epTierAt tiers k).stated_par_per_share.val : ℚ) ≤
        epTierEffClaimQ (epTierAt tiers k) cn cd := by
      have hrew : epTierEffClaimQ (epTierAt tiers k) cn cd =
          ((epTierAt tiers k).shares.val : ℚ) * epTierEffParQ (epTierAt tiers k) cn cd := by
        unfold epTierEffClaimQ epTierEffClaimScaled epTierEffParQ
        push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hcur hsh_nn
    unfold epStatedSum; rw [epEffClaimSumQ_succ]; push_cast; linarith

private theorem ep_overstatement_prefix_strict (tiers : Slice KernelPreferredTier) (cn cd : ℕ) :
    ∀ k, (∀ j < k, 0 < (epTierAt tiers j).shares.val) →
      (∀ j < k, ((epTierAt tiers j).stated_par_per_share.val : ℚ) ≤
        epTierEffParQ (epTierAt tiers j) cn cd) →
      (∃ j < k, ((epTierAt tiers j).stated_par_per_share.val : ℚ) <
        epTierEffParQ (epTierAt tiers j) cn cd) →
      (epStatedSum tiers k : ℚ) < epEffClaimSumQ tiers cn cd k := by
  intro k
  induction k with
  | zero => intro _ _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hsh hall ⟨j0, hj0, hstr⟩
    have hcur_le : ((epTierAt tiers k).shares.val : ℚ) *
        ((epTierAt tiers k).stated_par_per_share.val : ℚ) ≤
        epTierEffClaimQ (epTierAt tiers k) cn cd := by
      have hrew : epTierEffClaimQ (epTierAt tiers k) cn cd =
          ((epTierAt tiers k).shares.val : ℚ) * epTierEffParQ (epTierAt tiers k) cn cd := by
        unfold epTierEffClaimQ epTierEffClaimScaled epTierEffParQ; push_cast; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hall k (Nat.lt_succ_self k)) (Nat.cast_nonneg _)
    by_cases hjk : j0 < k
    · have hprev := ih (fun j hj => hsh j (by omega)) (fun j hj => hall j (by omega)) ⟨j0, hjk, hstr⟩
      unfold epStatedSum; rw [epEffClaimSumQ_succ]; push_cast; linarith
    · have hjeq : j0 = k := by omega
      subst hjeq
      have hprev := ep_overstatement_prefix_nonneg tiers cn cd j0 (fun j hj => hall j (by omega))
      have hsh_pos : (0 : ℚ) < ((epTierAt tiers j0).shares.val : ℚ) :=
        Nat.cast_pos.mpr (hsh j0 (Nat.lt_succ_self j0))
      have hcur_lt : ((epTierAt tiers j0).shares.val : ℚ) *
          ((epTierAt tiers j0).stated_par_per_share.val : ℚ) <
          epTierEffClaimQ (epTierAt tiers j0) cn cd := by
        have hrew : epTierEffClaimQ (epTierAt tiers j0) cn cd =
            ((epTierAt tiers j0).shares.val : ℚ) * epTierEffParQ (epTierAt tiers j0) cn cd := by
          unfold epTierEffClaimQ epTierEffClaimScaled epTierEffParQ; push_cast; ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left hstr hsh_pos
      unfold epStatedSum; rw [epEffClaimSumQ_succ]; push_cast; linarith

/-- Island Creek Coal overstatement law (Ch. 42, pp. 550-551): whenever every preferred
    tier's effective par is at least its stated par and at least one tier carries a
    low-par understatement (effective par strictly above stated par), common equity is
    strictly overstated on a stated-par basis and effective-par common BVPS is strictly
    below stated-par common BVPS. -/
theorem effective_par_island_creek_overstatement_law
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a)
    (hall : ∀ j < tiers.length,
      ((epTierAt tiers j).stated_par_per_share.val : ℚ) ≤
        epTierEffParQ (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val)
    (hex : ∃ j < tiers.length,
      ((epTierAt tiers j).stated_par_per_share.val : ℚ) <
        epTierEffParQ (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val) :
    0 < (a.common_equity_overstatement.num.val : ℚ) / (a.common_equity_overstatement.den.val : ℚ) ∧
    (a.effective_par_common_equity.num.val : ℚ) / (a.effective_par_common_equity.den.val : ℚ) <
      (a.stated_par_common_equity.val : ℚ) ∧
    (a.effective_par_common_bvps.num.val : ℚ) / (a.effective_par_common_bvps.den.val : ℚ) <
      (a.stated_par_common_bvps.num.val : ℚ) / (a.stated_par_common_bvps.den.val : ℚ) := by
  have hlt := ep_overstatement_prefix_strict tiers input.cap_rate_num.val input.cap_rate_den.val
    tiers.length hok.all_tier_shares_pos hall hex
  have hst_q : (a.stated_par_common_equity.val : ℚ) =
      (input.net_tangible_assets_before_preferred.val : ℚ) - (a.total_stated_par_claims.val : ℚ) := by
    exact_mod_cast hok.stated_common_eq
  have hcs_pos : (0 : ℚ) < (input.common_shares.val : ℚ) := Nat.cast_pos.mpr hok.common_pos
  have hover_pos : 0 < (a.common_equity_overstatement.num.val : ℚ) /
      (a.common_equity_overstatement.den.val : ℚ) := by
    rw [hok.overstatement_eq, hok.total_stated_eq]; linarith
  have heq_lt : (a.effective_par_common_equity.num.val : ℚ) /
      (a.effective_par_common_equity.den.val : ℚ) < (a.stated_par_common_equity.val : ℚ) := by
    rw [hok.eff_common_eq, hst_q, hok.total_stated_eq]; linarith
  refine ⟨hover_pos, heq_lt, ?_⟩
  rw [hok.eff_bvps_eq, hok.stated_bvps_eq]
  exact div_lt_div_of_pos_right (by rw [← hok.eff_common_eq]; exact heq_lt) hcs_pos

/-- Tubize Chatillon nominal equity wipeout law (Ch. 42, pp. 551-552): the nominal
    equity illusion flag holds iff stated-par common equity is strictly positive while
    effective-par common equity is non-positive, which implies strictly positive common
    equity overstatement and effective-par common BVPS at most zero while stated-par
    common BVPS is strictly positive. -/
theorem effective_par_tubize_chatillon_wipeout_law
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a) :
    (a.nominal_equity_illusion = true ↔
      0 < a.stated_par_common_equity.val ∧
        (a.effective_par_common_equity.num.val : ℚ) /
          (a.effective_par_common_equity.den.val : ℚ) ≤ 0) ∧
    (a.nominal_equity_illusion = true →
      0 < (a.common_equity_overstatement.num.val : ℚ) / (a.common_equity_overstatement.den.val : ℚ) ∧
      (a.effective_par_common_bvps.num.val : ℚ) / (a.effective_par_common_bvps.den.val : ℚ) ≤ 0 ∧
      0 < (a.stated_par_common_bvps.num.val : ℚ) / (a.stated_par_common_bvps.den.val : ℚ)) := by
  refine ⟨hok.illusion_iff, ?_⟩
  intro hill
  obtain ⟨hst_pos, heff_le0⟩ := hok.illusion_iff.mp hill
  have hcons := (effective_par_equity_conservation input tiers a hok).1
  have hst_pos_q : (0 : ℚ) < (a.stated_par_common_equity.val : ℚ) := Int.cast_pos.mpr hst_pos
  have hcs_pos_q : (0 : ℚ) < (input.common_shares.val : ℚ) := Nat.cast_pos.mpr hok.common_pos
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hok.eff_bvps_eq, ← hok.eff_common_eq]
    exact div_nonpos_of_nonpos_of_nonneg heff_le0 (le_of_lt hcs_pos_q)
  · rw [hok.stated_bvps_eq]
    exact div_pos hst_pos_q hcs_pos_q

/-- Call-price cap dominance law: a preferred tier's `call_cap_binding` flag is true iff
    it carries a call price strictly below `annual_dividend / cap_rate`; effective par
    per share is always bounded above by `annual_dividend / cap_rate + arrears`, and is
    strictly lower iff the call cap binds. -/
theorem effective_par_call_cap_dominance_law
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a)
    (j : ℕ) (hj : j < tiers.length) (v : KernelPreferredTierValuation)
    (hv : a.tiers.val[j]? = some v) :
    (v.call_cap_binding = true ↔
      ∃ c, (epTierAt tiers j).call_price_per_share = some c ∧
        (c.val : ℚ) < ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) *
          (input.cap_rate_den.val : ℚ) / (input.cap_rate_num.val : ℚ)) ∧
    (v.effective_par_per_share.num.val : ℚ) / (v.effective_par_per_share.den.val : ℚ) ≤
      ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) *
        (input.cap_rate_den.val : ℚ) / (input.cap_rate_num.val : ℚ) +
        ((epTierAt tiers j).cumulative_arrears_per_share.val : ℚ) ∧
    ((v.effective_par_per_share.num.val : ℚ) / (v.effective_par_per_share.den.val : ℚ) <
      ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) *
        (input.cap_rate_den.val : ℚ) / (input.cap_rate_num.val : ℚ) +
        ((epTierAt tiers j).cumulative_arrears_per_share.val : ℚ) ↔
      v.call_cap_binding = true) := by
  have hj_ok := hok.tiers_ok j hj
  rw [hv] at hj_ok
  have hcn_pos : (0 : ℚ) < (input.cap_rate_num.val : ℚ) := Nat.cast_pos.mpr hok.cap_num_pos
  have hcn_ne : (input.cap_rate_num.val : ℚ) ≠ 0 := ne_of_gt hcn_pos
  have heff_split : (v.effective_par_per_share.num.val : ℚ) / (v.effective_par_per_share.den.val : ℚ) =
      (epTierBaseScaled (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val : ℚ) /
        (input.cap_rate_num.val : ℚ) +
      ((epTierAt tiers j).cumulative_arrears_per_share.val : ℚ) := by
    rw [hj_ok.eff_par_eq]; unfold epTierEffParQ epTierEffParScaled
    push_cast; field_simp [hcn_ne]
  have hbase_le : epTierBaseScaled (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val ≤
      (epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val := by
    unfold epTierBaseScaled
    cases (epTierAt tiers j).call_price_per_share with
    | none => exact le_refl _
    | some c => exact Nat.min_le_right _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hj_ok.call_cap_eq]; unfold epTierCallCapBinding
    cases hcall : (epTierAt tiers j).call_price_per_share with
    | none => simp
    | some c =>
      simp only [decide_eq_true_eq, Option.some.injEq, exists_eq_left']
      rw [lt_div_iff₀ hcn_pos]
      exact_mod_cast Iff.rfl
  · rw [heff_split]
    have hq : (epTierBaseScaled (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val : ℚ) ≤
        ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) * (input.cap_rate_den.val : ℚ) := by
      exact_mod_cast hbase_le
    have := div_le_div_of_nonneg_right hq (le_of_lt hcn_pos)
    linarith
  · rw [heff_split, hj_ok.call_cap_eq]
    unfold epTierBaseScaled epTierCallCapBinding
    cases hcall : (epTierAt tiers j).call_price_per_share with
    | none => simp
    | some c =>
      simp only [decide_eq_true_eq]
      have hdiv_lt :
          ((min (c.val * input.cap_rate_num.val)
              ((epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val) : ℕ) : ℚ) /
            (input.cap_rate_num.val : ℚ) <
          ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) *
            (input.cap_rate_den.val : ℚ) / (input.cap_rate_num.val : ℚ) ↔
          c.val * input.cap_rate_num.val <
            (epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val := by
        rw [div_lt_div_iff_of_pos_right hcn_pos]
        have hcast : ((min (c.val * input.cap_rate_num.val)
            ((epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val) : ℕ) : ℚ) <
            (((epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val : ℕ) : ℚ) ↔
            min (c.val * input.cap_rate_num.val)
              ((epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val) <
            (epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val :=
          Nat.cast_lt
        have hpush : ((epTierAt tiers j).annual_dividend_per_share.val : ℚ) *
            (input.cap_rate_den.val : ℚ) =
            (((epTierAt tiers j).annual_dividend_per_share.val * input.cap_rate_den.val : ℕ) : ℚ) := by
          push_cast; rfl
        rw [hpush, hcast, min_lt_iff]
        simp
      constructor
      · intro h; exact hdiv_lt.mp (by linarith)
      · intro h; have := hdiv_lt.mpr h; linarith

private theorem ep_tier_eff_par_mono (t1 t2 : KernelPreferredTier) (cn1 cd1 cn2 cd2 : ℕ)
    (hcn1 : 0 < cn1) (hcn2 : 0 < cn2)
    (hdiv : t1.annual_dividend_per_share = t2.annual_dividend_per_share)
    (hcall : t1.call_price_per_share = t2.call_price_per_share)
    (harr : t1.cumulative_arrears_per_share.val ≤ t2.cumulative_arrears_per_share.val)
    (hrate : (cn2 : ℚ) / (cd2 : ℚ) ≤ (cn1 : ℚ) / (cd1 : ℚ))
    (hcd1 : 0 < cd1) (hcd2 : 0 < cd2) :
    epTierEffParQ t1 cn1 cd1 ≤ epTierEffParQ t2 cn2 cd2 := by
  have hcn1_pos : (0 : ℚ) < (cn1 : ℚ) := Nat.cast_pos.mpr hcn1
  have hcn2_pos : (0 : ℚ) < (cn2 : ℚ) := Nat.cast_pos.mpr hcn2
  have hcd1_pos : (0 : ℚ) < (cd1 : ℚ) := Nat.cast_pos.mpr hcd1
  have hcd2_pos : (0 : ℚ) < (cd2 : ℚ) := Nat.cast_pos.mpr hcd2
  have hinv_le : (cd1 : ℚ) / (cn1 : ℚ) ≤ (cd2 : ℚ) / (cn2 : ℚ) := by
    rw [div_le_div_iff₀ hcn1_pos hcn2_pos]
    rw [div_le_div_iff₀ hcd2_pos hcd1_pos] at hrate
    linarith
  have hdiv_le : (t1.annual_dividend_per_share.val : ℚ) * ((cd1 : ℚ) / (cn1 : ℚ)) ≤
      (t2.annual_dividend_per_share.val : ℚ) * ((cd2 : ℚ) / (cn2 : ℚ)) := by
    rw [hdiv]; exact mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
  have hrew : ∀ (t : KernelPreferredTier) (cn cd : ℕ), 0 < cn →
      epTierEffParQ t cn cd =
        (match t.call_price_per_share with
         | none => (t.annual_dividend_per_share.val : ℚ) * ((cd : ℚ) / (cn : ℚ))
         | some c => min (c.val : ℚ) ((t.annual_dividend_per_share.val : ℚ) * ((cd : ℚ) / (cn : ℚ)))) +
        (t.cumulative_arrears_per_share.val : ℚ) := by
    intro t cn cd hpos
    have hpos_q : (0 : ℚ) < (cn : ℚ) := Nat.cast_pos.mpr hpos
    have hne_q : (cn : ℚ) ≠ 0 := ne_of_gt hpos_q
    unfold epTierEffParQ epTierEffParScaled epTierBaseScaled
    cases t.call_price_per_share with
    | none => push_cast; field_simp [hne_q]
    | some c =>
      rw [Nat.cast_add, add_div, Nat.cast_mul, mul_div_cancel_right₀ _ hne_q]
      congr 1; dsimp only
      by_cases hle : c.val * cn ≤ t.annual_dividend_per_share.val * cd
      · rw [min_eq_left hle]
        have hq : (c.val : ℚ) ≤ (t.annual_dividend_per_share.val : ℚ) * ((cd : ℚ) / (cn : ℚ)) := by
          have : (c.val : ℚ) * (cn : ℚ) ≤ (t.annual_dividend_per_share.val : ℚ) * (cd : ℚ) := by
            exact_mod_cast hle
          rw [mul_div_assoc', le_div_iff₀ hpos_q]; exact this
        rw [min_eq_left hq]; push_cast; field_simp [hne_q]
      · have hge : t.annual_dividend_per_share.val * cd ≤ c.val * cn := by omega
        rw [min_eq_right hge]
        have hq : (t.annual_dividend_per_share.val : ℚ) * ((cd : ℚ) / (cn : ℚ)) ≤ (c.val : ℚ) := by
          have : (t.annual_dividend_per_share.val : ℚ) * (cd : ℚ) ≤ (c.val : ℚ) * (cn : ℚ) := by
            exact_mod_cast hge
          rw [mul_div_assoc', div_le_iff₀ hpos_q]; exact this
        rw [min_eq_right hq]; push_cast; field_simp [hne_q]
  rw [hrew t1 cn1 cd1 hcn1, hrew t2 cn2 cd2 hcn2, hcall]
  have harr_q : (t1.cumulative_arrears_per_share.val : ℚ) ≤ (t2.cumulative_arrears_per_share.val : ℚ) :=
    Nat.cast_le.mpr harr
  cases t2.call_price_per_share with
  | none => linarith
  | some c =>
    have hmin : min (c.val : ℚ) ((t1.annual_dividend_per_share.val : ℚ) * ((cd1 : ℚ) / (cn1 : ℚ))) ≤
        min (c.val : ℚ) ((t2.annual_dividend_per_share.val : ℚ) * ((cd2 : ℚ) / (cn2 : ℚ))) :=
      min_le_min (le_refl _) hdiv_le
    linarith

private theorem ep_eff_sum_mono
    (tiers1 tiers2 : Slice KernelPreferredTier) (cn1 cd1 cn2 cd2 : ℕ)
    (hcn1 : 0 < cn1) (hcd1 : 0 < cd1) (hcn2 : 0 < cn2) (hcd2 : 0 < cd2)
    (hrate : (cn2 : ℚ) / (cd2 : ℚ) ≤ (cn1 : ℚ) / (cd1 : ℚ)) :
    ∀ k, (∀ j < k,
        (epTierAt tiers1 j).shares = (epTierAt tiers2 j).shares ∧
        (epTierAt tiers1 j).annual_dividend_per_share = (epTierAt tiers2 j).annual_dividend_per_share ∧
        (epTierAt tiers1 j).call_price_per_share = (epTierAt tiers2 j).call_price_per_share ∧
        (epTierAt tiers1 j).cumulative_arrears_per_share.val ≤
          (epTierAt tiers2 j).cumulative_arrears_per_share.val) →
      epEffClaimSumQ tiers1 cn1 cd1 k ≤ epEffClaimSumQ tiers2 cn2 cd2 k := by
  intro k
  induction k with
  | zero => intro _; unfold epEffClaimSumQ epEffClaimScaledSum; simp
  | succ k ih =>
    intro hall
    have hprev := ih (fun j hj => hall j (by omega))
    obtain ⟨hsh, hdiv, hcall, harr⟩ := hall k (Nat.lt_succ_self k)
    have hpar := ep_tier_eff_par_mono (epTierAt tiers1 k) (epTierAt tiers2 k)
      cn1 cd1 cn2 cd2 hcn1 hcn2 hdiv hcall harr hrate hcd1 hcd2
    have hclaim : epTierEffClaimQ (epTierAt tiers1 k) cn1 cd1 ≤
        epTierEffClaimQ (epTierAt tiers2 k) cn2 cd2 := by
      unfold epTierEffParQ at hpar
      unfold epTierEffClaimQ epTierEffClaimScaled
      rw [hsh]; push_cast
      have h1 : (epTierEffParScaled (epTierAt tiers1 k) cn1 cd1 : ℚ) *
          ((epTierAt tiers2 k).shares.val : ℚ) / (cn1 : ℚ) =
          ((epTierAt tiers2 k).shares.val : ℚ) *
            ((epTierEffParScaled (epTierAt tiers1 k) cn1 cd1 : ℚ) / (cn1 : ℚ)) := by ring
      have h2 : (epTierEffParScaled (epTierAt tiers2 k) cn2 cd2 : ℚ) *
          ((epTierAt tiers2 k).shares.val : ℚ) / (cn2 : ℚ) =
          ((epTierAt tiers2 k).shares.val : ℚ) *
            ((epTierEffParScaled (epTierAt tiers2 k) cn2 cd2 : ℚ) / (cn2 : ℚ)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hpar (Nat.cast_nonneg _)
    rw [epEffClaimSumQ_succ, epEffClaimSumQ_succ]; linarith

/-- Monotonicity in capitalization rate and cumulative arrears: lowering the
    capitalization rate (`cap_rate_2 ≤ cap_rate_1`) and/or raising cumulative dividend
    arrears per share (holding shares, dividends, call prices, and net tangible assets
    fixed) increases total effective-par claims and reduces effective-par common equity
    and effective-par common BVPS. -/
theorem effective_par_cap_rate_and_arrears_monotonicity
    (in1 in2 : KernelEffectiveParInput)
    (tiers1 tiers2 : Slice KernelPreferredTier)
    (a1 a2 : KernelEffectiveParAudit)
    (hok1 : EffectiveParOk in1 tiers1 a1) (hok2 : EffectiveParOk in2 tiers2 a2)
    (hnta : in1.net_tangible_assets_before_preferred = in2.net_tangible_assets_before_preferred)
    (hcs : in1.common_shares = in2.common_shares)
    (hlen : tiers1.length = tiers2.length)
    (hrate : (in2.cap_rate_num.val : ℚ) / (in2.cap_rate_den.val : ℚ) ≤
      (in1.cap_rate_num.val : ℚ) / (in1.cap_rate_den.val : ℚ))
    (htiers : ∀ j < tiers1.length,
      (epTierAt tiers1 j).shares = (epTierAt tiers2 j).shares ∧
      (epTierAt tiers1 j).annual_dividend_per_share = (epTierAt tiers2 j).annual_dividend_per_share ∧
      (epTierAt tiers1 j).call_price_per_share = (epTierAt tiers2 j).call_price_per_share ∧
      (epTierAt tiers1 j).cumulative_arrears_per_share.val ≤
        (epTierAt tiers2 j).cumulative_arrears_per_share.val) :
    (a1.total_effective_par_claims.num.val : ℚ) / (a1.total_effective_par_claims.den.val : ℚ) ≤
      (a2.total_effective_par_claims.num.val : ℚ) / (a2.total_effective_par_claims.den.val : ℚ) ∧
    (a2.effective_par_common_equity.num.val : ℚ) / (a2.effective_par_common_equity.den.val : ℚ) ≤
      (a1.effective_par_common_equity.num.val : ℚ) / (a1.effective_par_common_equity.den.val : ℚ) ∧
    (a2.effective_par_common_bvps.num.val : ℚ) / (a2.effective_par_common_bvps.den.val : ℚ) ≤
      (a1.effective_par_common_bvps.num.val : ℚ) / (a1.effective_par_common_bvps.den.val : ℚ) := by
  have hsum := ep_eff_sum_mono tiers1 tiers2 in1.cap_rate_num.val in1.cap_rate_den.val
    in2.cap_rate_num.val in2.cap_rate_den.val hok1.cap_num_pos hok1.cap_den_pos
    hok2.cap_num_pos hok2.cap_den_pos hrate tiers1.length htiers
  have hcs_pos : (0 : ℚ) < (in1.common_shares.val : ℚ) := Nat.cast_pos.mpr hok1.common_pos
  have heff_le : (a2.effective_par_common_equity.num.val : ℚ) /
      (a2.effective_par_common_equity.den.val : ℚ) ≤
      (a1.effective_par_common_equity.num.val : ℚ) /
      (a1.effective_par_common_equity.den.val : ℚ) := by
    rw [hok1.eff_common_eq, hok2.eff_common_eq, hnta, ← hlen]; linarith
  refine ⟨by rw [hok1.total_eff_eq, hok2.total_eff_eq, ← hlen]; exact hsum, heff_le, ?_⟩
  rw [hok1.eff_bvps_eq, hok2.eff_bvps_eq, ← hcs, ← hok1.eff_common_eq, ← hok2.eff_common_eq]
  exact div_le_div_of_nonneg_right heff_le (le_of_lt hcs_pos)

private theorem ep_exact_match_prefix (tiers : Slice KernelPreferredTier) (cn cd : ℕ) :
    ∀ k, (∀ j < k, epTierEffParQ (epTierAt tiers j) cn cd =
        ((epTierAt tiers j).stated_par_per_share.val : ℚ)) →
      epEffClaimSumQ tiers cn cd k = (epStatedSum tiers k : ℚ) := by
  intro k
  induction k with
  | zero => intro _; unfold epEffClaimSumQ epEffClaimScaledSum epStatedSum; simp
  | succ k ih =>
    intro hall
    have hprev := ih (fun j hj => hall j (by omega))
    have hcur := hall k (Nat.lt_succ_self k)
    have hclaim : epTierEffClaimQ (epTierAt tiers k) cn cd =
        ((epTierAt tiers k).shares.val : ℚ) * ((epTierAt tiers k).stated_par_per_share.val : ℚ) := by
      have hrew : epTierEffClaimQ (epTierAt tiers k) cn cd =
          ((epTierAt tiers k).shares.val : ℚ) * epTierEffParQ (epTierAt tiers k) cn cd := by
        unfold epTierEffClaimQ epTierEffClaimScaled epTierEffParQ; push_cast; ring
      rw [hrew, hcur]
    unfold epStatedSum; rw [epEffClaimSumQ_succ, hprev, hclaim]; push_cast; rfl

/-- Exact par-match identity: when every preferred tier's effective par equals its
    stated par, total effective-par claims match total stated-par claims, common equity
    overstatement vanishes, effective-par common equity and BVPS equal their stated-par
    counterparts, and `nominal_equity_illusion` is false. -/
theorem effective_par_exact_par_match_identity
    (input : KernelEffectiveParInput) (tiers : Slice KernelPreferredTier)
    (a : KernelEffectiveParAudit) (hok : EffectiveParOk input tiers a)
    (hmatch : ∀ j < tiers.length,
      epTierEffParQ (epTierAt tiers j) input.cap_rate_num.val input.cap_rate_den.val =
        ((epTierAt tiers j).stated_par_per_share.val : ℚ)) :
    (a.total_effective_par_claims.num.val : ℚ) / (a.total_effective_par_claims.den.val : ℚ) =
      (a.total_stated_par_claims.val : ℚ) ∧
    (a.common_equity_overstatement.num.val : ℚ) / (a.common_equity_overstatement.den.val : ℚ) = 0 ∧
    (a.effective_par_common_equity.num.val : ℚ) / (a.effective_par_common_equity.den.val : ℚ) =
      (a.stated_par_common_equity.val : ℚ) ∧
    (a.effective_par_common_bvps.num.val : ℚ) / (a.effective_par_common_bvps.den.val : ℚ) =
      (a.stated_par_common_bvps.num.val : ℚ) / (a.stated_par_common_bvps.den.val : ℚ) ∧
    a.nominal_equity_illusion = false := by
  have heq_sum := ep_exact_match_prefix tiers input.cap_rate_num.val input.cap_rate_den.val
    tiers.length hmatch
  have hst_q : (a.stated_par_common_equity.val : ℚ) =
      (input.net_tangible_assets_before_preferred.val : ℚ) - (a.total_stated_par_claims.val : ℚ) := by
    exact_mod_cast hok.stated_common_eq
  have heff_eq_st : (a.effective_par_common_equity.num.val : ℚ) /
      (a.effective_par_common_equity.den.val : ℚ) = (a.stated_par_common_equity.val : ℚ) := by
    rw [hok.eff_common_eq, hst_q, hok.total_stated_eq, heq_sum]
  refine ⟨by rw [hok.total_eff_eq, hok.total_stated_eq, heq_sum],
    by rw [hok.overstatement_eq, hok.total_stated_eq, heq_sum, sub_self],
    heff_eq_st,
    by rw [hok.eff_bvps_eq, hok.stated_bvps_eq, ← hok.eff_common_eq, heff_eq_st],
    ?_⟩
  cases hill : a.nominal_equity_illusion with
  | false => rfl
  | true =>
    obtain ⟨hst_pos, heff_le0⟩ := hok.illusion_iff.mp hill
    rw [heff_eq_st] at heff_le0
    have hst_pos_q : (0 : ℚ) < (a.stated_par_common_equity.val : ℚ) := Int.cast_pos.mpr hst_pos
    linarith

end SecurityAnalysis
