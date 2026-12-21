/-
  Machine-checked proofs of Ch. 16-17 guaranteed obligations: joint-and-several
  vs. several pro-rata guarantees, double-barreled consolidated vs. standalone
  coverage, Indiana Harbor Belt distress masking, United Drug unguaranteed
  parent exclusion, Kansas City Terminal joint dominance, distressed-guarantor
  immunity, and guarantor EBIT monotonicity (Graham and Dodd, Security Analysis,
  Ch. 16-17, pp. 208-228).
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
open SecurityAnalysis.Generated.guaranteed_obligations

namespace SecurityAnalysis

/-- Exact non-negative excess earnings cushion of one guarantor above its own pari-passu charges. -/
def guarantorCushion (g : KernelGuarantorSpec) : ℕ :=
  if 0 ≤ g.guarantor_ebit.val then g.guarantor_ebit.val.toNat - g.guarantor_own_fixed_charges.val
  else 0

/-- Exact issuer standalone fixed-charge shortfall `max(0, issuer_fc - issuer_ebit)`. -/
def issuerShortfallNat (ebit : ℤ) (fc : ℕ) : ℕ :=
  if 0 ≤ ebit then fc - ebit.toNat else fc + ebit.natAbs

/-- Sum of guarantor EBITs across a list of guarantors. -/
def goEbitSum : List KernelGuarantorSpec → ℤ
  | [] => 0
  | g :: gs => g.guarantor_ebit.val + goEbitSum gs

/-- Sum of guarantor own fixed charges across a list of guarantors. -/
def goFcSum : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => g.guarantor_own_fixed_charges.val + goFcSum gs

/-- Sum of positive guarantor excess cushions across a list of guarantors. -/
def goCushionSum : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => guarantorCushion g + goCushionSum gs

/-- Count of guarantors with strictly positive excess earnings cushion. -/
def goSolventCount : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => (if 0 < guarantorCushion g then 1 else 0) + goSolventCount gs

/-- Sum of several pro-rata weights across a list of guarantors. -/
def goWeightSum : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => g.several_weight.val + goWeightSum gs

/-- Exact scaled support numerator for `SeveralProRata` with denominator `W` and divisor `wg`:
    `sum_j min (cushion_j * W) ((w_j / wg) * fc)`. -/
def goSevSupportScaled (fc wg W : ℕ) : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => min (guarantorCushion g * W) ((g.several_weight.val / wg) * fc) +
      goSevSupportScaled fc wg W gs

/-- Exact scaled covered shortfall numerator for `SeveralProRata` capped at `min sf fc`. -/
def goSevCoveredScaled (fc sf wg W : ℕ) : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs => min (guarantorCushion g * W) ((g.several_weight.val / wg) * min sf fc) +
      goSevCoveredScaled fc sf wg W gs

/-- Exact scaled uncovered shortfall numerator for `SeveralProRata`. -/
def goSevUncoveredScaled (fc sf wg W : ℕ) : List KernelGuarantorSpec → ℕ
  | [] => 0
  | g :: gs =>
      ((g.several_weight.val / wg) * sf -
        min (guarantorCushion g * W) ((g.several_weight.val / wg) * min sf fc)) +
      goSevUncoveredScaled fc sf wg W gs

/-- Exact rational support under `SeveralProRata` (`sum_j min(c_j, (w_j / W) * fc)`). -/
def goSeveralSupportQ (fc : ℕ) (W : ℚ) : List KernelGuarantorSpec → ℚ
  | [] => 0
  | g :: gs => min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (fc : ℚ)) +
      goSeveralSupportQ fc W gs

/-- Exact rational covered shortfall under `SeveralProRata` (`sum_j min(c_j, (w_j / W) * min(sf, fc))`). -/
def goSeveralCoveredQ (fc sf : ℕ) (W : ℚ) : List KernelGuarantorSpec → ℚ
  | [] => 0
  | g :: gs =>
      min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (min sf fc : ℚ)) +
      goSeveralCoveredQ fc sf W gs

/-- Exact rational uncovered shortfall under `SeveralProRata`. -/
def goSeveralUncoveredQ (fc sf : ℕ) (W : ℚ) : List KernelGuarantorSpec → ℚ
  | [] => 0
  | g :: gs =>
      ((g.several_weight.val : ℚ) / W * (sf : ℚ) -
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (min sf fc : ℚ))) +
      goSeveralUncoveredQ fc sf W gs

private theorem go_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem go_mono_wp {α : Type} {m : Result α} {P Q : α → Prop}
    (hm : m ⦃ x => P x ⦄) (himp : ∀ x, P x → Q x) : m ⦃ x => Q x ⦄ := by
  obtain ⟨x, hx_eq, hx_p⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]; exact himp x hx_p

private theorem go_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem go_i128_ge_zero_iff (x : Std.I128) : (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor <;> (intro h; scalar_tac)

private theorem go_i128_lt_zero_iff (x : Std.I128) : (x < 0#i128) ↔ x.val < 0 := by
  constructor <;> (intro h; scalar_tac)

private theorem go_u128_gt_zero_iff (x : Std.U128) : decide (x > 0#u128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem go_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem go_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem go_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem go_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem go_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem go_cmp_u256_spec (a b : U256) :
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

private theorem go_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem go_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem go_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv; exact hdiv

private theorem go_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    guaranteed_obligations.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold guaranteed_obligations.scale_i128_acc
  apply go_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  apply go_bind_wp (go_mul_u128_wide_spec mag f); intro u hu
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_nn : 0 ≤ v.val := (go_i128_ge_zero_iff v).mp hge
    have hmag_z : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nn]
    rw [hu, go_zero_u256_val]; push_cast; rw [hmag_z, sub_zero]
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have : ¬ (0 ≤ v.val) := fun h => hge ((go_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_z : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, go_zero_u256_val]; push_cast; rw [hmag_z]; ring

private theorem go_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    guaranteed_obligations.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold guaranteed_obligations.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := go_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := go_u128_pos hd2
      apply go_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_m : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply go_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩; dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_eq : u256Val m1 * g1.val = u256Val mag :=
            go_nat_div_exact_mul hg1_dvd_m hr1_lt hdiv1
          apply go_bind_wp (go_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red]; exact Nat.div_mul_cancel hg1_dvd_d
          apply go_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply go_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩; dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 :=
                go_nat_div_exact_mul hg2_dvd_m hr2_lt hdiv2
              apply go_bind_wp (go_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red]; exact Nat.div_mul_cancel hg2_dvd_d
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_val : u256Val m2 = m2.lo.val := go_u256_hi_eq_zero m2 hhi
                apply go_bind_wp (go_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hd1_mul, ← hd2_mul, ← hm1_eq, ← hm2_eq, hm2_val]; ring

private theorem go_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    guaranteed_obligations.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold guaranteed_obligations.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := go_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := go_u128_pos hd2
      apply go_bind_wp (go_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord ⊢
        apply go_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply go_bind_wp (go_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply go_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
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
        apply go_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply go_bind_wp (go_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply go_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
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

private theorem go_rational_i128_lt_spec (lhs rhs : RationalI128)
    (hl : 0 < lhs.den.val) (hr : 0 < rhs.den.val) :
    guaranteed_obligations.rational_i128_lt lhs rhs ⦃ b =>
      b = true ↔ (lhs.num.val : ℚ) / (lhs.den.val : ℚ) < (rhs.num.val : ℚ) / (rhs.den.val : ℚ) ⦄ := by
  have hl_q : (0 : ℚ) < (lhs.den.val : ℚ) := Nat.cast_pos.mpr hl
  have hr_q : (0 : ℚ) < (rhs.den.val : ℚ) := Nat.cast_pos.mpr hr
  have hiff : (lhs.num.val : ℚ) / (lhs.den.val : ℚ) < (rhs.num.val : ℚ) / (rhs.den.val : ℚ) ↔
      (lhs.num.val : ℚ) * (rhs.den.val : ℚ) < (rhs.num.val : ℚ) * (lhs.den.val : ℚ) :=
    div_lt_div_iff₀ hl_q hr_q
  unfold guaranteed_obligations.rational_i128_lt
  have hsame_sign :
      (lhs.num.val < 0 ∧ rhs.num.val < 0 ∨ 0 ≤ lhs.num.val ∧ 0 ≤ rhs.num.val) →
      (do
        let lm ← wide.abs_i128_to_u128 lhs.num
        let rm ← wide.abs_i128_to_u128 rhs.num
        let lp ← wide.mul_u128_wide lm rhs.den
        let rp ← wide.mul_u128_wide rm lhs.den
        if lhs.num >= 0#i128 then
          let ro ← wide.cmp_u256 lp rp
          match ro with | RatioOrdering.Less => ok true | RatioOrdering.Equal => ok false | RatioOrdering.Greater => ok false
        else
          let ro ← wide.cmp_u256 lp rp
          match ro with | RatioOrdering.Less => ok false | RatioOrdering.Equal => ok false | RatioOrdering.Greater => ok true)
      ⦃ b => b = true ↔ (lhs.num.val : ℚ) / (lhs.den.val : ℚ) < (rhs.num.val : ℚ) / (rhs.den.val : ℚ) ⦄ := by
    intro hss
    apply go_bind_wp (abs_i128_to_u128_spec lhs.num); intro lm hlm
    apply go_bind_wp (abs_i128_to_u128_spec rhs.num); intro rm hrm
    apply go_bind_wp (go_mul_u128_wide_spec lm rhs.den); intro lp hlp
    apply go_bind_wp (go_mul_u128_wide_spec rm lhs.den); intro rp hrp
    by_cases hge : lhs.num >= 0#i128
    · simp only [hge, ↓reduceIte]
      have hl_nn : 0 ≤ lhs.num.val := (go_i128_ge_zero_iff _).mp hge
      have hr_nn : 0 ≤ rhs.num.val := by rcases hss with ⟨h1, _⟩ | ⟨_, h2⟩; omega; exact h2
      have hlm_q : (lm.val : ℚ) = (lhs.num.val : ℚ) := by
        have hz : (lm.val : ℤ) = lhs.num.val := by rw [hlm, Int.natCast_natAbs, abs_of_nonneg hl_nn]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hz; simpa only [Int.cast_natCast] using hq
      have hrm_q : (rm.val : ℚ) = (rhs.num.val : ℚ) := by
        have hz : (rm.val : ℤ) = rhs.num.val := by rw [hrm, Int.natCast_natAbs, abs_of_nonneg hr_nn]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hz; simpa only [Int.cast_natCast] using hq
      apply go_bind_wp (go_cmp_u256_spec lp rp); intro ord hord
      cases ord with
      | Less =>
        simp only [WP.spec_ok, hiff, true_iff]
        have hq : (u256Val lp : ℚ) < (u256Val rp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; exact hq
      | Equal =>
        simp only [WP.spec_ok, hiff, Bool.false_eq_true, false_iff, not_lt]
        have hq : (u256Val lp : ℚ) = (u256Val rp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; linarith
      | Greater =>
        simp only [WP.spec_ok, hiff, Bool.false_eq_true, false_iff, not_lt]
        have hq : (u256Val rp : ℚ) < (u256Val lp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; linarith
    · simp only [hge, ↓reduceIte]
      have hl_lt : lhs.num.val < 0 := by
        have : ¬ (0 ≤ lhs.num.val) := fun h => hge ((go_i128_ge_zero_iff _).mpr h); omega
      have hr_lt : rhs.num.val < 0 := by rcases hss with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; omega
      have hlm_q : (lm.val : ℚ) = -(lhs.num.val : ℚ) := by
        have hz : (lm.val : ℤ) = -lhs.num.val := by rw [hlm, Int.natCast_natAbs, abs_of_neg hl_lt]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hz; simpa only [Int.cast_natCast, Int.cast_neg] using hq
      have hrm_q : (rm.val : ℚ) = -(rhs.num.val : ℚ) := by
        have hz : (rm.val : ℤ) = -rhs.num.val := by rw [hrm, Int.natCast_natAbs, abs_of_neg hr_lt]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hz; simpa only [Int.cast_natCast, Int.cast_neg] using hq
      apply go_bind_wp (go_cmp_u256_spec lp rp); intro ord hord
      cases ord with
      | Less =>
        simp only [WP.spec_ok, hiff, Bool.false_eq_true, false_iff, not_lt]
        have hq : (u256Val lp : ℚ) < (u256Val rp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; linarith
      | Equal =>
        simp only [WP.spec_ok, hiff, Bool.false_eq_true, false_iff, not_lt]
        have hq : (u256Val lp : ℚ) = (u256Val rp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; linarith
      | Greater =>
        simp only [WP.spec_ok, hiff, true_iff]
        have hq : (u256Val rp : ℚ) < (u256Val lp : ℚ) := by exact_mod_cast hord
        rw [hlp, hrp] at hq; push_cast at hq; rw [hlm_q, hrm_q] at hq; linarith
  by_cases h1 : lhs.num < 0#i128
  · simp only [h1, ↓reduceIte]
    have hl_neg : lhs.num.val < 0 := (go_i128_lt_zero_iff _).mp h1
    by_cases h2 : rhs.num >= 0#i128
    · simp only [h2, ↓reduceIte, WP.spec_ok, hiff, true_iff]
      have hr_nn : 0 ≤ rhs.num.val := (go_i128_ge_zero_iff _).mp h2
      have hln : (lhs.num.val : ℚ) * (rhs.den.val : ℚ) < 0 :=
        mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hl_neg) hr_q
      have hrn : 0 ≤ (rhs.num.val : ℚ) * (lhs.den.val : ℚ) :=
        mul_nonneg (by exact_mod_cast hr_nn) (le_of_lt hl_q)
      linarith
    · simp only [h2, ↓reduceIte]
      have hr_neg : rhs.num.val < 0 := by
        have : ¬ (0 ≤ rhs.num.val) := fun h => h2 ((go_i128_ge_zero_iff _).mpr h); omega
      have hnot_ge : ¬ (lhs.num >= 0#i128) := fun h => by
        have := (go_i128_ge_zero_iff _).mp h; omega
      rw [if_neg hnot_ge]
      exact hsame_sign (Or.inl ⟨hl_neg, hr_neg⟩)
  · simp only [h1, ↓reduceIte]
    have hl_nn : 0 ≤ lhs.num.val := by
      have : ¬ (lhs.num.val < 0) := fun h => h1 ((go_i128_lt_zero_iff _).mpr h); omega
    have hge_l : lhs.num >= 0#i128 := (go_i128_ge_zero_iff _).mpr hl_nn
    rw [if_pos hge_l]
    by_cases h3 : rhs.num < 0#i128
    · simp only [h3, ↓reduceIte, WP.spec_ok, hiff, Bool.false_eq_true, false_iff, not_lt]
      have hr_neg : rhs.num.val < 0 := (go_i128_lt_zero_iff _).mp h3
      have hln : 0 ≤ (lhs.num.val : ℚ) * (rhs.den.val : ℚ) :=
        mul_nonneg (by exact_mod_cast hl_nn) (le_of_lt hr_q)
      have hrn : (rhs.num.val : ℚ) * (lhs.den.val : ℚ) < 0 :=
        mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hr_neg) hl_q
      linarith
    · simp only [h3, ↓reduceIte]
      have hr_nn : 0 ≤ rhs.num.val := by
        have : ¬ (rhs.num.val < 0) := fun h => h3 ((go_i128_lt_zero_iff _).mpr h); omega
      exact hsame_sign (Or.inr ⟨hl_nn, hr_nn⟩)

private theorem go_positive_cushion_spec (g : KernelGuarantorSpec) :
    guaranteed_obligations.positive_cushion g.guarantor_ebit g.guarantor_own_fixed_charges ⦃ c =>
      c.val = guarantorCushion g ⦄ := by
  unfold guaranteed_obligations.positive_cushion guarantorCushion
  apply go_bind_wp (non_negative_i128_to_u128_spec g.guarantor_ebit); intro o ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    have hnot : ¬ (0 ≤ g.guarantor_ebit.val) := by omega
    simp only [hnot, ↓reduceIte]; decide
  | some eu =>
    dsimp only at ho ⊢
    simp only [WP.spec_ok, ho.2, ↓reduceIte]
    have hsub : (core.num.U128.saturating_sub eu g.guarantor_own_fixed_charges).val =
        eu.val - g.guarantor_own_fixed_charges.val := by
      simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat, max_eq_right (Nat.zero_le _)]
      exact Nat.mod_eq_of_lt (by
        have h1 : eu.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
        have h2 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
        omega)
    have heu_nat : eu.val = g.guarantor_ebit.val.toNat := by omega
    rw [hsub, heu_nat]

private theorem go_issuer_shortfall_spec (ebit : Std.I128) (fc : Std.U128) :
    guaranteed_obligations.issuer_shortfall ebit fc ⦃ opt =>
      match opt with
      | none => True
      | some sf => sf.val = issuerShortfallNat ebit.val fc.val ⦄ := by
  unfold guaranteed_obligations.issuer_shortfall issuerShortfallNat
  apply go_bind_wp (non_negative_i128_to_u128_spec ebit); intro o ho
  cases o with
  | none =>
    dsimp only at ho ⊢
    apply go_bind_wp (abs_i128_to_u128_spec ebit); intro lm hlm
    simp only [WP.spec_ok]
    cases hca : U128.checked_add fc lm with
    | none => trivial
    | some sf =>
      have hspec := go_checked_add_wp fc lm
      simp only [lift, hca, WP.spec_ok] at hspec
      have hnot : ¬ (0 ≤ ebit.val) := by omega
      simp only [hnot, ↓reduceIte, hspec, hlm]
  | some eu =>
    dsimp only at ho ⊢
    simp only [lift, bind_tc_ok, WP.spec_ok, ho.2, ↓reduceIte]
    have hsub : (core.num.U128.saturating_sub fc eu).val = fc.val - eu.val := by
      simp only [core.num.U128.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat, max_eq_right (Nat.zero_le _)]
      exact Nat.mod_eq_of_lt (by
        have h1 : fc.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
        have h2 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
        omega)
    have heu_nat : eu.val = ebit.val.toNat := by omega
    rw [hsub, heu_nat]

private theorem go_validate_weights_body_spec
    (guarantors : Slice KernelGuarantorSpec) (i : Std.Usize)
    (hi_lt : i.val < guarantors.val.length)
    (hprev : ∀ (k : ℕ) (hk : k < guarantors.val.length), k < i.val → 0 < (guarantors.val[k]'hk).several_weight.val) :
    guaranteed_obligations.validate_several_weights_loop.body guarantors i ⦃ cf =>
      match cf with
      | done res =>
          match res with
          | .Ok _ => False
          | .Err idx =>
              ∃ (hidx : idx.val < guarantors.val.length),
                (guarantors.val[idx.val]'hidx).several_weight.val = 0 ∧
                ∀ (k : ℕ) (hk : k < idx.val), 0 < (guarantors.val[k]'(by omega)).several_weight.val
      | cont i2 =>
          i2.val = i.val + 1 ∧
          ∀ (k : ℕ) (hk : k < guarantors.val.length), k < i2.val → 0 < (guarantors.val[k]'hk).several_weight.val ⦄ := by
  unfold guaranteed_obligations.validate_several_weights_loop.body
  have hlt : i < Slice.len guarantors := by
    have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
    scalar_tac
  simp only [hlt, ↓reduceIte]
  have hidx_spec := Slice.index_usize_spec guarantors i (by scalar_tac)
  obtain ⟨kgs, hkgs_eq, hkgs_val⟩ := WP.spec_imp_exists hidx_spec
  rw [hkgs_eq, bind_tc_ok]
  have hkgs_get : kgs = guarantors.val[i.val]'hi_lt := by simpa using hkgs_val
  by_cases hw0 : kgs.several_weight = 0#u128
  · simp only [hw0, ↓reduceIte, WP.spec_ok]
    refine ⟨hi_lt, ?_, fun k hk => hprev k (by omega) hk⟩
    rw [← hkgs_get, hw0]; decide
  · simp only [hw0, ↓reduceIte]
    have hw_pos : 0 < (guarantors.val[i.val]'hi_lt).several_weight.val := by
      rw [← hkgs_get]; exact go_u128_pos hw0
    have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
      have : (Slice.len guarantors).val ≤ Usize.max := by scalar_tac
      have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
      scalar_tac
    obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (UScalar.add_spec (x := i) (y := 1#usize) hlen_bound)
    rw [hi2_eq, bind_tc_ok, WP.spec_ok]
    have hi2_v : i2.val = i.val + 1 := by scalar_tac
    refine ⟨hi2_v, fun k hk hki2 => ?_⟩
    by_cases hki : k < i.val
    · exact hprev k hk hki
    · have hkeq : k = i.val := by omega
      subst hkeq; exact hw_pos

private theorem go_validate_weights_loop_spec (fuel : ℕ) :
    ∀ (guarantors : Slice KernelGuarantorSpec) (i : Std.Usize),
      guarantors.val.length - i.val = fuel →
      i.val ≤ guarantors.val.length →
      (∀ (k : ℕ) (hk : k < guarantors.val.length), k < i.val → 0 < (guarantors.val[k]'hk).several_weight.val) →
      guaranteed_obligations.validate_several_weights_loop guarantors i ⦃ res =>
        match res with
        | .Ok _ => ∀ (k : ℕ) (hk : k < guarantors.val.length), 0 < (guarantors.val[k]'hk).several_weight.val
        | .Err idx =>
            ∃ (hidx : idx.val < guarantors.val.length),
              (guarantors.val[idx.val]'hidx).several_weight.val = 0 ∧
              ∀ (k : ℕ) (hk : k < idx.val), 0 < (guarantors.val[k]'(by omega)).several_weight.val ⦄ := by
  induction fuel with
  | zero =>
    intro guarantors i hfuel hle hprev
    unfold guaranteed_obligations.validate_several_weights_loop
    rw [loop]
    unfold guaranteed_obligations.validate_several_weights_loop.body
    have hi_eq : i.val = guarantors.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len guarantors) := by
      have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
      intro hlt; scalar_tac
    simp only [hnot_lt, ↓reduceIte, WP.spec_ok]
    intro k hk; exact hprev k hk (by omega)
  | succ n ih =>
    intro guarantors i hfuel hle hprev
    unfold guaranteed_obligations.validate_several_weights_loop
    rw [loop]
    have hi_lt : i.val < guarantors.val.length := by omega
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists
      (go_validate_weights_body_spec guarantors i hi_lt hprev)
    rw [hcf_eq]; dsimp only
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      cases res with | Ok _ => exact False.elim hcf_p | Err _ => exact hcf_p
    | cont i2 =>
      exact ih guarantors i2 (by omega) (by omega) hcf_p.2

private theorem go_weight_gcd_loop_spec (fuel : ℕ) :
    ∀ (guarantors : Slice KernelGuarantorSpec) (g : Std.U128) (i : Std.Usize),
      guarantors.val.length - i.val = fuel →
      i.val ≤ guarantors.val.length →
      0 < g.val →
      (∀ (k : ℕ) (hk : k < guarantors.val.length), k < i.val → g.val ∣ (guarantors.val[k]'hk).several_weight.val) →
      (∀ (k : ℕ) (hk : k < guarantors.val.length), 0 < (guarantors.val[k]'hk).several_weight.val) →
      guaranteed_obligations.several_weight_gcd_loop guarantors g i ⦃ wg =>
        0 < wg.val ∧
        ∀ (k : ℕ) (hk : k < guarantors.val.length), wg.val ∣ (guarantors.val[k]'hk).several_weight.val ⦄ := by
  induction fuel with
  | zero =>
    intro guarantors g i hfuel hle hg_pos hdvd _
    unfold guaranteed_obligations.several_weight_gcd_loop
    rw [loop]; dsimp only
    unfold guaranteed_obligations.several_weight_gcd_loop.body
    have hi_eq : i.val = guarantors.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len guarantors) := by
      have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
      intro hlt; scalar_tac
    simp only [hnot_lt, ↓reduceIte, WP.spec_ok]
    exact ⟨hg_pos, fun k hk => hdvd k hk (by omega)⟩
  | succ n ih =>
    intro guarantors g i hfuel hle hg_pos hdvd hall_pos
    unfold guaranteed_obligations.several_weight_gcd_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < guarantors.val.length := by omega
    have hbody : guaranteed_obligations.several_weight_gcd_loop.body guarantors g i ⦃ cf =>
        match cf with
        | done _ => False
        | cont (g1, i2) =>
            i2.val = i.val + 1 ∧ 0 < g1.val ∧
            ∀ (k : ℕ) (hk : k < guarantors.val.length), k < i2.val → g1.val ∣ (guarantors.val[k]'hk).several_weight.val ⦄ := by
      unfold guaranteed_obligations.several_weight_gcd_loop.body
      have hlt : i < Slice.len guarantors := by
        have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨kgs, hkgs_eq, hkgs_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec guarantors i (by scalar_tac))
      rw [hkgs_eq, bind_tc_ok]
      have hkgs_get : kgs = guarantors.val[i.val]'hi_lt := by simpa using hkgs_val
      apply go_bind_wp (gcd_u128_spec g kgs.several_weight); intro g1 hg1
      have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
        have : (Slice.len guarantors).val ≤ Usize.max := by scalar_tac
        have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
        scalar_tac
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists (UScalar.add_spec (x := i) (y := 1#usize) hlen_bound)
      rw [hi2_eq, bind_tc_ok, WP.spec_ok]
      have hi2_v : i2.val = i.val + 1 := by scalar_tac
      refine ⟨hi2_v, by rw [hg1]; exact Nat.gcd_pos_of_pos_left _ hg_pos, fun k hk hki2 => ?_⟩
      by_cases hki : k < i.val
      · exact Nat.dvd_trans (by rw [hg1]; exact Nat.gcd_dvd_left _ _) (hdvd k hk hki)
      · have hkeq : k = i.val := by omega
        subst hkeq; rw [← hkgs_get, hg1]; exact Nat.gcd_dvd_right _ _
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]; dsimp only
    cases cf with
    | done _ => exact False.elim hcf_p
    | cont st =>
      rcases st with ⟨g1, i2⟩
      obtain ⟨hi2_v, hg1_pos, hg1_dvd⟩ := hcf_p
      exact ih guarantors g1 i2 (by omega) (by omega) hg1_pos hg1_dvd hall_pos

private theorem go_weight_gcd_spec (guarantors : Slice KernelGuarantorSpec)
    (hne : 0 < guarantors.val.length)
    (hall_pos : ∀ (k : ℕ) (hk : k < guarantors.val.length), 0 < (guarantors.val[k]'hk).several_weight.val) :
    guaranteed_obligations.several_weight_gcd guarantors ⦃ wg =>
      0 < wg.val ∧
      ∀ (k : ℕ) (hk : k < guarantors.val.length), wg.val ∣ (guarantors.val[k]'hk).several_weight.val ⦄ := by
  unfold guaranteed_obligations.several_weight_gcd
  obtain ⟨kgs, hkgs_eq, hkgs_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec guarantors 0#usize (by scalar_tac))
  rw [hkgs_eq, bind_tc_ok]
  have hkgs_get : kgs = guarantors.val[0]'hne := by simpa using hkgs_val
  have hg0_pos : 0 < kgs.several_weight.val := by rw [hkgs_get]; exact hall_pos 0 hne
  have h1v : (1#usize).val = 1 := by decide
  exact go_weight_gcd_loop_spec (guarantors.val.length - 1) guarantors kgs.several_weight 1#usize
    (by rw [h1v]) (by rw [h1v]; omega) hg0_pos
    (fun k _ hk => by
      have hk0 : k = 0 := by rw [h1v] at hk; omega
      simp only [hk0, hkgs_get, dvd_refl]) hall_pos

private theorem go_ebitSum_take_succ (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goEbitSum (l.take (k + 1)) = goEbitSum (l.take k) + l[k].guarantor_ebit.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goEbitSum]
  | cons x xs ih => simp [goEbitSum, ih]; omega

private theorem go_fcSum_take_succ (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goFcSum (l.take (k + 1)) = goFcSum (l.take k) + l[k].guarantor_own_fixed_charges.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goFcSum]
  | cons x xs ih => simp [goFcSum, ih]; omega

private theorem go_cushionSum_take_succ (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goCushionSum (l.take (k + 1)) = goCushionSum (l.take k) + guarantorCushion l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goCushionSum]
  | cons x xs ih => simp [goCushionSum, ih]; omega

private theorem go_solventCount_take_succ (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goSolventCount (l.take (k + 1)) =
      goSolventCount (l.take k) + (if 0 < guarantorCushion l[k] then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goSolventCount]
  | cons x xs ih => simp [goSolventCount, ih]; omega

private theorem go_weightSum_take_succ (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goWeightSum (l.take (k + 1)) = goWeightSum (l.take k) + l[k].several_weight.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goWeightSum]
  | cons x xs ih => simp [goWeightSum, ih]; omega

private theorem go_sev_support_take_succ (fc wg W : ℕ)
    (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goSevSupportScaled fc wg W (l.take (k + 1)) =
      goSevSupportScaled fc wg W (l.take k) +
      min (guarantorCushion l[k] * W) ((l[k].several_weight.val / wg) * fc) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goSevSupportScaled]
  | cons x xs ih => simp [goSevSupportScaled, ih]; omega

private theorem go_sev_covered_take_succ (fc sf wg W : ℕ)
    (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goSevCoveredScaled fc sf wg W (l.take (k + 1)) =
      goSevCoveredScaled fc sf wg W (l.take k) +
      min (guarantorCushion l[k] * W) ((l[k].several_weight.val / wg) * min sf fc) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goSevCoveredScaled]
  | cons x xs ih => simp [goSevCoveredScaled, ih]; omega

private theorem go_sev_uncovered_take_succ (fc sf wg W : ℕ)
    (l : List KernelGuarantorSpec) (k : ℕ) (hk : k < l.length) :
    goSevUncoveredScaled fc sf wg W (l.take (k + 1)) =
      goSevUncoveredScaled fc sf wg W (l.take k) +
      ((l[k].several_weight.val / wg) * sf -
        min (guarantorCushion l[k] * W) ((l[k].several_weight.val / wg) * min sf fc)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref; induction pref with
  | nil => simp [goSevUncoveredScaled]
  | cons x xs ih => simp [goSevUncoveredScaled, ih]; omega

private theorem go_solventCount_le_len (l : List KernelGuarantorSpec) :
    goSolventCount l ≤ l.length := by
  induction l with
  | nil => simp [goSolventCount]
  | cons x xs ih => simp [goSolventCount]; split_ifs <;> omega

private theorem go_acc_totals_loop_spec (fuel : ℕ) :
    ∀ (regime : KernelGuarantyRegime) (guarantors : Slice KernelGuarantorSpec)
      (wg : Std.U128) (ebit_acc : SignedAcc256) (total_fc total_cushion : Std.U128)
      (solvent_count : Std.Usize) (total_weight : Std.U128) (i : Std.Usize),
      guarantors.val.length - i.val = fuel →
      i.val ≤ guarantors.val.length →
      0 < wg.val →
      (regime = KernelGuarantyRegime.SeveralProRata →
        ∀ (k : ℕ) (hk : k < guarantors.val.length), wg.val ∣ (guarantors.val[k]'hk).several_weight.val) →
      accVal ebit_acc = goEbitSum (guarantors.val.take i.val) →
      total_fc.val = goFcSum (guarantors.val.take i.val) →
      total_cushion.val = goCushionSum (guarantors.val.take i.val) →
      solvent_count.val = goSolventCount (guarantors.val.take i.val) →
      (regime = KernelGuarantyRegime.SeveralProRata →
        total_weight.val * wg.val = goWeightSum (guarantors.val.take i.val)) →
      guaranteed_obligations.accumulate_syndicate_totals_loop
        regime guarantors wg ebit_acc total_fc total_cushion solvent_count total_weight i ⦃ opt =>
          match opt with
          | none => True
          | some tot =>
              tot.total_ebit.val = goEbitSum guarantors.val ∧
              tot.total_fc.val = goFcSum guarantors.val ∧
              tot.total_cushion.val = goCushionSum guarantors.val ∧
              tot.solvent_count.val = goSolventCount guarantors.val ∧
              tot.weight_gcd = wg ∧
              (regime = KernelGuarantyRegime.SeveralProRata →
                tot.total_weight.val * wg.val = goWeightSum guarantors.val) ⦄ := by
  induction fuel with
  | zero =>
    intro regime guarantors wg ebit_acc total_fc total_cushion solvent_count total_weight i
      hfuel hle hwg hdvd hebit hfc hcush hsol hwsum
    unfold guaranteed_obligations.accumulate_syndicate_totals_loop
    rw [loop]; dsimp only
    have hi_eq : i.val = guarantors.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len guarantors) := by
      have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
      intro hlt; scalar_tac
    rw [hi_eq, List.take_length] at hebit hfc hcush hsol hwsum
    have hdone : guaranteed_obligations.accumulate_syndicate_totals_loop.body
        regime guarantors wg ebit_acc total_fc total_cushion solvent_count total_weight i ⦃ cf =>
          match cf with
          | cont _ => False
          | done opt =>
              match opt with
              | none => True
              | some tot =>
                  tot.total_ebit.val = goEbitSum guarantors.val ∧
                  tot.total_fc.val = goFcSum guarantors.val ∧
                  tot.total_cushion.val = goCushionSum guarantors.val ∧
                  tot.solvent_count.val = goSolventCount guarantors.val ∧
                  tot.weight_gcd = wg ∧
                  (regime = KernelGuarantyRegime.SeveralProRata →
                    tot.total_weight.val * wg.val = goWeightSum guarantors.val) ⦄ := by
      unfold guaranteed_obligations.accumulate_syndicate_totals_loop.body
      simp only [hnot_lt, ↓reduceIte]
      apply go_bind_wp (acc_to_i128_spec ebit_acc); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some te =>
        simp only [WP.spec_ok]
        exact ⟨by rw [ho, hebit], hfc, hcush, hsol, trivial, hwsum⟩
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists hdone
    rw [hcf_eq]; dsimp only
    cases cf with
    | cont _ => exact False.elim hcf_p
    | done opt => rw [WP.spec_ok]; exact hcf_p
  | succ n ih =>
    intro regime guarantors wg ebit_acc total_fc total_cushion solvent_count total_weight i
      hfuel hle hwg hdvd hebit hfc hcush hsol hwsum
    unfold guaranteed_obligations.accumulate_syndicate_totals_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < guarantors.val.length := by omega
    have hbody : guaranteed_obligations.accumulate_syndicate_totals_loop.body
        regime guarantors wg ebit_acc total_fc total_cushion solvent_count total_weight i ⦃ cf =>
          match cf with
          | done opt => opt = none
          | cont (eb1, fc1, cu1, sc1, tw1, i2) =>
              i2.val = i.val + 1 ∧
              accVal eb1 = goEbitSum (guarantors.val.take i2.val) ∧
              fc1.val = goFcSum (guarantors.val.take i2.val) ∧
              cu1.val = goCushionSum (guarantors.val.take i2.val) ∧
              sc1.val = goSolventCount (guarantors.val.take i2.val) ∧
              (regime = KernelGuarantyRegime.SeveralProRata →
                tw1.val * wg.val = goWeightSum (guarantors.val.take i2.val)) ⦄ := by
      unfold guaranteed_obligations.accumulate_syndicate_totals_loop.body
      have hlt : i < Slice.len guarantors := by
        have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨g, hg_eq, hg_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec guarantors i (by scalar_tac))
      rw [hg_eq, bind_tc_ok]
      have hg_get : g = guarantors.val[i.val]'hi_lt := by simpa using hg_val
      apply go_bind_wp (acc_add_i128_spec ebit_acc g.guarantor_ebit); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some eb1 =>
        dsimp only at ho ⊢
        apply go_bind_wp (go_checked_add_wp total_fc g.guarantor_own_fixed_charges); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some fc1 =>
          dsimp only at ho1 ⊢
          apply go_bind_wp (go_positive_cushion_spec g); intro cushion hcushion
          have hsol_step :
              (if cushion > 0#u128 then solvent_count + 1#usize else ok solvent_count) ⦃ sc1 =>
                sc1.val = goSolventCount (guarantors.val.take (i.val + 1)) ⦄ := by
            have hsc_le : solvent_count.val ≤ i.val := by
              rw [hsol]; have := go_solventCount_le_len (guarantors.val.take i.val)
              have htl : (guarantors.val.take i.val).length = i.val := List.length_take_of_le (by omega)
              omega
            by_cases hcp : cushion > 0#u128
            · simp only [hcp, ↓reduceIte]
              have hsc_bound : solvent_count.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
                have : (Slice.len guarantors).val ≤ Usize.max := by scalar_tac
                have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
                scalar_tac
              obtain ⟨sc1, hsc1_eq, hsc1_v⟩ := WP.spec_imp_exists
                (UScalar.add_spec (x := solvent_count) (y := 1#usize) hsc_bound)
              rw [hsc1_eq, WP.spec_ok, go_solventCount_take_succ _ _ hi_lt, ← hg_get, ← hsol]
              have hpos : 0 < guarantorCushion g := by rw [← hcushion]; scalar_tac
              simp only [hpos, ↓reduceIte]; scalar_tac
            · simp only [hcp, ↓reduceIte, WP.spec_ok]
              rw [go_solventCount_take_succ _ _ hi_lt, ← hg_get, ← hsol]
              have hnotp : ¬ (0 < guarantorCushion g) := by
                rw [← hcushion]; intro h; apply hcp; scalar_tac
              simp only [hnotp, ↓reduceIte, Nat.add_zero]
          apply go_bind_wp hsol_step; intro sc1 hsc1
          apply go_bind_wp (go_checked_add_wp total_cushion cushion); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some cu1 =>
            dsimp only at ho2 ⊢
            have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
              have : (Slice.len guarantors).val ≤ Usize.max := by scalar_tac
              have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
              scalar_tac
            have hcont : ∀ (tw1 : Std.U128),
                (regime = KernelGuarantyRegime.SeveralProRata →
                  tw1.val * wg.val = goWeightSum (guarantors.val.take (i.val + 1))) →
                (do let i2 ← i + 1#usize; ok (cont (eb1, fc1, cu1, sc1, tw1, i2) :
                    ControlFlow _ (Option SyndicateTotals))) ⦃ cf =>
                  match cf with
                  | done opt => opt = none
                  | cont (eb1, fc1, cu1, sc1, tw1, i2) =>
                      i2.val = i.val + 1 ∧
                      accVal eb1 = goEbitSum (guarantors.val.take i2.val) ∧
                      fc1.val = goFcSum (guarantors.val.take i2.val) ∧
                      cu1.val = goCushionSum (guarantors.val.take i2.val) ∧
                      sc1.val = goSolventCount (guarantors.val.take i2.val) ∧
                      (regime = KernelGuarantyRegime.SeveralProRata →
                        tw1.val * wg.val = goWeightSum (guarantors.val.take i2.val)) ⦄ :=
              fun tw1 htw1 => by
                obtain ⟨i2, hi2_eq, _⟩ := WP.spec_imp_exists
                  (UScalar.add_spec (x := i) (y := 1#usize) hlen_bound)
                rw [hi2_eq, bind_tc_ok, WP.spec_ok]
                have hi2_v : i2.val = i.val + 1 := by
                  have hadd := UScalar.add_spec (x := i) (y := 1#usize) hlen_bound
                  rw [hi2_eq, WP.spec_ok] at hadd
                  scalar_tac
                refine ⟨hi2_v, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hi2_v, go_ebitSum_take_succ _ _ hi_lt, ← hg_get, ← hebit]; exact ho
                · rw [hi2_v, go_fcSum_take_succ _ _ hi_lt, ← hg_get, ← hfc]; exact ho1
                · rw [hi2_v, go_cushionSum_take_succ _ _ hi_lt, ← hg_get, ← hcush, ← hcushion]; exact ho2
                · rw [hi2_v]; exact hsc1
                · rw [hi2_v]; exact htw1
            cases regime with
            | Unguaranteed =>
              simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
              exact hcont total_weight (fun h => KernelGuarantyRegime.noConfusion h)
            | JointAndSeveral =>
              simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
              exact hcont total_weight (fun h => KernelGuarantyRegime.noConfusion h)
            | SeveralProRata =>
              rw [bind_tc_ok, if_pos rfl]
              apply go_bind_wp (go_u128_div_wp g.several_weight wg (Nat.ne_of_gt hwg)); intro nw hnw
              apply go_bind_wp (go_checked_add_wp total_weight nw); intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some tw1 =>
                dsimp only at ho3 ⊢
                refine hcont tw1 (fun _ => ?_)
                rw [go_weightSum_take_succ _ _ hi_lt, ← hg_get, ← hwsum rfl, ho3, Nat.add_mul, hnw]
                have hd := hdvd rfl i.val hi_lt
                rw [← hg_get] at hd
                rw [Nat.div_mul_cancel hd]
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]; dsimp only
    cases cf with
    | done opt => rw [hcf_p]; simp only [WP.spec_ok]
    | cont st =>
      rcases st with ⟨eb1, fc1, cu1, sc1, tw1, i2⟩
      obtain ⟨hi2_v, h1, h2, h3, h4, h5⟩ := hcf_p
      exact ih regime guarantors wg eb1 fc1 cu1 sc1 tw1 i2 (by omega) (by omega) hwg hdvd h1 h2 h3 h4 h5

private theorem go_acc_totals_spec
    (regime : KernelGuarantyRegime) (guarantors : Slice KernelGuarantorSpec)
    (hne_sev : regime = KernelGuarantyRegime.SeveralProRata → 0 < guarantors.val.length)
    (hpos_sev : regime = KernelGuarantyRegime.SeveralProRata →
      ∀ (k : ℕ) (hk : k < guarantors.val.length), 0 < (guarantors.val[k]'hk).several_weight.val) :
    guaranteed_obligations.accumulate_syndicate_totals regime guarantors ⦃ opt =>
      match opt with
      | none => True
      | some tot =>
          tot.total_ebit.val = goEbitSum guarantors.val ∧
          tot.total_fc.val = goFcSum guarantors.val ∧
          tot.total_cushion.val = goCushionSum guarantors.val ∧
          tot.solvent_count.val = goSolventCount guarantors.val ∧
          0 < tot.weight_gcd.val ∧
          (regime = KernelGuarantyRegime.SeveralProRata →
            (∀ (k : ℕ) (hk : k < guarantors.val.length),
              tot.weight_gcd.val ∣ (guarantors.val[k]'hk).several_weight.val) ∧
            0 < tot.total_weight.val ∧
            tot.total_weight.val * tot.weight_gcd.val = goWeightSum guarantors.val) ⦄ := by
  unfold guaranteed_obligations.accumulate_syndicate_totals
  have hzero_acc : accVal SignedAcc256.ZERO = 0 := by unfold accVal SignedAcc256.ZERO u256Val; decide
  cases regime with
  | Unguaranteed =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    exact go_mono_wp (go_acc_totals_loop_spec guarantors.val.length
      KernelGuarantyRegime.Unguaranteed guarantors 1#u128 SignedAcc256.ZERO 0#u128 0#u128 0#usize 0#u128 0#usize
      (by simp) (by simp) (by decide) (fun h => by cases h)
      (by rw [hzero_acc]; simp [goEbitSum]) (by simp [goFcSum]) (by simp [goCushionSum])
      (by simp [goSolventCount]) (fun h => by cases h)) (by
        intro opt ho; cases opt with
        | none => trivial
        | some tot =>
          rcases ho with ⟨h1, h2, h3, h4, h5, _⟩
          exact ⟨h1, h2, h3, h4, by rw [h5]; decide, fun h => by cases h⟩)
  | JointAndSeveral =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    exact go_mono_wp (go_acc_totals_loop_spec guarantors.val.length
      KernelGuarantyRegime.JointAndSeveral guarantors 1#u128 SignedAcc256.ZERO 0#u128 0#u128 0#usize 0#u128 0#usize
      (by simp) (by simp) (by decide) (fun h => by cases h)
      (by rw [hzero_acc]; simp [goEbitSum]) (by simp [goFcSum]) (by simp [goCushionSum])
      (by simp [goSolventCount]) (fun h => by cases h)) (by
        intro opt ho; cases opt with
        | none => trivial
        | some tot =>
          rcases ho with ⟨h1, h2, h3, h4, h5, _⟩
          exact ⟨h1, h2, h3, h4, by rw [h5]; decide, fun h => by cases h⟩)
  | SeveralProRata =>
    simp only [bind_tc_ok, ↓reduceIte]
    have hne := hne_sev rfl
    have hpos := hpos_sev rfl
    apply go_bind_wp (go_weight_gcd_spec guarantors hne hpos); intro wg hwg
    exact go_mono_wp (go_acc_totals_loop_spec guarantors.val.length
      KernelGuarantyRegime.SeveralProRata guarantors wg SignedAcc256.ZERO 0#u128 0#u128 0#usize 0#u128 0#usize
      (by simp) (by simp) hwg.1 (fun _ => hwg.2)
      (by rw [hzero_acc]; simp [goEbitSum]) (by simp [goFcSum]) (by simp [goCushionSum])
      (by simp [goSolventCount]) (fun _ => by simp [goWeightSum])) (by
        intro opt ho; cases opt with
        | none => trivial
        | some tot =>
          rcases ho with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨h1, h2, h3, h4, by rw [h5]; exact hwg.1, fun _ => ?_⟩
          have htw_mul := h6 rfl
          have hwsum_pos : 0 < goWeightSum guarantors.val := by
            cases hgl : guarantors.val with
            | nil => rw [hgl] at hne; simp at hne
            | cons g0 gs =>
              simp only [goWeightSum]
              have h0 := hpos 0 hne
              simp only [hgl, List.getElem_cons_zero] at h0
              omega
          have htw_pos : 0 < tot.total_weight.val := by
            by_contra h0; have : tot.total_weight.val = 0 := by omega
            rw [this, zero_mul] at htw_mul; omega
          exact ⟨by rw [h5]; exact hwg.2, htw_pos, by rw [h5]; exact htw_mul⟩)

private theorem go_acc_several_loop_spec (fuel : ℕ) :
    ∀ (guarantors : Slice KernelGuarantorSpec)
      (issuer_fc shortfall wg total_weight capped_sf : Std.U128)
      (sup cov uncov : U256) (i : Std.Usize),
      guarantors.val.length - i.val = fuel →
      i.val ≤ guarantors.val.length →
      0 < wg.val →
      capped_sf.val = min shortfall.val issuer_fc.val →
      u256Val sup = goSevSupportScaled issuer_fc.val wg.val total_weight.val (guarantors.val.take i.val) →
      u256Val cov = goSevCoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val (guarantors.val.take i.val) →
      u256Val uncov = goSevUncoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val (guarantors.val.take i.val) →
      guaranteed_obligations.accumulate_several_pro_rata_loop
        guarantors issuer_fc shortfall wg total_weight capped_sf sup cov uncov i ⦃ opt =>
          match opt with
          | none => True
          | some sev =>
              u256Val sev.support = goSevSupportScaled issuer_fc.val wg.val total_weight.val guarantors.val ∧
              u256Val sev.covered = goSevCoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val guarantors.val ∧
              u256Val sev.uncovered = goSevUncoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val guarantors.val ⦄ := by
  induction fuel with
  | zero =>
    intro guarantors issuer_fc shortfall wg total_weight capped_sf sup cov uncov i
      hfuel hle hwg hcsf hsup hcov hunc
    unfold guaranteed_obligations.accumulate_several_pro_rata_loop
    rw [loop]; dsimp only
    unfold guaranteed_obligations.accumulate_several_pro_rata_loop.body
    have hi_eq : i.val = guarantors.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len guarantors) := by
      have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
      intro hlt; scalar_tac
    simp only [hnot_lt, ↓reduceIte, WP.spec_ok]
    rw [hi_eq, List.take_length] at hsup hcov hunc
    exact ⟨hsup, hcov, hunc⟩
  | succ n ih =>
    intro guarantors issuer_fc shortfall wg total_weight capped_sf sup cov uncov i
      hfuel hle hwg hcsf hsup hcov hunc
    unfold guaranteed_obligations.accumulate_several_pro_rata_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < guarantors.val.length := by omega
    have hbody : guaranteed_obligations.accumulate_several_pro_rata_loop.body
        guarantors issuer_fc shortfall wg total_weight capped_sf sup cov uncov i ⦃ cf =>
          match cf with
          | done opt => opt = none
          | cont (sup1, cov1, uncov1, i2) =>
              i2.val = i.val + 1 ∧
              u256Val sup1 = goSevSupportScaled issuer_fc.val wg.val total_weight.val (guarantors.val.take i2.val) ∧
              u256Val cov1 = goSevCoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val (guarantors.val.take i2.val) ∧
              u256Val uncov1 = goSevUncoveredScaled issuer_fc.val shortfall.val wg.val total_weight.val (guarantors.val.take i2.val) ⦄ := by
      unfold guaranteed_obligations.accumulate_several_pro_rata_loop.body
      have hlt : i < Slice.len guarantors := by
        have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
        scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨g, hg_eq, hg_val⟩ := WP.spec_imp_exists (Slice.index_usize_spec guarantors i (by scalar_tac))
      rw [hg_eq, bind_tc_ok]
      have hg_get : g = guarantors.val[i.val]'hi_lt := by simpa using hg_val
      apply go_bind_wp (go_u128_div_wp g.several_weight wg (Nat.ne_of_gt hwg)); intro nw hnw
      apply go_bind_wp (go_positive_cushion_spec g); intro cushion hcushion
      apply go_bind_wp (go_mul_u128_wide_spec cushion total_weight); intro cw hcw
      apply go_bind_wp (go_mul_u128_wide_spec nw issuer_fc); intro chs hchs
      apply go_bind_wp (go_cmp_u256_spec cw chs); intro ord1 hord1
      have hsup_t :
          (match ord1 with | RatioOrdering.Less => ok cw | RatioOrdering.Equal => ok cw | RatioOrdering.Greater => ok chs)
          ⦃ st => u256Val st = min (guarantorCushion g * total_weight.val) ((g.several_weight.val / wg.val) * issuer_fc.val) ⦄ := by
        cases ord1 with
        | Less =>
          simp only [WP.spec_ok]
          have h1 : guarantorCushion g * total_weight.val < (g.several_weight.val / wg.val) * issuer_fc.val := by
            rw [hcw, hchs, hcushion, hnw] at hord1; exact hord1
          rw [hcw, hcushion]; exact (Nat.min_eq_left (le_of_lt h1)).symm
        | Equal =>
          simp only [WP.spec_ok]
          have h1 : guarantorCushion g * total_weight.val = (g.several_weight.val / wg.val) * issuer_fc.val := by
            rw [hcw, hchs, hcushion, hnw] at hord1; exact hord1
          rw [hcw, hcushion, h1, min_self]
        | Greater =>
          simp only [WP.spec_ok]
          have h1 : (g.several_weight.val / wg.val) * issuer_fc.val < guarantorCushion g * total_weight.val := by
            rw [hcw, hchs, hcushion, hnw] at hord1; exact hord1
          rw [hchs, hnw]; exact (Nat.min_eq_right (le_of_lt h1)).symm
      apply go_bind_wp hsup_t; intro st hst
      apply go_bind_wp (add_u256_spec sup st); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some sup1 =>
        dsimp only at ho ⊢
        apply go_bind_wp (go_mul_u128_wide_spec nw capped_sf); intro csfs hcsfs
        apply go_bind_wp (go_cmp_u256_spec cw csfs); intro ord2 hord2
        have hcov_t :
            (match ord2 with | RatioOrdering.Less => ok cw | RatioOrdering.Equal => ok cw | RatioOrdering.Greater => ok csfs)
            ⦃ ct => u256Val ct = min (guarantorCushion g * total_weight.val)
              ((g.several_weight.val / wg.val) * min shortfall.val issuer_fc.val) ⦄ := by
          cases ord2 with
          | Less =>
            simp only [WP.spec_ok]
            have h1 : guarantorCushion g * total_weight.val < (g.several_weight.val / wg.val) * min shortfall.val issuer_fc.val := by
              rw [hcw, hcsfs, hcushion, hnw, hcsf] at hord2; exact hord2
            rw [hcw, hcushion]; exact (Nat.min_eq_left (le_of_lt h1)).symm
          | Equal =>
            simp only [WP.spec_ok]
            have h1 : guarantorCushion g * total_weight.val = (g.several_weight.val / wg.val) * min shortfall.val issuer_fc.val := by
              rw [hcw, hcsfs, hcushion, hnw, hcsf] at hord2; exact hord2
            rw [hcw, hcushion, h1, min_self]
          | Greater =>
            simp only [WP.spec_ok]
            have h1 : (g.several_weight.val / wg.val) * min shortfall.val issuer_fc.val < guarantorCushion g * total_weight.val := by
              rw [hcw, hcsfs, hcushion, hnw, hcsf] at hord2; exact hord2
            rw [hcsfs, hnw, hcsf]; exact (Nat.min_eq_right (le_of_lt h1)).symm
        apply go_bind_wp hcov_t; intro ct hct
        apply go_bind_wp (go_mul_u128_wide_spec nw shortfall); intro fsfs hfsfs
        apply go_bind_wp (sub_u256_spec fsfs ct); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some ut =>
          dsimp only at ho1 ⊢
          apply go_bind_wp (add_u256_spec cov ct); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some cov1 =>
            dsimp only at ho2 ⊢
            apply go_bind_wp (add_u256_spec uncov ut); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some uncov1 =>
              dsimp only at ho3 ⊢
              have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
                have : (Slice.len guarantors).val ≤ Usize.max := by scalar_tac
                have : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
                scalar_tac
              obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists
                (UScalar.add_spec (x := i) (y := 1#usize) hlen_bound)
              rw [hi2_eq, bind_tc_ok, WP.spec_ok]
              have hi2_v : i2.val = i.val + 1 := by scalar_tac
              have hut_eq : u256Val ut = (g.several_weight.val / wg.val) * shortfall.val -
                  min (guarantorCushion g * total_weight.val)
                    ((g.several_weight.val / wg.val) * min shortfall.val issuer_fc.val) := by
                rw [hfsfs, hnw] at ho1; rw [hct] at ho1; omega
              refine ⟨hi2_v, ?_, ?_, ?_⟩
              · rw [hi2_v, go_sev_support_take_succ _ _ _ _ _ hi_lt, ← hg_get, ho, hsup, hst]
              · rw [hi2_v, go_sev_covered_take_succ _ _ _ _ _ _ hi_lt, ← hg_get, ho2, hcov, hct]
              · rw [hi2_v, go_sev_uncovered_take_succ _ _ _ _ _ _ hi_lt, ← hg_get, ho3, hunc, hut_eq]
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists hbody
    rw [hcf_eq]; dsimp only
    cases cf with
    | done opt => rw [hcf_p]; simp only [WP.spec_ok]
    | cont st =>
      rcases st with ⟨sup1, cov1, uncov1, i2⟩
      obtain ⟨hi2_v, h1, h2, h3⟩ := hcf_p
      exact ih guarantors issuer_fc shortfall wg total_weight capped_sf sup1 cov1 uncov1 i2
        (by omega) (by omega) hwg hcsf h1 h2 h3

private theorem go_sev_scaled_to_q (fc sf wg tw : ℕ) (gs : List KernelGuarantorSpec)
    (hwg : 0 < wg) (htw : 0 < tw)
    (hdvd : ∀ g ∈ gs, wg ∣ g.several_weight.val) :
    (goSevSupportScaled fc wg tw gs : ℚ) / (tw : ℚ) =
      goSeveralSupportQ fc ((tw * wg : ℕ) : ℚ) gs ∧
    (goSevCoveredScaled fc sf wg tw gs : ℚ) / (tw : ℚ) =
      goSeveralCoveredQ fc sf ((tw * wg : ℕ) : ℚ) gs ∧
    (goSevUncoveredScaled fc sf wg tw gs : ℚ) / (tw : ℚ) =
      goSeveralUncoveredQ fc sf ((tw * wg : ℕ) : ℚ) gs := by
  have htw_q : (0 : ℚ) < (tw : ℚ) := Nat.cast_pos.mpr htw
  have hwg_q : (0 : ℚ) < (wg : ℚ) := Nat.cast_pos.mpr hwg
  induction gs with
  | nil => simp [goSevSupportScaled, goSevCoveredScaled, goSevUncoveredScaled,
      goSeveralSupportQ, goSeveralCoveredQ, goSeveralUncoveredQ]
  | cons g rest ih =>
    have hg_dvd : wg ∣ g.several_weight.val := hdvd g (List.mem_cons_self ..)
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun x hx => hdvd x (List.mem_cons_of_mem g hx))
    have hmul : g.several_weight.val / wg * wg = g.several_weight.val := Nat.div_mul_cancel hg_dvd
    have hw_ratio : ((g.several_weight.val / wg : ℕ) : ℚ) / (tw : ℚ) =
        (g.several_weight.val : ℚ) / ((tw * wg : ℕ) : ℚ) := by
      have h1 : ((g.several_weight.val / wg : ℕ) : ℚ) * (wg : ℚ) = (g.several_weight.val : ℚ) := by
        exact_mod_cast hmul
      rw [Nat.cast_mul, ← h1]; field_simp
    have hmin_div : ∀ (a b : ℕ), ((min (a * tw) b : ℕ) : ℚ) / (tw : ℚ) = min (a : ℚ) ((b : ℚ) / (tw : ℚ)) := by
      intro a b
      rcases le_total (a * tw) b with h | h
      · have hq : (a : ℚ) ≤ (b : ℚ) / (tw : ℚ) := by
          rw [le_div_iff₀ htw_q]; exact_mod_cast h
        rw [Nat.min_eq_left h, min_eq_left hq, Nat.cast_mul, mul_div_cancel_right₀ _ (ne_of_gt htw_q)]
      · have hq : (b : ℚ) / (tw : ℚ) ≤ (a : ℚ) := by
          rw [div_le_iff₀ htw_q]; exact_mod_cast h
        rw [Nat.min_eq_right h, min_eq_right hq]
    have hle_sf : min (guarantorCushion g * tw) (g.several_weight.val / wg * min sf fc) ≤
        g.several_weight.val / wg * sf :=
      le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left _ (Nat.min_le_left _ _))
    refine ⟨?_, ?_, ?_⟩
    · simp only [goSevSupportScaled, goSeveralSupportQ, Nat.cast_add, add_div, ih1]
      rw [hmin_div, Nat.cast_mul, mul_div_right_comm, hw_ratio]
    · simp only [goSevCoveredScaled, goSeveralCoveredQ, Nat.cast_add, add_div, ih2]
      rw [hmin_div, Nat.cast_mul, Nat.cast_min, mul_div_right_comm, hw_ratio]
    · simp only [goSevUncoveredScaled, goSeveralUncoveredQ, Nat.cast_add, add_div, ih3]
      rw [Nat.cast_sub hle_sf, sub_div, hmin_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_min,
        mul_div_right_comm, mul_div_right_comm, hw_ratio]

private theorem go_reduce_u256_over_u128_sum_spec
    (pos neg : U256) (d1 d2 : Std.U128) (hd1 : 0 < d1.val) :
    guaranteed_obligations.reduce_signed_u256_over_u128_sum pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < r.den.val ∧
          (r.num.val : ℚ) / (r.den.val : ℚ) =
            ((u256Val pos : ℚ) - (u256Val neg : ℚ)) / ((d1.val : ℚ) + (d2.val : ℚ)) ⦄ := by
  unfold guaranteed_obligations.reduce_signed_u256_over_u128_sum
  have hsum_pos : 0 < d1.val + d2.val := by omega
  have hsum_q : (0 : ℚ) < (d1.val : ℚ) + (d2.val : ℚ) := by exact_mod_cast hsum_pos
  apply go_bind_wp (add_u256_u128_spec { hi := 0#u128, lo := d1 } d2); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some den_wide =>
    dsimp only at ho ⊢
    have hdw_val : u256Val den_wide = d1.val + d2.val := by
      have h0 : u256Val { hi := 0#u128, lo := d1 } = d1.val := by unfold u256Val; simp
      rw [ho, h0]
    have hdw_q : (u256Val den_wide : ℚ) = (d1.val : ℚ) + (d2.val : ℚ) := by exact_mod_cast hdw_val
    by_cases hhi0 : den_wide.hi = 0#u128
    · simp only [hhi0, ↓reduceIte]
      have hlo_eq : den_wide.lo.val = d1.val + d2.val := by
        have : u256Val den_wide = den_wide.lo.val := by unfold u256Val; rw [hhi0]; simp
        omega
      apply go_bind_wp (reduce_signed_u256_over_u128_spec pos neg den_wide.lo); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨num, den⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hden_pos, _, hcross⟩ := ho1
        change ok (some ({ num := num, den := den } : RationalI128)) ⦃ _ => _ ⦄
        rw [WP.spec_ok]; dsimp only
        refine ⟨hden_pos, ?_⟩
        rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)) (ne_of_gt hsum_q)]
        have hq := congrArg (fun z : ℤ => (z : ℚ)) hcross
        have hlo_q : (den_wide.lo.val : ℚ) = (d1.val : ℚ) + (d2.val : ℚ) := by exact_mod_cast hlo_eq
        simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, hlo_q] using hq
    · simp only [hhi0, ↓reduceIte]
      have hsign_branch : ∀ (signFn : Std.U128 → Result (Option Std.I128)) (m : U256),
          (∀ (num_u den_u : Std.U128), 0 < den_u.val →
            (num_u.val : ℚ) / (den_u.val : ℚ) = (u256Val m : ℚ) / (u256Val den_wide : ℚ) →
            (do
              let o4 ← signFn num_u
              match o4 with
              | none => ok none
              | some num => ok (some ({ num, den := den_u } : RationalI128))) ⦃ opt =>
                match opt with
                | none => True
                | some r =>
                    0 < r.den.val ∧
                    (r.num.val : ℚ) / (r.den.val : ℚ) =
                      ((u256Val pos : ℚ) - (u256Val neg : ℚ)) / ((d1.val : ℚ) + (d2.val : ℚ)) ⦄) →
          0 < u256Val m →
          (if m.hi = 0#u128 then do
            let o2 ← wide.div_rem_u256_by_u128 den_wide m.lo
            match o2 with
            | none => ok none
            | some p =>
              let (_, rem) := p
              let g ← wide.gcd_u128 m.lo rem
              let o3 ← wide.div_rem_u256_by_u128 den_wide g
              match o3 with
              | none => ok none
              | some p1 =>
                let (den_red, _) := p1
                if den_red.hi != 0#u128 then ok none
                else
                  let num_u ← m.lo / g
                  let o4 ← signFn num_u
                  match o4 with
                  | none => ok none
                  | some num => ok (some ({ num, den := den_red.lo } : RationalI128))
          else
            if m.hi = 1#u128 then
              if m.lo = 0#u128 then
                if den_wide.lo = 0#u128 then do
                  let o2 ← signFn 1#u128
                  match o2 with
                  | none => ok none
                  | some num => ok (some ({ num, den := 1#u128 } : RationalI128))
                else do
                  let o2 ← wide.gcd_u256_u128 m den_wide.lo
                  match o2 with
                  | none => ok none
                  | some g =>
                    let o3 ← wide.div_rem_u256_by_u128 m g
                    match o3 with
                    | none => ok none
                    | some p =>
                      let (num_red, _) := p
                      let o4 ← wide.div_rem_u256_by_u128 den_wide g
                      match o4 with
                      | none => ok none
                      | some p1 =>
                        let (den_red, _) := p1
                        if num_red.hi != 0#u128 then ok none
                        else if den_red.hi != 0#u128 then ok none
                        else
                          let o5 ← signFn num_red.lo
                          match o5 with
                          | none => ok none
                          | some num => ok (some ({ num, den := den_red.lo } : RationalI128))
              else ok none
            else ok none) ⦃ opt =>
              match opt with
              | none => True
              | some r =>
                  0 < r.den.val ∧
                  (r.num.val : ℚ) / (r.den.val : ℚ) =
                    ((u256Val pos : ℚ) - (u256Val neg : ℚ)) / ((d1.val : ℚ) + (d2.val : ℚ)) ⦄ := by
        intro signFn m hfinish hm_pos
        have hdw_hi_le : den_wide.hi.val = 1 := by
          have hd1_lt : d1.val < 2 ^ 128 := by
            have : d1.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
            have : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
            omega
          have hd2_lt : d2.val < 2 ^ 128 := by
            have : d2.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
            have : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
            omega
          have hhi_pos : 0 < den_wide.hi.val := go_u128_pos hhi0
          unfold u256Val at hdw_val; omega
        by_cases hmhi0 : m.hi = 0#u128
        · simp only [hmhi0, ↓reduceIte]
          have hm_lo_eq : u256Val m = m.lo.val := by unfold u256Val; rw [hmhi0]; simp
          have hmlo_pos : 0 < m.lo.val := by omega
          apply go_bind_wp (div_rem_u256_by_u128_spec den_wide m.lo); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some p =>
            rcases p with ⟨q_d, rem⟩; dsimp only at ho2 ⊢
            obtain ⟨_, hrem_lt, hdiv_d⟩ := ho2
            apply go_bind_wp (gcd_u128_spec m.lo rem); intro g hg
            have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hmlo_pos
            have hmod : u256Val den_wide % m.lo.val = rem.val := by
              rw [← hdiv_d, mul_comm (u256Val q_d) m.lo.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
            have hg_dvd_m : g.val ∣ m.lo.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
            have hg_dvd_d : g.val ∣ u256Val den_wide := by
              have hgcd : g.val = Nat.gcd m.lo.val (u256Val den_wide) := by
                rw [hg, ← hmod, Nat.gcd_comm m.lo.val, ← Nat.gcd_rec]
              rw [hgcd]; exact Nat.gcd_dvd_right _ _
            apply go_bind_wp (div_rem_u256_by_u128_spec den_wide g); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p1 =>
              rcases p1 with ⟨den_red, r_dr⟩; dsimp only at ho3 ⊢
              obtain ⟨_, hrdr_lt, hdiv_dr⟩ := ho3
              have hdr_eq : u256Val den_red * g.val = u256Val den_wide :=
                go_nat_div_exact_mul hg_dvd_d hrdr_lt hdiv_dr
              change (if (den_red.hi != 0#u128) = true then ok none else _) ⦃ _ => _ ⦄
              by_cases hdr_hi : (den_red.hi != 0#u128) = true
              · simp only [hdr_hi, ↓reduceIte, WP.spec_ok]
              · simp only [hdr_hi, Bool.false_eq_true, ↓reduceIte]
                have hdr_val : u256Val den_red = den_red.lo.val := go_u256_hi_eq_zero den_red hdr_hi
                have hdr_pos : 0 < den_red.lo.val := by
                  by_contra h0; have : den_red.lo.val = 0 := by omega
                  rw [hdr_val, this, zero_mul] at hdr_eq; omega
                apply go_bind_wp (go_u128_div_wp m.lo g (Nat.ne_of_gt hg_pos)); intro num_u hnum_u
                have hnum_mul : num_u.val * g.val = m.lo.val := by
                  rw [hnum_u]; exact Nat.div_mul_cancel hg_dvd_m
                refine hfinish num_u den_red.lo hdr_pos ?_
                have hcross : num_u.val * u256Val den_wide = u256Val m * den_red.lo.val := by
                  rw [hm_lo_eq, ← hnum_mul, ← hdr_eq, hdr_val]; ring
                rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdr_pos)) (by rw [hdw_q]; exact ne_of_gt hsum_q)]
                have hq := congrArg (fun k : ℕ => (k : ℚ)) hcross
                simpa only [Nat.cast_mul] using hq
        · simp only [hmhi0, ↓reduceIte]
          by_cases hmhi1 : m.hi = 1#u128
          · simp only [hmhi1, ↓reduceIte]
            by_cases hmlo0 : m.lo = 0#u128
            · simp only [hmlo0, ↓reduceIte]
              have hm_val : u256Val m = 2 ^ 128 := by
                unfold u256Val; rw [hmhi1, hmlo0]; simp
              by_cases hdwlo0 : den_wide.lo = 0#u128
              · simp only [hdwlo0, ↓reduceIte]
                have hdw_eq : u256Val den_wide = 2 ^ 128 := by
                  unfold u256Val; rw [hdw_hi_le, hdwlo0]; simp
                refine hfinish 1#u128 1#u128 (by decide) ?_
                rw [hm_val, hdw_eq, div_self (by norm_num)]; simp
              · simp only [hdwlo0, ↓reduceIte]
                have hdw_eq : u256Val den_wide = 2 ^ 128 + den_wide.lo.val := by
                  unfold u256Val; rw [hdw_hi_le]; ring
                apply go_bind_wp (gcd_u256_u128_spec m den_wide.lo); intro o2 ho2
                cases o2 with
                | none => simp only [WP.spec_ok]
                | some g =>
                  dsimp only at ho2 ⊢
                  obtain ⟨_, hg_pos, hg_eq⟩ := ho2
                  have hg_dvd_m : g.val ∣ u256Val m := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
                  have hg_dvd_lo : g.val ∣ den_wide.lo.val := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
                  have hg_dvd_d : g.val ∣ u256Val den_wide := by
                    rw [hdw_eq, ← hm_val]; exact Nat.dvd_add hg_dvd_m hg_dvd_lo
                  apply go_bind_wp (div_rem_u256_by_u128_spec m g); intro o3 ho3
                  cases o3 with
                  | none => simp only [WP.spec_ok]
                  | some p =>
                    rcases p with ⟨num_red, r_nr⟩; dsimp only at ho3 ⊢
                    obtain ⟨_, hrnr_lt, hdiv_nr⟩ := ho3
                    have hnr_eq : u256Val num_red * g.val = u256Val m :=
                      go_nat_div_exact_mul hg_dvd_m hrnr_lt hdiv_nr
                    apply go_bind_wp (div_rem_u256_by_u128_spec den_wide g); intro o4 ho4
                    cases o4 with
                    | none => simp only [WP.spec_ok]
                    | some p1 =>
                      rcases p1 with ⟨den_red, r_dr⟩; dsimp only at ho4 ⊢
                      obtain ⟨_, hrdr_lt, hdiv_dr⟩ := ho4
                      have hdr_eq : u256Val den_red * g.val = u256Val den_wide :=
                        go_nat_div_exact_mul hg_dvd_d hrdr_lt hdiv_dr
                      change (if (num_red.hi != 0#u128) = true then ok none
                        else if (den_red.hi != 0#u128) = true then ok none else _) ⦃ _ => _ ⦄
                      by_cases hnr_hi : (num_red.hi != 0#u128) = true
                      · simp only [hnr_hi, ↓reduceIte, WP.spec_ok]
                      · simp only [hnr_hi, Bool.false_eq_true, ↓reduceIte]
                        by_cases hdr_hi : (den_red.hi != 0#u128) = true
                        · simp only [hdr_hi, ↓reduceIte, WP.spec_ok]
                        · simp only [hdr_hi, Bool.false_eq_true, ↓reduceIte]
                          have hnr_val : u256Val num_red = num_red.lo.val := go_u256_hi_eq_zero num_red hnr_hi
                          have hdr_val : u256Val den_red = den_red.lo.val := go_u256_hi_eq_zero den_red hdr_hi
                          have hdr_pos : 0 < den_red.lo.val := by
                            by_contra h0; have : den_red.lo.val = 0 := by omega
                            rw [hdr_val, this, zero_mul] at hdr_eq; omega
                          refine hfinish num_red.lo den_red.lo hdr_pos ?_
                          have hcross : num_red.lo.val * u256Val den_wide = u256Val m * den_red.lo.val := by
                            rw [← hnr_eq, ← hdr_eq, hnr_val, hdr_val]; ring
                          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdr_pos)) (by rw [hdw_q]; exact ne_of_gt hsum_q)]
                          have hq := congrArg (fun k : ℕ => (k : ℚ)) hcross
                          simpa only [Nat.cast_mul] using hq
            · simp only [hmlo0, ↓reduceIte, WP.spec_ok]
          · simp only [hmhi1, ↓reduceIte, WP.spec_ok]
      apply go_bind_wp (go_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord ⊢
        apply go_bind_wp (sub_u256_spec neg pos); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho1 ⊢
          have hneg_m : (u256Val m : ℚ) = (u256Val neg : ℚ) - (u256Val pos : ℚ) := by
            have := congrArg (fun k : ℕ => (k : ℚ)) ho1; push_cast at this; linarith
          refine hsign_branch wide.negate_u128_to_i128 m (fun num_u den_u hden_u hrat => ?_) (by omega)
          apply go_bind_wp (negate_u128_to_i128_spec num_u); intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some num =>
            simp only [WP.spec_ok]
            refine ⟨hden_u, ?_⟩
            rw [ho4, Int.cast_neg, Int.cast_natCast, neg_div, hrat, hneg_m, hdw_q]; ring
      | Equal =>
        simp only [WP.spec_ok]
        refine ⟨by decide, ?_⟩
        rw [hord]; simp
      | Greater =>
        dsimp only at hord ⊢
        apply go_bind_wp (sub_u256_spec pos neg); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho1 ⊢
          have hpos_m : (u256Val m : ℚ) = (u256Val pos : ℚ) - (u256Val neg : ℚ) := by
            have := congrArg (fun k : ℕ => (k : ℚ)) ho1; push_cast at this; linarith
          refine hsign_branch wide.u128_to_non_negative_i128 m (fun num_u den_u hden_u hrat => ?_) (by omega)
          apply go_bind_wp (u128_to_non_negative_i128_spec num_u); intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some num =>
            simp only [WP.spec_ok]
            refine ⟨hden_u, ?_⟩
            rw [ho4.1, Int.cast_natCast, hrat, hpos_m, hdw_q]

/-- Full exact specification of `evaluate_guaranteed_obligations`, including
    strict validation precedence on every error variant (including `Overflow`). -/
def GuaranteedObligationPost (input : KernelGuaranteedObligationInput)
    (gs : List KernelGuarantorSpec)
    (res : core.result.Result KernelGuaranteedObligationAudit GuaranteedObligationKernelError) : Prop :=
  match res with
  | .Err .ZeroIssuerFixedCharges => input.issuer_fixed_charges.val = 0
  | .Err .TooManyGuarantors => 0 < input.issuer_fixed_charges.val ∧ 12 < gs.length
  | .Err .MissingGuarantors =>
      0 < input.issuer_fixed_charges.val ∧ gs.length ≤ 12 ∧
      input.regime ≠ KernelGuarantyRegime.Unguaranteed ∧ gs.length = 0
  | .Err (.ZeroSeveralWeight idx) =>
      0 < input.issuer_fixed_charges.val ∧ gs.length ≤ 12 ∧
      input.regime = KernelGuarantyRegime.SeveralProRata ∧ 0 < gs.length ∧
      ∃ (hidx : idx.val < gs.length),
        (gs[idx.val]'hidx).several_weight.val = 0 ∧
        ∀ (k : ℕ) (hk : k < idx.val), 0 < (gs[k]'(by omega)).several_weight.val
  | .Err .Overflow =>
      0 < input.issuer_fixed_charges.val ∧ gs.length ≤ 12 ∧
      (input.regime ≠ KernelGuarantyRegime.Unguaranteed → 0 < gs.length) ∧
      (input.regime = KernelGuarantyRegime.SeveralProRata →
        ∀ (k : ℕ) (hk : k < gs.length), 0 < (gs[k]'hk).several_weight.val)
  | .Ok audit =>
      0 < input.issuer_fixed_charges.val ∧ gs.length ≤ 12 ∧
      (input.regime ≠ KernelGuarantyRegime.Unguaranteed → 0 < gs.length) ∧
      (input.regime = KernelGuarantyRegime.SeveralProRata →
        ∀ (k : ℕ) (hk : k < gs.length), 0 < (gs[k]'hk).several_weight.val) ∧
      audit.guarantor_count.val = gs.length ∧
      audit.total_guarantor_ebit.val = goEbitSum gs ∧
      audit.total_guarantor_fixed_charges.val = goFcSum gs ∧
      audit.total_syndicate_excess_cushion.val = goCushionSum gs ∧
      audit.solvent_guarantor_count.val = goSolventCount gs ∧
      audit.issuer_charge_shortfall.val = issuerShortfallNat input.issuer_ebit.val input.issuer_fixed_charges.val ∧
      0 < audit.standalone_coverage.den.val ∧
      (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) =
        (input.issuer_ebit.val : ℚ) / (input.issuer_fixed_charges.val : ℚ) ∧
      0 < audit.naive_consolidated_coverage.den.val ∧
      (audit.naive_consolidated_coverage.num.val : ℚ) / (audit.naive_consolidated_coverage.den.val : ℚ) =
        ((input.issuer_ebit.val : ℚ) + (goEbitSum gs : ℚ)) /
          ((input.issuer_fixed_charges.val : ℚ) + (goFcSum gs : ℚ)) ∧
      0 < audit.effective_guarantor_support.den.val ∧
      0 < audit.effective_backed_coverage.den.val ∧
      (audit.effective_backed_coverage.num.val : ℚ) / (audit.effective_backed_coverage.den.val : ℚ) =
        ((input.issuer_ebit.val : ℚ) +
          (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ)) /
          (input.issuer_fixed_charges.val : ℚ) ∧
      0 < audit.shortfall_covered_by_guarantors.den.val ∧
      0 < audit.uncovered_charge_shortfall.den.val ∧
      (input.regime = KernelGuarantyRegime.Unguaranteed →
        (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ) = 0 ∧
        (audit.shortfall_covered_by_guarantors.num.val : ℚ) / (audit.shortfall_covered_by_guarantors.den.val : ℚ) = 0 ∧
        (audit.uncovered_charge_shortfall.num.val : ℚ) / (audit.uncovered_charge_shortfall.den.val : ℚ) =
          (audit.issuer_charge_shortfall.val : ℚ)) ∧
      (input.regime = KernelGuarantyRegime.JointAndSeveral →
        (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ) =
          (goCushionSum gs : ℚ) ∧
        (audit.shortfall_covered_by_guarantors.num.val : ℚ) / (audit.shortfall_covered_by_guarantors.den.val : ℚ) =
          min (goCushionSum gs : ℚ) (audit.issuer_charge_shortfall.val : ℚ) ∧
        (audit.uncovered_charge_shortfall.num.val : ℚ) / (audit.uncovered_charge_shortfall.den.val : ℚ) =
          (audit.issuer_charge_shortfall.val : ℚ) -
            min (goCushionSum gs : ℚ) (audit.issuer_charge_shortfall.val : ℚ)) ∧
      (input.regime = KernelGuarantyRegime.SeveralProRata →
        0 < goWeightSum gs ∧
        (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ) =
          goSeveralSupportQ input.issuer_fixed_charges.val (goWeightSum gs : ℚ) gs ∧
        (audit.shortfall_covered_by_guarantors.num.val : ℚ) / (audit.shortfall_covered_by_guarantors.den.val : ℚ) =
          goSeveralCoveredQ input.issuer_fixed_charges.val audit.issuer_charge_shortfall.val (goWeightSum gs : ℚ) gs ∧
        (audit.uncovered_charge_shortfall.num.val : ℚ) / (audit.uncovered_charge_shortfall.den.val : ℚ) =
          goSeveralUncoveredQ input.issuer_fixed_charges.val audit.issuer_charge_shortfall.val (goWeightSum gs : ℚ) gs) ∧
      0 < audit.double_barreled_consolidated_coverage.den.val ∧
      (input.regime = KernelGuarantyRegime.Unguaranteed →
        audit.guarantor_distress_masked = false ∧
        (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
          (audit.double_barreled_consolidated_coverage.den.val : ℚ) =
          (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ)) ∧
      (input.regime ≠ KernelGuarantyRegime.Unguaranteed →
        (audit.guarantor_distress_masked = true ↔
          (audit.naive_consolidated_coverage.num.val : ℚ) / (audit.naive_consolidated_coverage.den.val : ℚ) <
            (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ)) ∧
        (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
          (audit.double_barreled_consolidated_coverage.den.val : ℚ) =
          max ((audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ))
            ((audit.naive_consolidated_coverage.num.val : ℚ) / (audit.naive_consolidated_coverage.den.val : ℚ))) ∧
      (audit.guaranty_adds_value = true ↔
        0 < (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ))

private theorem go_compute_regime_outputs_spec
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (totals : SyndicateTotals) (shortfall : Std.U128) (standalone_coverage : RationalI128)
    (hfc : 0 < input.issuer_fixed_charges.val)
    (hstandalone_den : 0 < standalone_coverage.den.val)
    (hstandalone_q : (standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ) =
      (input.issuer_ebit.val : ℚ) / (input.issuer_fixed_charges.val : ℚ))
    (hcush : totals.total_cushion.val = goCushionSum guarantors.val)
    (hwg : 0 < totals.weight_gcd.val)
    (hsev : input.regime = KernelGuarantyRegime.SeveralProRata →
      (∀ (k : ℕ) (hk : k < guarantors.val.length),
        totals.weight_gcd.val ∣ (guarantors.val[k]'hk).several_weight.val) ∧
      0 < totals.total_weight.val ∧
      totals.total_weight.val * totals.weight_gcd.val = goWeightSum guarantors.val) :
    guaranteed_obligations.compute_regime_outputs input guarantors totals shortfall standalone_coverage ⦃ opt =>
      match opt with
      | none => True
      | some reg =>
          0 < reg.effective_guarantor_support.den.val ∧
          0 < reg.effective_backed_coverage.den.val ∧
          (reg.effective_backed_coverage.num.val : ℚ) / (reg.effective_backed_coverage.den.val : ℚ) =
            ((input.issuer_ebit.val : ℚ) +
              (reg.effective_guarantor_support.num.val : ℚ) / (reg.effective_guarantor_support.den.val : ℚ)) /
              (input.issuer_fixed_charges.val : ℚ) ∧
          0 < reg.shortfall_covered_by_guarantors.den.val ∧
          0 < reg.uncovered_charge_shortfall.den.val ∧
          (input.regime = KernelGuarantyRegime.Unguaranteed →
            (reg.effective_guarantor_support.num.val : ℚ) / (reg.effective_guarantor_support.den.val : ℚ) = 0 ∧
            (reg.shortfall_covered_by_guarantors.num.val : ℚ) / (reg.shortfall_covered_by_guarantors.den.val : ℚ) = 0 ∧
            (reg.uncovered_charge_shortfall.num.val : ℚ) / (reg.uncovered_charge_shortfall.den.val : ℚ) =
              (shortfall.val : ℚ)) ∧
          (input.regime = KernelGuarantyRegime.JointAndSeveral →
            (reg.effective_guarantor_support.num.val : ℚ) / (reg.effective_guarantor_support.den.val : ℚ) =
              (goCushionSum guarantors.val : ℚ) ∧
            (reg.shortfall_covered_by_guarantors.num.val : ℚ) / (reg.shortfall_covered_by_guarantors.den.val : ℚ) =
              min (goCushionSum guarantors.val : ℚ) (shortfall.val : ℚ) ∧
            (reg.uncovered_charge_shortfall.num.val : ℚ) / (reg.uncovered_charge_shortfall.den.val : ℚ) =
              (shortfall.val : ℚ) - min (goCushionSum guarantors.val : ℚ) (shortfall.val : ℚ)) ∧
          (input.regime = KernelGuarantyRegime.SeveralProRata →
            0 < goWeightSum guarantors.val ∧
            (reg.effective_guarantor_support.num.val : ℚ) / (reg.effective_guarantor_support.den.val : ℚ) =
              goSeveralSupportQ input.issuer_fixed_charges.val (goWeightSum guarantors.val : ℚ) guarantors.val ∧
            (reg.shortfall_covered_by_guarantors.num.val : ℚ) / (reg.shortfall_covered_by_guarantors.den.val : ℚ) =
              goSeveralCoveredQ input.issuer_fixed_charges.val shortfall.val (goWeightSum guarantors.val : ℚ) guarantors.val ∧
            (reg.uncovered_charge_shortfall.num.val : ℚ) / (reg.uncovered_charge_shortfall.den.val : ℚ) =
              goSeveralUncoveredQ input.issuer_fixed_charges.val shortfall.val (goWeightSum guarantors.val : ℚ) guarantors.val) ⦄ := by
  unfold guaranteed_obligations.compute_regime_outputs
  have hfc_q : (0 : ℚ) < (input.issuer_fixed_charges.val : ℚ) := Nat.cast_pos.mpr hfc
  cases hreg : input.regime with
  | Unguaranteed =>
    simp only [WP.spec_ok]
    have h0 : (0#u128).val = 0 := by decide
    have h1 : (1#u128).val = 1 := by decide
    refine ⟨by decide, hstandalone_den, ?_, by decide, by decide, ?_,
      fun h => KernelGuarantyRegime.noConfusion h, fun h => KernelGuarantyRegime.noConfusion h⟩
    · rw [hstandalone_q, h0, h1]; simp
    · intro _; rw [h0, h1]; simp
  | JointAndSeveral =>
    dsimp only
    apply go_bind_wp (go_scale_i128_acc_spec input.issuer_ebit 1#u128); intro ebit_acc hebit_acc
    apply go_bind_wp (add_u256_spec ebit_acc.pos { hi := 0#u128, lo := totals.total_cushion }); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some eff_pos =>
      dsimp only at ho ⊢
      apply go_bind_wp (reduce_signed_u256_over_u128_spec eff_pos ebit_acc.neg input.issuer_fixed_charges)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨ec_num, ec_den⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hec_den, _, hec_cross⟩ := ho1
        have hcov_step :
            (if totals.total_cushion < shortfall then ok totals.total_cushion else ok shortfall) ⦃ cov =>
              cov.val = min totals.total_cushion.val shortfall.val ⦄ := by
          by_cases hlt : totals.total_cushion < shortfall
          · simp only [hlt, ↓reduceIte, WP.spec_ok]
            have : totals.total_cushion.val < shortfall.val := by scalar_tac
            exact (Nat.min_eq_left (le_of_lt this)).symm
          · simp only [hlt, ↓reduceIte, WP.spec_ok]
            have : shortfall.val ≤ totals.total_cushion.val := by scalar_tac
            exact (Nat.min_eq_right this).symm
        apply go_bind_wp hcov_step; intro covered hcov
        have hcov_le : covered.val ≤ shortfall.val := by rw [hcov]; exact Nat.min_le_right _ _
        apply go_bind_wp (go_u128_sub_wp shortfall covered hcov_le); intro uncovered hunc
        simp only [WP.spec_ok]
        have h1 : (1#u128).val = 1 := by decide
        have hcw_val : u256Val { hi := 0#u128, lo := totals.total_cushion } = totals.total_cushion.val := by
          unfold u256Val; simp
        have hec_q : (ec_num.val : ℚ) / (ec_den.val : ℚ) =
            ((input.issuer_ebit.val : ℚ) + (totals.total_cushion.val : ℚ)) /
              (input.issuer_fixed_charges.val : ℚ) := by
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hec_den)) (ne_of_gt hfc_q)]
          have h1q := congrArg (fun z : ℤ => (z : ℚ)) hec_cross
          have h2q := congrArg (fun z : ℤ => (z : ℚ)) hebit_acc
          have h3q : (u256Val eff_pos : ℚ) = (u256Val ebit_acc.pos : ℚ) + (totals.total_cushion.val : ℚ) := by
            rw [ho, hcw_val, Nat.cast_add]
          simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, h1, Nat.cast_one, mul_one] at h1q h2q
          have hnet : (u256Val eff_pos : ℚ) - (u256Val ebit_acc.neg : ℚ) =
              (input.issuer_ebit.val : ℚ) + (totals.total_cushion.val : ℚ) := by linarith
          rw [hnet] at h1q; exact h1q
        refine ⟨by decide, hec_den, ?_, by decide, by decide,
          fun h => KernelGuarantyRegime.noConfusion h, ?_, fun h => KernelGuarantyRegime.noConfusion h⟩
        · rw [hec_q, h1]; simp
        · intro _
          rw [h1, hcush] at *
          have hcov_q : (covered.val : ℚ) = min (goCushionSum guarantors.val : ℚ) (shortfall.val : ℚ) := by
            rw [hcov, hcush]; exact Nat.cast_min (goCushionSum guarantors.val) shortfall.val
          refine ⟨by simp, by simpa using hcov_q, ?_⟩
          rw [hunc, Nat.cast_sub hcov_le, hcov_q]; simp
  | SeveralProRata =>
    dsimp only
    unfold guaranteed_obligations.compute_several_regime_outputs
    obtain ⟨hdvd_idx, htw_pos, htw_mul⟩ := hsev hreg
    have hdvd_mem : ∀ g ∈ guarantors.val, totals.weight_gcd.val ∣ g.several_weight.val := by
      intro g hg
      obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
      rw [← hgk]; exact hdvd_idx k hk
    have hwsum_pos : 0 < goWeightSum guarantors.val := by
      rw [← htw_mul]; exact Nat.mul_pos htw_pos hwg
    have hacc_sev : guaranteed_obligations.accumulate_several_pro_rata
        guarantors input.issuer_fixed_charges shortfall totals.weight_gcd totals.total_weight ⦃ opt =>
          match opt with
          | none => True
          | some sev =>
              u256Val sev.support = goSevSupportScaled input.issuer_fixed_charges.val
                totals.weight_gcd.val totals.total_weight.val guarantors.val ∧
              u256Val sev.covered = goSevCoveredScaled input.issuer_fixed_charges.val shortfall.val
                totals.weight_gcd.val totals.total_weight.val guarantors.val ∧
              u256Val sev.uncovered = goSevUncoveredScaled input.issuer_fixed_charges.val shortfall.val
                totals.weight_gcd.val totals.total_weight.val guarantors.val ⦄ := by
      unfold guaranteed_obligations.accumulate_several_pro_rata
      have hcsf_step :
          (if shortfall < input.issuer_fixed_charges then ok shortfall else ok input.issuer_fixed_charges) ⦃ csf =>
            csf.val = min shortfall.val input.issuer_fixed_charges.val ⦄ := by
        by_cases hlt : shortfall < input.issuer_fixed_charges
        · simp only [hlt, ↓reduceIte, WP.spec_ok]
          have : shortfall.val < input.issuer_fixed_charges.val := by scalar_tac
          exact (Nat.min_eq_left (le_of_lt this)).symm
        · simp only [hlt, ↓reduceIte, WP.spec_ok]
          have : input.issuer_fixed_charges.val ≤ shortfall.val := by scalar_tac
          exact (Nat.min_eq_right this).symm
      apply go_bind_wp hcsf_step; intro csf hcsf
      exact go_acc_several_loop_spec guarantors.val.length guarantors
        input.issuer_fixed_charges shortfall totals.weight_gcd totals.total_weight csf
        { hi := 0#u128, lo := 0#u128 } { hi := 0#u128, lo := 0#u128 } { hi := 0#u128, lo := 0#u128 } 0#usize
        (by simp) (by simp) hwg hcsf
        (by rw [go_zero_u256_val]; simp [goSevSupportScaled])
        (by rw [go_zero_u256_val]; simp [goSevCoveredScaled])
        (by rw [go_zero_u256_val]; simp [goSevUncoveredScaled])
    apply go_bind_wp hacc_sev
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some sev =>
      dsimp only at ho ⊢
      obtain ⟨hsup_v, hcov_v, hunc_v⟩ := ho
      obtain ⟨hq_sup, hq_cov, hq_unc⟩ := go_sev_scaled_to_q
        input.issuer_fixed_charges.val shortfall.val totals.weight_gcd.val totals.total_weight.val
        guarantors.val hwg htw_pos hdvd_mem
      rw [htw_mul] at hq_sup hq_cov hq_unc
      have htw_q : (0 : ℚ) < (totals.total_weight.val : ℚ) := Nat.cast_pos.mpr htw_pos
      apply go_bind_wp (reduce_u256_over_u128_spec sev.support totals.total_weight); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨sup_num, sup_den⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hsup_den, _, hsup_cross⟩ := ho1
        have hsup_q : (sup_num.val : ℚ) / (sup_den.val : ℚ) =
            (u256Val sev.support : ℚ) / (totals.total_weight.val : ℚ) := by
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsup_den)) (ne_of_gt htw_q)]
          have hc := congrArg (fun k : ℕ => (k : ℚ)) hsup_cross; simpa only [Nat.cast_mul] using hc
        apply go_bind_wp (reduce_u256_over_u128_spec sev.covered totals.total_weight); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨cov_num, cov_den⟩; dsimp only at ho2 ⊢
          obtain ⟨_, hcov_den, _, hcov_cross⟩ := ho2
          have hcov_q : (cov_num.val : ℚ) / (cov_den.val : ℚ) =
              (u256Val sev.covered : ℚ) / (totals.total_weight.val : ℚ) := by
            rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcov_den)) (ne_of_gt htw_q)]
            have hc := congrArg (fun k : ℕ => (k : ℚ)) hcov_cross; simpa only [Nat.cast_mul] using hc
          apply go_bind_wp (reduce_u256_over_u128_spec sev.uncovered totals.total_weight); intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some p2 =>
            rcases p2 with ⟨unc_num, unc_den⟩; dsimp only at ho3 ⊢
            obtain ⟨_, hunc_den, _, hunc_cross⟩ := ho3
            have hunc_q : (unc_num.val : ℚ) / (unc_den.val : ℚ) =
                (u256Val sev.uncovered : ℚ) / (totals.total_weight.val : ℚ) := by
              rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hunc_den)) (ne_of_gt htw_q)]
              have hc := congrArg (fun k : ℕ => (k : ℚ)) hunc_cross; simpa only [Nat.cast_mul] using hc
            apply go_bind_wp (go_scale_i128_acc_spec input.issuer_ebit totals.total_weight)
            intro ebit_scaled hebit_scaled
            apply go_bind_wp (add_u256_spec ebit_scaled.pos sev.support); intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some eff_pos =>
              dsimp only at ho4 ⊢
              apply go_bind_wp (go_reduce_signed_u256_over_product_spec
                eff_pos ebit_scaled.neg totals.total_weight input.issuer_fixed_charges)
              intro o5 ho5
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some ebc =>
                dsimp only at ho5 ⊢
                obtain ⟨_, _, hebc_den, hebc_cross⟩ := ho5
                change ok (some ({
                  effective_guarantor_support := { num := sup_num, den := sup_den },
                  effective_backed_coverage := ebc,
                  shortfall_covered_by_guarantors := { num := cov_num, den := cov_den },
                  uncovered_charge_shortfall := { num := unc_num, den := unc_den }
                } : RegimeOutputs)) ⦃ _ => _ ⦄
                rw [WP.spec_ok]; dsimp only
                have hebc_q : (ebc.num.val : ℚ) / (ebc.den.val : ℚ) =
                    ((input.issuer_ebit.val : ℚ) + (sup_num.val : ℚ) / (sup_den.val : ℚ)) /
                      (input.issuer_fixed_charges.val : ℚ) := by
                  have h1q := congrArg (fun z : ℤ => (z : ℚ)) hebc_cross
                  have h2q := congrArg (fun z : ℤ => (z : ℚ)) hebit_scaled
                  have h3q : (u256Val eff_pos : ℚ) = (u256Val ebit_scaled.pos : ℚ) + (u256Val sev.support : ℚ) := by
                    rw [ho4, Nat.cast_add]
                  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at h1q h2q
                  rw [h3q] at h1q
                  have hebc_den_ne : (ebc.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hebc_den)
                  have htw_ne : (totals.total_weight.val : ℚ) ≠ 0 := ne_of_gt htw_q
                  have hfc_ne : (input.issuer_fixed_charges.val : ℚ) ≠ 0 := ne_of_gt hfc_q
                  rw [hsup_q]
                  field_simp [hebc_den_ne, htw_ne, hfc_ne]
                  nlinarith
                refine ⟨hsup_den, hebc_den, hebc_q, hcov_den, hunc_den,
                  fun h => KernelGuarantyRegime.noConfusion h,
                  fun h => KernelGuarantyRegime.noConfusion h, fun _ => ?_⟩
                exact ⟨hwsum_pos, by rw [hsup_q, hsup_v, hq_sup],
                  by rw [hcov_q, hcov_v, hq_cov], by rw [hunc_q, hunc_v, hq_unc]⟩

private theorem go_eval_tail_spec
    (input : KernelGuaranteedObligationInput) (kgr : KernelGuarantyRegime)
    (hkgr : input.regime = kgr) (guarantors : Slice KernelGuarantorSpec)
    (hfc : 0 < input.issuer_fixed_charges.val)
    (hle_max : guarantors.val.length ≤ 12)
    (hne : input.regime ≠ KernelGuarantyRegime.Unguaranteed → 0 < guarantors.val.length)
    (hpos_w : input.regime = KernelGuarantyRegime.SeveralProRata →
      ∀ (k : ℕ) (hk : k < guarantors.val.length), 0 < (guarantors.val[k]'hk).several_weight.val) :
    (do
      let o ← guaranteed_obligations.accumulate_syndicate_totals kgr guarantors
      match o with
      | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
      | some totals =>
        let o1 ← guaranteed_obligations.issuer_shortfall input.issuer_ebit input.issuer_fixed_charges
        match o1 with
        | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
        | some shortfall =>
          let r1 ← subsidiary_earnings.reduce_rational_i128 input.issuer_ebit input.issuer_fixed_charges
          match r1 with
          | core.result.Result.Ok standalone_coverage =>
            let o2 ← wide.acc_add_i128 wide.SignedAcc256.ZERO input.issuer_ebit
            match o2 with
            | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
            | some cons_ebit_acc1 =>
              let o3 ← wide.acc_add_i128 cons_ebit_acc1 totals.total_ebit
              match o3 with
              | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
              | some cons_ebit_acc2 =>
                let o4 ← guaranteed_obligations.reduce_signed_u256_over_u128_sum
                  cons_ebit_acc2.pos cons_ebit_acc2.neg input.issuer_fixed_charges totals.total_fc
                match o4 with
                | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
                | some naive_consolidated_coverage =>
                  let o5 ← guaranteed_obligations.compute_regime_outputs
                    { input with regime := kgr } guarantors totals shortfall standalone_coverage
                  match o5 with
                  | none => ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow)
                  | some reg =>
                    let (double_barreled_consolidated_coverage, guarantor_distress_masked) ←
                      match kgr with
                      | KernelGuarantyRegime.Unguaranteed => ok (standalone_coverage, false)
                      | KernelGuarantyRegime.JointAndSeveral => do
                        let b3 ← guaranteed_obligations.rational_i128_lt naive_consolidated_coverage standalone_coverage
                        let ri ← if b3 then ok standalone_coverage else ok naive_consolidated_coverage
                        ok (ri, b3)
                      | KernelGuarantyRegime.SeveralProRata => do
                        let b3 ← guaranteed_obligations.rational_i128_lt naive_consolidated_coverage standalone_coverage
                        let ri ← if b3 then ok standalone_coverage else ok naive_consolidated_coverage
                        ok (ri, b3)
                    ok (core.result.Result.Ok ({
                      guarantor_count := Slice.len guarantors,
                      total_guarantor_ebit := totals.total_ebit,
                      total_guarantor_fixed_charges := totals.total_fc,
                      total_syndicate_excess_cushion := totals.total_cushion,
                      solvent_guarantor_count := totals.solvent_count,
                      issuer_charge_shortfall := shortfall,
                      standalone_coverage,
                      naive_consolidated_coverage,
                      effective_guarantor_support := reg.effective_guarantor_support,
                      effective_backed_coverage := reg.effective_backed_coverage,
                      shortfall_covered_by_guarantors := reg.shortfall_covered_by_guarantors,
                      uncovered_charge_shortfall := reg.uncovered_charge_shortfall,
                      double_barreled_consolidated_coverage,
                      guaranty_adds_value := (reg.effective_guarantor_support.num > 0#u128),
                      guarantor_distress_masked
                    } : KernelGuaranteedObligationAudit))
          | core.result.Result.Err _ =>
            ok (core.result.Result.Err GuaranteedObligationKernelError.Overflow))
    ⦃ res => GuaranteedObligationPost input guarantors.val res ⦄ := by
  rw [← hkgr]
  have hlen_val : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
  have hovf : GuaranteedObligationPost input guarantors.val
      (core.result.Result.Err GuaranteedObligationKernelError.Overflow) :=
    ⟨hfc, hle_max, hne, hpos_w⟩
  apply go_bind_wp (go_acc_totals_spec input.regime guarantors
    (fun h => hne (by rw [h]; intro c; cases c)) hpos_w)
  intro o ho
  cases o with
  | none => rw [WP.spec_ok]; exact hovf
  | some totals =>
    dsimp only at ho ⊢
    obtain ⟨ht_ebit, ht_fc, ht_cush, ht_sol, ht_wg, ht_sev⟩ := ho
    apply go_bind_wp (go_issuer_shortfall_spec input.issuer_ebit input.issuer_fixed_charges)
    intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; exact hovf
    | some shortfall =>
      dsimp only at ho1 ⊢
      apply go_bind_wp (reduce_rational_i128_spec input.issuer_ebit input.issuer_fixed_charges)
      intro r1 hr1
      cases r1 with
      | Err _ => rw [WP.spec_ok]; exact hovf
      | Ok standalone_coverage =>
        dsimp only at hr1 ⊢
        obtain ⟨_, hsc_den, _, _, hsc_q⟩ := hr1
        apply go_bind_wp (acc_add_i128_spec SignedAcc256.ZERO input.issuer_ebit); intro o2 ho2
        cases o2 with
        | none => rw [WP.spec_ok]; exact hovf
        | some acc1 =>
          dsimp only at ho2 ⊢
          apply go_bind_wp (acc_add_i128_spec acc1 totals.total_ebit); intro o3 ho3
          cases o3 with
          | none => rw [WP.spec_ok]; exact hovf
          | some acc2 =>
            dsimp only at ho3 ⊢
            have hzero_acc : accVal SignedAcc256.ZERO = 0 := by unfold accVal SignedAcc256.ZERO u256Val; decide
            have hacc2_z : (u256Val acc2.pos : ℤ) - (u256Val acc2.neg : ℤ) =
                input.issuer_ebit.val + goEbitSum guarantors.val := by
              unfold accVal at ho2 ho3 hzero_acc
              rw [ho3, ho2, hzero_acc, zero_add, ht_ebit]
            apply go_bind_wp (go_reduce_u256_over_u128_sum_spec acc2.pos acc2.neg
              input.issuer_fixed_charges totals.total_fc hfc)
            intro o4 ho4
            cases o4 with
            | none => rw [WP.spec_ok]; exact hovf
            | some naive_cov =>
              dsimp only at ho4 ⊢
              obtain ⟨hnc_den, hnc_q⟩ := ho4
              have hnc_q2 : (naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ) =
                  ((input.issuer_ebit.val : ℚ) + (goEbitSum guarantors.val : ℚ)) /
                    ((input.issuer_fixed_charges.val : ℚ) + (goFcSum guarantors.val : ℚ)) := by
                have hz := congrArg (fun z : ℤ => (z : ℚ)) hacc2_z
                simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hz
                rw [hnc_q, hz, ht_fc]
              have hrec_eq : ({ input with regime := input.regime } : KernelGuaranteedObligationInput) = input := rfl
              rw [hrec_eq]
              apply go_bind_wp (go_compute_regime_outputs_spec input guarantors totals shortfall
                standalone_coverage hfc hsc_den hsc_q ht_cush ht_wg ht_sev)
              intro o5 ho5
              cases o5 with
              | none => rw [WP.spec_ok]; exact hovf
              | some reg =>
                dsimp only at ho5 ⊢
                obtain ⟨hs_den, hebc_den, hebc_q, hcov_den, hunc_den, h_ung, h_jas, h_sev⟩ := ho5
                have hadds_iff : decide (reg.effective_guarantor_support.num > 0#u128) = true ↔
                    0 < (reg.effective_guarantor_support.num.val : ℚ) / (reg.effective_guarantor_support.den.val : ℚ) := by
                  rw [go_u128_gt_zero_iff, lt_div_iff₀ (Nat.cast_pos.mpr hs_den), zero_mul]
                  exact Nat.cast_pos.symm
                have hdb_step :
                    (match input.regime with
                    | KernelGuarantyRegime.Unguaranteed => ok (standalone_coverage, false)
                    | KernelGuarantyRegime.JointAndSeveral => do
                      let b3 ← guaranteed_obligations.rational_i128_lt naive_cov standalone_coverage
                      let ri ← if b3 then ok standalone_coverage else ok naive_cov
                      ok (ri, b3)
                    | KernelGuarantyRegime.SeveralProRata => do
                      let b3 ← guaranteed_obligations.rational_i128_lt naive_cov standalone_coverage
                      let ri ← if b3 then ok standalone_coverage else ok naive_cov
                      ok (ri, b3)) ⦃ p =>
                        0 < p.1.den.val ∧
                        (input.regime = KernelGuarantyRegime.Unguaranteed →
                          p.2 = false ∧ (p.1.num.val : ℚ) / (p.1.den.val : ℚ) =
                            (standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ)) ∧
                        (input.regime ≠ KernelGuarantyRegime.Unguaranteed →
                          (p.2 = true ↔
                            (naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ) <
                              (standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ)) ∧
                          (p.1.num.val : ℚ) / (p.1.den.val : ℚ) =
                            max ((standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ))
                              ((naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ))) ⦄ := by
                  have hbind_case :
                      (do
                        let b3 ← guaranteed_obligations.rational_i128_lt naive_cov standalone_coverage
                        let ri ← if b3 then ok standalone_coverage else ok naive_cov
                        ok (ri, b3)) ⦃ p =>
                          0 < p.1.den.val ∧
                          (p.2 = true ↔
                            (naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ) <
                              (standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ)) ∧
                          (p.1.num.val : ℚ) / (p.1.den.val : ℚ) =
                            max ((standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ))
                              ((naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ)) ⦄ := by
                    apply go_bind_wp (go_rational_i128_lt_spec naive_cov standalone_coverage hnc_den hsc_den)
                    intro b3 hb3
                    cases b3 with
                    | true =>
                      simp only [↓reduceIte, bind_tc_ok, WP.spec_ok]
                      have hlt := hb3.mp rfl
                      exact ⟨hsc_den, by simpa using hb3, (max_eq_left (le_of_lt hlt)).symm⟩
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, WP.spec_ok]
                      have hge : (standalone_coverage.num.val : ℚ) / (standalone_coverage.den.val : ℚ) ≤
                          (naive_cov.num.val : ℚ) / (naive_cov.den.val : ℚ) :=
                        le_of_not_gt (fun h => by have := hb3.mpr h; cases this)
                      exact ⟨hnc_den, by simpa using hb3, (max_eq_right hge).symm⟩
                  cases hreg : input.regime with
                  | Unguaranteed =>
                    rw [WP.spec_ok]
                    exact ⟨hsc_den, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
                  | JointAndSeveral =>
                    exact go_mono_wp hbind_case (fun p hp => ⟨hp.1, (fun h => by cases h), fun _ => ⟨hp.2.1, hp.2.2⟩⟩)
                  | SeveralProRata =>
                    exact go_mono_wp hbind_case (fun p hp => ⟨hp.1, (fun h => by cases h), fun _ => ⟨hp.2.1, hp.2.2⟩⟩)
                apply go_bind_wp hdb_step; intro p hp
                rcases p with ⟨db_cov, masked⟩; dsimp only at hp ⊢
                obtain ⟨hdb_den, hdb_ung, hdb_bind⟩ := hp
                change ok (core.result.Result.Ok ({
                  guarantor_count := Slice.len guarantors,
                  total_guarantor_ebit := totals.total_ebit,
                  total_guarantor_fixed_charges := totals.total_fc,
                  total_syndicate_excess_cushion := totals.total_cushion,
                  solvent_guarantor_count := totals.solvent_count,
                  issuer_charge_shortfall := shortfall,
                  standalone_coverage := standalone_coverage,
                  naive_consolidated_coverage := naive_cov,
                  effective_guarantor_support := reg.effective_guarantor_support,
                  effective_backed_coverage := reg.effective_backed_coverage,
                  shortfall_covered_by_guarantors := reg.shortfall_covered_by_guarantors,
                  uncovered_charge_shortfall := reg.uncovered_charge_shortfall,
                  double_barreled_consolidated_coverage := db_cov,
                  guaranty_adds_value := decide (reg.effective_guarantor_support.num > 0#u128),
                  guarantor_distress_masked := masked
                } : KernelGuaranteedObligationAudit)) ⦃ _ => _ ⦄
                rw [WP.spec_ok]; dsimp only [GuaranteedObligationPost]
                exact ⟨hfc, hle_max, hne, hpos_w, hlen_val, ht_ebit, ht_fc, ht_cush, ht_sol, ho1,
                  hsc_den, hsc_q, hnc_den, hnc_q2, hs_den, hebc_den, hebc_q, hcov_den, hunc_den,
                  h_ung, h_jas, h_sev, hdb_den, hdb_ung, hdb_bind, hadds_iff⟩

private theorem go_bind_ok_pair {α β γ : Type} (a : α) (b : β)
    (f : α → β → Result γ) (P : γ → Prop) :
    (do let (x, y) ← ok (a, b); f x y) ⦃ P ⦄ ↔ f a b ⦃ P ⦄ := by
  simp [bind_tc_ok]

/-- Theorem 1: Full exact specification of `evaluate_guaranteed_obligations`. -/
theorem evaluate_guaranteed_obligations_spec
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec) :
    guaranteed_obligations.evaluate_guaranteed_obligations input guarantors ⦃ res =>
      GuaranteedObligationPost input guarantors.val res ⦄ := by
  unfold guaranteed_obligations.evaluate_guaranteed_obligations
  have hlen_val : (Slice.len guarantors).val = guarantors.val.length := by scalar_tac
  by_cases hfc0 : input.issuer_fixed_charges = 0#u128
  · simp only [hfc0, ↓reduceIte, WP.spec_ok, GuaranteedObligationPost]; decide
  · simp only [hfc0, ↓reduceIte]
    have hfc : 0 < input.issuer_fixed_charges.val := go_u128_pos hfc0
    by_cases htoo : Slice.len guarantors > guaranteed_obligations.MAX_GUARANTORS
    · simp only [htoo, ↓reduceIte, WP.spec_ok, GuaranteedObligationPost]
      refine ⟨hfc, ?_⟩
      unfold guaranteed_obligations.MAX_GUARANTORS at htoo; scalar_tac
    · simp only [htoo, ↓reduceIte]
      have hle_max : guarantors.val.length ≤ 12 := by
        unfold guaranteed_obligations.MAX_GUARANTORS at htoo; scalar_tac
      cases hreg : input.regime with
      | Unguaranteed =>
        rw [go_bind_ok_pair, if_pos rfl, bind_tc_ok, if_neg Bool.false_ne_true]
        exact go_eval_tail_spec input KernelGuarantyRegime.Unguaranteed hreg guarantors hfc hle_max
          (fun h => absurd hreg h) (fun h => by rw [hreg] at h; cases h)
      | JointAndSeveral =>
        rw [go_bind_ok_pair, if_neg Bool.false_ne_true]
        apply go_bind_wp (core.slice.Slice.is_empty_spec guarantors); intro b_emp hb_emp
        by_cases hemp : b_emp = true
        · simp only [hemp, ↓reduceIte, WP.spec_ok, GuaranteedObligationPost]
          have h0 : guarantors.val.length = 0 := by simpa [hemp] using hb_emp
          exact ⟨hfc, hle_max, by rw [hreg]; exact KernelGuarantyRegime.noConfusion, h0⟩
        · rw [if_neg hemp, bind_tc_ok, if_neg Bool.false_ne_true]
          have hne : 0 < guarantors.val.length := by
            have : guarantors.val.length ≠ 0 := fun hz => hemp (by rw [hb_emp]; simp [hz])
            omega
          exact go_eval_tail_spec input KernelGuarantyRegime.JointAndSeveral hreg guarantors hfc hle_max
            (fun _ => hne) (fun h => by rw [hreg] at h; cases h)
      | SeveralProRata =>
        rw [go_bind_ok_pair, if_neg Bool.false_ne_true]
        apply go_bind_wp (core.slice.Slice.is_empty_spec guarantors); intro b_emp hb_emp
        by_cases hemp : b_emp = true
        · simp only [hemp, ↓reduceIte, WP.spec_ok, GuaranteedObligationPost]
          have h0 : guarantors.val.length = 0 := by simpa [hemp] using hb_emp
          exact ⟨hfc, hle_max, by rw [hreg]; exact KernelGuarantyRegime.noConfusion, h0⟩
        · rw [if_neg hemp, bind_tc_ok, if_pos rfl]
          have hne : 0 < guarantors.val.length := by
            have : guarantors.val.length ≠ 0 := fun hz => hemp (by rw [hb_emp]; simp [hz])
            omega
          apply go_bind_wp (go_validate_weights_loop_spec guarantors.val.length guarantors 0#usize
            (by simp) (by simp) (fun _ _ hk => by simp at hk))
          intro r hr
          cases r with
          | Err idx =>
            dsimp only at hr ⊢
            simp only [WP.spec_ok, GuaranteedObligationPost]
            exact ⟨hfc, hle_max, hreg, hne, hr⟩
          | Ok _ =>
            dsimp only at hr ⊢
            exact go_eval_tail_spec input KernelGuarantyRegime.SeveralProRata hreg guarantors hfc hle_max
              (fun _ => hne) (fun _ => hr)

private theorem go_several_conservation_and_bounds (fc sf : ℕ) (W : ℚ) (hW : 0 < W)
    (gs : List KernelGuarantorSpec) :
    goSeveralCoveredQ fc sf W gs + goSeveralUncoveredQ fc sf W gs =
      (goWeightSum gs : ℚ) / W * (sf : ℚ) ∧
    goSeveralCoveredQ fc sf W gs ≤ goSeveralSupportQ fc W gs ∧
    0 ≤ goSeveralSupportQ fc W gs ∧
    goSeveralSupportQ fc W gs ≤ (goCushionSum gs : ℚ) ∧
    goSeveralCoveredQ fc sf W gs ≤ (goCushionSum gs : ℚ) ∧
    goSeveralCoveredQ fc sf W gs ≤ (goWeightSum gs : ℚ) / W * (sf : ℚ) := by
  induction gs with
  | nil =>
    simp [goSeveralCoveredQ, goSeveralUncoveredQ, goSeveralSupportQ, goWeightSum, goCushionSum]
  | cons g rest ih =>
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
    simp only [goSeveralCoveredQ, goSeveralUncoveredQ, goSeveralSupportQ, goWeightSum, goCushionSum, Nat.cast_add]
    have hmin_le_fc : (min sf fc : ℚ) ≤ (fc : ℚ) := by exact_mod_cast Nat.min_le_right sf fc
    have hmin_le_sf : (min sf fc : ℚ) ≤ (sf : ℚ) := by exact_mod_cast Nat.min_le_left sf fc
    have hfrac_nn : 0 ≤ (g.several_weight.val : ℚ) / W :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hW)
    have hterm_cov_le_sup :
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (min sf fc : ℚ)) ≤
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (fc : ℚ)) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_left hmin_le_fc hfrac_nn)
    have hterm_sup_nn :
        0 ≤ min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (fc : ℚ)) :=
      le_min (Nat.cast_nonneg _) (mul_nonneg hfrac_nn (Nat.cast_nonneg _))
    have hterm_sup_le_c :
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (fc : ℚ)) ≤ (guarantorCushion g : ℚ) :=
      min_le_left _ _
    have hterm_cov_le_c :
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (min sf fc : ℚ)) ≤ (guarantorCushion g : ℚ) :=
      min_le_left _ _
    have hterm_cov_le_sf :
        min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (min sf fc : ℚ)) ≤
          (g.several_weight.val : ℚ) / W * (sf : ℚ) :=
      le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hmin_le_sf hfrac_nn)
    refine ⟨?_, by linarith, by linarith, by linarith, by linarith, ?_⟩
    · rw [add_div, add_mul]; linarith
    · rw [add_div, add_mul]; linarith

/-- Theorem 2 (Shortfall conservation, support cap, and effective-coverage identity):
    Under every regime, `shortfall_covered + uncovered = issuer_charge_shortfall`,
    `shortfall_covered <= effective_guarantor_support`, and
    `effective_backed_coverage = (issuer_ebit + effective_guarantor_support) / issuer_fixed_charges`. -/
theorem guaranteed_obligations_shortfall_and_coverage_conservation
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (audit : KernelGuaranteedObligationAudit)
    (hok : guaranteed_obligations.evaluate_guaranteed_obligations input guarantors =
      ok (core.result.Result.Ok audit)) :
    (audit.shortfall_covered_by_guarantors.num.val : ℚ) /
      (audit.shortfall_covered_by_guarantors.den.val : ℚ) +
    (audit.uncovered_charge_shortfall.num.val : ℚ) /
      (audit.uncovered_charge_shortfall.den.val : ℚ) =
      (audit.issuer_charge_shortfall.val : ℚ) ∧
    (audit.shortfall_covered_by_guarantors.num.val : ℚ) /
      (audit.shortfall_covered_by_guarantors.den.val : ℚ) ≤
    (audit.effective_guarantor_support.num.val : ℚ) /
      (audit.effective_guarantor_support.den.val : ℚ) ∧
    (audit.effective_backed_coverage.num.val : ℚ) / (audit.effective_backed_coverage.den.val : ℚ) =
      ((input.issuer_ebit.val : ℚ) +
        (audit.effective_guarantor_support.num.val : ℚ) /
          (audit.effective_guarantor_support.den.val : ℚ)) /
        (input.issuer_fixed_charges.val : ℚ) := by
  have hspec := evaluate_guaranteed_obligations_spec input guarantors
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hebc, _, _,
    hung, hjas, hsev, _, _, _, _⟩
  cases hreg : input.regime with
  | Unguaranteed =>
    obtain ⟨hs, hc, hu⟩ := hung hreg
    exact ⟨by rw [hc, hu, zero_add], by rw [hc, hs], hebc⟩
  | JointAndSeveral =>
    obtain ⟨hs, hc, hu⟩ := hjas hreg
    exact ⟨by rw [hc, hu]; ring, by rw [hc, hs]; exact min_le_left _ _, hebc⟩
  | SeveralProRata =>
    obtain ⟨hW, hs, hc, hu⟩ := hsev hreg
    have hW_q : (0 : ℚ) < (goWeightSum guarantors.val : ℚ) := Nat.cast_pos.mpr hW
    obtain ⟨hcons, hle_sup, _, _, _, _⟩ := go_several_conservation_and_bounds
      input.issuer_fixed_charges.val audit.issuer_charge_shortfall.val
      (goWeightSum guarantors.val : ℚ) hW_q guarantors.val
    rw [div_self (ne_of_gt hW_q), one_mul] at hcons
    exact ⟨by rw [hc, hu]; exact hcons, by rw [hc, hs]; exact hle_sup, hebc⟩

/-- Theorem 3 (Ch. 16, p. 209 non-detraction law): A guaranty can never detract
    from standalone issuer creditworthiness:
    `standalone_coverage <= effective_backed_coverage` and
    `standalone_coverage <= double_barreled_consolidated_coverage`. -/
theorem guaranteed_obligations_non_detraction_law
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (audit : KernelGuaranteedObligationAudit)
    (hok : guaranteed_obligations.evaluate_guaranteed_obligations input guarantors =
      ok (core.result.Result.Ok audit)) :
    (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ≤
      (audit.effective_backed_coverage.num.val : ℚ) / (audit.effective_backed_coverage.den.val : ℚ) ∧
    (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ≤
      (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
        (audit.double_barreled_consolidated_coverage.den.val : ℚ) := by
  have hspec := evaluate_guaranteed_obligations_spec input guarantors
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨hfc, _, _, _, _, _, _, _, _, _, _, hsc, _, _, hs_den, _, hebc, _, _,
    _, _, _, _, hdb_ung, hdb_bind, _⟩
  have hsup_nn : 0 ≤ (audit.effective_guarantor_support.num.val : ℚ) /
      (audit.effective_guarantor_support.den.val : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (Nat.cast_pos.mpr hs_den))
  constructor
  · rw [hsc, hebc]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (Nat.cast_pos.mpr hfc))
  · cases hreg : input.regime with
    | Unguaranteed => rw [(hdb_ung hreg).2]
    | JointAndSeveral => rw [(hdb_bind (by rw [hreg]; intro c; cases c)).2]; exact le_max_left _ _
    | SeveralProRata => rw [(hdb_bind (by rw [hreg]; intro c; cases c)).2]; exact le_max_left _ _

/-- Theorem 4 (Ch. 17, pp. 227-228 United Drug / Drug, Inc. unguaranteed-parent
    exclusion law): Under `Unguaranteed`, parent earnings are never credited:
    support is `0`, backed and double-barreled coverages equal standalone coverage,
    uncovered shortfall equals full issuer shortfall, and both flags are `false`. -/
theorem guaranteed_obligations_unguaranteed_parent_exclusion_law
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (audit : KernelGuaranteedObligationAudit)
    (hok : guaranteed_obligations.evaluate_guaranteed_obligations input guarantors =
      ok (core.result.Result.Ok audit))
    (hung : input.regime = KernelGuarantyRegime.Unguaranteed) :
    (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ) = 0 ∧
    (audit.effective_backed_coverage.num.val : ℚ) / (audit.effective_backed_coverage.den.val : ℚ) =
      (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ∧
    (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
      (audit.double_barreled_consolidated_coverage.den.val : ℚ) =
      (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ∧
    (audit.uncovered_charge_shortfall.num.val : ℚ) / (audit.uncovered_charge_shortfall.den.val : ℚ) =
      (audit.issuer_charge_shortfall.val : ℚ) ∧
    audit.guaranty_adds_value = false ∧
    audit.guarantor_distress_masked = false := by
  have hspec := evaluate_guaranteed_obligations_spec input guarantors
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, hsc, _, _, _, _, hebc, _, _,
    hu, _, _, _, hdb_ung, _, hadds⟩
  obtain ⟨hs0, _, hunc⟩ := hu hung
  obtain ⟨hmask, hdb⟩ := hdb_ung hung
  have hadds_f : audit.guaranty_adds_value = false := by
    cases hb : audit.guaranty_adds_value
    · rfl
    · have := hadds.mp hb; linarith
  exact ⟨hs0, by rw [hebc, hs0, add_zero, hsc], hdb, hunc, hadds_f, hmask⟩

/-- Theorem 5 (Ch. 17, p. 226 Indiana Harbor Belt distress-masking law): Under a
    binding guaranty (`regime != Unguaranteed`), `guarantor_distress_masked = true`
    iff naive consolidated coverage is strictly below standalone coverage, in which
    case double-barreled coverage strictly exceeds naive consolidated coverage and
    recovers standalone coverage. -/
theorem guaranteed_obligations_indiana_harbor_distress_masking_law
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (audit : KernelGuaranteedObligationAudit)
    (hok : guaranteed_obligations.evaluate_guaranteed_obligations input guarantors =
      ok (core.result.Result.Ok audit))
    (hbind : input.regime ≠ KernelGuarantyRegime.Unguaranteed) :
    (audit.guarantor_distress_masked = true ↔
      (audit.naive_consolidated_coverage.num.val : ℚ) / (audit.naive_consolidated_coverage.den.val : ℚ) <
        (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ)) ∧
    (audit.guarantor_distress_masked = true →
      (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
        (audit.double_barreled_consolidated_coverage.den.val : ℚ) =
        (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ∧
      (audit.naive_consolidated_coverage.num.val : ℚ) / (audit.naive_consolidated_coverage.den.val : ℚ) <
        (audit.double_barreled_consolidated_coverage.num.val : ℚ) /
          (audit.double_barreled_consolidated_coverage.den.val : ℚ)) := by
  have hspec := evaluate_guaranteed_obligations_spec input guarantors
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hdb_bind, _⟩
  obtain ⟨hiff, hmax⟩ := hdb_bind hbind
  refine ⟨hiff, fun hm => ?_⟩
  have hlt := hiff.mp hm
  rw [hmax, max_eq_left (le_of_lt hlt)]
  exact ⟨rfl, hlt⟩

private theorem go_several_strict_gap (fc : ℕ) (W : ℚ) (hW : 0 < W)
    (gs : List KernelGuarantorSpec)
    (hex : ∃ g ∈ gs, (g.several_weight.val : ℚ) / W * (fc : ℚ) < (guarantorCushion g : ℚ)) :
    goSeveralSupportQ fc W gs < (goCushionSum gs : ℚ) := by
  induction gs with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons g rest ih =>
    simp only [goSeveralSupportQ, goCushionSum, Nat.cast_add]
    have hrest_le : goSeveralSupportQ fc W rest ≤ (goCushionSum rest : ℚ) :=
      (go_several_conservation_and_bounds fc 0 W hW rest).2.2.2.1
    rcases hex with ⟨x, hx, hlt⟩
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · have hlt_head : min (guarantorCushion x : ℚ) ((x.several_weight.val : ℚ) / W * (fc : ℚ)) <
          (guarantorCushion x : ℚ) := by
        rw [min_eq_right (le_of_lt hlt)]; exact hlt
      linarith
    · have hlt_rest := ih ⟨x, hx_rest, hlt⟩
      have hhead_le : min (guarantorCushion g : ℚ) ((g.several_weight.val : ℚ) / W * (fc : ℚ)) ≤
          (guarantorCushion g : ℚ) := min_le_left _ _
      linarith

/-- Theorem 6 (Ch. 16, pp. 212-214 Kansas City Terminal joint-and-several
    dominance law): For identical issuer and guarantors, `JointAndSeveral`
    dominates `SeveralProRata` in effective support, effective backed coverage,
    and uncovered charge shortfall (strictly in support and coverage whenever
    at least one solvent guarantor's excess cushion exceeds its pro-rata slice). -/
theorem guaranteed_obligations_joint_dominates_several_law
    (ebit : Std.I128) (fc : Std.U128) (guarantors : Slice KernelGuarantorSpec)
    (a_joint a_sev : KernelGuaranteedObligationAudit)
    (hjoint : guaranteed_obligations.evaluate_guaranteed_obligations
      { regime := KernelGuarantyRegime.JointAndSeveral, issuer_ebit := ebit, issuer_fixed_charges := fc }
      guarantors = ok (core.result.Result.Ok a_joint))
    (hsev : guaranteed_obligations.evaluate_guaranteed_obligations
      { regime := KernelGuarantyRegime.SeveralProRata, issuer_ebit := ebit, issuer_fixed_charges := fc }
      guarantors = ok (core.result.Result.Ok a_sev)) :
    (a_sev.effective_guarantor_support.num.val : ℚ) / (a_sev.effective_guarantor_support.den.val : ℚ) ≤
      (a_joint.effective_guarantor_support.num.val : ℚ) / (a_joint.effective_guarantor_support.den.val : ℚ) ∧
    (a_sev.effective_backed_coverage.num.val : ℚ) / (a_sev.effective_backed_coverage.den.val : ℚ) ≤
      (a_joint.effective_backed_coverage.num.val : ℚ) / (a_joint.effective_backed_coverage.den.val : ℚ) ∧
    (a_joint.uncovered_charge_shortfall.num.val : ℚ) / (a_joint.uncovered_charge_shortfall.den.val : ℚ) ≤
      (a_sev.uncovered_charge_shortfall.num.val : ℚ) / (a_sev.uncovered_charge_shortfall.den.val : ℚ) ∧
    ((∃ g ∈ guarantors.val,
        (g.several_weight.val : ℚ) / (goWeightSum guarantors.val : ℚ) * (fc.val : ℚ) <
          (guarantorCushion g : ℚ)) →
      (a_sev.effective_backed_coverage.num.val : ℚ) / (a_sev.effective_backed_coverage.den.val : ℚ) <
        (a_joint.effective_backed_coverage.num.val : ℚ) / (a_joint.effective_backed_coverage.den.val : ℚ)) := by
  have hsj := evaluate_guaranteed_obligations_spec
    { regime := KernelGuarantyRegime.JointAndSeveral, issuer_ebit := ebit, issuer_fixed_charges := fc } guarantors
  rw [hjoint, WP.spec_ok] at hsj
  have hss := evaluate_guaranteed_obligations_spec
    { regime := KernelGuarantyRegime.SeveralProRata, issuer_ebit := ebit, issuer_fixed_charges := fc } guarantors
  rw [hsev, WP.spec_ok] at hss
  rcases hsj with ⟨hfc_pos, _, _, _, _, _, _, _, _, hsf_j, _, _, _, _, _, _, hebc_j, _, _, _, hjas_j, _, _, _, _, _⟩
  rcases hss with ⟨_, _, _, _, _, _, _, _, _, hsf_s, _, _, _, _, _, _, hebc_s, _, _, _, _, hsev_s, _, _, _, _⟩
  obtain ⟨hsup_j, _, hunc_j⟩ := hjas_j rfl
  obtain ⟨hW_pos, hsup_s, hcov_s, hunc_s⟩ := hsev_s rfl
  have hW_q : (0 : ℚ) < (goWeightSum guarantors.val : ℚ) := Nat.cast_pos.mpr hW_pos
  have hfc_q : (0 : ℚ) < (fc.val : ℚ) := Nat.cast_pos.mpr hfc_pos
  have hsf_eq : a_joint.issuer_charge_shortfall.val = a_sev.issuer_charge_shortfall.val := by
    rw [hsf_j, hsf_s]
  obtain ⟨hcons, _, _, hsup_le, hcov_le_c, hcov_le_sf⟩ := go_several_conservation_and_bounds
    fc.val a_sev.issuer_charge_shortfall.val (goWeightSum guarantors.val : ℚ) hW_q guarantors.val
  rw [div_self (ne_of_gt hW_q), one_mul] at hcons hcov_le_sf
  have hcov_le_min : goSeveralCoveredQ fc.val a_sev.issuer_charge_shortfall.val
      (goWeightSum guarantors.val : ℚ) guarantors.val ≤
      min (goCushionSum guarantors.val : ℚ) (a_sev.issuer_charge_shortfall.val : ℚ) :=
    le_min hcov_le_c hcov_le_sf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsup_s, hsup_j]; exact hsup_le
  · rw [hebc_s, hebc_j, hsup_s, hsup_j]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hfc_q)
  · rw [hunc_j, hunc_s, hsf_eq]; linarith
  · intro hex
    have hlt_sup := go_several_strict_gap fc.val (goWeightSum guarantors.val : ℚ) hW_q guarantors.val hex
    rw [hebc_s, hebc_j, hsup_s, hsup_j]
    exact div_lt_div_of_pos_right (by linarith) hfc_q

private theorem go_all_distressed_zero (fc sf : ℕ) (W : ℚ) (hW : 0 < W)
    (gs : List KernelGuarantorSpec) (hall : ∀ g ∈ gs, guarantorCushion g = 0) :
    goCushionSum gs = 0 ∧ goSolventCount gs = 0 ∧
    goSeveralSupportQ fc W gs = 0 ∧ goSeveralCoveredQ fc sf W gs = 0 := by
  induction gs with
  | nil => simp [goCushionSum, goSolventCount, goSeveralSupportQ, goSeveralCoveredQ]
  | cons g rest ih =>
    have hg0 : guarantorCushion g = 0 := hall g (List.mem_cons_self ..)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem g hx))
    have hfrac_nn : 0 ≤ (g.several_weight.val : ℚ) / W := div_nonneg (Nat.cast_nonneg _) (le_of_lt hW)
    simp only [goCushionSum, goSolventCount, goSeveralSupportQ, goSeveralCoveredQ, hg0, ih1, ih2, ih3, ih4]
    refine ⟨trivial, by simp, ?_, ?_⟩
    · rw [Nat.cast_zero, min_eq_left (mul_nonneg hfrac_nn (Nat.cast_nonneg _)), add_zero]
    · have hmin_nn : (0 : ℚ) ≤ min (sf : ℚ) (fc : ℚ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [Nat.cast_zero, min_eq_left (mul_nonneg hfrac_nn hmin_nn), add_zero]

/-- Theorem 7 (Distressed-guarantor immunity): If every guarantor has
    `guarantor_ebit <= guarantor_own_fixed_charges`, then total syndicate excess
    cushion and solvent guarantor count are `0`, effective guarantor support is
    `0`, effective backed coverage equals standalone coverage, and
    `guaranty_adds_value = false`. -/
theorem guaranteed_obligations_distressed_guarantor_immunity
    (input : KernelGuaranteedObligationInput) (guarantors : Slice KernelGuarantorSpec)
    (audit : KernelGuaranteedObligationAudit)
    (hok : guaranteed_obligations.evaluate_guaranteed_obligations input guarantors =
      ok (core.result.Result.Ok audit))
    (hdist : ∀ g ∈ guarantors.val, g.guarantor_ebit.val ≤ (g.guarantor_own_fixed_charges.val : ℤ)) :
    audit.total_syndicate_excess_cushion.val = 0 ∧
    audit.solvent_guarantor_count.val = 0 ∧
    (audit.effective_guarantor_support.num.val : ℚ) / (audit.effective_guarantor_support.den.val : ℚ) = 0 ∧
    (audit.effective_backed_coverage.num.val : ℚ) / (audit.effective_backed_coverage.den.val : ℚ) =
      (audit.standalone_coverage.num.val : ℚ) / (audit.standalone_coverage.den.val : ℚ) ∧
    audit.guaranty_adds_value = false := by
  have hall0 : ∀ g ∈ guarantors.val, guarantorCushion g = 0 := by
    intro g hg
    have hle := hdist g hg
    unfold guarantorCushion
    split_ifs with hnn
    · omega
    · rfl
  have hspec := evaluate_guaranteed_obligations_spec input guarantors
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, hcush, hsol, _, _, hsc, _, _, _, _, hebc, _, _,
    hung, hjas, hsev, _, _, _, hadds⟩
  obtain ⟨hc0, hs0, _, _⟩ := go_all_distressed_zero 0 0 1 one_pos guarantors.val hall0
  have hsup0 : (audit.effective_guarantor_support.num.val : ℚ) /
      (audit.effective_guarantor_support.den.val : ℚ) = 0 := by
    cases hreg : input.regime with
    | Unguaranteed => exact (hung hreg).1
    | JointAndSeveral => rw [(hjas hreg).1, hc0]; simp
    | SeveralProRata =>
      obtain ⟨hW, hs, _, _⟩ := hsev hreg
      rw [hs]
      exact (go_all_distressed_zero input.issuer_fixed_charges.val audit.issuer_charge_shortfall.val
        (goWeightSum guarantors.val : ℚ) (Nat.cast_pos.mpr hW) guarantors.val hall0).2.2.1
  have hadds_f : audit.guaranty_adds_value = false := by
    cases hb : audit.guaranty_adds_value
    · rfl
    · have := hadds.mp hb; linarith
  exact ⟨by rw [hcush, hc0], by rw [hsol, hs0], hsup0, by rw [hebc, hsup0, add_zero, hsc], hadds_f⟩

private theorem go_ebit_mono_lists (fc sf : ℕ) (W : ℚ) (_hW : 0 < W) :
    ∀ (l1 l2 : List KernelGuarantorSpec),
      List.Forall₂ (fun g1 g2 =>
        g1.guarantor_ebit.val ≤ g2.guarantor_ebit.val ∧
        g1.guarantor_own_fixed_charges = g2.guarantor_own_fixed_charges ∧
        g1.several_weight = g2.several_weight) l1 l2 →
      goEbitSum l1 ≤ goEbitSum l2 ∧
      goFcSum l1 = goFcSum l2 ∧
      goWeightSum l1 = goWeightSum l2 ∧
      goCushionSum l1 ≤ goCushionSum l2 ∧
      goSeveralSupportQ fc W l1 ≤ goSeveralSupportQ fc W l2 ∧
      goSeveralCoveredQ fc sf W l1 ≤ goSeveralCoveredQ fc sf W l2 := by
  intro l1 l2 hrel
  induction hrel with
  | nil => simp [goEbitSum, goFcSum, goWeightSum, goCushionSum, goSeveralSupportQ, goSeveralCoveredQ]
  | @cons g1 g2 r1 r2 hhead _ ih =>
    obtain ⟨he_le, hfc_eq, hw_eq⟩ := hhead
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih
    have hc_le : guarantorCushion g1 ≤ guarantorCushion g2 := by
      unfold guarantorCushion; rw [hfc_eq]
      split_ifs <;> omega
    have hc_le_q : (guarantorCushion g1 : ℚ) ≤ (guarantorCushion g2 : ℚ) := by exact_mod_cast hc_le
    simp only [goEbitSum, goFcSum, goWeightSum, goCushionSum, goSeveralSupportQ, goSeveralCoveredQ,
      hfc_eq, hw_eq]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · have h1 := min_le_min_right ((g2.several_weight.val : ℚ) / W * (fc : ℚ)) hc_le_q
      linarith
    · have h2 := min_le_min_right ((g2.several_weight.val : ℚ) / W * (min sf fc : ℚ)) hc_le_q
      linarith

/-- Theorem 8 (Guarantor EBIT monotonicity): Pointwise weakly higher guarantor
    EBIT (with fixed issuer, regime, guarantor own charges, and several weights)
    yields weakly higher syndicate excess cushion, effective guarantor support,
    effective backed coverage, naive consolidated coverage, and double-barreled
    consolidated coverage, and weakly lower uncovered charge shortfall. -/
theorem guaranteed_obligations_guarantor_ebit_monotonicity
    (input : KernelGuaranteedObligationInput)
    (g1 g2 : Slice KernelGuarantorSpec)
    (a1 a2 : KernelGuaranteedObligationAudit)
    (hok1 : guaranteed_obligations.evaluate_guaranteed_obligations input g1 =
      ok (core.result.Result.Ok a1))
    (hok2 : guaranteed_obligations.evaluate_guaranteed_obligations input g2 =
      ok (core.result.Result.Ok a2))
    (hrel : List.Forall₂ (fun x y =>
      x.guarantor_ebit.val ≤ y.guarantor_ebit.val ∧
      x.guarantor_own_fixed_charges = y.guarantor_own_fixed_charges ∧
      x.several_weight = y.several_weight) g1.val g2.val) :
    a1.total_syndicate_excess_cushion.val ≤ a2.total_syndicate_excess_cushion.val ∧
    (a1.effective_guarantor_support.num.val : ℚ) / (a1.effective_guarantor_support.den.val : ℚ) ≤
      (a2.effective_guarantor_support.num.val : ℚ) / (a2.effective_guarantor_support.den.val : ℚ) ∧
    (a1.effective_backed_coverage.num.val : ℚ) / (a1.effective_backed_coverage.den.val : ℚ) ≤
      (a2.effective_backed_coverage.num.val : ℚ) / (a2.effective_backed_coverage.den.val : ℚ) ∧
    (a1.naive_consolidated_coverage.num.val : ℚ) / (a1.naive_consolidated_coverage.den.val : ℚ) ≤
      (a2.naive_consolidated_coverage.num.val : ℚ) / (a2.naive_consolidated_coverage.den.val : ℚ) ∧
    (a1.double_barreled_consolidated_coverage.num.val : ℚ) /
      (a1.double_barreled_consolidated_coverage.den.val : ℚ) ≤
      (a2.double_barreled_consolidated_coverage.num.val : ℚ) /
        (a2.double_barreled_consolidated_coverage.den.val : ℚ) ∧
    (a2.uncovered_charge_shortfall.num.val : ℚ) / (a2.uncovered_charge_shortfall.den.val : ℚ) ≤
      (a1.uncovered_charge_shortfall.num.val : ℚ) / (a1.uncovered_charge_shortfall.den.val : ℚ) := by
  have hs1 := evaluate_guaranteed_obligations_spec input g1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_guaranteed_obligations_spec input g2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨hfc, _, _, _, _, _, _, hcush1, _, hsf1, _, hsc1, _, hnc1, _, _, hebc1, _, _,
    hung1, hjas1, hsev1, _, hdb_u1, hdb_b1, _⟩
  rcases hs2 with ⟨_, _, _, _, _, _, _, hcush2, _, hsf2, _, hsc2, _, hnc2, _, _, hebc2, _, _,
    hung2, hjas2, hsev2, _, hdb_u2, hdb_b2, _⟩
  have hcons1 := (guaranteed_obligations_shortfall_and_coverage_conservation input g1 a1 hok1).1
  have hcons2 := (guaranteed_obligations_shortfall_and_coverage_conservation input g2 a2 hok2).1
  obtain ⟨he_le, hfc_eq, hw_eq, hc_le, _, _⟩ := go_ebit_mono_lists 0 0 1 one_pos g1.val g2.val hrel
  have hsf_eq : a1.issuer_charge_shortfall.val = a2.issuer_charge_shortfall.val := by rw [hsf1, hsf2]
  have hnc_le : (a1.naive_consolidated_coverage.num.val : ℚ) / (a1.naive_consolidated_coverage.den.val : ℚ) ≤
      (a2.naive_consolidated_coverage.num.val : ℚ) / (a2.naive_consolidated_coverage.den.val : ℚ) := by
    rw [hnc1, hnc2, hfc_eq]
    have hden_pos : (0 : ℚ) < (input.issuer_fixed_charges.val : ℚ) + (goFcSum g2.val : ℚ) := by
      have h1 : (0 : ℚ) < (input.issuer_fixed_charges.val : ℚ) := Nat.cast_pos.mpr hfc
      have h2 : (0 : ℚ) ≤ (goFcSum g2.val : ℚ) := Nat.cast_nonneg _
      linarith
    have he_q : (goEbitSum g1.val : ℚ) ≤ (goEbitSum g2.val : ℚ) := by exact_mod_cast he_le
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_pos)
  have hsup_cov_le :
      (a1.effective_guarantor_support.num.val : ℚ) / (a1.effective_guarantor_support.den.val : ℚ) ≤
        (a2.effective_guarantor_support.num.val : ℚ) / (a2.effective_guarantor_support.den.val : ℚ) ∧
      (a1.shortfall_covered_by_guarantors.num.val : ℚ) / (a1.shortfall_covered_by_guarantors.den.val : ℚ) ≤
        (a2.shortfall_covered_by_guarantors.num.val : ℚ) / (a2.shortfall_covered_by_guarantors.den.val : ℚ) := by
    cases hreg : input.regime with
    | Unguaranteed =>
      rw [(hung1 hreg).1, (hung2 hreg).1, (hung1 hreg).2.1, (hung2 hreg).2.1]; exact ⟨le_rfl, le_rfl⟩
    | JointAndSeveral =>
      rw [(hjas1 hreg).1, (hjas2 hreg).1, (hjas1 hreg).2.1, (hjas2 hreg).2.1, hsf_eq]
      have hc_q : (goCushionSum g1.val : ℚ) ≤ (goCushionSum g2.val : ℚ) := by exact_mod_cast hc_le
      exact ⟨hc_q, min_le_min_right _ hc_q⟩
    | SeveralProRata =>
      obtain ⟨hW1, hs1_q, hc1_q, _⟩ := hsev1 hreg
      obtain ⟨_, hs2_q, hc2_q, _⟩ := hsev2 hreg
      obtain ⟨_, _, _, _, hsup_m, hcov_m⟩ := go_ebit_mono_lists
        input.issuer_fixed_charges.val a1.issuer_charge_shortfall.val
        (goWeightSum g1.val : ℚ) (Nat.cast_pos.mpr hW1) g1.val g2.val hrel
      rw [hs1_q, hs2_q, hc1_q, hc2_q, ← hw_eq, ← hsf_eq]
      exact ⟨hsup_m, hcov_m⟩
  have hdb_le :
      (a1.double_barreled_consolidated_coverage.num.val : ℚ) /
        (a1.double_barreled_consolidated_coverage.den.val : ℚ) ≤
      (a2.double_barreled_consolidated_coverage.num.val : ℚ) /
        (a2.double_barreled_consolidated_coverage.den.val : ℚ) := by
    cases hreg : input.regime with
    | Unguaranteed => rw [(hdb_u1 hreg).2, (hdb_u2 hreg).2, hsc1, hsc2]
    | JointAndSeveral =>
      rw [(hdb_b1 (by rw [hreg]; intro c; cases c)).2, (hdb_b2 (by rw [hreg]; intro c; cases c)).2, hsc1, hsc2]
      exact max_le_max_left _ hnc_le
    | SeveralProRata =>
      rw [(hdb_b1 (by rw [hreg]; intro c; cases c)).2, (hdb_b2 (by rw [hreg]; intro c; cases c)).2, hsc1, hsc2]
      exact max_le_max_left _ hnc_le
  refine ⟨by rw [hcush1, hcush2]; exact hc_le, hsup_cov_le.1, ?_, hnc_le, hdb_le, ?_⟩
  · rw [hebc1, hebc2]
    exact div_le_div_of_nonneg_right (by linarith [hsup_cov_le.1]) (le_of_lt (Nat.cast_pos.mpr hfc))
  · rw [hsf_eq] at hcons1; linarith [hsup_cov_le.2]

end SecurityAnalysis
