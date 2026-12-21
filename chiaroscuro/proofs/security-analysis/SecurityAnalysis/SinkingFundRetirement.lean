/-
  Machine-checked proofs of multi-period sinking-fund principal retirement,
  realized below-par discount acceleration, fixed-charge coverage amplification,
  and call-cleanup extinguishment savings (Graham and Dodd, Security Analysis,
  Ch. 18-19 and Ch. 26, p. 328: Francis H. Leggett 7% Preferred, Century Ribbon
  Mills Preferred, Lawrence Portland Cement Debenture 5.5s, Belding, Heminway 6s).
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
open SecurityAnalysis.Generated.sinking_fund_retirement

namespace SecurityAnalysis

/-- Exact natural-number sum of a `KernelSinkingFundPeriod` field over a list. -/
def sfFieldSum (f : KernelSinkingFundPeriod → Nat) : List KernelSinkingFundPeriod → Nat
  | [] => 0
  | p :: ps => f p + sfFieldSum f ps

private theorem sfFieldSum_take_succ (f : KernelSinkingFundPeriod → Nat)
    (l : List KernelSinkingFundPeriod) (k : Nat) (hk : k < l.length) :
    sfFieldSum f (l.take (k + 1)) = sfFieldSum f (l.take k) + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [sfFieldSum]
  | cons x xs ih => simp [sfFieldSum, ih]; omega

private theorem sf_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem sf_mono_wp {α : Type} {m : Result α} {P Q : α → Prop}
    (hm : m ⦃ x => P x ⦄) (himp : ∀ x, P x → Q x) : m ⦃ x => Q x ⦄ := by
  obtain ⟨x, hx_eq, hx_p⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]; exact himp x hx_p

private theorem sf_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem sf_u128_val_zero {x : Std.U128} (h : x = 0#u128) : x.val = 0 := by
  subst h; decide

private theorem sf_u128_gt_zero_iff (x : Std.U128) :
    (x > 0#u128) ↔ 0 < x.val := by
  constructor <;> (intro h; scalar_tac)

private theorem sf_i128_gt_zero_iff (x : Std.I128) :
    decide (x > 0#i128) = true ↔ 0 < x.val := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; scalar_tac
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem sf_i128_ge_zero_iff (x : Std.I128) :
    (x >= 0#i128) ↔ 0 ≤ x.val := by
  constructor <;> (intro h; scalar_tac)

private theorem sf_u128_eq_zero_iff (x : Std.U128) :
    decide (x = 0#u128) = true ↔ x.val = 0 := by
  constructor
  · intro h; simp only [decide_eq_true_eq] at h; subst h; decide
  · intro h; simp only [decide_eq_true_eq]; scalar_tac

private theorem sf_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem sf_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem sf_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => U128.max < a.val + b.val
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => omega
  | some s => scalar_tac

private theorem sf_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem sf_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem sf_cmp_u256_spec (a b : U256) :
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

private theorem sf_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem sf_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val
  rw [hhi, zero_mul, zero_add]

private theorem sf_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem sf_scale_i128_acc_spec (v : Std.I128) (f : Std.U128) :
    sinking_fund_retirement.scale_i128_acc v f ⦃ acc =>
      (u256Val acc.pos : ℤ) - (u256Val acc.neg : ℤ) = v.val * (f.val : ℤ) ⦄ := by
  unfold sinking_fund_retirement.scale_i128_acc
  apply sf_bind_wp (abs_i128_to_u128_spec v); intro mag hmag
  apply sf_bind_wp (sf_mul_u128_wide_spec mag f); intro u hu
  by_cases hge : v >= 0#i128
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_nonneg : 0 ≤ v.val := (sf_i128_ge_zero_iff v).mp hge
    have hmag_eq : (mag.val : ℤ) = v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_nonneg hv_nonneg]
    rw [hu, sf_zero_u256_val]; push_cast; rw [hmag_eq, sub_zero]
  · simp only [hge, ↓reduceIte, WP.spec_ok]
    have hv_neg : v.val < 0 := by
      have hnot : ¬ (0 ≤ v.val) := fun h => hge ((sf_i128_ge_zero_iff v).mpr h)
      omega
    have hmag_eq : (mag.val : ℤ) = -v.val := by
      rw [hmag, Int.natCast_natAbs, abs_of_neg hv_neg]
    rw [hu, sf_zero_u256_val]; push_cast; rw [hmag_eq]; ring

private theorem sf_reduce_u256_over_product_spec (mag : U256) (d1 d2 : Std.U128) :
    sinking_fund_retirement.reduce_u256_over_product mag d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val) = u256Val mag * r.den.val ⦄ := by
  unfold sinking_fund_retirement.reduce_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sf_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sf_u128_pos hd2
      apply sf_bind_wp (gcd_u256_u128_spec mag d1); intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some g1 =>
        dsimp only at ho
        obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
        have hg1_dvd_mag : g1.val ∣ u256Val mag := by rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
        have hg1_dvd_d1 : g1.val ∣ d1.val := by rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
        apply sf_bind_wp (div_rem_u256_by_u128_spec mag g1); intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some p1 =>
          rcases p1 with ⟨m1, r1⟩
          dsimp only at ho1
          obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
          have hm1_eq : u256Val m1 * g1.val = u256Val mag :=
            sf_nat_div_exact_mul hg1_dvd_mag hr1_lt hdiv1
          apply sf_bind_wp (sf_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red_val
          have hd1_red_pos : 0 < d1_red.val := by
            rw [hd1_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd1_pos hg1_dvd_d1) hg1_pos
          have hd1_mul : d1_red.val * g1.val = d1.val := by
            rw [hd1_red_val]; exact Nat.div_mul_cancel hg1_dvd_d1
          apply sf_bind_wp (gcd_u256_u128_spec m1 d2); intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some g2 =>
            dsimp only at ho2
            obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
            have hg2_dvd_m1 : g2.val ∣ u256Val m1 := by rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
            have hg2_dvd_d2 : g2.val ∣ d2.val := by rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
            apply sf_bind_wp (div_rem_u256_by_u128_spec m1 g2); intro o3 ho3
            cases o3 with
            | none => simp only [WP.spec_ok]
            | some p2 =>
              rcases p2 with ⟨m2, r2⟩
              dsimp only at ho3
              obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
              have hm2_eq : u256Val m2 * g2.val = u256Val m1 :=
                sf_nat_div_exact_mul hg2_dvd_m1 hr2_lt hdiv2
              apply sf_bind_wp (sf_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red_val
              have hd2_red_pos : 0 < d2_red.val := by
                rw [hd2_red_val]; exact Nat.div_pos (Nat.le_of_dvd hd2_pos hg2_dvd_d2) hg2_pos
              have hd2_mul : d2_red.val * g2.val = d2.val := by
                rw [hd2_red_val]; exact Nat.div_mul_cancel hg2_dvd_d2
              by_cases hhi : (m2.hi != 0#u128) = true
              · simp only [hhi, ↓reduceIte, WP.spec_ok]
              · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                have hm2_val : u256Val m2 = m2.lo.val := sf_u256_hi_eq_zero m2 hhi
                apply sf_bind_wp (sf_checked_mul_wp d1_red d2_red); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  simp only [WP.spec_ok]
                  refine ⟨hd1_pos, hd2_pos, ?_, ?_⟩
                  · rw [ho4]; exact Nat.mul_pos hd1_red_pos hd2_red_pos
                  · rw [ho4, ← hd1_mul, ← hd2_mul, ← hm1_eq, ← hm2_eq, hm2_val]; ring

private theorem sf_reduce_signed_u256_over_product_spec
    (pos neg : U256) (d1 d2 : Std.U128) :
    sinking_fund_retirement.reduce_signed_u256_over_product pos neg d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ)) =
            ((u256Val pos : ℤ) - (u256Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold sinking_fund_retirement.reduce_signed_u256_over_product
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := sf_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := sf_u128_pos hd2
      apply sf_bind_wp (sf_cmp_u256_spec pos neg); intro ord hord
      cases ord with
      | Less =>
        dsimp only at hord ⊢
        apply sf_bind_wp (sub_u256_spec neg pos); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply sf_bind_wp (sf_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply sf_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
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
        apply sf_bind_wp (sub_u256_spec pos neg); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some m =>
          dsimp only at ho ⊢
          apply sf_bind_wp (sf_reduce_u256_over_product_spec m d1 d2); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some red =>
            dsimp only at ho1 ⊢
            obtain ⟨_, _, hden_pos, hcross⟩ := ho1
            apply sf_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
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

private theorem sf_sum_retired_body_spec
    (opening_principal : Std.U128) (periods : Slice KernelSinkingFundPeriod)
    (total_retired : Std.U128) (i : Std.Usize)
    (hi_lt : i.val < periods.val.length)
    (hsum : total_retired.val = sfFieldSum (fun p => p.principal_retired.val) (periods.val.take i.val)) :
    sinking_fund_retirement.sum_principal_retired_bounded_loop.body
      opening_principal periods total_retired i ⦃ cf =>
        match cf with
        | done res =>
            match res with
            | .Ok _ => False
            | .Err e =>
                e = SinkingFundKernelError.RetirementExceedsPrincipal ∧
                opening_principal.val < sfFieldSum (fun p => p.principal_retired.val) periods.val
        | cont (next, i2) =>
            i2.val = i.val + 1 ∧
            next.val = sfFieldSum (fun p => p.principal_retired.val) (periods.val.take i2.val) ∧
            next.val ≤ opening_principal.val ⦄ := by
  unfold sinking_fund_retirement.sum_principal_retired_bounded_loop.body
  have hlt : i < Slice.len periods := by
    have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
    scalar_tac
  simp only [hlt, ↓reduceIte]
  have hidx_spec := Slice.index_usize_spec periods i (by scalar_tac)
  obtain ⟨ksfp, hksfp_eq, hksfp_val⟩ := WP.spec_imp_exists hidx_spec
  rw [hksfp_eq, bind_tc_ok]
  have hksfp_get : ksfp = periods.val[i.val]'hi_lt := by simpa using hksfp_val
  have hsum_succ :
      total_retired.val + ksfp.principal_retired.val =
        sfFieldSum (fun p => p.principal_retired.val) (periods.val.take (i.val + 1)) := by
    rw [sfFieldSum_take_succ _ periods.val i.val hi_lt, ← hsum, ← hksfp_get]
  have hprefix_le :
      sfFieldSum (fun p => p.principal_retired.val) (periods.val.take (i.val + 1)) ≤
        sfFieldSum (fun p => p.principal_retired.val) periods.val := by
    have hsplit := List.take_append_drop (i.val + 1) periods.val
    have hsum_app : ∀ (a b : List KernelSinkingFundPeriod),
        sfFieldSum (fun p => p.principal_retired.val) (a ++ b) =
          sfFieldSum (fun p => p.principal_retired.val) a +
          sfFieldSum (fun p => p.principal_retired.val) b := by
      intro a b; induction a with
      | nil => simp [sfFieldSum]
      | cons x xs ih2 => simp [sfFieldSum, ih2]; omega
    have := hsum_app (periods.val.take (i.val + 1)) (periods.val.drop (i.val + 1))
    rw [hsplit] at this; omega
  apply sf_bind_wp (sf_checked_add_wp total_retired ksfp.principal_retired); intro o ho
  cases o with
  | none =>
    simp only [WP.spec_ok]
    have hmax : opening_principal.val ≤ U128.max := by scalar_tac
    exact ⟨trivial, by omega⟩
  | some next =>
    dsimp only at ho ⊢
    by_cases hgt : next > opening_principal
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hgt_nat : opening_principal.val < next.val := by scalar_tac
      exact ⟨trivial, by omega⟩
    · simp only [hgt, ↓reduceIte]
      have hle_open : next.val ≤ opening_principal.val := by scalar_tac
      have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
        have : (Slice.len periods).val ≤ Usize.max := by scalar_tac
        have : (Slice.len periods).val = periods.val.length := by scalar_tac
        scalar_tac
      have hadd_spec := UScalar.add_spec (x := i) (y := 1#usize) hlen_bound
      obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists hadd_spec
      rw [hi2_eq, bind_tc_ok, WP.spec_ok]
      have hi2_v : i2.val = i.val + 1 := by scalar_tac
      exact ⟨hi2_v, by rw [hi2_v, ← hsum_succ, ho], hle_open⟩

private theorem sf_sum_retired_loop_spec (fuel : Nat) :
    ∀ (opening_principal : Std.U128) (periods : Slice KernelSinkingFundPeriod)
      (total_retired : Std.U128) (i : Std.Usize),
      periods.val.length - i.val = fuel →
      i.val ≤ periods.val.length →
      total_retired.val = sfFieldSum (fun p => p.principal_retired.val) (periods.val.take i.val) →
      total_retired.val ≤ opening_principal.val →
      sinking_fund_retirement.sum_principal_retired_bounded_loop
        opening_principal periods total_retired i ⦃ res =>
          match res with
          | .Ok v =>
              v.val = sfFieldSum (fun p => p.principal_retired.val) periods.val ∧
              v.val ≤ opening_principal.val
          | .Err e =>
              e = SinkingFundKernelError.RetirementExceedsPrincipal ∧
              opening_principal.val < sfFieldSum (fun p => p.principal_retired.val) periods.val ⦄ := by
  induction fuel with
  | zero =>
    intro opening_principal periods total_retired i hfuel hle hsum hbound
    unfold sinking_fund_retirement.sum_principal_retired_bounded_loop
    rw [loop]; dsimp only
    unfold sinking_fund_retirement.sum_principal_retired_bounded_loop.body
    have hi_eq : i.val = periods.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      intro hlt; scalar_tac
    simp only [hnot_lt, ↓reduceIte, bind_tc_ok, WP.spec_ok]
    rw [hi_eq, List.take_length] at hsum
    exact ⟨hsum, hbound⟩
  | succ n ih =>
    intro opening_principal periods total_retired i hfuel hle hsum hbound
    unfold sinking_fund_retirement.sum_principal_retired_bounded_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < periods.val.length := by omega
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists
      (sf_sum_retired_body_spec opening_principal periods total_retired i hi_lt hsum)
    rw [hcf_eq]; dsimp only
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      cases res with
      | Ok _ => exact False.elim hcf_p
      | Err _ => exact hcf_p
    | cont st =>
      rcases st with ⟨next, i2⟩
      obtain ⟨hi2_v, hnext_sum, hnext_le⟩ := hcf_p
      exact ih opening_principal periods next i2 (by omega) (by omega) hnext_sum hnext_le

private theorem sf_sum_cash_body_spec
    (periods : Slice KernelSinkingFundPeriod) (total_cash : Std.U128) (i : Std.Usize)
    (hi_lt : i.val < periods.val.length)
    (hsum : total_cash.val = sfFieldSum (fun p => p.cash_applied.val) (periods.val.take i.val)) :
    sinking_fund_retirement.sum_cash_applied_loop.body periods total_cash i ⦃ cf =>
      match cf with
      | done opt => opt = none
      | cont (next, i2) =>
          i2.val = i.val + 1 ∧
          next.val = sfFieldSum (fun p => p.cash_applied.val) (periods.val.take i2.val) ⦄ := by
  unfold sinking_fund_retirement.sum_cash_applied_loop.body
  have hlt : i < Slice.len periods := by
    have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
    scalar_tac
  simp only [hlt, ↓reduceIte]
  have hidx_spec := Slice.index_usize_spec periods i (by scalar_tac)
  obtain ⟨ksfp, hksfp_eq, hksfp_val⟩ := WP.spec_imp_exists hidx_spec
  rw [hksfp_eq, bind_tc_ok]
  have hksfp_get : ksfp = periods.val[i.val]'hi_lt := by simpa using hksfp_val
  apply sf_bind_wp (sf_checked_add_wp total_cash ksfp.cash_applied); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some next =>
    dsimp only at ho ⊢
    have hlen_bound : i.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
      have : (Slice.len periods).val ≤ Usize.max := by scalar_tac
      have : (Slice.len periods).val = periods.val.length := by scalar_tac
      scalar_tac
    have hadd_spec := UScalar.add_spec (x := i) (y := 1#usize) hlen_bound
    obtain ⟨i2, hi2_eq, hi2_val⟩ := WP.spec_imp_exists hadd_spec
    rw [hi2_eq, bind_tc_ok, WP.spec_ok]
    have hi2_v : i2.val = i.val + 1 := by scalar_tac
    have hsum_succ :
        next.val = sfFieldSum (fun p => p.cash_applied.val) (periods.val.take (i.val + 1)) := by
      rw [sfFieldSum_take_succ _ periods.val i.val hi_lt, ← hsum, ← hksfp_get, ho]
    exact ⟨hi2_v, by rw [hi2_v]; exact hsum_succ⟩

private theorem sf_sum_cash_loop_spec (fuel : Nat) :
    ∀ (periods : Slice KernelSinkingFundPeriod) (total_cash : Std.U128) (i : Std.Usize),
      periods.val.length - i.val = fuel →
      i.val ≤ periods.val.length →
      total_cash.val = sfFieldSum (fun p => p.cash_applied.val) (periods.val.take i.val) →
      sinking_fund_retirement.sum_cash_applied_loop periods total_cash i ⦃ opt =>
        match opt with
        | none => True
        | some v => v.val = sfFieldSum (fun p => p.cash_applied.val) periods.val ⦄ := by
  induction fuel with
  | zero =>
    intro periods total_cash i hfuel hle hsum
    unfold sinking_fund_retirement.sum_cash_applied_loop
    rw [loop]; dsimp only
    unfold sinking_fund_retirement.sum_cash_applied_loop.body
    have hi_eq : i.val = periods.val.length := by omega
    have hnot_lt : ¬ (i < Slice.len periods) := by
      have hlen : (Slice.len periods).val = periods.val.length := by scalar_tac
      intro hlt; scalar_tac
    simp only [hnot_lt, ↓reduceIte, bind_tc_ok, WP.spec_ok]
    rw [hi_eq, List.take_length] at hsum; exact hsum
  | succ n ih =>
    intro periods total_cash i hfuel hle hsum
    unfold sinking_fund_retirement.sum_cash_applied_loop
    rw [loop]; dsimp only
    have hi_lt : i.val < periods.val.length := by omega
    obtain ⟨cf, hcf_eq, hcf_p⟩ := WP.spec_imp_exists
      (sf_sum_cash_body_spec periods total_cash i hi_lt hsum)
    rw [hcf_eq]; dsimp only
    cases cf with
    | done opt =>
      rw [hcf_p]; simp only [WP.spec_ok]
    | cont st =>
      rcases st with ⟨next, i2⟩
      obtain ⟨hi2_v, hnext_sum⟩ := hcf_p
      exact ih periods next i2 (by omega) (by omega) hnext_sum

private def SfCallTailPost (input : KernelSinkingFundInput)
    (total_cash_applied total_principal_retired ending_principal : Std.U128)
    (open_chg end_chg saved_chg : RationalU128)
    (open_cov end_cov : Option RationalI128)
    (opt : Option ChargeAndCallOutputs) : Prop :=
  match opt with
  | none => True
  | some cc =>
      cc.opening_annual_charge = open_chg ∧
      cc.ending_annual_charge = end_chg ∧
      cc.annual_charge_saved = saved_chg ∧
      cc.opening_coverage = open_cov ∧
      cc.ending_coverage = end_cov ∧
      0 < cc.call_payoff_remaining.den.val ∧
      (cc.call_payoff_remaining.num.val : ℚ) / (cc.call_payoff_remaining.den.val : ℚ) =
        (ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) / (input.call_price_den.val : ℚ) ∧
      0 < cc.total_cash_to_extinguish.den.val ∧
      (cc.total_cash_to_extinguish.num.val : ℚ) / (cc.total_cash_to_extinguish.den.val : ℚ) =
        (total_cash_applied.val : ℚ) +
        (ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) / (input.call_price_den.val : ℚ) ∧
      0 < cc.opening_full_call_cost.den.val ∧
      (cc.opening_full_call_cost.num.val : ℚ) / (cc.opening_full_call_cost.den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.call_price_num.val : ℚ) / (input.call_price_den.val : ℚ) ∧
      0 < cc.extinguishment_savings_vs_full_call.den.val ∧
      (cc.extinguishment_savings_vs_full_call.num.val : ℚ) /
        (cc.extinguishment_savings_vs_full_call.den.val : ℚ) =
        (total_principal_retired.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) - (total_cash_applied.val : ℚ)

private theorem sf_rat_u256_div_q {num den kd : ℕ} {mag : ℕ}
    (hden : 0 < den) (hkd : 0 < kd) (hcross : num * kd = mag * den) :
    (num : ℚ) / (den : ℚ) = (mag : ℚ) / (kd : ℚ) := by
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hkd_q : (kd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkd)
  rw [div_eq_div_iff hden_q hkd_q]
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hcross
  simpa only [Nat.cast_mul] using hq

private theorem sf_rat_signed_u256_div_q {num : ℤ} {den kd : ℕ} {p n : ℕ}
    (hden : 0 < den) (hkd : 0 < kd)
    (hcross : num * (kd : ℤ) = ((p : ℤ) - (n : ℤ)) * (den : ℤ)) :
    (num : ℚ) / (den : ℚ) = ((p : ℚ) - (n : ℚ)) / (kd : ℚ) := by
  have hden_q : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hkd_q : (kd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkd)
  rw [div_eq_div_iff hden_q hkd_q]
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hcross
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hq

private theorem sf_call_tail_spec
    (input : KernelSinkingFundInput)
    (total_cash_applied total_principal_retired ending_principal : Std.U128)
    (open_chg end_chg saved_chg : RationalU128)
    (open_cov end_cov : Option RationalI128)
    (hcall_den : 0 < input.call_price_den.val) :
    (do
      let call_rem_wide ← wide.mul_u128_wide ending_principal input.call_price_num
      let o5 ← wide.reduce_u256_over_u128 call_rem_wide input.call_price_den
      match o5 with
      | none => ok none
      | some p3 =>
        let (cr_num, cr_den) := p3
        let cash_scaled ← wide.mul_u128_wide total_cash_applied input.call_price_den
        let o6 ← wide.add_u256 cash_scaled call_rem_wide
        match o6 with
        | none => ok none
        | some ext_wide =>
          let o7 ← wide.reduce_u256_over_u128 ext_wide input.call_price_den
          match o7 with
          | none => ok none
          | some p4 =>
            let (ext_num, ext_den) := p4
            let full_call_wide ← wide.mul_u128_wide input.opening_principal input.call_price_num
            let o8 ← wide.reduce_u256_over_u128 full_call_wide input.call_price_den
            match o8 with
            | none => ok none
            | some p5 =>
              let (fc_num, fc_den) := p5
              let retired_call_wide ← wide.mul_u128_wide total_principal_retired input.call_price_num
              let o9 ← wide.reduce_signed_u256_over_u128 retired_call_wide cash_scaled input.call_price_den
              match o9 with
              | none => ok none
              | some p6 =>
                let (sav_num, sav_den) := p6
                ok (some ({
                  opening_annual_charge := open_chg,
                  ending_annual_charge := end_chg,
                  annual_charge_saved := saved_chg,
                  opening_coverage := open_cov,
                  ending_coverage := end_cov,
                  call_payoff_remaining := { num := cr_num, den := cr_den },
                  total_cash_to_extinguish := { num := ext_num, den := ext_den },
                  opening_full_call_cost := { num := fc_num, den := fc_den },
                  extinguishment_savings_vs_full_call := { num := sav_num, den := sav_den }
                } : ChargeAndCallOutputs))) ⦃ opt =>
      SfCallTailPost input total_cash_applied total_principal_retired ending_principal
        open_chg end_chg saved_chg open_cov end_cov opt ⦄ := by
  have hkd_q : (input.call_price_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcall_den)
  apply sf_bind_wp (sf_mul_u128_wide_spec ending_principal input.call_price_num); intro crw hcrw
  apply sf_bind_wp (reduce_u256_over_u128_spec crw input.call_price_den); intro o5 ho5
  cases o5 with
  | none => simp only [WP.spec_ok, SfCallTailPost]
  | some p3 =>
    rcases p3 with ⟨cr_num, cr_den⟩
    dsimp only at ho5 ⊢
    obtain ⟨_, hcr_den, _, hcr_cross⟩ := ho5
    apply sf_bind_wp (sf_mul_u128_wide_spec total_cash_applied input.call_price_den); intro cs hcs
    apply sf_bind_wp (add_u256_spec cs crw); intro o6 ho6
    cases o6 with
    | none => simp only [WP.spec_ok, SfCallTailPost]
    | some ew =>
      dsimp only at ho6 ⊢
      apply sf_bind_wp (reduce_u256_over_u128_spec ew input.call_price_den); intro o7 ho7
      cases o7 with
      | none => simp only [WP.spec_ok, SfCallTailPost]
      | some p4 =>
        rcases p4 with ⟨ext_num, ext_den⟩
        dsimp only at ho7 ⊢
        obtain ⟨_, hext_den, _, hext_cross⟩ := ho7
        apply sf_bind_wp (sf_mul_u128_wide_spec input.opening_principal input.call_price_num); intro fcw hfcw
        apply sf_bind_wp (reduce_u256_over_u128_spec fcw input.call_price_den); intro o8 ho8
        cases o8 with
        | none => simp only [WP.spec_ok, SfCallTailPost]
        | some p5 =>
          rcases p5 with ⟨fc_num, fc_den⟩
          dsimp only at ho8 ⊢
          obtain ⟨_, hfc_den, _, hfc_cross⟩ := ho8
          apply sf_bind_wp (sf_mul_u128_wide_spec total_principal_retired input.call_price_num); intro rcw hrcw
          apply sf_bind_wp (reduce_signed_u256_over_u128_spec rcw cs input.call_price_den); intro o9 ho9
          cases o9 with
          | none => simp only [WP.spec_ok, SfCallTailPost]
          | some p6 =>
            rcases p6 with ⟨sav_num, sav_den⟩
            dsimp only at ho9 ⊢
            obtain ⟨_, hsav_den, _, hsav_cross⟩ := ho9
            simp only [WP.spec_ok, SfCallTailPost]
            refine ⟨rfl, rfl, rfl, rfl, rfl, hcr_den, ?_, hext_den, ?_, hfc_den, ?_, hsav_den, ?_⟩
            · rw [sf_rat_u256_div_q hcr_den hcall_den hcr_cross, hcrw, Nat.cast_mul]
            · rw [sf_rat_u256_div_q hext_den hcall_den hext_cross, ho6, hcs, hcrw]
              push_cast; field_simp
            · rw [sf_rat_u256_div_q hfc_den hcall_den hfc_cross, hfcw, Nat.cast_mul]
            · rw [sf_rat_signed_u256_div_q hsav_den hcall_den hsav_cross, hrcw, hcs]
              push_cast; field_simp

private def ChargeCallPost (input : KernelSinkingFundInput)
    (total_cash_applied total_principal_retired ending_principal : Std.U128)
    (opt : Option ChargeAndCallOutputs) : Prop :=
  match opt with
  | none => True
  | some cc =>
      0 < cc.opening_annual_charge.den.val ∧
      (cc.opening_annual_charge.num.val : ℚ) / (cc.opening_annual_charge.den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      0 < cc.ending_annual_charge.den.val ∧
      (cc.ending_annual_charge.num.val : ℚ) / (cc.ending_annual_charge.den.val : ℚ) =
        (ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      0 < cc.annual_charge_saved.den.val ∧
      (cc.annual_charge_saved.num.val : ℚ) / (cc.annual_charge_saved.den.val : ℚ) =
        (total_principal_retired.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      (input.coupon_rate_num.val = 0 → cc.opening_coverage = none) ∧
      (0 < input.coupon_rate_num.val →
        ∃ oc, cc.opening_coverage = some oc ∧ 0 < oc.den.val ∧
          (oc.num.val : ℚ) / (oc.den.val : ℚ) =
            (input.normalized_ebit.val : ℚ) * (input.coupon_rate_den.val : ℚ) /
              ((input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ))) ∧
      ((ending_principal.val = 0 ∨ input.coupon_rate_num.val = 0) → cc.ending_coverage = none) ∧
      (0 < ending_principal.val ∧ 0 < input.coupon_rate_num.val →
        ∃ ec, cc.ending_coverage = some ec ∧ 0 < ec.den.val ∧
          (ec.num.val : ℚ) / (ec.den.val : ℚ) =
            (input.normalized_ebit.val : ℚ) * (input.coupon_rate_den.val : ℚ) /
              ((ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ))) ∧
      0 < cc.call_payoff_remaining.den.val ∧
      (cc.call_payoff_remaining.num.val : ℚ) / (cc.call_payoff_remaining.den.val : ℚ) =
        (ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < cc.total_cash_to_extinguish.den.val ∧
      (cc.total_cash_to_extinguish.num.val : ℚ) / (cc.total_cash_to_extinguish.den.val : ℚ) =
        (total_cash_applied.val : ℚ) +
        (ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < cc.opening_full_call_cost.den.val ∧
      (cc.opening_full_call_cost.num.val : ℚ) / (cc.opening_full_call_cost.den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < cc.extinguishment_savings_vs_full_call.den.val ∧
      (cc.extinguishment_savings_vs_full_call.num.val : ℚ) /
        (cc.extinguishment_savings_vs_full_call.den.val : ℚ) =
        (total_principal_retired.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) - (total_cash_applied.val : ℚ)

private theorem sf_prod_cov_q {r : RationalI128} {ebit : ℤ} {cd p cn : ℕ}
    (hden : 0 < r.den.val) (hp : 0 < p) (hcn : 0 < cn)
    (hcross : r.num.val * ((p : ℤ) * (cn : ℤ)) = (ebit * (cd : ℤ)) * (r.den.val : ℤ)) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = (ebit : ℚ) * (cd : ℚ) / ((p : ℚ) * (cn : ℚ)) := by
  have hden_q : (r.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  have hpc_q : (p : ℚ) * (cn : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcn))
  rw [div_eq_div_iff hden_q hpc_q]
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hcross
  simpa only [Int.cast_mul, Int.cast_natCast] using hq

private theorem sf_compute_charge_and_call_outputs_spec
    (input : KernelSinkingFundInput)
    (total_cash_applied total_principal_retired ending_principal : Std.U128)
    (hopen : 0 < input.opening_principal.val)
    (hcden : 0 < input.coupon_rate_den.val)
    (hkden : 0 < input.call_price_den.val) :
    sinking_fund_retirement.compute_charge_and_call_outputs
      input total_cash_applied total_principal_retired ending_principal ⦃ opt =>
        ChargeCallPost input total_cash_applied total_principal_retired ending_principal opt ⦄ := by
  unfold sinking_fund_retirement.compute_charge_and_call_outputs
  apply sf_bind_wp (sf_mul_u128_wide_spec input.opening_principal input.coupon_rate_num); intro ocw hocw
  apply sf_bind_wp (reduce_u256_over_u128_spec ocw input.coupon_rate_den); intro o ho
  cases o with
  | none => simp only [WP.spec_ok, ChargeCallPost]
  | some p =>
    rcases p with ⟨oc_num, oc_den⟩; dsimp only at ho ⊢
    obtain ⟨_, hoc_den, _, hoc_cross⟩ := ho
    have hoc_q : (oc_num.val : ℚ) / (oc_den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) := by
      rw [sf_rat_u256_div_q hoc_den hcden hoc_cross, hocw, Nat.cast_mul]
    apply sf_bind_wp (sf_mul_u128_wide_spec ending_principal input.coupon_rate_num); intro ecw hecw
    apply sf_bind_wp (reduce_u256_over_u128_spec ecw input.coupon_rate_den); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok, ChargeCallPost]
    | some p1 =>
      rcases p1 with ⟨ec_num, ec_den⟩; dsimp only at ho1 ⊢
      obtain ⟨_, hec_den, _, hec_cross⟩ := ho1
      have hec_q : (ec_num.val : ℚ) / (ec_den.val : ℚ) =
          (ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
            (input.coupon_rate_den.val : ℚ) := by
        rw [sf_rat_u256_div_q hec_den hcden hec_cross, hecw, Nat.cast_mul]
      apply sf_bind_wp (sf_mul_u128_wide_spec total_principal_retired input.coupon_rate_num); intro scw hscw
      apply sf_bind_wp (reduce_u256_over_u128_spec scw input.coupon_rate_den); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok, ChargeCallPost]
      | some p2 =>
        rcases p2 with ⟨sc_num, sc_den⟩; dsimp only at ho2 ⊢
        obtain ⟨_, hsc_den, _, hsc_cross⟩ := ho2
        have hsc_q : (sc_num.val : ℚ) / (sc_den.val : ℚ) =
            (total_principal_retired.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
              (input.coupon_rate_den.val : ℚ) := by
          rw [sf_rat_u256_div_q hsc_den hcden hsc_cross, hscw, Nat.cast_mul]
        apply sf_bind_wp (sf_scale_i128_acc_spec input.normalized_ebit input.coupon_rate_den)
        intro ebit_scaled hebit
        by_cases hcn : input.coupon_rate_num > 0#u128
        · simp only [hcn, ↓reduceIte]
          have hcn_pos : 0 < input.coupon_rate_num.val := (sf_u128_gt_zero_iff _).mp hcn
          apply sf_bind_wp (sf_reduce_signed_u256_over_product_spec
            ebit_scaled.pos ebit_scaled.neg input.opening_principal input.coupon_rate_num)
          intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok, ChargeCallPost]
          | some oc =>
            dsimp only at ho3 ⊢
            obtain ⟨_, _, hocv_den, hocv_cross⟩ := ho3
            rw [hebit] at hocv_cross
            have hocv_q := sf_prod_cov_q hocv_den hopen hcn_pos hocv_cross
            by_cases hend : ending_principal > 0#u128
            · simp only [hend, ↓reduceIte]
              have hend_pos : 0 < ending_principal.val := (sf_u128_gt_zero_iff _).mp hend
              apply sf_bind_wp (sf_reduce_signed_u256_over_product_spec
                ebit_scaled.pos ebit_scaled.neg ending_principal input.coupon_rate_num)
              intro o4 ho4
              cases o4 with
              | none => simp only [WP.spec_ok, ChargeCallPost]
              | some ec =>
                dsimp only at ho4 ⊢
                obtain ⟨_, _, hecv_den, hecv_cross⟩ := ho4
                rw [hebit] at hecv_cross
                have hecv_q := sf_prod_cov_q hecv_den hend_pos hcn_pos hecv_cross
                exact sf_mono_wp (sf_call_tail_spec input total_cash_applied total_principal_retired
                  ending_principal { num := oc_num, den := oc_den } { num := ec_num, den := ec_den }
                  { num := sc_num, den := sc_den } (some oc) (some ec) hkden) (by
                    intro opt hopt_p
                    cases opt with
                    | none => trivial
                    | some cc =>
                      rcases hopt_p with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
                      · rw [h1]; exact hoc_den
                      · rw [h1]; exact hoc_q
                      · rw [h2]; exact hec_den
                      · rw [h2]; exact hec_q
                      · rw [h3]; exact hsc_den
                      · rw [h3]; exact hsc_q
                      · intro hz; omega
                      · intro _; exact ⟨oc, h4, hocv_den, hocv_q⟩
                      · intro hz; omega
                      · intro _; exact ⟨ec, h5, hecv_den, hecv_q⟩)
            · simp only [hend, ↓reduceIte]
              have hend0 : ending_principal.val = 0 := by
                have : ¬ (0 < ending_principal.val) := fun h => hend ((sf_u128_gt_zero_iff _).mpr h)
                omega
              exact sf_mono_wp (sf_call_tail_spec input total_cash_applied total_principal_retired
                ending_principal { num := oc_num, den := oc_den } { num := ec_num, den := ec_den }
                { num := sc_num, den := sc_den } (some oc) none hkden) (by
                  intro opt hopt_p
                  cases opt with
                  | none => trivial
                  | some cc =>
                    rcases hopt_p with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
                    · rw [h1]; exact hoc_den
                    · rw [h1]; exact hoc_q
                    · rw [h2]; exact hec_den
                    · rw [h2]; exact hec_q
                    · rw [h3]; exact hsc_den
                    · rw [h3]; exact hsc_q
                    · intro hz; omega
                    · intro _; exact ⟨oc, h4, hocv_den, hocv_q⟩
                    · intro _; exact h5
                    · intro hboth; omega)
        · simp only [hcn, ↓reduceIte]
          have hcn0 : input.coupon_rate_num.val = 0 := by
            have : ¬ (0 < input.coupon_rate_num.val) := fun h => hcn ((sf_u128_gt_zero_iff _).mpr h)
            omega
          have htail := sf_call_tail_spec input total_cash_applied total_principal_retired
            ending_principal { num := oc_num, den := oc_den } { num := ec_num, den := ec_den }
            { num := sc_num, den := sc_den } none none hkden
          have hgoal : ∀ (opt : Option ChargeAndCallOutputs),
              SfCallTailPost input total_cash_applied total_principal_retired ending_principal
                { num := oc_num, den := oc_den } { num := ec_num, den := ec_den }
                { num := sc_num, den := sc_den } none none opt →
              ChargeCallPost input total_cash_applied total_principal_retired ending_principal opt := by
            intro opt hopt_p
            cases opt with
            | none => trivial
            | some cc =>
              rcases hopt_p with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
              · rw [h1]; exact hoc_den
              · rw [h1]; exact hoc_q
              · rw [h2]; exact hec_den
              · rw [h2]; exact hec_q
              · rw [h3]; exact hsc_den
              · rw [h3]; exact hsc_q
              · intro _; exact h4
              · intro hp; omega
              · intro _; exact h5
              · intro hboth; omega
          by_cases hend : ending_principal > 0#u128
          · simp only [hend, ↓reduceIte]
            exact sf_mono_wp htail hgoal
          · simp only [hend, ↓reduceIte]
            exact sf_mono_wp htail hgoal

/-- Full exact specification of `evaluate_sinking_fund_retirement`, including
    strict validation precedence on every error variant (including `Overflow`). -/
def SinkingFundPost (input : KernelSinkingFundInput)
    (periods : List KernelSinkingFundPeriod)
    (res : core.result.Result KernelSinkingFundAudit SinkingFundKernelError) : Prop :=
  match res with
  | .Err .EmptyPeriods => periods.length = 0
  | .Err .TooManyPeriods => 0 < periods.length ∧ 32 < periods.length
  | .Err .ZeroOpeningPrincipal =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ input.opening_principal.val = 0
  | .Err .InvalidCouponRate =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ 0 < input.opening_principal.val ∧
      (input.coupon_rate_den.val = 0 ∨ input.coupon_rate_den.val < input.coupon_rate_num.val)
  | .Err .InvalidCallPrice =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ 0 < input.opening_principal.val ∧
      0 < input.coupon_rate_den.val ∧ input.coupon_rate_num.val ≤ input.coupon_rate_den.val ∧
      (input.call_price_den.val = 0 ∨ input.call_price_num.val < input.call_price_den.val)
  | .Err .RetirementExceedsPrincipal =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ 0 < input.opening_principal.val ∧
      0 < input.coupon_rate_den.val ∧ input.coupon_rate_num.val ≤ input.coupon_rate_den.val ∧
      0 < input.call_price_den.val ∧ input.call_price_den.val ≤ input.call_price_num.val ∧
      input.opening_principal.val < sfFieldSum (fun p => p.principal_retired.val) periods
  | .Err .Overflow =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ 0 < input.opening_principal.val ∧
      0 < input.coupon_rate_den.val ∧ input.coupon_rate_num.val ≤ input.coupon_rate_den.val ∧
      0 < input.call_price_den.val ∧ input.call_price_den.val ≤ input.call_price_num.val ∧
      sfFieldSum (fun p => p.principal_retired.val) periods ≤ input.opening_principal.val
  | .Ok audit =>
      0 < periods.length ∧ periods.length ≤ 32 ∧ 0 < input.opening_principal.val ∧
      0 < input.coupon_rate_den.val ∧ input.coupon_rate_num.val ≤ input.coupon_rate_den.val ∧
      0 < input.call_price_den.val ∧ input.call_price_den.val ≤ input.call_price_num.val ∧
      audit.period_count.val = periods.length ∧
      audit.total_cash_applied.val = sfFieldSum (fun p => p.cash_applied.val) periods ∧
      audit.total_principal_retired.val = sfFieldSum (fun p => p.principal_retired.val) periods ∧
      audit.total_principal_retired.val ≤ input.opening_principal.val ∧
      audit.ending_principal.val = input.opening_principal.val - audit.total_principal_retired.val ∧
      audit.net_retirement_discount_gain.val =
        (audit.total_principal_retired.val : ℤ) - (audit.total_cash_applied.val : ℤ) ∧
      0 < audit.cumulative_retirement_fraction.den.val ∧
      (audit.cumulative_retirement_fraction.num.val : ℚ) /
        (audit.cumulative_retirement_fraction.den.val : ℚ) =
        (audit.total_principal_retired.val : ℚ) / (input.opening_principal.val : ℚ) ∧
      0 < audit.remaining_principal_fraction.den.val ∧
      (audit.remaining_principal_fraction.num.val : ℚ) /
        (audit.remaining_principal_fraction.den.val : ℚ) =
        (audit.ending_principal.val : ℚ) / (input.opening_principal.val : ℚ) ∧
      (audit.total_principal_retired.val = 0 → audit.average_retirement_price_to_par = none) ∧
      (0 < audit.total_principal_retired.val →
        ∃ avg, audit.average_retirement_price_to_par = some avg ∧ 0 < avg.den.val ∧
          (avg.num.val : ℚ) / (avg.den.val : ℚ) =
            (audit.total_cash_applied.val : ℚ) / (audit.total_principal_retired.val : ℚ)) ∧
      0 < audit.opening_annual_charge.den.val ∧
      (audit.opening_annual_charge.num.val : ℚ) / (audit.opening_annual_charge.den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      0 < audit.ending_annual_charge.den.val ∧
      (audit.ending_annual_charge.num.val : ℚ) / (audit.ending_annual_charge.den.val : ℚ) =
        (audit.ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      0 < audit.annual_charge_saved.den.val ∧
      (audit.annual_charge_saved.num.val : ℚ) / (audit.annual_charge_saved.den.val : ℚ) =
        (audit.total_principal_retired.val : ℚ) * (input.coupon_rate_num.val : ℚ) /
          (input.coupon_rate_den.val : ℚ) ∧
      (input.coupon_rate_num.val = 0 → audit.opening_coverage = none) ∧
      (0 < input.coupon_rate_num.val →
        ∃ oc, audit.opening_coverage = some oc ∧ 0 < oc.den.val ∧
          (oc.num.val : ℚ) / (oc.den.val : ℚ) =
            (input.normalized_ebit.val : ℚ) * (input.coupon_rate_den.val : ℚ) /
              ((input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ))) ∧
      ((audit.ending_principal.val = 0 ∨ input.coupon_rate_num.val = 0) →
        audit.ending_coverage = none) ∧
      (0 < audit.ending_principal.val ∧ 0 < input.coupon_rate_num.val →
        ∃ ec, audit.ending_coverage = some ec ∧ 0 < ec.den.val ∧
          (ec.num.val : ℚ) / (ec.den.val : ℚ) =
            (input.normalized_ebit.val : ℚ) * (input.coupon_rate_den.val : ℚ) /
              ((audit.ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ))) ∧
      0 < audit.call_payoff_remaining.den.val ∧
      (audit.call_payoff_remaining.num.val : ℚ) / (audit.call_payoff_remaining.den.val : ℚ) =
        (audit.ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < audit.total_cash_to_extinguish.den.val ∧
      (audit.total_cash_to_extinguish.num.val : ℚ) /
        (audit.total_cash_to_extinguish.den.val : ℚ) =
        (audit.total_cash_applied.val : ℚ) +
        (audit.ending_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < audit.opening_full_call_cost.den.val ∧
      (audit.opening_full_call_cost.num.val : ℚ) / (audit.opening_full_call_cost.den.val : ℚ) =
        (input.opening_principal.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) ∧
      0 < audit.extinguishment_savings_vs_full_call.den.val ∧
      (audit.extinguishment_savings_vs_full_call.num.val : ℚ) /
        (audit.extinguishment_savings_vs_full_call.den.val : ℚ) =
        (audit.total_principal_retired.val : ℚ) * (input.call_price_num.val : ℚ) /
          (input.call_price_den.val : ℚ) - (audit.total_cash_applied.val : ℚ) ∧
      (audit.retired_at_net_discount = true ↔ 0 < audit.net_retirement_discount_gain.val) ∧
      (audit.fully_retired = true ↔ audit.ending_principal.val = 0)

private theorem sf_reduce_u128_q {r : RationalU128} {n d : Std.U128}
    (hd : 0 < d.val) (hr : 0 < r.den.val) (hcross : r.num.val * d.val = n.val * r.den.val) :
    (r.num.val : ℚ) / (r.den.val : ℚ) = (n.val : ℚ) / (d.val : ℚ) :=
  sf_rat_u256_div_q hr hd hcross

/-- Theorem 1: Full exact specification of `evaluate_sinking_fund_retirement`. -/
theorem evaluate_sinking_fund_retirement_spec
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod) :
    sinking_fund_retirement.evaluate_sinking_fund_retirement input periods ⦃ res =>
      SinkingFundPost input periods.val res ⦄ := by
  unfold sinking_fund_retirement.evaluate_sinking_fund_retirement
  have hlen_val : (Slice.len periods).val = periods.val.length := by scalar_tac
  step as ⟨b_emp, hb_emp⟩
  by_cases hempty : b_emp = true
  · simp only [hempty, ↓reduceIte, WP.spec_ok, SinkingFundPost]
    have : periods.val.length = 0 := by simpa [hempty] using hb_emp
    exact this
  · simp only [hempty, ↓reduceIte]
    have hpos_len : 0 < periods.val.length := by
      have hne : periods.val.length ≠ 0 := by
        intro hz
        have : b_emp = true := hb_emp.mpr hz
        exact hempty this
      omega
    by_cases htoo : Slice.len periods > sinking_fund_retirement.MAX_SINKING_FUND_PERIODS
    · simp only [htoo, ↓reduceIte, WP.spec_ok, SinkingFundPost]
      refine ⟨hpos_len, ?_⟩
      unfold sinking_fund_retirement.MAX_SINKING_FUND_PERIODS at htoo
      scalar_tac
    · simp only [htoo, ↓reduceIte]
      have hle_max : periods.val.length ≤ 32 := by
        unfold sinking_fund_retirement.MAX_SINKING_FUND_PERIODS at htoo
        scalar_tac
      by_cases hopen0 : input.opening_principal = 0#u128
      · simp only [hopen0, ↓reduceIte, WP.spec_ok, SinkingFundPost]
        exact ⟨hpos_len, hle_max, by decide⟩
      · simp only [hopen0, ↓reduceIte]
        have hopen_pos : 0 < input.opening_principal.val := sf_u128_pos hopen0
        by_cases hcden0 : input.coupon_rate_den = 0#u128
        · simp only [hcden0, ↓reduceIte, WP.spec_ok, SinkingFundPost]
          exact ⟨hpos_len, hle_max, hopen_pos, Or.inl (by decide)⟩
        · simp only [hcden0, ↓reduceIte]
          have hcden_pos : 0 < input.coupon_rate_den.val := sf_u128_pos hcden0
          by_cases hcgt : input.coupon_rate_num > input.coupon_rate_den
          · simp only [hcgt, ↓reduceIte, WP.spec_ok, SinkingFundPost]
            exact ⟨hpos_len, hle_max, hopen_pos, Or.inr (by scalar_tac)⟩
          · simp only [hcgt, ↓reduceIte]
            have hcle : input.coupon_rate_num.val ≤ input.coupon_rate_den.val := by scalar_tac
            by_cases hkden0 : input.call_price_den = 0#u128
            · simp only [hkden0, ↓reduceIte, WP.spec_ok, SinkingFundPost]
              exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, Or.inl (by decide)⟩
            · simp only [hkden0, ↓reduceIte]
              have hkden_pos : 0 < input.call_price_den.val := sf_u128_pos hkden0
              by_cases hklt : input.call_price_num < input.call_price_den
              · simp only [hklt, ↓reduceIte, WP.spec_ok, SinkingFundPost]
                exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, Or.inr (by scalar_tac)⟩
              · simp only [hklt, ↓reduceIte]
                have hkle : input.call_price_den.val ≤ input.call_price_num.val := by scalar_tac
                apply sf_bind_wp (sf_sum_retired_loop_spec periods.val.length
                  input.opening_principal periods 0#u128 0#usize (by simp) (by simp)
                  (by simp [sfFieldSum]) (by simp))
                intro rret hrret
                cases rret with
                | Err e =>
                  dsimp only at hrret ⊢
                  rcases hrret with ⟨he, hex⟩
                  rw [he]
                  simp only [WP.spec_ok, SinkingFundPost]
                  exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hex⟩
                | Ok v =>
                  dsimp only at hrret ⊢
                  rcases hrret with ⟨hv_sum, hv_le⟩
                  have hv_sum_le : sfFieldSum (fun p => p.principal_retired.val) periods.val ≤
                      input.opening_principal.val := by omega
                  apply sf_bind_wp (sf_u128_sub_wp input.opening_principal v hv_le)
                  intro ending_principal hend_val
                  apply sf_bind_wp (sf_sum_cash_loop_spec periods.val.length periods 0#u128 0#usize
                    (by simp) (by simp) (by simp [sfFieldSum]))
                  intro ocash hocash
                  cases ocash with
                  | none =>
                    simp only [WP.spec_ok, SinkingFundPost]
                    exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                  | some total_cash_applied =>
                    dsimp only at hocash ⊢
                    apply sf_bind_wp (checked_sub_u128_to_i128_spec v total_cash_applied)
                    intro odisc hodisc
                    cases odisc with
                    | none =>
                      simp only [WP.spec_ok, SinkingFundPost]
                      exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                    | some net_disc =>
                      dsimp only at hodisc ⊢
                      apply sf_bind_wp (reduce_rational_u128_spec v input.opening_principal)
                      intro rcum hrcum
                      cases rcum with
                      | Err _ =>
                        simp only [WP.spec_ok, SinkingFundPost]
                        exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                      | Ok cum_frac =>
                        dsimp only at hrcum ⊢
                        obtain ⟨_, hcum_den, hcum_cross, _⟩ := hrcum
                        have hcum_q := sf_reduce_u128_q hopen_pos hcum_den hcum_cross
                        apply sf_bind_wp (reduce_rational_u128_spec ending_principal input.opening_principal)
                        intro rrem hrrem
                        cases rrem with
                        | Err _ =>
                          simp only [WP.spec_ok, SinkingFundPost]
                          exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                        | Ok rem_frac =>
                          dsimp only at hrrem ⊢
                          obtain ⟨_, hrem_den, hrem_cross, _⟩ := hrrem
                          have hrem_q := sf_reduce_u128_q hopen_pos hrem_den hrem_cross
                          by_cases hvpos : v > 0#u128
                          · simp only [hvpos, ↓reduceIte]
                            have hv_gt0 : 0 < v.val := (sf_u128_gt_zero_iff v).mp hvpos
                            apply sf_bind_wp (reduce_rational_u128_spec total_cash_applied v)
                            intro ravg hravg
                            cases ravg with
                            | Err _ =>
                              simp only [WP.spec_ok, SinkingFundPost]
                              exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                            | Ok avg =>
                              dsimp only at hravg ⊢
                              obtain ⟨_, havg_den, havg_cross, _⟩ := hravg
                              have havg_q := sf_reduce_u128_q hv_gt0 havg_den havg_cross
                              apply sf_bind_wp (sf_compute_charge_and_call_outputs_spec
                                input total_cash_applied v ending_principal hopen_pos hcden_pos hkden_pos)
                              intro occ hocc
                              cases occ with
                              | none =>
                                simp only [WP.spec_ok, SinkingFundPost]
                                exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                              | some cc =>
                                dsimp only [ChargeCallPost] at hocc
                                rcases hocc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
                                  c11, c12, c13, c14, c15, c16, c17, c18⟩
                                simp only [WP.spec_ok, SinkingFundPost]
                                refine ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos,
                                  hkle, hlen_val, hocash, hv_sum, hv_le, hend_val, hodisc,
                                  hcum_den, hcum_q, hrem_den, hrem_q, ?_, ?_,
                                  c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
                                  c11, c12, c13, c14, c15, c16, c17, c18,
                                  sf_i128_gt_zero_iff net_disc, sf_u128_eq_zero_iff ending_principal⟩
                                · intro hz; omega
                                · intro _; exact ⟨avg, rfl, havg_den, havg_q⟩
                          · simp only [hvpos, ↓reduceIte]
                            have hv0 : v.val = 0 := by
                              have : ¬ (0 < v.val) := fun h => hvpos ((sf_u128_gt_zero_iff v).mpr h)
                              omega
                            apply sf_bind_wp (sf_compute_charge_and_call_outputs_spec
                              input total_cash_applied v ending_principal hopen_pos hcden_pos hkden_pos)
                            intro occ hocc
                            cases occ with
                            | none =>
                              simp only [WP.spec_ok, SinkingFundPost]
                              exact ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos, hkle, hv_sum_le⟩
                            | some cc =>
                              dsimp only [ChargeCallPost] at hocc
                              rcases hocc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
                                c11, c12, c13, c14, c15, c16, c17, c18⟩
                              simp only [WP.spec_ok, SinkingFundPost]
                              refine ⟨hpos_len, hle_max, hopen_pos, hcden_pos, hcle, hkden_pos,
                                hkle, hlen_val, hocash, hv_sum, hv_le, hend_val, hodisc,
                                hcum_den, hcum_q, hrem_den, hrem_q, ?_, ?_,
                                c1, c2, c3, c4, c5, c6, c7, c8, c9, c10,
                                c11, c12, c13, c14, c15, c16, c17, c18,
                                sf_i128_gt_zero_iff net_disc, sf_u128_eq_zero_iff ending_principal⟩
                              · intro _; trivial
                              · intro hp; omega

/-- Theorem 2: Principal, retirement-fraction, annual-charge, discount-gain,
    and full-call extinguishment conservation identities. -/
theorem sinking_fund_principal_charge_and_call_conservation
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit)) :
    audit.ending_principal.val + audit.total_principal_retired.val = input.opening_principal.val ∧
    (audit.cumulative_retirement_fraction.num.val : ℚ) /
      (audit.cumulative_retirement_fraction.den.val : ℚ) +
    (audit.remaining_principal_fraction.num.val : ℚ) /
      (audit.remaining_principal_fraction.den.val : ℚ) = 1 ∧
    (audit.ending_annual_charge.num.val : ℚ) / (audit.ending_annual_charge.den.val : ℚ) +
    (audit.annual_charge_saved.num.val : ℚ) / (audit.annual_charge_saved.den.val : ℚ) =
      (audit.opening_annual_charge.num.val : ℚ) / (audit.opening_annual_charge.den.val : ℚ) ∧
    (audit.total_cash_to_extinguish.num.val : ℚ) / (audit.total_cash_to_extinguish.den.val : ℚ) +
    (audit.extinguishment_savings_vs_full_call.num.val : ℚ) /
      (audit.extinguishment_savings_vs_full_call.den.val : ℚ) =
      (audit.opening_full_call_cost.num.val : ℚ) / (audit.opening_full_call_cost.den.val : ℚ) ∧
    (audit.total_cash_applied.val : ℤ) + audit.net_retirement_discount_gain.val =
      (audit.total_principal_retired.val : ℤ) := by
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hopen, hcden, _, hkden, _, _, _, _, hle, hend, hdisc,
    _, hcum, _, hrem, _, _, _, hoc, _, hec, _, hsc, _, _, _, _, _, _, _, hext, _, hfc, _, hsav, _, _⟩
  have hprin : audit.ending_principal.val + audit.total_principal_retired.val =
      input.opening_principal.val := by rw [hend]; exact Nat.sub_add_cancel hle
  have hprin_q : (audit.ending_principal.val : ℚ) + (audit.total_principal_retired.val : ℚ) =
      (input.opening_principal.val : ℚ) := by exact_mod_cast hprin
  have hopen_q : (input.opening_principal.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hopen)
  have hdisc_cons : (audit.total_cash_applied.val : ℤ) + audit.net_retirement_discount_gain.val =
      (audit.total_principal_retired.val : ℤ) := by rw [hdisc]; ring
  refine ⟨hprin, ?_, ?_, ?_, hdisc_cons⟩
  · rw [hcum, hrem]; field_simp; linarith
  · rw [hec, hsc, hoc]
    have hcden_q : (input.coupon_rate_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcden)
    field_simp; nlinarith
  · rw [hext, hsav, hfc]
    have hkden_q : (input.call_price_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkden)
    field_simp; nlinarith

/-- Theorem 3 (Ch. 26, p. 328 coverage amplification law): For any positive
    coupon and partial retirement (`ending_principal > 0`), ending fixed-charge
    coverage equals opening coverage multiplied by `opening_principal / ending_principal`,
    and strictly improves whenever `normalized_ebit > 0` and `total_principal_retired > 0`. -/
theorem sinking_fund_coverage_amplification_law
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit))
    (hcoup : 0 < input.coupon_rate_num.val)
    (hend_pos : 0 < audit.ending_principal.val) :
    ∃ oc ec,
      audit.opening_coverage = some oc ∧
      audit.ending_coverage = some ec ∧
      (ec.num.val : ℚ) / (ec.den.val : ℚ) =
        ((oc.num.val : ℚ) / (oc.den.val : ℚ)) *
          ((input.opening_principal.val : ℚ) / (audit.ending_principal.val : ℚ)) ∧
      (0 < input.normalized_ebit.val → 0 < audit.total_principal_retired.val →
        (oc.num.val : ℚ) / (oc.den.val : ℚ) < (ec.num.val : ℚ) / (ec.den.val : ℚ)) := by
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hopen, hcden, _, _, _, _, _, _, hle, hend, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hoc_fn, _, hec_fn, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨oc, hoc_eq, _, hoc_q⟩ := hoc_fn hcoup
  obtain ⟨ec, hec_eq, _, hec_q⟩ := hec_fn ⟨hend_pos, hcoup⟩
  have hopen_q : (0 : ℚ) < (input.opening_principal.val : ℚ) := Nat.cast_pos.mpr hopen
  have hend_q : (0 : ℚ) < (audit.ending_principal.val : ℚ) := Nat.cast_pos.mpr hend_pos
  have hc_q : (0 : ℚ) < (input.coupon_rate_num.val : ℚ) := Nat.cast_pos.mpr hcoup
  have hcd_q : (0 : ℚ) < (input.coupon_rate_den.val : ℚ) := Nat.cast_pos.mpr hcden
  refine ⟨oc, ec, hoc_eq, hec_eq, ?_, ?_⟩
  · rw [hoc_q, hec_q]; field_simp
  · intro hebit hret
    rw [hoc_q, hec_q]
    have hebit_q : (0 : ℚ) < (input.normalized_ebit.val : ℚ) := Int.cast_pos.mpr hebit
    have hlt_prin : (audit.ending_principal.val : ℚ) < (input.opening_principal.val : ℚ) := by
      have hsum : audit.ending_principal.val + audit.total_principal_retired.val =
          input.opening_principal.val := by rw [hend]; exact Nat.sub_add_cancel hle
      have hlt_nat : audit.ending_principal.val < input.opening_principal.val :=
        lt_of_lt_of_eq (Nat.lt_add_of_pos_right hret) hsum
      exact_mod_cast hlt_nat
    have hnum_pos : (0 : ℚ) < (input.normalized_ebit.val : ℚ) * (input.coupon_rate_den.val : ℚ) :=
      mul_pos hebit_q hcd_q
    rw [div_lt_div_iff₀ (mul_pos hopen_q hc_q) (mul_pos hend_q hc_q)]
    have hprod_lt : (audit.ending_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) <
        (input.opening_principal.val : ℚ) * (input.coupon_rate_num.val : ℚ) :=
      mul_lt_mul_of_pos_right hlt_prin hc_q
    exact mul_lt_mul_of_pos_left hprod_lt hnum_pos

/-- Theorem 4 (Belding, Heminway / Lawrence Portland Cement below-par discount
    acceleration law): `retired_at_net_discount = true` iff cumulative cash
    applied is strictly below principal retired, and iff average retirement
    price to par exists and is strictly below `1`. -/
theorem sinking_fund_below_par_discount_acceleration_law
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit)) :
    (audit.retired_at_net_discount = true ↔
      audit.total_cash_applied.val < audit.total_principal_retired.val) ∧
    (audit.retired_at_net_discount = true ↔
      ∃ avg, audit.average_retirement_price_to_par = some avg ∧
        (avg.num.val : ℚ) / (avg.den.val : ℚ) < 1) := by
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hdisc,
    _, _, _, _, havg0, havg_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflag, _⟩
  have h1 : audit.retired_at_net_discount = true ↔
      audit.total_cash_applied.val < audit.total_principal_retired.val := by
    rw [hflag, hdisc]; omega
  refine ⟨h1, ?_⟩
  constructor
  · intro ht
    have hlt := h1.mp ht
    have hret_pos : 0 < audit.total_principal_retired.val := by omega
    obtain ⟨avg, havg_eq, _, havg_q⟩ := havg_pos hret_pos
    refine ⟨avg, havg_eq, ?_⟩
    rw [havg_q, div_lt_iff₀ (Nat.cast_pos.mpr hret_pos), one_mul]
    exact_mod_cast hlt
  · rintro ⟨avg, havg_eq, hlt1⟩
    by_cases hret0 : audit.total_principal_retired.val = 0
    · rw [havg0 hret0] at havg_eq; cases havg_eq
    · have hret_pos : 0 < audit.total_principal_retired.val := by omega
      obtain ⟨avg', havg_eq', _, havg_q⟩ := havg_pos hret_pos
      rw [havg_eq'] at havg_eq; injection havg_eq with heq; subst heq
      rw [havg_q, div_lt_iff₀ (Nat.cast_pos.mpr hret_pos), one_mul] at hlt1
      have hlt_nat : audit.total_cash_applied.val < audit.total_principal_retired.val := by
        exact_mod_cast hlt1
      exact h1.mpr hlt_nat

/-- Theorem 5 (Par-retirement identity): When cumulative cash applied equals
    cumulative principal retired (`> 0`), net retirement discount gain is `0`,
    average retirement price to par is `1`, `retired_at_net_discount` is
    `false`, and extinguishment savings equal `(call_price - 1) * retired`. -/
theorem sinking_fund_par_retirement_identity
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit))
    (hpos : 0 < audit.total_principal_retired.val)
    (hpar : audit.total_cash_applied.val = audit.total_principal_retired.val) :
    audit.net_retirement_discount_gain.val = 0 ∧
    audit.retired_at_net_discount = false ∧
    (∃ avg, audit.average_retirement_price_to_par = some avg ∧
      (avg.num.val : ℚ) / (avg.den.val : ℚ) = 1) ∧
    (audit.extinguishment_savings_vs_full_call.num.val : ℚ) /
      (audit.extinguishment_savings_vs_full_call.den.val : ℚ) =
      ((input.call_price_num.val : ℚ) / (input.call_price_den.val : ℚ) - 1) *
        (audit.total_principal_retired.val : ℚ) := by
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, hkden, _, _, _, _, _, _, hdisc,
    _, _, _, _, _, havg_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsav, hflag, _⟩
  obtain ⟨avg, havg_eq, _, havg_q⟩ := havg_pos hpos
  have hdisc0 : audit.net_retirement_discount_gain.val = 0 := by omega
  have hfalse : audit.retired_at_net_discount = false := by
    cases hb : audit.retired_at_net_discount
    · rfl
    · have := hflag.mp hb; omega
  have hret_q : (audit.total_principal_retired.val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  refine ⟨hdisc0, hfalse, ⟨avg, havg_eq, ?_⟩, ?_⟩
  · rw [havg_q, hpar, div_self hret_q]
  · rw [hsav, hpar]
    have hkden_q : (input.call_price_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkden)
    field_simp

/-- Theorem 6 (Call-cleanup extinguishment savings law): Retiring principal at
    cash cost strictly below its contractual call value strictly reduces total
    extinguishment cash outlay compared to calling the entire opening issue. -/
theorem sinking_fund_call_extinguishment_savings_law
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit)) :
    (0 < (audit.extinguishment_savings_vs_full_call.num.val : ℚ) /
      (audit.extinguishment_savings_vs_full_call.den.val : ℚ) ↔
      (audit.total_cash_applied.val : ℚ) <
        (audit.total_principal_retired.val : ℚ) *
          ((input.call_price_num.val : ℚ) / (input.call_price_den.val : ℚ))) ∧
    ((audit.total_cash_to_extinguish.num.val : ℚ) / (audit.total_cash_to_extinguish.den.val : ℚ) <
      (audit.opening_full_call_cost.num.val : ℚ) / (audit.opening_full_call_cost.den.val : ℚ) ↔
      0 < (audit.extinguishment_savings_vs_full_call.num.val : ℚ) /
        (audit.extinguishment_savings_vs_full_call.den.val : ℚ)) := by
  have hcons := sinking_fund_principal_charge_and_call_conservation input periods audit hok
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsav, _, _⟩
  constructor
  · rw [hsav, mul_div_assoc]; constructor <;> (intro h; linarith)
  · have hsum := hcons.2.2.2.1; constructor <;> (intro h; linarith)

/-- Theorem 7 (Full-retirement and zero-retirement boundary identities):
    Full retirement eliminates all ending charges and sets `ending_coverage = none`
    and `total_cash_to_extinguish = total_cash_applied`; zero retirement leaves
    ending coverage equal to opening coverage and `average_retirement_price_to_par = none`. -/
theorem sinking_fund_full_and_zero_retirement_identities
    (input : KernelSinkingFundInput) (periods : Slice KernelSinkingFundPeriod)
    (audit : KernelSinkingFundAudit)
    (hok : sinking_fund_retirement.evaluate_sinking_fund_retirement input periods =
      ok (core.result.Result.Ok audit)) :
    (audit.fully_retired = true →
      audit.ending_principal.val = 0 ∧
      (audit.ending_annual_charge.num.val : ℚ) / (audit.ending_annual_charge.den.val : ℚ) = 0 ∧
      audit.ending_coverage = none ∧
      (audit.call_payoff_remaining.num.val : ℚ) / (audit.call_payoff_remaining.den.val : ℚ) = 0 ∧
      (audit.total_cash_to_extinguish.num.val : ℚ) /
        (audit.total_cash_to_extinguish.den.val : ℚ) = (audit.total_cash_applied.val : ℚ)) ∧
    (audit.total_principal_retired.val = 0 →
      audit.ending_principal.val = input.opening_principal.val ∧
      audit.average_retirement_price_to_par = none ∧
      (audit.annual_charge_saved.num.val : ℚ) / (audit.annual_charge_saved.den.val : ℚ) = 0 ∧
      (0 < input.coupon_rate_num.val →
        ∃ oc ec, audit.opening_coverage = some oc ∧ audit.ending_coverage = some ec ∧
          (ec.num.val : ℚ) / (ec.den.val : ℚ) = (oc.num.val : ℚ) / (oc.den.val : ℚ))) := by
  have hspec := evaluate_sinking_fund_retirement_spec input periods
  rw [hok, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hopen, _, _, _, _, _, _, _, _, hend, _,
    _, _, _, _, havg0, _, _, _, _, hec, _, hsc, _, hoc_fn, hec0, hec_fn,
    _, hcr, _, hext, _, _, _, _, _, hfull⟩
  constructor
  · intro hf
    have he0 : audit.ending_principal.val = 0 := hfull.mp hf
    refine ⟨he0, ?_, hec0 (Or.inl he0), ?_, ?_⟩
    · rw [hec, he0]; simp
    · rw [hcr, he0]; simp
    · rw [hext, he0]; simp
  · intro hr0
    have he_eq : audit.ending_principal.val = input.opening_principal.val := by
      rw [hend, hr0, Nat.sub_zero]
    refine ⟨he_eq, havg0 hr0, ?_, ?_⟩
    · rw [hsc, hr0]; simp
    · intro hcoup
      obtain ⟨oc, hoc_eq, _, hoc_q⟩ := hoc_fn hcoup
      obtain ⟨ec, hec_eq, _, hec_q⟩ := hec_fn ⟨by rw [he_eq]; exact hopen, hcoup⟩
      refine ⟨oc, ec, hoc_eq, hec_eq, ?_⟩
      rw [hec_q, hoc_q, he_eq]

/-- Theorem 8 (Retirement and call-price monotonicity): For fixed opening terms,
    retiring weakly more principal with weakly less cash yields weakly higher
    discount gain, annual charge saved, and extinguishment savings (and weakly
    higher ending coverage when `normalized_ebit >= 0`, `coupon_rate_num > 0`,
    and both end with positive principal); raising the contractual call price
    weakly raises extinguishment savings vs. full call. -/
theorem sinking_fund_retirement_and_call_price_monotonicity
    (in1 in2 : KernelSinkingFundInput)
    (p1 p2 : Slice KernelSinkingFundPeriod)
    (a1 a2 : KernelSinkingFundAudit)
    (hok1 : sinking_fund_retirement.evaluate_sinking_fund_retirement in1 p1 =
      ok (core.result.Result.Ok a1))
    (hok2 : sinking_fund_retirement.evaluate_sinking_fund_retirement in2 p2 =
      ok (core.result.Result.Ok a2))
    (hopen : in1.opening_principal = in2.opening_principal)
    (hcnum : in1.coupon_rate_num = in2.coupon_rate_num)
    (hcden : in1.coupon_rate_den = in2.coupon_rate_den)
    (hebit : in1.normalized_ebit = in2.normalized_ebit)
    (hret : a1.total_principal_retired.val ≤ a2.total_principal_retired.val)
    (hcash : a2.total_cash_applied.val ≤ a1.total_cash_applied.val)
    (hcall : (in1.call_price_num.val : ℚ) / (in1.call_price_den.val : ℚ) ≤
      (in2.call_price_num.val : ℚ) / (in2.call_price_den.val : ℚ)) :
    a1.net_retirement_discount_gain.val ≤ a2.net_retirement_discount_gain.val ∧
    (a1.annual_charge_saved.num.val : ℚ) / (a1.annual_charge_saved.den.val : ℚ) ≤
      (a2.annual_charge_saved.num.val : ℚ) / (a2.annual_charge_saved.den.val : ℚ) ∧
    (a1.extinguishment_savings_vs_full_call.num.val : ℚ) /
      (a1.extinguishment_savings_vs_full_call.den.val : ℚ) ≤
      (a2.extinguishment_savings_vs_full_call.num.val : ℚ) /
        (a2.extinguishment_savings_vs_full_call.den.val : ℚ) ∧
    (0 ≤ in1.normalized_ebit.val → 0 < in1.coupon_rate_num.val →
      0 < a2.ending_principal.val →
      ∃ ec1 ec2, a1.ending_coverage = some ec1 ∧ a2.ending_coverage = some ec2 ∧
        (ec1.num.val : ℚ) / (ec1.den.val : ℚ) ≤ (ec2.num.val : ℚ) / (ec2.den.val : ℚ)) := by
  have hs1 := evaluate_sinking_fund_retirement_spec in1 p1
  rw [hok1, WP.spec_ok] at hs1
  have hs2 := evaluate_sinking_fund_retirement_spec in2 p2
  rw [hok2, WP.spec_ok] at hs2
  rcases hs1 with ⟨_, _, _, hcd1, _, hk1, hkle1, _, _, _, _, hend1, hdisc1,
    _, _, _, _, _, _, _, _, _, _, _, hsc1, _, _, _, hec_fn1, _, _, _, _, _, _, _, hsav1, _, _⟩
  rcases hs2 with ⟨_, _, _, _, _, hk2, _, _, _, _, _, hend2, hdisc2,
    _, _, _, _, _, _, _, _, _, _, _, hsc2, _, _, _, hec_fn2, _, _, _, _, _, _, _, hsav2, _, _⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hsc1, hsc2, hcnum, hcden]
    have hcd_q : (0 : ℚ) < (in2.coupon_rate_den.val : ℚ) := by rw [← hcden]; exact Nat.cast_pos.mpr hcd1
    have hret_q : (a1.total_principal_retired.val : ℚ) ≤ (a2.total_principal_retired.val : ℚ) := by
      exact_mod_cast hret
    have hcn_q : (0 : ℚ) ≤ (in2.coupon_rate_num.val : ℚ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hret_q hcn_q) (le_of_lt hcd_q)
  · rw [hsav1, hsav2, mul_div_assoc, mul_div_assoc]
    have hret_q : (a1.total_principal_retired.val : ℚ) ≤ (a2.total_principal_retired.val : ℚ) := by
      exact_mod_cast hret
    have hcash_q : (a2.total_cash_applied.val : ℚ) ≤ (a1.total_cash_applied.val : ℚ) := by
      exact_mod_cast hcash
    have hk1_pos : (0 : ℚ) < (in1.call_price_den.val : ℚ) := Nat.cast_pos.mpr hk1
    have hcall1_nn : (0 : ℚ) ≤ (in1.call_price_num.val : ℚ) / (in1.call_price_den.val : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hk1_pos)
    have hret1_nn : (0 : ℚ) ≤ (a1.total_principal_retired.val : ℚ) := Nat.cast_nonneg _
    have hret2_nn : (0 : ℚ) ≤ (a2.total_principal_retired.val : ℚ) := Nat.cast_nonneg _
    have hmul :
        (a1.total_principal_retired.val : ℚ) *
          ((in1.call_price_num.val : ℚ) / (in1.call_price_den.val : ℚ)) ≤
        (a2.total_principal_retired.val : ℚ) *
          ((in2.call_price_num.val : ℚ) / (in2.call_price_den.val : ℚ)) := by
      calc
        (a1.total_principal_retired.val : ℚ) *
            ((in1.call_price_num.val : ℚ) / (in1.call_price_den.val : ℚ))
          ≤ (a1.total_principal_retired.val : ℚ) *
            ((in2.call_price_num.val : ℚ) / (in2.call_price_den.val : ℚ)) :=
              mul_le_mul_of_nonneg_left hcall hret1_nn
        _ ≤ (a2.total_principal_retired.val : ℚ) *
            ((in2.call_price_num.val : ℚ) / (in2.call_price_den.val : ℚ)) :=
              mul_le_mul_of_nonneg_right hret_q (le_trans hcall1_nn hcall)
    linarith
  · intro hebit_nn hcoup ha2_pos
    have ha1_ge : a2.ending_principal.val ≤ a1.ending_principal.val := by
      rw [hend1, hend2, hopen]; exact Nat.sub_le_sub_left hret _
    have ha1_pos : 0 < a1.ending_principal.val := lt_of_lt_of_le ha2_pos ha1_ge
    obtain ⟨ec1, hec1_eq, _, hec1_q⟩ := hec_fn1 ⟨ha1_pos, hcoup⟩
    obtain ⟨ec2, hec2_eq, _, hec2_q⟩ := hec_fn2 ⟨ha2_pos, by rw [← hcnum]; exact hcoup⟩
    refine ⟨ec1, ec2, hec1_eq, hec2_eq, ?_⟩
    rw [hec1_q, hec2_q, hcnum, hcden, hebit]
    have hebit_q_nn : (0 : ℚ) ≤ (in2.normalized_ebit.val : ℚ) := by
      rw [← hebit]; exact_mod_cast hebit_nn
    have hnum_nn : (0 : ℚ) ≤ (in2.normalized_ebit.val : ℚ) * (in2.coupon_rate_den.val : ℚ) :=
      mul_nonneg hebit_q_nn (Nat.cast_nonneg _)
    have hcn_pos : (0 : ℚ) < (in2.coupon_rate_num.val : ℚ) := by
      rw [← hcnum]; exact Nat.cast_pos.mpr hcoup
    have ha1_q : (0 : ℚ) < (a1.ending_principal.val : ℚ) := Nat.cast_pos.mpr ha1_pos
    have ha2_q : (0 : ℚ) < (a2.ending_principal.val : ℚ) := Nat.cast_pos.mpr ha2_pos
    have hge_q : (a2.ending_principal.val : ℚ) ≤ (a1.ending_principal.val : ℚ) := by
      exact_mod_cast ha1_ge
    rw [div_le_div_iff₀ (mul_pos ha1_q hcn_pos) (mul_pos ha2_q hcn_pos)]
    have hprod_le : (a2.ending_principal.val : ℚ) * (in2.coupon_rate_num.val : ℚ) ≤
        (a1.ending_principal.val : ℚ) * (in2.coupon_rate_num.val : ℚ) :=
      mul_le_mul_of_nonneg_right hge_q (le_of_lt hcn_pos)
    exact mul_le_mul_of_nonneg_left hprod_le hnum_nn

end SecurityAnalysis
