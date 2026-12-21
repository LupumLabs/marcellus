import SecurityAnalysis.Wide
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.wide Generated.subsidiary_earnings

/-- Exact rational value of a `RationalI128` in `ℚ`. -/
def ratVal (r : RationalI128) : ℚ :=
  (r.num.val : ℚ) / (r.den.val : ℚ)

/-- Parent's exact proportionate share of one unconsolidated subsidiary's earnings. -/
def holdingPropShare (h : KernelSubsidiaryHolding) : ℚ :=
  ((h.ownership_num.val : ℚ) / (h.ownership_den.val : ℚ)) * (h.subsidiary_earnings.val : ℚ)

/-- Exact full-consolidation undistributed-earnings distortion for one holding:
    `ownership * subsidiary_earnings - dividends_received`. -/
def holdingFullDist (h : KernelSubsidiaryHolding) : ℚ :=
  holdingPropShare h - (h.dividends_received_by_parent.val : ℚ)

/-- Exact abandonable-subsidiary distortion for one holding (Graham and Dodd,
    Ch. 33, p. 449): `max(0, ownership * subsidiary_earnings) - dividends_received`. -/
def holdingAbandDist (h : KernelSubsidiaryHolding) : ℚ :=
  max 0 (holdingPropShare h) - (h.dividends_received_by_parent.val : ℚ)

/-- Sum of full-consolidation distortions across a list of holdings. -/
def fullDistSum : List KernelSubsidiaryHolding → ℚ
  | [] => 0
  | h :: hs => holdingFullDist h + fullDistSum hs

/-- Sum of abandonable-subsidiary distortions across a list of holdings. -/
def abandDistSum : List KernelSubsidiaryHolding → ℚ
  | [] => 0
  | h :: hs => holdingAbandDist h + abandDistSum hs

private theorem fullDistSum_take_succ (l : List KernelSubsidiaryHolding) (k : Nat) (hk : k < l.length) :
    fullDistSum (l.take (k + 1)) = fullDistSum (l.take k) + holdingFullDist l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [fullDistSum]
  | cons x xs ih => simp [fullDistSum, ih]; ring

private theorem abandDistSum_take_succ (l : List KernelSubsidiaryHolding) (k : Nat) (hk : k < l.length) :
    abandDistSum (l.take (k + 1)) = abandDistSum (l.take k) + holdingAbandDist l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [abandDistSum]
  | cons x xs ih => simp [abandDistSum, ih]; ring

private theorem fullDistSum_le_abandDistSum :
    ∀ (l : List KernelSubsidiaryHolding), fullDistSum l ≤ abandDistSum l
  | [] => by simp [fullDistSum, abandDistSum]
  | h :: hs => by
    simp only [fullDistSum, abandDistSum]
    have h1 : holdingFullDist h ≤ holdingAbandDist h := by
      unfold holdingFullDist holdingAbandDist
      linarith [le_max_right (0 : ℚ) (holdingPropShare h)]
    linarith [fullDistSum_le_abandDistSum hs]

private theorem fullDistSum_eq_abandDistSum_of_nonneg :
    ∀ (l : List KernelSubsidiaryHolding),
      (∀ (k : Nat) (hk : k < l.length),
        0 < l[k].ownership_den.val ∧ 0 ≤ l[k].subsidiary_earnings.val) →
      fullDistSum l = abandDistSum l
  | [], _ => by simp [fullDistSum, abandDistSum]
  | h :: hs, hnn => by
    have hh := hnn 0 (by simp)
    have hprop_nn : 0 ≤ holdingPropShare h := by
      unfold holdingPropShare
      apply mul_nonneg
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact_mod_cast hh.2
    have h1 : holdingFullDist h = holdingAbandDist h := by
      unfold holdingFullDist holdingAbandDist
      rw [max_eq_right hprop_nn]
    have h2 : fullDistSum hs = abandDistSum hs :=
      fullDistSum_eq_abandDistSum_of_nonneg hs (fun k hk => hnn (k + 1) (by simp; omega))
    simp only [fullDistSum, abandDistSum, h1, h2]

private theorem rat_div_eq_of_cross (a c : Int) (b d : Nat)
    (hb : 0 < b) (hd : 0 < d) (hcross : a * (d : Int) = c * (b : Int)) :
    (a : ℚ) / (b : ℚ) = (c : ℚ) / (d : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hb0 hd0]
  have hc : ((a * (d : Int) : Int) : ℚ) = ((c * (b : Int) : Int) : ℚ) := by exact_mod_cast hcross
  push_cast at hc
  exact hc

/-- Soundness specification for `reduce_rational_i128` on `.Ok` outcomes
    (returning `.Err _` is unconstrained). Guarantees positive denominator,
    exact rational equivalence, and coprime lowest terms. -/
@[step]
theorem reduce_rational_i128_spec (num : Std.I128) (den : Std.U128) :
    reduce_rational_i128 num den ⦃ res =>
      match res with
      | .Ok out =>
        0 < den.val ∧
        0 < out.den.val ∧
        out.num.val * (den.val : Int) = num.val * (out.den.val : Int) ∧
        Nat.Coprime (Int.natAbs out.num.val) out.den.val ∧
        ratVal out = (num.val : ℚ) / (den.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold reduce_rational_i128
  by_cases hd0 : den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < den.val := by by_contra h; apply hd0; scalar_tac
    by_cases hn0 : num = 0#i128
    · simp only [hn0, ↓reduceIte, WP.spec_ok]
      have h0i : (0#i128 : Std.I128).val = 0 := by scalar_tac
      have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
      have hnum0 : num.val = 0 := by rw [hn0]; exact h0i
      refine ⟨hd_pos, by omega, by simp [h0i], by simp [h0i, h1u], ?_⟩
      simp [ratVal, h0i, h1u]
    · simp only [hn0, ↓reduceIte]
      step as ⟨mag, hmag⟩
      step as ⟨g, hg⟩
      have hg_pos : 0 < g.val := by
        rw [hg]
        exact Nat.gcd_pos_of_pos_right _ hd_pos
      have hg_ne : g ≠ 0#u128 := by intro h; rw [h] at hg_pos; scalar_tac
      step as ⟨red_mag, hrm⟩
      step as ⟨red_den, hrd⟩
      have hgm_dvd : g.val ∣ mag.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
      have hgd_dvd : g.val ∣ den.val := by rw [hg]; exact Nat.gcd_dvd_right _ _
      have hrm_mul : red_mag.val * g.val = mag.val := by
        rw [hrm]; exact Nat.div_mul_cancel hgm_dvd
      have hrd_mul : red_den.val * g.val = den.val := by
        rw [hrd]; exact Nat.div_mul_cancel hgd_dvd
      have hrd_pos : 0 < red_den.val := by
        by_contra h
        have h0 : red_den.val = 0 := by omega
        rw [h0, zero_mul] at hrd_mul
        omega
      have hcop : Nat.Coprime red_mag.val red_den.val := by
        rw [hrm, hrd, hg]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hd_pos)
      by_cases hge : num ≥ 0#i128
      · simp only [hge, ↓reduceIte]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some pos =>
          simp only [WP.spec_ok]
          have hnum_ge : 0 ≤ num.val := by scalar_tac
          have hnum_eq : num.val = (mag.val : Int) := by omega
          have hcross : pos.val * (den.val : Int) = num.val * (red_den.val : Int) := by
            have h1 : (pos.val : Int) = (red_mag.val : Int) := ho.1
            have h2 : (red_mag.val : Int) * (g.val : Int) = (mag.val : Int) := by exact_mod_cast hrm_mul
            have h3 : (red_den.val : Int) * (g.val : Int) = (den.val : Int) := by exact_mod_cast hrd_mul
            rw [h1, hnum_eq, ← h3, ← h2]
            ring
          have hcop_pos : Nat.Coprime (Int.natAbs pos.val) red_den.val := by
            have : Int.natAbs pos.val = red_mag.val := by omega
            rw [this]; exact hcop
          refine ⟨hd_pos, hrd_pos, hcross, hcop_pos, ?_⟩
          exact rat_div_eq_of_cross pos.val num.val red_den.val den.val hrd_pos hd_pos hcross
      · simp only [hge, ↓reduceIte]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some neg =>
          simp only [WP.spec_ok]
          have hnum_lt : num.val < 0 := by scalar_tac
          have hnum_eq : num.val = -(mag.val : Int) := by omega
          have hcross : neg.val * (den.val : Int) = num.val * (red_den.val : Int) := by
            have h1 : neg.val = -(red_mag.val : Int) := ho
            have h2 : (red_mag.val : Int) * (g.val : Int) = (mag.val : Int) := by exact_mod_cast hrm_mul
            have h3 : (red_den.val : Int) * (g.val : Int) = (den.val : Int) := by exact_mod_cast hrd_mul
            rw [h1, hnum_eq, ← h3, ← h2]
            ring
          have hcop_neg : Nat.Coprime (Int.natAbs neg.val) red_den.val := by
            have : Int.natAbs neg.val = red_mag.val := by omega
            rw [this]; exact hcop
          refine ⟨hd_pos, hrd_pos, hcross, hcop_neg, ?_⟩
          exact rat_div_eq_of_cross neg.val num.val red_den.val den.val hrd_pos hd_pos hcross

/-- Soundness specification for `add_rational_i128` on `.Ok` outcomes
    (returning `.Err _` is unconstrained). Guarantees exact rational addition
    in `ℚ` and reduced lowest terms. -/
@[step]
theorem add_rational_i128_spec (a b : RationalI128) :
    add_rational_i128 a b ⦃ res =>
      match res with
      | .Ok out =>
        0 < a.den.val ∧
        0 < b.den.val ∧
        0 < out.den.val ∧
        Nat.Coprime (Int.natAbs out.num.val) out.den.val ∧
        ratVal out = ratVal a + ratVal b
      | .Err _ => True ⦄ := by
  unfold add_rational_i128
  by_cases ha0 : a.den = 0#u128
  · simp only [ha0, ↓reduceIte, WP.spec_ok]
  · simp only [ha0, ↓reduceIte]
    have ha_pos : 0 < a.den.val := by by_contra h; apply ha0; scalar_tac
    by_cases hb0 : b.den = 0#u128
    · simp only [hb0, ↓reduceIte, WP.spec_ok]
    · simp only [hb0, ↓reduceIte]
      have hb_pos : 0 < b.den.val := by by_contra h; apply hb0; scalar_tac
      by_cases han0 : a.num = 0#i128
      · simp only [han0, ↓reduceIte]
        step as ⟨res, hres⟩
        cases res with
        | Err _ => trivial
        | Ok out =>
          rcases hres with ⟨_, hod, _, hcop, hrat⟩
          have han_val : a.num.val = 0 := by rw [han0]; scalar_tac
          refine ⟨ha_pos, hb_pos, hod, hcop, ?_⟩
          simp only [ratVal, han_val, Int.cast_zero, zero_div, zero_add] at hrat ⊢
          exact hrat
      · simp only [han0, ↓reduceIte]
        by_cases hbn0 : b.num = 0#i128
        · simp only [hbn0, ↓reduceIte]
          step as ⟨res, hres⟩
          cases res with
          | Err _ => trivial
          | Ok out =>
            rcases hres with ⟨_, hod, _, hcop, hrat⟩
            have hbn_val : b.num.val = 0 := by rw [hbn0]; scalar_tac
            refine ⟨ha_pos, hb_pos, hod, hcop, ?_⟩
            simp only [ratVal, hbn_val, Int.cast_zero, zero_div, add_zero] at hrat ⊢
            exact hrat
        · simp only [hbn0, ↓reduceIte]
          step as ⟨g, hg⟩
          have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ ha_pos
          have hg_ne : g ≠ 0#u128 := by intro h; rw [h] at hg_pos; scalar_tac
          step as ⟨b_scale, hbs⟩
          step as ⟨a_scale, has⟩
          step as ⟨o_cd, hcd⟩
          cases o_cd with
          | none => simp only [WP.spec_ok]
          | some common_den =>
            have hcd_val : common_den.val = a.den.val * b_scale.val := by scalar_tac
            step as ⟨o_bsi, hbsi⟩
            cases o_bsi with
            | none => simp only [WP.spec_ok]
            | some b_scale_i =>
              step as ⟨o_asi, hasi⟩
              cases o_asi with
              | none => simp only [WP.spec_ok]
              | some a_scale_i =>
                have hlhs_spec := core.num.checked_mul_IScalar_bv_spec a.num b_scale_i
                cases hlhs_eq : I128.checked_mul a.num b_scale_i with
                | none => simp only [lift, bind_tc_ok, WP.spec_ok]
                | some lhs =>
                  simp only [lift, bind_tc_ok]
                  have hlhs_v : lhs.val = a.num.val * b_scale_i.val := by
                    simp only [I128.checked_mul] at hlhs_eq
                    rw [hlhs_eq] at hlhs_spec
                    exact hlhs_spec.2.2.1
                  have hrhs_spec := core.num.checked_mul_IScalar_bv_spec b.num a_scale_i
                  cases hrhs_eq : I128.checked_mul b.num a_scale_i with
                  | none => simp only [WP.spec_ok]
                  | some rhs =>
                    dsimp only
                    have hrhs_v : rhs.val = b.num.val * a_scale_i.val := by
                      simp only [I128.checked_mul] at hrhs_eq
                      rw [hrhs_eq] at hrhs_spec
                      exact hrhs_spec.2.2.1
                    have hsum_spec := core.num.checked_add_IScalar_bv_spec lhs rhs
                    cases hsum_eq : I128.checked_add lhs rhs with
                    | none => simp only [WP.spec_ok]
                    | some sum_num =>
                      dsimp only
                      have hsum_v : sum_num.val = lhs.val + rhs.val := by
                        simp only [I128.checked_add] at hsum_eq
                        rw [hsum_eq] at hsum_spec
                        exact hsum_spec.2.2.1
                      step as ⟨res, hres⟩
                      cases res with
                      | Err _ => trivial
                      | Ok out =>
                        rcases hres with ⟨hcd_pos, hod, _, hcop, hrat⟩
                        refine ⟨ha_pos, hb_pos, hod, hcop, ?_⟩
                        rw [hrat]
                        have hbs_mul : b_scale.val * g.val = b.den.val := by
                          rw [hbs, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                        have has_mul : a_scale.val * g.val = a.den.val := by
                          rw [has, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                        have hbs_pos : 0 < b_scale.val := by
                          by_contra h
                          have h0 : b_scale.val = 0 := by omega
                          rw [h0, zero_mul] at hbs_mul
                          omega
                        have haq : (a.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        have hbq : (b.den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        have hcdq : (common_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        have hgq : (g.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                        have hbsq : (b_scale.val : ℚ) * (g.val : ℚ) = (b.den.val : ℚ) := by
                          exact_mod_cast hbs_mul
                        have hasq : (a_scale.val : ℚ) * (g.val : ℚ) = (a.den.val : ℚ) := by
                          exact_mod_cast has_mul
                        have hcd_q : (common_den.val : ℚ) = (a.den.val : ℚ) * (b_scale.val : ℚ) := by
                          exact_mod_cast hcd_val
                        have hsum_q : (sum_num.val : ℚ) =
                            (a.num.val : ℚ) * (b_scale.val : ℚ) +
                            (b.num.val : ℚ) * (a_scale.val : ℚ) := by
                          have h1 : sum_num.val =
                              a.num.val * (b_scale.val : Int) + b.num.val * (a_scale.val : Int) := by
                            rw [hsum_v, hlhs_v, hrhs_v, hbsi.1, hasi.1]
                          exact_mod_cast h1
                        unfold ratVal
                        rw [hsum_q, hcd_q]
                        field_simp [haq, hbq]
                        have hmul_g : ((a.num.val : ℚ) * (b_scale.val : ℚ) +
                            (b.num.val : ℚ) * (a_scale.val : ℚ)) * (b.den.val : ℚ) * (g.val : ℚ) =
                            ((a.num.val : ℚ) * (b.den.val : ℚ) + (b.num.val : ℚ) * (a.den.val : ℚ)) *
                            (b_scale.val : ℚ) * (g.val : ℚ) := by
                          calc
                            ((a.num.val : ℚ) * (b_scale.val : ℚ) +
                              (b.num.val : ℚ) * (a_scale.val : ℚ)) * (b.den.val : ℚ) * (g.val : ℚ)
                                = (a.num.val : ℚ) * (b.den.val : ℚ) * ((b_scale.val : ℚ) * (g.val : ℚ)) +
                                  (b.num.val : ℚ) * (b.den.val : ℚ) * ((a_scale.val : ℚ) * (g.val : ℚ)) := by ring
                            _ = (a.num.val : ℚ) * (b.den.val : ℚ) * (b.den.val : ℚ) +
                                  (b.num.val : ℚ) * (b.den.val : ℚ) * (a.den.val : ℚ) := by rw [hbsq, hasq]
                            _ = ((a.num.val : ℚ) * (b.den.val : ℚ) + (b.num.val : ℚ) * (a.den.val : ℚ)) *
                                  (b.den.val : ℚ) := by ring
                            _ = ((a.num.val : ℚ) * (b.den.val : ℚ) + (b.num.val : ℚ) * (a.den.val : ℚ)) *
                                  ((b_scale.val : ℚ) * (g.val : ℚ)) := by rw [← hbsq]
                            _ = ((a.num.val : ℚ) * (b.den.val : ℚ) + (b.num.val : ℚ) * (a.den.val : ℚ)) *
                                  (b_scale.val : ℚ) * (g.val : ℚ) := by ring
                        exact mul_right_cancel₀ hgq (by linarith)

/-- Exact per-holding specification relating an input `KernelSubsidiaryHolding`
    to its evaluated `KernelSubsidiaryAdjustment`. -/
def HoldingAdjRel (h : KernelSubsidiaryHolding) (adj : KernelSubsidiaryAdjustment) : Prop :=
  0 < h.ownership_num.val ∧
  h.ownership_num.val ≤ h.ownership_den.val ∧
  0 < h.ownership_den.val ∧
  0 < adj.proportionate_share.den.val ∧
  0 < adj.undistributed_distortion.den.val ∧
  0 < adj.abandonable_distortion.den.val ∧
  ratVal adj.proportionate_share = holdingPropShare h ∧
  ratVal adj.undistributed_distortion = holdingFullDist h ∧
  ratVal adj.abandonable_distortion = holdingAbandDist h

private structure SubInv (holdings : List KernelSubsidiaryHolding)
    (total_full total_aband : RationalI128)
    (out_holdings : List KernelSubsidiaryAdjustment) (idx : Nat) : Prop where
  len_eq : out_holdings.length = idx
  idx_le : idx ≤ holdings.length
  tf_pos : 0 < total_full.den.val
  ta_pos : 0 < total_aband.den.val
  tf_eq : ratVal total_full = fullDistSum (holdings.take idx)
  ta_eq : ratVal total_aband = abandDistSum (holdings.take idx)
  adj_rel : ∀ (k : Nat) (hk : k < out_holdings.length),
    HoldingAdjRel (holdings[k]'(by omega)) out_holdings[k]

private def SubPost (parent : Std.I128) (holdings : List KernelSubsidiaryHolding)
    (res : core.result.Result KernelSubsidiaryReconciliation SubsidiaryKernelError) : Prop :=
  match res with
  | .Ok reconcil =>
    ∃ (hlen : reconcil.holdings.val.length = holdings.length),
      reconcil.parent_reported_earnings = parent ∧
      0 < reconcil.total_full_distortion.den.val ∧
      0 < reconcil.full_consolidated_earnings.den.val ∧
      0 < reconcil.total_abandonable_distortion.den.val ∧
      0 < reconcil.abandonable_loss_capped_earnings.den.val ∧
      ratVal reconcil.total_full_distortion = fullDistSum holdings ∧
      ratVal reconcil.total_abandonable_distortion = abandDistSum holdings ∧
      ratVal reconcil.full_consolidated_earnings = (parent.val : ℚ) + fullDistSum holdings ∧
      ratVal reconcil.abandonable_loss_capped_earnings = (parent.val : ℚ) + abandDistSum holdings ∧
      ∀ (k : Nat) (hk : k < reconcil.holdings.val.length),
        HoldingAdjRel (holdings[k]'(by omega)) reconcil.holdings.val[k]
  | .Err _ => True

private theorem sub_inv_push (holdings : List KernelSubsidiaryHolding)
    (total_full total_aband val1 val2 : RationalI128)
    (out_holdings out_holdings1 : alloc.vec.Vec KernelSubsidiaryAdjustment)
    (adj : KernelSubsidiaryAdjustment) (idx idx1 : Std.Usize)
    (hidx_lt : idx.val < holdings.length)
    (hinv : SubInv holdings total_full total_aband out_holdings.val idx.val)
    (hadj : HoldingAdjRel (holdings[idx.val]'hidx_lt) adj)
    (hv1_pos : 0 < val1.den.val)
    (hv1_eq : ratVal val1 = ratVal total_full + ratVal adj.undistributed_distortion)
    (hv2_pos : 0 < val2.den.val)
    (hv2_eq : ratVal val2 = ratVal total_aband + ratVal adj.abandonable_distortion)
    (hpush : out_holdings1.val = out_holdings.val ++ [adj])
    (hidx1 : idx1.val = idx.val + 1) :
    SubInv holdings val1 val2 out_holdings1.val idx1.val := by
  have hlen_old := hinv.len_eq
  have hlen1 : out_holdings1.val.length = idx.val + 1 := by
    rw [hpush, List.length_append, List.length_singleton, hlen_old]
  refine
    { len_eq := by omega
      idx_le := by omega
      tf_pos := hv1_pos
      ta_pos := hv2_pos
      tf_eq := by
        rw [hidx1, fullDistSum_take_succ _ idx.val hidx_lt, ← hinv.tf_eq, hv1_eq, hadj.2.2.2.2.2.2.2.1]
      ta_eq := by
        rw [hidx1, abandDistSum_take_succ _ idx.val hidx_lt, ← hinv.ta_eq, hv2_eq, hadj.2.2.2.2.2.2.2.2]
      adj_rel := fun k hk => by
        by_cases hki : k < idx.val
        · have hget : out_holdings1.val[k]'hk = out_holdings.val[k]'(by omega) := by
            simp only [hpush]
            rw [List.getElem_append_left (by omega)]
          rw [hget]
          exact hinv.adj_rel k (by omega)
        · have hk_eq : k = idx.val := by omega
          subst hk_eq
          have hget : out_holdings1.val[idx.val]'hk = adj := by
            simp only [hpush]
            rw [List.getElem_append_right (by omega)]
            simp [hinv.len_eq]
          rw [hget]
          exact hadj }

private theorem bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem evaluate_subsidiaries_loop_aux :
    ∀ (fuel : Nat) (parent : Std.I128) (holdings : Slice KernelSubsidiaryHolding)
      (total_full total_aband : RationalI128)
      (out_holdings : alloc.vec.Vec KernelSubsidiaryAdjustment) (idx : Std.Usize),
    holdings.val.length - idx.val ≤ fuel →
    SubInv holdings.val total_full total_aband out_holdings.val idx.val →
    evaluate_unconsolidated_subsidiaries_loop parent holdings total_full total_aband
      out_holdings idx ⦃ res => SubPost parent holdings.val res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro parent holdings total_full total_aband out_holdings idx hfuel hinv
    unfold evaluate_unconsolidated_subsidiaries_loop
    rw [loop]
    dsimp only
    have hge : ¬(idx < Slice.len holdings) := by
      have hlen : (Slice.len holdings).val = holdings.val.length := by scalar_tac
      have := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = holdings.val.length := by have := hinv.idx_le; omega
    have hbody_spec :
        evaluate_unconsolidated_subsidiaries_loop.body parent holdings total_full total_aband
          out_holdings idx ⦃ cf =>
            match cf with
            | done res => SubPost parent holdings.val res
            | cont _ => False ⦄ := by
      unfold evaluate_unconsolidated_subsidiaries_loop.body
      simp only [hge, ↓reduceIte]
      apply bind_wp (add_rational_i128_spec { num := parent, den := 1#u128 } total_full)
      intro r hr; cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok, SubPost]
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; dsimp only at hr
        apply bind_wp (add_rational_i128_spec { num := parent, den := 1#u128 } total_aband)
        intro r1 hr1; cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok, SubPost]
        | Ok val1 =>
          simp only [bind_tc_ok, WP.spec_ok, SubPost]
          dsimp only at hr1
          have htake : holdings.val.take idx.val = holdings.val := by
            rw [hidx_eq, List.take_length]
          have htf : ratVal total_full = fullDistSum holdings.val := by
            rw [hinv.tf_eq, htake]
          have hta : ratVal total_aband = abandDistSum holdings.val := by
            rw [hinv.ta_eq, htake]
          have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
          have hpar : ratVal { num := parent, den := 1#u128 } = (parent.val : ℚ) := by
            simp [ratVal, h1u]
          refine ⟨by rw [hinv.len_eq, hidx_eq], trivial, hinv.tf_pos, hr.2.2.1,
            hinv.ta_pos, hr1.2.2.1, htf, hta, ?_, ?_, hinv.adj_rel⟩
          · rw [hr.2.2.2.2, hpar, htf]
          · rw [hr1.2.2.2.2, hpar, hta]
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res => simpa using hcf_post
  | succ n ih =>
    intro parent holdings total_full total_aband out_holdings idx hfuel hinv
    by_cases hlt : idx < Slice.len holdings
    · unfold evaluate_unconsolidated_subsidiaries_loop
      rw [loop]
      dsimp only
      have hidx_lt : idx.val < holdings.val.length := by
        have hlen : (Slice.len holdings).val = holdings.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_unconsolidated_subsidiaries_loop.body parent holdings total_full total_aband
            out_holdings idx ⦃ cf =>
              match cf with
              | done res => SubPost parent holdings.val res
              | cont (tf1, ta1, out1, idx1) =>
                  idx1.val = idx.val + 1 ∧
                  SubInv holdings.val tf1 ta1 out1.val idx1.val ⦄ := by
        unfold evaluate_unconsolidated_subsidiaries_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨h, hh⟩
        have hh_eq : h = holdings.val[idx.val]'hidx_lt := by simpa using hh
        by_cases hden0 : h.ownership_den = 0#u128
        · simp only [hden0, ↓reduceIte, WP.spec_ok, SubPost]
        · simp only [hden0, ↓reduceIte]
          have hden_pos : 0 < h.ownership_den.val := by by_contra hc; apply hden0; scalar_tac
          by_cases hnum0 : h.ownership_num = 0#u128
          · simp only [hnum0, ↓reduceIte, WP.spec_ok, SubPost]
          · simp only [hnum0, ↓reduceIte]
            have hnum_pos : 0 < h.ownership_num.val := by by_contra hc; apply hnum0; scalar_tac
            by_cases hgt : h.ownership_num > h.ownership_den
            · simp only [hgt, ↓reduceIte, WP.spec_ok, SubPost]
            · simp only [hgt, ↓reduceIte]
              have hnum_le : h.ownership_num.val ≤ h.ownership_den.val := by scalar_tac
              step as ⟨g_own, hg_own⟩
              have hg_own_pos : 0 < g_own.val := by
                rw [hg_own]; exact Nat.gcd_pos_of_pos_right _ hden_pos
              have hg_own_ne : g_own ≠ 0#u128 := by intro hc; rw [hc] at hg_own_pos; scalar_tac
              step as ⟨own_num, hon⟩
              step as ⟨own_den, hod⟩
              have hon_mul : own_num.val * g_own.val = h.ownership_num.val := by
                rw [hon, hg_own]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
              have hod_mul : own_den.val * g_own.val = h.ownership_den.val := by
                rw [hod, hg_own]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
              have hon_pos : 0 < own_num.val := by
                by_contra hc; have h0 : own_num.val = 0 := by omega
                rw [h0, zero_mul] at hon_mul; omega
              have hod_pos : 0 < own_den.val := by
                by_contra hc; have h0 : own_den.val = 0 := by omega
                rw [h0, zero_mul] at hod_mul; omega
              step as ⟨earn_mag, hem⟩
              have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
              have h0i : (0#i128 : Std.I128).val = 0 := by scalar_tac
              by_cases hem0 : earn_mag = 0#u128
              · simp only [hem0, ↓reduceIte]
                have he0 : h.subsidiary_earnings.val = 0 := by
                  have : earn_mag.val = 0 := by rw [hem0]; scalar_tac
                  omega
                step as ⟨o, ho⟩
                cases o with
                | none => simp only [WP.spec_ok, SubPost]
                | some div_scaled =>
                  dsimp only
                  have hds_v : div_scaled.val = h.dividends_received_by_parent.val := by
                    have : div_scaled.val = h.dividends_received_by_parent.val * (1#u128 : Std.U128).val := by scalar_tac
                    rw [h1u, mul_one] at this; exact this
                  apply bind_wp (checked_sub_i128_u128_spec 0#i128 div_scaled)
                  intro o1 ho1; cases o1 with
                  | none => simp only [WP.spec_ok, SubPost]
                  | some full_dist_num =>
                    dsimp only at ho1 ⊢
                    apply bind_wp (reduce_rational_i128_spec full_dist_num 1#u128)
                    intro r hr; cases r with
                    | Err _ =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        bind_tc_ok, WP.spec_ok, SubPost]
                    | Ok val =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; dsimp only at hr
                      have h0ge : (0#i128 : Std.I128) ≥ 0#i128 := by scalar_tac
                      simp only [h0ge, ↓reduceIte]
                      apply bind_wp (add_rational_i128_spec total_full val)
                      intro r1 hr1; cases r1 with
                      | Err _ =>
                        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                          bind_tc_ok, WP.spec_ok, SubPost]
                      | Ok val1 =>
                        simp only [bind_tc_ok]; dsimp only at hr1
                        apply bind_wp (add_rational_i128_spec total_aband val)
                        intro r2 hr2; cases r2 with
                        | Err _ =>
                          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            bind_tc_ok, WP.spec_ok, SubPost]
                        | Ok val2 =>
                          simp only [bind_tc_ok]; dsimp only at hr2
                          have hpush_len : out_holdings.val.length < Usize.max := by
                            have := hinv.len_eq; scalar_tac
                          step as ⟨out1, hout1⟩
                          step as ⟨idx1, hidx1⟩
                          have hadj : HoldingAdjRel (holdings.val[idx.val]'hidx_lt)
                              { proportionate_share := { num := 0#i128, den := 1#u128 },
                                undistributed_distortion := val,
                                abandonable_distortion := val } := by
                            rw [← hh_eq]
                            have hprop0 : holdingPropShare h = 0 := by
                              simp [holdingPropShare, he0]
                            have hfd_val : ratVal val = -(h.dividends_received_by_parent.val : ℚ) := by
                              rw [hr.2.2.2.2]
                              have hfn : full_dist_num.val = -(h.dividends_received_by_parent.val : Int) := by
                                omega
                              simp [hfn]
                            refine ⟨hnum_pos, hnum_le, hden_pos, by rw [h1u]; omega, hr.2.1, hr.2.1, ?_, ?_, ?_⟩
                            · simp [ratVal, h0i, h1u, hprop0]
                            · unfold holdingFullDist; rw [hprop0, hfd_val]; ring
                            · unfold holdingAbandDist; rw [hprop0, hfd_val]; simp
                          exact ⟨hidx1, sub_inv_push holdings.val total_full total_aband val1 val2
                            out_holdings out1 _ idx idx1 hidx_lt hinv hadj
                            hr1.2.2.1 hr1.2.2.2.2 hr2.2.2.1 hr2.2.2.2.2 hout1 hidx1⟩
              · simp only [hem0, ↓reduceIte]
                have hem_pos : 0 < earn_mag.val := by by_contra hc; apply hem0; scalar_tac
                step as ⟨g_earn, hg_earn⟩
                have hg_earn_pos : 0 < g_earn.val := by
                  rw [hg_earn]; exact Nat.gcd_pos_of_pos_right _ hod_pos
                have hg_earn_ne : g_earn ≠ 0#u128 := by intro hc; rw [hc] at hg_earn_pos; scalar_tac
                step as ⟨earn_red, her⟩
                step as ⟨share_den, hsd⟩
                have her_mul : earn_red.val * g_earn.val = earn_mag.val := by
                  rw [her, hg_earn]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                have hsd_mul : share_den.val * g_earn.val = own_den.val := by
                  rw [hsd, hg_earn]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                have her_pos : 0 < earn_red.val := by
                  by_contra hc; have h0 : earn_red.val = 0 := by omega
                  rw [h0, zero_mul] at her_mul; omega
                have hsd_pos : 0 < share_den.val := by
                  by_contra hc; have h0 : share_den.val = 0 := by omega
                  rw [h0, zero_mul] at hsd_mul; omega
                step as ⟨o, ho⟩
                cases o with
                | none => simp only [WP.spec_ok, SubPost]
                | some share_mag =>
                  have hsm_val : share_mag.val = earn_red.val * own_num.val := by scalar_tac
                  have hsm_pos : 0 < share_mag.val := by
                    rw [hsm_val]; exact Nat.mul_pos her_pos hon_pos
                  have hmag_rat : (share_mag.val : ℚ) / (share_den.val : ℚ) =
                      ((h.ownership_num.val : ℚ) / (h.ownership_den.val : ℚ)) * (earn_mag.val : ℚ) := by
                    have hsdq : (share_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                    have hhdq : (h.ownership_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                    have hgoq : (g_own.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                    have hgeq : (g_earn.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                    have h1 : (own_num.val : ℚ) * (g_own.val : ℚ) = (h.ownership_num.val : ℚ) := by
                      exact_mod_cast hon_mul
                    have h2 : (own_den.val : ℚ) * (g_own.val : ℚ) = (h.ownership_den.val : ℚ) := by
                      exact_mod_cast hod_mul
                    have h3 : (earn_red.val : ℚ) * (g_earn.val : ℚ) = (earn_mag.val : ℚ) := by
                      exact_mod_cast her_mul
                    have h4 : (share_den.val : ℚ) * (g_earn.val : ℚ) = (own_den.val : ℚ) := by
                      exact_mod_cast hsd_mul
                    have h5 : (share_mag.val : ℚ) = (earn_red.val : ℚ) * (own_num.val : ℚ) := by
                      exact_mod_cast hsm_val
                    rw [h5]
                    field_simp [hsdq, hhdq]
                    have hmul : (earn_red.val : ℚ) * (own_num.val : ℚ) * (h.ownership_den.val : ℚ) *
                        (g_earn.val : ℚ) =
                        (h.ownership_num.val : ℚ) * (earn_mag.val : ℚ) * (share_den.val : ℚ) *
                        (g_earn.val : ℚ) := by
                      calc
                        (earn_red.val : ℚ) * (own_num.val : ℚ) * (h.ownership_den.val : ℚ) * (g_earn.val : ℚ)
                            = ((earn_red.val : ℚ) * (g_earn.val : ℚ)) * (own_num.val : ℚ) *
                              ((own_den.val : ℚ) * (g_own.val : ℚ)) := by rw [← h2]; ring
                        _ = (earn_mag.val : ℚ) * ((own_num.val : ℚ) * (g_own.val : ℚ)) *
                              ((share_den.val : ℚ) * (g_earn.val : ℚ)) := by rw [h3, ← h4]; ring
                        _ = (h.ownership_num.val : ℚ) * (earn_mag.val : ℚ) * (share_den.val : ℚ) *
                              (g_earn.val : ℚ) := by rw [h1]; ring
                    exact mul_right_cancel₀ hgeq (by linarith)
                  by_cases hse_ge : h.subsidiary_earnings ≥ 0#i128
                  · simp only [hse_ge, ↓reduceIte]
                    have hse_nn : 0 ≤ h.subsidiary_earnings.val := by scalar_tac
                    have hse_eq_mag : (h.subsidiary_earnings.val : ℚ) = (earn_mag.val : ℚ) := by
                      have : h.subsidiary_earnings.val = (earn_mag.val : Int) := by omega
                      exact_mod_cast this
                    apply bind_wp (u128_to_non_negative_i128_spec share_mag)
                    intro o1 ho1; cases o1 with
                    | none => simp only [WP.spec_ok, SubPost]
                    | some pos =>
                      dsimp only at ho1 ⊢
                      step as ⟨o2, ho2⟩
                      cases o2 with
                      | none => simp only [WP.spec_ok, SubPost]
                      | some div_scaled =>
                        dsimp only
                        have hds_v : div_scaled.val = h.dividends_received_by_parent.val * share_den.val := by
                          scalar_tac
                        apply bind_wp (checked_sub_i128_u128_spec pos div_scaled)
                        intro o3 ho3; cases o3 with
                        | none => simp only [WP.spec_ok, SubPost]
                        | some full_dist_num =>
                          dsimp only at ho3 ⊢
                          apply bind_wp (reduce_rational_i128_spec full_dist_num share_den)
                          intro r hr; cases r with
                          | Err _ =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              bind_tc_ok, WP.spec_ok, SubPost]
                          | Ok val =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; dsimp only at hr
                            have hpos_ge : pos ≥ 0#i128 := by have := ho1.2; scalar_tac
                            simp only [hpos_ge, ↓reduceIte]
                            apply bind_wp (add_rational_i128_spec total_full val)
                            intro r1 hr1; cases r1 with
                            | Err _ =>
                              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                bind_tc_ok, WP.spec_ok, SubPost]
                            | Ok val1 =>
                              simp only [bind_tc_ok]; dsimp only at hr1
                              apply bind_wp (add_rational_i128_spec total_aband val)
                              intro r2 hr2; cases r2 with
                              | Err _ =>
                                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  bind_tc_ok, WP.spec_ok, SubPost]
                              | Ok val2 =>
                                simp only [bind_tc_ok]; dsimp only at hr2
                                have hpush_len : out_holdings.val.length < Usize.max := by
                                  have := hinv.len_eq; scalar_tac
                                step as ⟨out1, hout1⟩
                                step as ⟨idx1, hidx1⟩
                                have hadj : HoldingAdjRel (holdings.val[idx.val]'hidx_lt)
                                    { proportionate_share := { num := pos, den := share_den },
                                      undistributed_distortion := val,
                                      abandonable_distortion := val } := by
                                  rw [← hh_eq]
                                  have hps : ratVal { num := pos, den := share_den } = holdingPropShare h := by
                                    unfold ratVal holdingPropShare
                                    have hpq : (pos.val : ℚ) = (share_mag.val : ℚ) := by exact_mod_cast ho1.1
                                    rw [hpq, hse_eq_mag, hmag_rat]
                                  have hps_nn : 0 ≤ holdingPropShare h := by
                                    rw [← hps]; unfold ratVal
                                    exact div_nonneg (by exact_mod_cast ho1.2) (Nat.cast_nonneg _)
                                  have hfd : ratVal val = holdingFullDist h := by
                                    rw [hr.2.2.2.2]
                                    unfold holdingFullDist
                                    rw [← hps]; unfold ratVal
                                    have hsdq : (share_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                                    have hfn_q : (full_dist_num.val : ℚ) =
                                        (pos.val : ℚ) - (h.dividends_received_by_parent.val : ℚ) * (share_den.val : ℚ) := by
                                      have h1 : full_dist_num.val =
                                          pos.val - (h.dividends_received_by_parent.val * share_den.val : Nat) := by
                                        rw [ho3, hds_v]
                                      exact_mod_cast h1
                                    rw [hfn_q]; field_simp [hsdq]
                                  refine ⟨hnum_pos, hnum_le, hden_pos, hsd_pos, hr.2.1, hr.2.1, hps, hfd, ?_⟩
                                  unfold holdingAbandDist
                                  rw [max_eq_right hps_nn]
                                  exact hfd
                                exact ⟨hidx1, sub_inv_push holdings.val total_full total_aband val1 val2
                                  out_holdings out1 _ idx idx1 hidx_lt hinv hadj
                                  hr1.2.2.1 hr1.2.2.2.2 hr2.2.2.1 hr2.2.2.2.2 hout1 hidx1⟩
                  · simp only [hse_ge, ↓reduceIte]
                    have hse_lt : h.subsidiary_earnings.val < 0 := by scalar_tac
                    have hse_eq_neg : (h.subsidiary_earnings.val : ℚ) = -(earn_mag.val : ℚ) := by
                      have : h.subsidiary_earnings.val = -(earn_mag.val : Int) := by omega
                      exact_mod_cast this
                    apply bind_wp (negate_u128_to_i128_spec share_mag)
                    intro o1 ho1; cases o1 with
                    | none => simp only [WP.spec_ok, SubPost]
                    | some neg =>
                      dsimp only at ho1 ⊢
                      step as ⟨o2, ho2⟩
                      cases o2 with
                      | none => simp only [WP.spec_ok, SubPost]
                      | some div_scaled =>
                        dsimp only
                        have hds_v : div_scaled.val = h.dividends_received_by_parent.val * share_den.val := by
                          scalar_tac
                        apply bind_wp (checked_sub_i128_u128_spec neg div_scaled)
                        intro o3 ho3; cases o3 with
                        | none => simp only [WP.spec_ok, SubPost]
                        | some full_dist_num =>
                          dsimp only at ho3 ⊢
                          apply bind_wp (reduce_rational_i128_spec full_dist_num share_den)
                          intro r hr; cases r with
                          | Err _ =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,
                              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                              bind_tc_ok, WP.spec_ok, SubPost]
                          | Ok val =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; dsimp only at hr
                            have hneg_lt : ¬(neg ≥ 0#i128) := by
                              have : neg.val < 0 := by omega
                              scalar_tac
                            simp only [hneg_lt, ↓reduceIte]
                            apply bind_wp (negate_u128_to_i128_spec h.dividends_received_by_parent)
                            intro o4 ho4; cases o4 with
                            | none => simp only [WP.spec_ok, SubPost]
                            | some neg_div_i =>
                              dsimp only at ho4 ⊢
                              apply bind_wp (add_rational_i128_spec total_full val)
                              intro r1 hr1; cases r1 with
                              | Err _ =>
                                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                  bind_tc_ok, WP.spec_ok, SubPost]
                              | Ok val1 =>
                                simp only [bind_tc_ok]; dsimp only at hr1
                                apply bind_wp (add_rational_i128_spec total_aband { num := neg_div_i, den := 1#u128 })
                                intro r2 hr2; cases r2 with
                                | Err _ =>
                                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                    bind_tc_ok, WP.spec_ok, SubPost]
                                | Ok val2 =>
                                  simp only [bind_tc_ok]; dsimp only at hr2
                                  have hpush_len : out_holdings.val.length < Usize.max := by
                                    have := hinv.len_eq; scalar_tac
                                  step as ⟨out1, hout1⟩
                                  step as ⟨idx1, hidx1⟩
                                  have hadj : HoldingAdjRel (holdings.val[idx.val]'hidx_lt)
                                      { proportionate_share := { num := neg, den := share_den },
                                        undistributed_distortion := val,
                                        abandonable_distortion := { num := neg_div_i, den := 1#u128 } } := by
                                    rw [← hh_eq]
                                    have hps : ratVal { num := neg, den := share_den } = holdingPropShare h := by
                                      unfold ratVal holdingPropShare
                                      have hnq : (neg.val : ℚ) = -(share_mag.val : ℚ) := by exact_mod_cast ho1
                                      rw [hnq, hse_eq_neg, neg_div, mul_neg, hmag_rat]
                                    have hps_le : holdingPropShare h ≤ 0 := by
                                      rw [← hps]; unfold ratVal
                                      have hneg_le : neg.val ≤ 0 := by omega
                                      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg_le)
                                        (Nat.cast_nonneg _)
                                    have hfd : ratVal val = holdingFullDist h := by
                                      rw [hr.2.2.2.2]
                                      unfold holdingFullDist
                                      rw [← hps]; unfold ratVal
                                      have hsdq : (share_den.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                                      have hfn_q : (full_dist_num.val : ℚ) =
                                          (neg.val : ℚ) - (h.dividends_received_by_parent.val : ℚ) * (share_den.val : ℚ) := by
                                        have h1 : full_dist_num.val =
                                            neg.val - (h.dividends_received_by_parent.val * share_den.val : Nat) := by
                                          rw [ho3, hds_v]
                                        exact_mod_cast h1
                                      rw [hfn_q]; field_simp [hsdq]
                                    have had : ratVal { num := neg_div_i, den := 1#u128 } = holdingAbandDist h := by
                                      unfold ratVal holdingAbandDist
                                      rw [max_eq_left hps_le, h1u]
                                      have hnd_q : (neg_div_i.val : ℚ) = -(h.dividends_received_by_parent.val : ℚ) := by
                                        exact_mod_cast ho4
                                      simp [hnd_q]
                                    refine ⟨hnum_pos, hnum_le, hden_pos, hsd_pos, hr.2.1, by rw [h1u]; omega, hps, hfd, had⟩
                                  exact ⟨hidx1, sub_inv_push holdings.val total_full total_aband val1 val2
                                    out_holdings out1 _ idx idx1 hidx_lt hinv hadj
                                    hr1.2.2.1 hr1.2.2.2.2 hr2.2.2.1 hr2.2.2.2.2 hout1 hidx1⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨tf1, ta1, out1, idx1⟩
        exact ih parent holdings tf1 ta1 out1 idx1 (by omega) hcf_post.2
    · have hidx_eq : idx.val = holdings.val.length := by
        have hlen : (Slice.len holdings).val = holdings.val.length := by scalar_tac
        have := hinv.idx_le
        scalar_tac
      exact ih parent holdings total_full total_aband out_holdings idx (by omega) hinv

/-- Soundness specification for `evaluate_unconsolidated_subsidiaries` on `.Ok`
    outcomes (returning `.Err _` is unconstrained). Binds exact proportionate
    shares, undistributed distortions, abandonable loss-capped distortions, and
    parent-level consolidated earning power (Graham and Dodd,
    *Security Analysis*, Ch. 33, pp. 441-452). -/
@[step]
theorem evaluate_unconsolidated_subsidiaries_spec (parent : Std.I128)
    (holdings : Slice KernelSubsidiaryHolding) :
    evaluate_unconsolidated_subsidiaries parent holdings ⦃ res =>
      SubPost parent holdings.val res ⦄ := by
  unfold evaluate_unconsolidated_subsidiaries
  by_cases htoo : Slice.len holdings > MAX_UNCONSOLIDATED_SUBSIDIARIES
  · simp only [htoo, ↓reduceIte, WP.spec_ok, SubPost]
  · simp only [htoo, ↓reduceIte]
    have h0v : (0#usize : Std.Usize).val = 0 := by scalar_tac
    have h0i : (0#i128 : Std.I128).val = 0 := by scalar_tac
    have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
    have hinv0 : SubInv holdings.val { num := 0#i128, den := 1#u128 }
        { num := 0#i128, den := 1#u128 }
        (alloc.vec.Vec.new KernelSubsidiaryAdjustment).val (0#usize : Std.Usize).val :=
      { len_eq := by simp [h0v]
        idx_le := by omega
        tf_pos := by rw [h1u]; omega
        ta_pos := by rw [h1u]; omega
        tf_eq := by simp [ratVal, h0i, h1u, h0v, fullDistSum]
        ta_eq := by simp [ratVal, h0i, h1u, h0v, abandDistSum]
        adj_rel := fun k hk => by simp at hk }
    exact evaluate_subsidiaries_loop_aux holdings.val.length parent holdings
      { num := 0#i128, den := 1#u128 } { num := 0#i128, den := 1#u128 }
      (alloc.vec.Vec.new KernelSubsidiaryAdjustment) 0#usize (by omega) hinv0

/-- **Graham and Dodd Ch. 33 Unconsolidated Subsidiary Reconciliation Conservation**:
    For every admitted parent and subsidiary holding schedule, full consolidated
    earnings equal parent reported earnings plus the exact sum of undistributed
    subsidiary distortions (`ownership * earnings - dividends`), and
    abandonable-subsidiary earnings equal parent reported earnings plus the
    exact sum of loss-capped distortions. -/
theorem subsidiary_reconciliation_conservation (parent : Std.I128)
    (holdings : Slice KernelSubsidiaryHolding) :
    evaluate_unconsolidated_subsidiaries parent holdings ⦃ res =>
      match res with
      | .Ok reconcil =>
        ratVal reconcil.full_consolidated_earnings =
          (parent.val : ℚ) + fullDistSum holdings.val ∧
        ratVal reconcil.abandonable_loss_capped_earnings =
          (parent.val : ℚ) + abandDistSum holdings.val
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok reconcil =>
    rcases hres with ⟨_, _, _, _, _, _, _, _, hfull, haband, _⟩
    exact ⟨hfull, haband⟩

/-- **Surplus-Drain Overstatement and Retained-Earnings Understatement Law
    (Ch. 33: Western Pacific 1925, Erie 1922, Northern Pacific)**:
    For every evaluated unconsolidated subsidiary, when dividends received by
    the parent exceed its proportionate share of subsidiary earnings, the
    undistributed distortion is strictly negative (parent earnings overstated);
    when proportionate share exceeds dividends received, the distortion is
    strictly positive (parent earnings understated). -/
theorem subsidiary_distortion_sign_direction (parent : Std.I128)
    (holdings : Slice KernelSubsidiaryHolding) :
    evaluate_unconsolidated_subsidiaries parent holdings ⦃ res =>
      match res with
      | .Ok reconcil =>
        ∀ (k : Nat) (hk : k < reconcil.holdings.val.length),
          ∃ (hkh : k < holdings.val.length),
            (holdingPropShare (holdings.val[k]'hkh) <
                ((holdings.val[k]'hkh).dividends_received_by_parent.val : ℚ) →
              ratVal reconcil.holdings.val[k].undistributed_distortion < 0) ∧
            (((holdings.val[k]'hkh).dividends_received_by_parent.val : ℚ) <
                holdingPropShare (holdings.val[k]'hkh) →
              0 < ratVal reconcil.holdings.val[k].undistributed_distortion)
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok reconcil =>
    rcases hres with ⟨hlen, _, _, _, _, _, _, _, _, _, hadj⟩
    intro k hk
    refine ⟨by omega, ?_, ?_⟩
    · intro hlt
      have hfd := (hadj k hk).2.2.2.2.2.2.2.1
      rw [hfd]; unfold holdingFullDist; linarith
    · intro hgt
      have hfd := (hadj k hk).2.2.2.2.2.2.2.1
      rw [hfd]; unfold holdingFullDist; linarith

/-- **Graham and Dodd Ch. 33 p. 449 Abandonable-Subsidiary Loss-Cap Bracket**:
    Full proportionate consolidation never exceeds the abandonable-subsidiary
    loss-capped earning power (`full_consolidated_earnings ≤
    abandonable_loss_capped_earnings`), with exact equality whenever every
    unconsolidated subsidiary has non-negative earnings. -/
theorem subsidiary_abandonable_loss_bracket (parent : Std.I128)
    (holdings : Slice KernelSubsidiaryHolding) :
    evaluate_unconsolidated_subsidiaries parent holdings ⦃ res =>
      match res with
      | .Ok reconcil =>
        ratVal reconcil.full_consolidated_earnings ≤ ratVal reconcil.abandonable_loss_capped_earnings ∧
        ((∀ (k : Nat) (hk : k < holdings.val.length),
            0 ≤ (holdings.val[k]'hk).subsidiary_earnings.val) →
          ratVal reconcil.full_consolidated_earnings = ratVal reconcil.abandonable_loss_capped_earnings)
      | .Err _ => True ⦄ := by
  step as ⟨res, hres⟩
  cases res with
  | Err _ => trivial
  | Ok reconcil =>
    dsimp only
    rcases hres with ⟨hlen, _, _, _, _, _, _, _, hfull, haband, hadj⟩
    rw [hfull, haband]
    refine ⟨by linarith [fullDistSum_le_abandDistSum holdings.val], fun hnn => ?_⟩
    have heq := fullDistSum_eq_abandDistSum_of_nonneg holdings.val (fun k hk =>
      ⟨(hadj k (by omega)).2.2.1, hnn k hk⟩)
    rw [heq]

end SecurityAnalysis
