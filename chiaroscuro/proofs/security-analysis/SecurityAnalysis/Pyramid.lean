import SecurityAnalysis.Wide

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.pyramid

@[step]
private theorem i128_checked_mul_step (x y : Std.I128) :
    lift (I128.checked_mul x y) ⦃ o =>
      match o with
      | some z => z.val = x.val * y.val
      | none => True ⦄ := by
  have h := I128.checked_mul_bv_spec x y
  simp only [I128.checked_mul, lift, WP.spec_ok]
  cases hm : core.num.checked_mul_IScalar x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.2.1

/-- Structural validity invariant of a single evaluated pyramid tier. -/
def ValidTierEval (t : KernelPyramidTierEval) : Prop :=
  0 < t.cumulative_equity_num.val ∧
  0 < t.cumulative_equity_den.val ∧
  t.cumulative_equity_num.val ≤ t.cumulative_equity_den.val ∧
  0 < t.residual_den.val ∧
  t.overall_den = t.cumulative_equity_den

/-- Exact single-step relation between consecutive pyramid tiers `prev` and `next`
    under holding-company specification `tier`. -/
def StepHoldingRel (prev next : KernelPyramidTierEval) (tier : KernelPyramidTierInput) : Prop :=
  ValidTierEval prev ∧
  ValidTierEval next ∧
  0 < tier.ownership_num.val ∧
  0 < tier.ownership_den.val ∧
  tier.ownership_num.val ≤ tier.ownership_den.val ∧
  next.cumulative_equity_num.val = prev.cumulative_equity_num.val * tier.ownership_num.val ∧
  next.cumulative_equity_den.val = prev.cumulative_equity_den.val * tier.ownership_den.val ∧
  next.overall_earnings_num.val = prev.overall_earnings_num.val * (tier.ownership_num.val : Int) ∧
  next.overall_charges_num.val =
    prev.overall_charges_num.val * tier.ownership_num.val +
      tier.fixed_charges.val * next.cumulative_equity_den.val ∧
  (prev.residual_num.val ≤ 0 →
    next.upstream_income_num = 0#i128 ∧
    next.upstream_income_den = 1#u128 ∧
    next.residual_num.val = -(tier.fixed_charges.val : Int) ∧
    next.residual_den = 1#u128) ∧
  (0 < prev.residual_num.val →
    next.upstream_income_num.val = prev.residual_num.val * (tier.ownership_num.val : Int) ∧
    next.upstream_income_den.val = prev.residual_den.val * tier.ownership_den.val ∧
    next.residual_den = next.upstream_income_den ∧
    next.residual_num.val =
      next.upstream_income_num.val -
        ((tier.fixed_charges.val * next.upstream_income_den.val : Nat) : Int))

/-- Exact specification of successful (`Ok`) outcomes of `step_holding_tier`
    (Graham and Dodd, Ch. 48, pp. 574-579). Error (`Err`) outcomes are
    unconstrained. -/
@[step]
theorem step_holding_tier_spec
    (prev : KernelPyramidTierEval) (tier : KernelPyramidTierInput) :
    step_holding_tier prev tier ⦃ res =>
      match res with
      | .Ok next => StepHoldingRel prev next tier
      | .Err _ => True ⦄ := by
  unfold step_holding_tier
  by_cases h1 : prev.cumulative_equity_den = 0#u128
  · simp [h1]
  by_cases h2 : prev.cumulative_equity_num = 0#u128
  · simp [h1, h2]
  by_cases h3 : prev.cumulative_equity_num > prev.cumulative_equity_den
  · simp [h1, h2, h3]
  by_cases h4 : prev.residual_den = 0#u128
  · simp [h1, h2, h3, h4]
  by_cases h5 : prev.overall_den = prev.cumulative_equity_den
  swap
  · simp [h1, h2, h3, h4, h5]
  by_cases h6 : tier.ownership_den = 0#u128
  · simp [h1, h2, h3, h4, h5, h6]
  by_cases h7 : tier.ownership_num = 0#u128
  · simp [h1, h2, h3, h4, h5, h6, h7]
  by_cases h8 : tier.ownership_num > tier.ownership_den
  · simp [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hp_cd : 0 < prev.cumulative_equity_den.val := by by_contra h; apply h1; scalar_tac
  have hp_cn : 0 < prev.cumulative_equity_num.val := by by_contra h; apply h2; scalar_tac
  have hp_le : prev.cumulative_equity_num.val ≤ prev.cumulative_equity_den.val := by scalar_tac
  have hp_rd : 0 < prev.residual_den.val := by by_contra h; apply h4; scalar_tac
  have hp_od : prev.overall_den = prev.cumulative_equity_den := h5
  have ht_od : 0 < tier.ownership_den.val := by by_contra h; apply h6; scalar_tac
  have ht_on : 0 < tier.ownership_num.val := by by_contra h; apply h7; scalar_tac
  have ht_le : tier.ownership_num.val ≤ tier.ownership_den.val := by scalar_tac
  have hprev_valid : ValidTierEval prev := ⟨hp_cn, hp_cd, hp_le, hp_rd, hp_od⟩
  step as ⟨o0, ho0⟩
  cases o0 with
  | none => simp only [WP.spec_ok]
  | some next_cum_num =>
    have hncn : next_cum_num.val = prev.cumulative_equity_num.val * tier.ownership_num.val := by
      scalar_tac
    step as ⟨o1, ho1⟩
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some next_cum_den =>
      have hncd : next_cum_den.val = prev.cumulative_equity_den.val * tier.ownership_den.val := by
        scalar_tac
      have hncn_pos : 0 < next_cum_num.val := by rw [hncn]; exact Nat.mul_pos hp_cn ht_on
      have hncd_pos : 0 < next_cum_den.val := by rw [hncd]; exact Nat.mul_pos hp_cd ht_od
      have hnc_le : next_cum_num.val ≤ next_cum_den.val := by
        rw [hncn, hncd]; exact Nat.mul_le_mul hp_le ht_le
      step as ⟨o2, ho2⟩
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some own_num_i128 =>
        have hown_i : own_num_i128.val = (tier.ownership_num.val : Int) := ho2.1
        by_cases hpos_res : prev.residual_num > 0#i128
        · simp only [hpos_res, ↓reduceIte]
          have hpr_pos : 0 < prev.residual_num.val := by scalar_tac
          step as ⟨o3, ho3⟩
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some u_num =>
            have hun : u_num.val = prev.residual_num.val * own_num_i128.val := ho3
            step as ⟨o4, ho4⟩
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some u_den =>
              have hud : u_den.val = prev.residual_den.val * tier.ownership_den.val := by scalar_tac
              have hud_pos : 0 < u_den.val := by rw [hud]; exact Nat.mul_pos hp_rd ht_od
              step as ⟨o5, ho5⟩
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some tier_charges_scaled =>
                have htcs : tier_charges_scaled.val = tier.fixed_charges.val * u_den.val := by
                  scalar_tac
                step as ⟨o6, ho6⟩
                cases o6 with
                | none => simp only [WP.spec_ok]
                | some residual_num =>
                  have hrn : residual_num.val = u_num.val - (tier_charges_scaled.val : Int) := ho6
                  step as ⟨o7, ho7⟩
                  cases o7 with
                  | none => simp only [WP.spec_ok]
                  | some next_oe =>
                    have hnoe : next_oe.val = prev.overall_earnings_num.val * own_num_i128.val :=
                      ho7
                    step as ⟨o8, ho8⟩
                    cases o8 with
                    | none => simp only [WP.spec_ok]
                    | some sub_c =>
                      have hsc : sub_c.val = prev.overall_charges_num.val * tier.ownership_num.val := by
                        scalar_tac
                      step as ⟨o9, ho9⟩
                      cases o9 with
                      | none => simp only [WP.spec_ok]
                      | some own_c =>
                        have hoc : own_c.val = tier.fixed_charges.val * next_cum_den.val := by
                          scalar_tac
                        step as ⟨o10, ho10⟩
                        cases o10 with
                        | none => simp only [WP.spec_ok]
                        | some next_oc =>
                          have hnoc : next_oc.val = sub_c.val + own_c.val := by scalar_tac
                          simp only [WP.spec_ok, StepHoldingRel, ValidTierEval]
                          refine ⟨hprev_valid, ⟨hncn_pos, hncd_pos, hnc_le, hud_pos, trivial⟩,
                            ht_on, ht_od, ht_le, hncn, hncd, ?_, ?_, ?_, ?_⟩
                          · rw [hnoe, hown_i]
                          · rw [hnoc, hsc, hoc]
                          · intro hle; omega
                          · intro _
                            refine ⟨by rw [hun, hown_i], hud, trivial, ?_⟩
                            rw [hrn, htcs]
        · simp only [hpos_res, ↓reduceIte]
          have hpr_le : prev.residual_num.val ≤ 0 := by scalar_tac
          step as ⟨o3, ho3⟩
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some tier_charges_scaled =>
            have htcs : tier_charges_scaled.val = tier.fixed_charges.val := by
              have h1 : tier_charges_scaled.val = tier.fixed_charges.val * (1#u128).val := by
                scalar_tac
              have h2 : (1#u128).val = 1 := by scalar_tac
              omega
            step as ⟨o4, ho4⟩
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some residual_num =>
              have hrn : residual_num.val = -(tier.fixed_charges.val : Int) := by
                have h0 : (0#i128).val = 0 := by scalar_tac
                omega
              step as ⟨o5, ho5⟩
              cases o5 with
              | none => simp only [WP.spec_ok]
              | some next_oe =>
                have hnoe : next_oe.val = prev.overall_earnings_num.val * own_num_i128.val :=
                  ho5
                step as ⟨o6, ho6⟩
                cases o6 with
                | none => simp only [WP.spec_ok]
                | some sub_c =>
                  have hsc : sub_c.val = prev.overall_charges_num.val * tier.ownership_num.val := by
                    scalar_tac
                  step as ⟨o7, ho7⟩
                  cases o7 with
                  | none => simp only [WP.spec_ok]
                  | some own_c =>
                    have hoc : own_c.val = tier.fixed_charges.val * next_cum_den.val := by
                      scalar_tac
                    step as ⟨o8, ho8⟩
                    cases o8 with
                    | none => simp only [WP.spec_ok]
                    | some next_oc =>
                      have hnoc : next_oc.val = sub_c.val + own_c.val := by scalar_tac
                      simp only [WP.spec_ok, StepHoldingRel, ValidTierEval]
                      refine ⟨hprev_valid, ⟨hncn_pos, hncd_pos, hnc_le, by scalar_tac, trivial⟩,
                        ht_on, ht_od, ht_le, hncn, hncd, ?_, ?_, ?_, ?_⟩
                      · rw [hnoe, hown_i]
                      · rw [hnoc, hsc, hoc]
                      · intro _
                        exact ⟨trivial, trivial, hrn, trivial⟩
                      · intro hgt; omega

/-- Exact specification of `tier_non_negative_overall_earnings`. -/
@[step]
theorem tier_non_negative_overall_earnings_spec (eval : KernelPyramidTierEval) :
    tier_non_negative_overall_earnings eval ⦃ opt =>
      match opt with
      | some nn => (nn.val : Int) = eval.overall_earnings_num.val ∧ 0 ≤ eval.overall_earnings_num.val
      | none => eval.overall_earnings_num.val < 0 ⦄ := by
  unfold tier_non_negative_overall_earnings
  exact non_negative_i128_to_u128_spec eval.overall_earnings_num

private structure PyramidInv (operating_income : Std.I128)
    (inputs : List KernelPyramidTierInput)
    (prev : KernelPyramidTierEval) (evals : List KernelPyramidTierEval) (idx : Nat) : Prop where
  idx_pos : 0 < idx
  idx_le : idx ≤ inputs.length
  len_eq : evals.length = idx
  last_eq : evals[idx - 1]'(by omega) = prev
  op_eval :
    evals[0]'(by omega) = {
      cumulative_equity_num := 1#u128
      cumulative_equity_den := 1#u128
      upstream_income_num := operating_income
      upstream_income_den := 1#u128
      residual_num := evals[0].residual_num
      residual_den := 1#u128
      overall_earnings_num := operating_income
      overall_charges_num := (inputs[0]'(by omega)).fixed_charges
      overall_den := 1#u128
    }
  op_residual :
    (evals[0]'(by omega)).residual_num.val =
      operating_income.val - ((inputs[0]'(by omega)).fixed_charges.val : Int)
  valid_all : ∀ (k : Nat) (hk : k < evals.length), ValidTierEval evals[k]
  steps : ∀ (k : Nat) (hk : k + 1 < evals.length),
    StepHoldingRel evals[k] evals[k + 1] (inputs[k + 1]'(by omega))

private def PyramidPost (operating_income : Std.I128)
    (inputs : List KernelPyramidTierInput)
    (res : core.result.Result KernelCorporatePyramid PyramidKernelError) : Prop :=
  match res with
  | .Ok pyr =>
    ∃ (hlen_pos : 0 < pyr.tiers.val.length) (hlen_eq : pyr.tiers.val.length = inputs.length),
      pyr.operating_income = operating_income ∧
      (∀ (k : Nat) (hk : k < pyr.tiers.val.length), ValidTierEval pyr.tiers.val[k]) ∧
      (pyr.tiers.val[0]'hlen_pos).cumulative_equity_num = 1#u128 ∧
      (pyr.tiers.val[0]'hlen_pos).cumulative_equity_den = 1#u128 ∧
      (pyr.tiers.val[0]'hlen_pos).upstream_income_num = operating_income ∧
      (pyr.tiers.val[0]'hlen_pos).upstream_income_den = 1#u128 ∧
      (pyr.tiers.val[0]'hlen_pos).residual_den = 1#u128 ∧
      (pyr.tiers.val[0]'hlen_pos).overall_earnings_num = operating_income ∧
      (pyr.tiers.val[0]'hlen_pos).overall_charges_num = (inputs[0]'(by omega)).fixed_charges ∧
      (pyr.tiers.val[0]'hlen_pos).overall_den = 1#u128 ∧
      (pyr.tiers.val[0]'hlen_pos).residual_num.val =
        operating_income.val - ((inputs[0]'(by omega)).fixed_charges.val : Int) ∧
      (∀ (k : Nat) (hk : k + 1 < pyr.tiers.val.length),
        StepHoldingRel pyr.tiers.val[k] pyr.tiers.val[k + 1] (inputs[k + 1]'(by omega)))
  | .Err _ => True

private theorem evaluate_pyramid_loop_aux :
    ∀ (fuel : Nat) (operating_income : Std.I128) (tiers : Slice KernelPyramidTierInput)
      (prev : KernelPyramidTierEval) (evals : alloc.vec.Vec KernelPyramidTierEval) (idx : Std.Usize),
    tiers.val.length - idx.val ≤ fuel →
    PyramidInv operating_income tiers.val prev evals.val idx.val →
    evaluate_corporate_pyramid_loop operating_income tiers prev evals idx ⦃ res =>
      PyramidPost operating_income tiers.val res ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro operating_income tiers prev evals idx hfuel hinv
    unfold evaluate_corporate_pyramid_loop
    rw [loop]
    dsimp only
    have hnot : ¬(idx < Slice.len tiers) := by
      have hlen : (Slice.len tiers).val = tiers.val.length := by scalar_tac
      have := hinv.idx_le
      scalar_tac
    have hidx_eq : idx.val = tiers.val.length := by have := hinv.idx_le; omega
    have hbody : evaluate_corporate_pyramid_loop.body operating_income tiers prev evals idx =
        ok (done (core.result.Result.Ok { operating_income, tiers := evals })) := by
      unfold evaluate_corporate_pyramid_loop.body
      simp [hnot]
    rw [hbody]
    simp only [WP.spec_ok, PyramidPost]
    have hlen_eq : evals.val.length = tiers.val.length := by rw [hinv.len_eq, hidx_eq]
    have hlen_pos : 0 < evals.val.length := by have := hinv.idx_pos; omega
    have hop := hinv.op_eval
    refine ⟨hlen_pos, hlen_eq, trivial, hinv.valid_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.op_residual, hinv.steps⟩
    · rw [hop]
    · rw [hop]
    · rw [hop]
    · rw [hop]
    · rw [hop]
    · rw [hop]
    · rw [hop]
    · rw [hop]
  | succ n ih =>
    intro operating_income tiers prev evals idx hfuel hinv
    unfold evaluate_corporate_pyramid_loop
    rw [loop]
    dsimp only
    by_cases hlt : idx < Slice.len tiers
    · have hidx_lt : idx.val < tiers.val.length := by
        have hlen : (Slice.len tiers).val = tiers.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_corporate_pyramid_loop.body operating_income tiers prev evals idx ⦃ cf =>
            match cf with
            | done res => PyramidPost operating_income tiers.val res
            | cont (next_prev, evals1, idx1) =>
                idx1.val = idx.val + 1 ∧
                PyramidInv operating_income tiers.val next_prev evals1.val idx1.val ⦄ := by
        unfold evaluate_corporate_pyramid_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨kpti, hkpti⟩
        step as ⟨r_step, hr_step⟩
        cases r_step with
        | Err e =>
          step as ⟨cf, hcf⟩
          rw [hcf]; dsimp only
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            PyramidPost]
        | Ok next_eval =>
          step as ⟨cf, hcf⟩
          rw [hcf]; dsimp only
          have hpush_bound : evals.val.length < Usize.max := by
            have : tiers.val.length ≤ Usize.max := by scalar_tac
            have := hinv.len_eq
            omega
          step as ⟨evals1, hevals1⟩
          have hidx_bound : idx.val < Usize.max := by
            have : tiers.val.length ≤ Usize.max := by scalar_tac
            omega
          step as ⟨idx1, hidx1⟩
          have hev_list : evals1.val = evals.val ++ [next_eval] := by simpa using hevals1
          have hlen1 : evals1.val.length = idx.val + 1 := by
            rw [hev_list, List.length_append, List.length_singleton, hinv.len_eq]
          have h0_evals : 0 < evals.val.length := by have := hinv.idx_pos; have := hinv.len_eq; omega
          have h0_eq : evals1.val[0]'(by omega) = evals.val[0]'h0_evals := by
            simp only [hev_list]
            rw [List.getElem_append_left h0_evals]
          refine ⟨by omega, {
            idx_pos := by omega
            idx_le := by omega
            len_eq := by omega
            last_eq := by
              have hsub : idx1.val - 1 = evals.val.length := by have := hinv.len_eq; omega
              simp only [hev_list, hsub]
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            op_eval := by
              rw [h0_eq]
              exact hinv.op_eval
            op_residual := by
              rw [h0_eq]
              exact hinv.op_residual
            valid_all := by
              intro k hk
              simp only [hev_list] at hk ⊢
              by_cases hkl : k < evals.val.length
              · rw [List.getElem_append_left hkl]
                exact hinv.valid_all k hkl
              · have hkeq : k = evals.val.length := by
                  simp only [List.length_append, List.length_singleton] at hk; omega
                subst hkeq
                simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_singleton]
                exact hr_step.2.1
            steps := by
              intro k hk
              simp only [hev_list] at hk ⊢
              by_cases hk1 : k + 1 < evals.val.length
              · have hkl : k < evals.val.length := by omega
                rw [List.getElem_append_left hkl, List.getElem_append_left hk1]
                exact hinv.steps k hk1
              · have hk1_eq : k + 1 = evals.val.length := by
                  simp only [List.length_append, List.length_singleton] at hk; omega
                have hkl : k < evals.val.length := by omega
                rw [List.getElem_append_left hkl]
                have hlast : evals.val[k]'hkl = prev := by
                  have hkeq : k = idx.val - 1 := by have := hinv.len_eq; omega
                  simpa [hkeq] using hinv.last_eq
                rw [hlast]
                have hidx_k1 : k + 1 = idx.val := by have := hinv.len_eq; omega
                simp only [hk1_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_singleton]
                have hkpti_eq : tiers.val[evals.val.length]'(by omega) = kpti := by
                  simpa [hinv.len_eq] using hkpti.symm
                rw [hkpti_eq]
                exact hr_step
          }⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res => simpa using hcf_post
      | cont st =>
        rcases st with ⟨next_prev, evals1, idx1⟩
        rcases hcf_post with ⟨hidx1_eq, hinv1⟩
        exact ih operating_income tiers next_prev evals1 idx1 (by omega) hinv1
    · have hidx_eq : idx.val = tiers.val.length := by
        have hlen : (Slice.len tiers).val = tiers.val.length := by scalar_tac
        have hle := hinv.idx_le
        have hge : tiers.val.length ≤ idx.val := by scalar_tac
        omega
      have hbody : evaluate_corporate_pyramid_loop.body operating_income tiers prev evals idx =
          ok (done (core.result.Result.Ok { operating_income, tiers := evals })) := by
        unfold evaluate_corporate_pyramid_loop.body
        simp [hlt]
      rw [hbody]
      simp only [WP.spec_ok, PyramidPost]
      have hlen_eq : evals.val.length = tiers.val.length := by rw [hinv.len_eq, hidx_eq]
      have hlen_pos : 0 < evals.val.length := by have := hinv.idx_pos; omega
      have hop := hinv.op_eval
      refine ⟨hlen_pos, hlen_eq, trivial, hinv.valid_all, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.op_residual, hinv.steps⟩
      · rw [hop]
      · rw [hop]
      · rw [hop]
      · rw [hop]
      · rw [hop]
      · rw [hop]
      · rw [hop]
      · rw [hop]

/-- Exact specification of successful (`Ok`) outcomes of
    `evaluate_corporate_pyramid` (Graham and Dodd, Ch. 48, pp. 574-579).
    Error (`Err`) outcomes (empty/oversized pyramid, invalid ownership, or
    integer overflow) are unconstrained. -/
@[step]
theorem evaluate_corporate_pyramid_spec
    (operating_income : Std.I128) (tiers : Slice KernelPyramidTierInput) :
    evaluate_corporate_pyramid operating_income tiers ⦃ res =>
      PyramidPost operating_income tiers.val res ⦄ := by
  unfold evaluate_corporate_pyramid
  step as ⟨b_empty, hb_empty⟩
  by_cases hempty : b_empty = true
  · simp [hempty, PyramidPost]
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    have hlen_pos : 0 < tiers.val.length := by
      have : tiers.val.length ≠ 0 := by
        intro h0
        have : b_empty = true := by simp [hb_empty, h0]
        exact hempty this
      omega
    by_cases hgt : Slice.len tiers > MAX_PYRAMID_TIERS
    · simp [hgt, PyramidPost]
    · simp only [hgt, ↓reduceIte]
      step as ⟨op, hop⟩
      by_cases hod0 : op.ownership_den = 0#u128
      · simp [hod0, PyramidPost]
      by_cases hone : op.ownership_num = op.ownership_den
      swap
      · simp [hod0, hone, PyramidPost]
      simp only [hod0, hone, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨o_res, ho_res⟩
      cases o_res with
      | none => simp only [WP.spec_ok, PyramidPost]
      | some op_residual =>
        let op_eval : KernelPyramidTierEval := {
          cumulative_equity_num := 1#u128
          cumulative_equity_den := 1#u128
          upstream_income_num := operating_income
          upstream_income_den := 1#u128
          residual_num := op_residual
          residual_den := 1#u128
          overall_earnings_num := operating_income
          overall_charges_num := op.fixed_charges
          overall_den := 1#u128
        }
        have hpush_bound : (alloc.vec.Vec.new KernelPyramidTierEval).val.length < Usize.max := by
          simp; scalar_tac
        step as ⟨evals0, hevals0⟩
        have hev0 : evals0.val = [op_eval] := by simpa using hevals0
        apply evaluate_pyramid_loop_aux tiers.val.length operating_income tiers op_eval evals0
          1#usize (by scalar_tac)
        refine {
          idx_pos := by scalar_tac
          idx_le := by
            have h1 : (1#usize).val = 1 := by scalar_tac
            rw [h1]; exact hlen_pos
          len_eq := by rw [hev0]; simp
          last_eq := by
            have h1 : (1#usize).val - 1 = 0 := by scalar_tac
            simp only [hev0, h1, List.getElem_singleton]
          op_eval := by
            simp only [hev0, List.getElem_singleton, op_eval]
            have h0 : (0#usize).val = 0 := by scalar_tac
            simpa [h0] using congrArg KernelPyramidTierInput.fixed_charges hop
          op_residual := by
            simp only [hev0, List.getElem_singleton, op_eval]
            have h0 : (0#usize).val = 0 := by scalar_tac
            have hfc : op.fixed_charges = (tiers.val[0]'hlen_pos).fixed_charges := by
              simpa [h0] using congrArg KernelPyramidTierInput.fixed_charges hop
            rw [← hfc]; exact ho_res
          valid_all := by
            intro k hk
            simp only [hev0, List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0
            simp only [hev0, List.getElem_singleton, ValidTierEval, op_eval]
            refine ⟨by scalar_tac, by scalar_tac, le_refl _, by scalar_tac, trivial⟩
          steps := by
            intro k hk
            simp only [hev0, List.length_singleton] at hk
            omega
        }

/-- Single-step economic equity monotonicity helper. -/
private theorem step_equity_monotone {prev next : KernelPyramidTierEval}
    {tier : KernelPyramidTierInput} (hs : StepHoldingRel prev next tier) :
    next.cumulative_equity_num.val * prev.cumulative_equity_den.val ≤
      prev.cumulative_equity_num.val * next.cumulative_equity_den.val := by
  rcases hs with ⟨_, _, _, _, hown_le, hcn, hcd, _, _, _, _⟩
  rw [hcn, hcd]
  calc
    prev.cumulative_equity_num.val * tier.ownership_num.val * prev.cumulative_equity_den.val
        = (prev.cumulative_equity_num.val * prev.cumulative_equity_den.val) * tier.ownership_num.val := by ring
    _ ≤ (prev.cumulative_equity_num.val * prev.cumulative_equity_den.val) * tier.ownership_den.val :=
          Nat.mul_le_mul_left _ hown_le
    _ = prev.cumulative_equity_num.val * (prev.cumulative_equity_den.val * tier.ownership_den.val) := by ring

/-- Multi-tier economic equity decay (Graham and Dodd, Ch. 48): for any tiers
    `i ≤ j`, the parent's cumulative economic interest in the operating company
    satisfies `0 < equity_j ≤ equity_i ≤ 1`. -/
theorem pyramid_economic_equity_monotone
    (operating_income : Std.I128) (tiers : Slice KernelPyramidTierInput)
    (pyr : KernelCorporatePyramid)
    (h : evaluate_corporate_pyramid operating_income tiers = ok (.Ok pyr))
    (i j : Nat) (hi : i < pyr.tiers.val.length) (hj : j < pyr.tiers.val.length) (hij : i ≤ j) :
    0 < pyr.tiers.val[j].cumulative_equity_num.val ∧
    0 < pyr.tiers.val[j].cumulative_equity_den.val ∧
    pyr.tiers.val[j].cumulative_equity_num.val ≤ pyr.tiers.val[j].cumulative_equity_den.val ∧
    pyr.tiers.val[j].cumulative_equity_num.val * pyr.tiers.val[i].cumulative_equity_den.val ≤
      pyr.tiers.val[i].cumulative_equity_num.val * pyr.tiers.val[j].cumulative_equity_den.val := by
  have hs := evaluate_corporate_pyramid_spec operating_income tiers
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨_, _, _, hvalid, _, _, _, _, _, _, _, _, _, hsteps⟩
  have hvj := hvalid j hj
  refine ⟨hvj.1, hvj.2.1, hvj.2.2.1, ?_⟩
  clear hvj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hid : i + d < pyr.tiers.val.length := by omega
    have hj' : i + d + 1 < pyr.tiers.val.length := by omega
    have hstep_le := step_equity_monotone (hsteps (i + d) hj')
    have hih := ih hid (by omega)
    have hden_pos : 0 < pyr.tiers.val[i + d].cumulative_equity_den.val := (hvalid (i + d) hid).2.1
    simp only [← Nat.add_assoc]
    have hmul :
        pyr.tiers.val[i + d + 1].cumulative_equity_num.val *
          pyr.tiers.val[i].cumulative_equity_den.val *
          pyr.tiers.val[i + d].cumulative_equity_den.val ≤
        pyr.tiers.val[i].cumulative_equity_num.val *
          pyr.tiers.val[i + d + 1].cumulative_equity_den.val *
          pyr.tiers.val[i + d].cumulative_equity_den.val := by
      calc
        pyr.tiers.val[i + d + 1].cumulative_equity_num.val *
            pyr.tiers.val[i].cumulative_equity_den.val *
            pyr.tiers.val[i + d].cumulative_equity_den.val
            = (pyr.tiers.val[i + d + 1].cumulative_equity_num.val *
                pyr.tiers.val[i + d].cumulative_equity_den.val) *
              pyr.tiers.val[i].cumulative_equity_den.val := by ring
        _ ≤ (pyr.tiers.val[i + d].cumulative_equity_num.val *
              pyr.tiers.val[i + d + 1].cumulative_equity_den.val) *
            pyr.tiers.val[i].cumulative_equity_den.val := Nat.mul_le_mul_right _ hstep_le
        _ = (pyr.tiers.val[i + d].cumulative_equity_num.val *
              pyr.tiers.val[i].cumulative_equity_den.val) *
            pyr.tiers.val[i + d + 1].cumulative_equity_den.val := by ring
        _ ≤ (pyr.tiers.val[i].cumulative_equity_num.val *
              pyr.tiers.val[i + d].cumulative_equity_den.val) *
            pyr.tiers.val[i + d + 1].cumulative_equity_den.val := Nat.mul_le_mul_right _ hih
        _ = pyr.tiers.val[i].cumulative_equity_num.val *
            pyr.tiers.val[i + d + 1].cumulative_equity_den.val *
            pyr.tiers.val[i + d].cumulative_equity_den.val := by ring
    exact Nat.le_of_mul_le_mul_right hmul hden_pos

/-- Non-negative overall earnings propagate upward across all pyramid tiers. -/
private theorem pyramid_overall_earnings_nonneg
    {operating_income : Std.I128} {inputs : List KernelPyramidTierInput}
    {evals : List KernelPyramidTierEval}
    (hne : 0 ≤ operating_income.val)
    (hlen : 0 < evals.length)
    (hlen_eq : evals.length = inputs.length)
    (he0 : (evals[0]'hlen).overall_earnings_num = operating_income)
    (hsteps : ∀ (k : Nat) (hk : k + 1 < evals.length),
      StepHoldingRel evals[k] evals[k + 1] (inputs[k + 1]'(by omega))) :
    ∀ (k : Nat) (hk : k < evals.length), 0 ≤ evals[k].overall_earnings_num.val := by
  intro k
  induction k with
  | zero => intro hk; rw [he0]; exact hne
  | succ k ih =>
    intro hk
    have hk_prev : k < evals.length := by omega
    have hprev_nn := ih hk_prev
    have hs := hsteps k hk
    rcases hs with ⟨_, _, hon_pos, _, _, _, _, hoe, _, _, _⟩
    rw [hoe]
    exact mul_nonneg hprev_nn (Int.natCast_nonneg _)

/-- Positive overall charges propagate upward across all pyramid tiers. -/
private theorem pyramid_overall_charges_pos
    {inputs : List KernelPyramidTierInput} {evals : List KernelPyramidTierEval}
    (hlen_eq : evals.length = inputs.length)
    (hsteps : ∀ (k : Nat) (hk : k + 1 < evals.length),
      StepHoldingRel evals[k] evals[k + 1] (inputs[k + 1]'(by omega)))
    (i : Nat) (hi : i < evals.length) (hci : 0 < evals[i].overall_charges_num.val) :
    ∀ (d : Nat) (hid : i + d < evals.length), 0 < evals[i + d].overall_charges_num.val := by
  intro d
  induction d with
  | zero => intro _; simpa using hci
  | succ d ih =>
    intro hid
    have hprev_pos := ih (by omega)
    have hid' : i + d + 1 < evals.length := by omega
    have hs := hsteps (i + d) hid'
    rcases hs with ⟨_, _, hon_pos, _, _, _, _, _, hoc, _, _⟩
    simp only [← Nat.add_assoc]
    rw [hoc]
    have : 0 < evals[i + d].overall_charges_num.val * (inputs[i + d + 1]'(by omega)).ownership_num.val :=
      Nat.mul_pos hprev_pos hon_pos
    omega

/-- Overall-basis pyramid coverage collapse (Graham and Dodd, Ch. 48,
    pp. 574-579): for non-negative operating income and any tiers `i ≤ j`
    with positive cumulative charges at tier `i`, overall-basis coverage at
    higher holding tier `j` never exceeds overall-basis coverage at lower tier
    `i`, expressed by exact cross-multiplication
    `E_j * Q_i ≤ E_i * Q_j` (common `overall_den` cancels). -/
theorem pyramid_overall_coverage_collapse
    (operating_income : Std.I128) (tiers : Slice KernelPyramidTierInput)
    (pyr : KernelCorporatePyramid)
    (h : evaluate_corporate_pyramid operating_income tiers = ok (.Ok pyr))
    (hne : 0 ≤ operating_income.val)
    (i j : Nat) (hi : i < pyr.tiers.val.length) (hj : j < pyr.tiers.val.length) (hij : i ≤ j)
    (hci : 0 < pyr.tiers.val[i].overall_charges_num.val) :
    0 ≤ pyr.tiers.val[i].overall_earnings_num.val ∧
    0 ≤ pyr.tiers.val[j].overall_earnings_num.val ∧
    0 < pyr.tiers.val[j].overall_charges_num.val ∧
    pyr.tiers.val[j].overall_earnings_num.val * (pyr.tiers.val[i].overall_charges_num.val : Int) ≤
      pyr.tiers.val[i].overall_earnings_num.val * (pyr.tiers.val[j].overall_charges_num.val : Int) := by
  have hs := evaluate_corporate_pyramid_spec operating_income tiers
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨hlen_pos, hlen_eq, _, _, _, _, _, _, _, he0, _, _, _, hsteps⟩
  have hnn_all := pyramid_overall_earnings_nonneg hne hlen_pos hlen_eq he0 hsteps
  have hpos_all := pyramid_overall_charges_pos hlen_eq hsteps i hi hci
  refine ⟨hnn_all i hi, hnn_all j hj, ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact hpos_all d hj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hid : i + d < pyr.tiers.val.length := by omega
      have hj' : i + d + 1 < pyr.tiers.val.length := by omega
      have hih := ih hid (by omega)
      have hstep := hsteps (i + d) hj'
      rcases hstep with ⟨_, _, hon_pos, _, _, _, _, hoe, hoc, _, _⟩
      have hnn_id := hnn_all (i + d) hid
      have hq_id_pos := hpos_all d hid
      simp only [← Nat.add_assoc]
      have hstep_le :
          pyr.tiers.val[i + d + 1].overall_earnings_num.val *
            (pyr.tiers.val[i + d].overall_charges_num.val : Int) ≤
          pyr.tiers.val[i + d].overall_earnings_num.val *
            (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int) := by
        rw [hoe, hoc]
        push_cast
        have hadd_nn :
            0 ≤ pyr.tiers.val[i + d].overall_earnings_num.val *
              ((tiers.val[i + d + 1]'(by omega)).fixed_charges.val *
                pyr.tiers.val[i + d + 1].cumulative_equity_den.val : Int) :=
          mul_nonneg hnn_id (by positivity)
        linarith
      have hq_id_int_pos : (0 : Int) < (pyr.tiers.val[i + d].overall_charges_num.val : Int) :=
        Int.natCast_pos.mpr hq_id_pos
      have hmul :
          pyr.tiers.val[i + d + 1].overall_earnings_num.val *
            (pyr.tiers.val[i].overall_charges_num.val : Int) *
            (pyr.tiers.val[i + d].overall_charges_num.val : Int) ≤
          pyr.tiers.val[i].overall_earnings_num.val *
            (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int) *
            (pyr.tiers.val[i + d].overall_charges_num.val : Int) := by
        calc
          pyr.tiers.val[i + d + 1].overall_earnings_num.val *
              (pyr.tiers.val[i].overall_charges_num.val : Int) *
              (pyr.tiers.val[i + d].overall_charges_num.val : Int)
              = (pyr.tiers.val[i + d + 1].overall_earnings_num.val *
                  (pyr.tiers.val[i + d].overall_charges_num.val : Int)) *
                (pyr.tiers.val[i].overall_charges_num.val : Int) := by ring
          _ ≤ (pyr.tiers.val[i + d].overall_earnings_num.val *
                (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int)) *
              (pyr.tiers.val[i].overall_charges_num.val : Int) :=
                mul_le_mul_of_nonneg_right hstep_le (Int.natCast_nonneg _)
          _ = (pyr.tiers.val[i + d].overall_earnings_num.val *
                (pyr.tiers.val[i].overall_charges_num.val : Int)) *
              (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int) := by ring
          _ ≤ (pyr.tiers.val[i].overall_earnings_num.val *
                (pyr.tiers.val[i + d].overall_charges_num.val : Int)) *
              (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int) :=
                mul_le_mul_of_nonneg_right hih (Int.natCast_nonneg _)
          _ = pyr.tiers.val[i].overall_earnings_num.val *
              (pyr.tiers.val[i + d + 1].overall_charges_num.val : Int) *
              (pyr.tiers.val[i + d].overall_charges_num.val : Int) := by ring
      exact le_of_mul_le_mul_right hmul hq_id_int_pos

/-- Structural-subordination wipeout cascade (Graham and Dodd, Ch. 48 and
    Ch. 16-17): once any tier `i` has non-positive residual earnings
    (`residual_num ≤ 0`), limited liability cuts off upstream dividends so
    EVERY higher holding tier `j > i` receives zero upstream income and ends
    with non-positive residual earnings. -/
theorem pyramid_structural_subordination_wipeout
    (operating_income : Std.I128) (tiers : Slice KernelPyramidTierInput)
    (pyr : KernelCorporatePyramid)
    (h : evaluate_corporate_pyramid operating_income tiers = ok (.Ok pyr))
    (i j : Nat) (hi : i < pyr.tiers.val.length) (hj : j < pyr.tiers.val.length) (hij : i < j)
    (hwipe : pyr.tiers.val[i].residual_num.val ≤ 0) :
    pyr.tiers.val[j].upstream_income_num = 0#i128 ∧
    pyr.tiers.val[j].residual_num.val ≤ 0 := by
  have hs := evaluate_corporate_pyramid_spec operating_income tiers
  rw [h, WP.spec_ok] at hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hsteps⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.succ_eq_add_one] at hj ⊢
    have hstep := hsteps i hj
    rcases hstep.2.2.2.2.2.2.2.2.2.1 hwipe with ⟨hup, _, hres, _⟩
    exact ⟨hup, by omega⟩
  | succ d ih =>
    have hid : i + 1 + d < pyr.tiers.val.length := by omega
    have hj' : i + 1 + d + 1 < pyr.tiers.val.length := by omega
    have hprev := ih hid (by omega)
    have hstep := hsteps (i + 1 + d) hj'
    simp only [Nat.succ_eq_add_one, ← Nat.add_assoc] at hprev ⊢
    rcases hstep.2.2.2.2.2.2.2.2.2.1 hprev.2 with ⟨hup, _, hres, _⟩
    exact ⟨hup, by omega⟩

end SecurityAnalysis
