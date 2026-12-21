/-
  Machine-checked proofs of Ch. 17 leasehold and guaranteed-rental fixed-charge
  coverage, Graham & Dodd's simplified coverage formula, the leasehold coverage
  compression ("coverage illusion") theorem, inclusion-fraction and
  capitalization-rate monotonicity, and effective debt-to-equity dominance
  (Graham and Dodd, Security Analysis, Ch. 17, pp. 219-227).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.Waterfall
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.waterfall
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.lease_coverage

namespace SecurityAnalysis

private theorem lc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem lc_u128_checked_mul_wp (x y : Std.U128) :
    lift (U128.checked_mul x y) ⦃ o =>
      match o with
      | some z => z.val = x.val * y.val
      | none => True ⦄ := by
  have h := U128.checked_mul_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_mul x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

private theorem lc_u128_checked_add_wp (x y : Std.U128) :
    lift (U128.checked_add x y) ⦃ o =>
      match o with
      | some z => z.val = x.val + y.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec x y
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add x y with
  | none => trivial
  | some z => rw [hm] at h; exact h.2.1

private theorem lc_ratU128Q_of_reduce (r : RationalU128) (n d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d) (hcross : r.num.val * d = n * r.den.val) :
    ratU128Q r = (n : ℚ) / (d : ℚ) := by
  unfold ratU128Q
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

private theorem lc_scale_u128_by_ratio_coprime (amount weight_num weight_den : Std.U128) :
    scale_u128_by_ratio amount weight_num weight_den ⦃ res =>
      match res with
      | .Ok r => Nat.Coprime r.num.val r.den.val
      | .Err _ => True ⦄ := by
  unfold scale_u128_by_ratio
  by_cases hwd0 : weight_den = 0#u128
  · simp only [hwd0, ↓reduceIte, WP.spec_ok]
  · simp only [hwd0, ↓reduceIte]
    have hwd_pos : 0 < weight_den.val := by
      by_contra h0; exact hwd0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases ha0 : amount = 0#u128
    · simp only [ha0, ↓reduceIte, WP.spec_ok]; simp
    · simp only [ha0, ↓reduceIte]
      by_cases hwn0 : weight_num = 0#u128
      · simp only [hwn0, ↓reduceIte, WP.spec_ok]; simp
      · simp only [hwn0, ↓reduceIte]
        apply lc_bind_wp (gcd_u128_spec weight_num weight_den)
        intro g1 hg1
        have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hwd_pos
        apply lc_bind_wp (U128.div_spec (x := weight_num) (y := g1) (by omega))
        intro wn _
        apply lc_bind_wp (U128.div_spec (x := weight_den) (y := g1) (by omega))
        intro wd hwd
        have hwd_mul : wd.val * g1.val = weight_den.val := by
          rw [hwd, hg1]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
        have hwd'_pos : 0 < wd.val := by
          by_contra h0; have hz : wd.val = 0 := by omega
          rw [hz, zero_mul] at hwd_mul; omega
        apply lc_bind_wp (gcd_u128_spec amount wd)
        intro g2 hg2
        have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hwd'_pos
        apply lc_bind_wp (U128.div_spec (x := amount) (y := g2) (by omega))
        intro a_red _
        apply lc_bind_wp (U128.div_spec (x := wd) (y := g2) (by omega))
        intro d_red _
        apply lc_bind_wp (lc_u128_checked_mul_wp a_red wn)
        intro o _
        cases o with
        | none => simp only [WP.spec_ok]
        | some num =>
          apply lc_bind_wp (reduce_rational_u128_spec num d_red)
          intro r hr
          cases r with
          | Err _ => simp only [WP.spec_ok]
          | Ok r1 => simp only [WP.spec_ok]; exact hr.2.2.2

private theorem lc_add_u128_and_rational_coprime (base : Std.U128) (r : RationalU128) :
    add_u128_and_rational base r ⦃ res =>
      match res with
      | .Ok out => Nat.Coprime out.num.val out.den.val
      | .Err _ => True ⦄ := by
  unfold add_u128_and_rational
  apply lc_bind_wp (reduce_rational_u128_spec r.num r.den)
  intro r1 hr1
  cases r1 with
  | Err _ => simp only [WP.spec_ok]
  | Ok r_red =>
    dsimp only at hr1 ⊢
    by_cases hb0 : base = 0#u128
    · rw [if_pos hb0]; simp only [WP.spec_ok]; exact hr1.2.2.2
    · rw [if_neg hb0]
      apply lc_bind_wp (lc_u128_checked_mul_wp base r_red.den)
      intro o _
      cases o with
      | none => simp only [WP.spec_ok]
      | some scaled =>
        dsimp only
        apply lc_bind_wp (lc_u128_checked_add_wp scaled r_red.num)
        intro o1 _
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some num =>
          dsimp only
          apply lc_bind_wp (reduce_rational_u128_spec num r_red.den)
          intro r2 hr2
          cases r2 with
          | Err _ => simp only [WP.spec_ok]
          | Ok v => simp only [WP.spec_ok]; exact hr2.2.2.2

private theorem lc_div_rational_by_u128_coprime (r : RationalU128) (divisor : Std.U128) :
    div_rational_by_u128 r divisor ⦃ res =>
      match res with
      | .Ok out => Nat.Coprime out.num.val out.den.val
      | .Err _ => True ⦄ := by
  unfold div_rational_by_u128
  by_cases hd0 : divisor = 0#u128
  · rw [if_pos hd0]; simp only [WP.spec_ok]
  · rw [if_neg hd0]
    have hd_pos : 0 < divisor.val := by
      by_contra h0; exact hd0 (UScalar.eq_of_val_eq (by simp; omega))
    apply lc_bind_wp (reduce_rational_u128_spec r.num r.den)
    intro r1 hr1
    cases r1 with
    | Err _ => simp only [WP.spec_ok]
    | Ok r_red =>
      dsimp only at hr1 ⊢
      by_cases hnum0 : r_red.num = 0#u128
      · rw [if_pos hnum0]; simp only [WP.spec_ok]; simp
      · rw [if_neg hnum0]
        apply lc_bind_wp (gcd_u128_spec r_red.num divisor)
        intro g hg
        have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hd_pos
        apply lc_bind_wp (U128.div_spec (x := r_red.num) (y := g) (by omega))
        intro num _
        apply lc_bind_wp (U128.div_spec (x := divisor) (y := g) (by omega))
        intro div_red _
        apply lc_bind_wp (lc_u128_checked_mul_wp r_red.den div_red)
        intro o _
        cases o with
        | none => simp only [WP.spec_ok]
        | some den =>
          dsimp only
          apply lc_bind_wp (reduce_rational_u128_spec num den)
          intro r2 hr2
          cases r2 with
          | Err _ => simp only [WP.spec_ok]
          | Ok v => simp only [WP.spec_ok]; exact hr2.2.2.2

/-- Exact reduced-rational specification of `div_rational_u128`. -/
@[step]
theorem div_rational_u128_spec (lhs rhs : RationalU128) :
    div_rational_u128 lhs rhs ⦃ res =>
      match res with
      | .Ok out =>
        0 < lhs.den.val ∧ 0 < rhs.num.val ∧ 0 < rhs.den.val ∧
        0 < out.den.val ∧
        Nat.Coprime out.num.val out.den.val ∧
        ratU128Q out = ratU128Q lhs / ratU128Q rhs
      | .Err _ => True ⦄ := by
  unfold div_rational_u128
  by_cases hld0 : lhs.den = 0#u128
  · rw [if_pos hld0]; simp only [WP.spec_ok]
  · rw [if_neg hld0]
    have hld_pos : 0 < lhs.den.val := by
      by_contra h0; exact hld0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases hrn0 : rhs.num = 0#u128
    · rw [if_pos hrn0]; simp only [WP.spec_ok]
    · rw [if_neg hrn0]
      have hrn_pos : 0 < rhs.num.val := by
        by_contra h0; exact hrn0 (UScalar.eq_of_val_eq (by simp; omega))
      by_cases hrd0 : rhs.den = 0#u128
      · rw [if_pos hrd0]; simp only [WP.spec_ok]
      · rw [if_neg hrd0]
        have hrd_pos : 0 < rhs.den.val := by
          by_contra h0; exact hrd0 (UScalar.eq_of_val_eq (by simp; omega))
        apply lc_bind_wp (reduce_rational_u128_spec lhs.num lhs.den)
        intro r hr
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok lhs_red =>
          dsimp only at hr ⊢
          rcases hr with ⟨_, hlrd_pos, hl_cross, _⟩
          have hl_q : ratU128Q lhs_red = ratU128Q lhs := by
            unfold ratU128Q
            exact lc_ratU128Q_of_reduce lhs_red lhs.num.val lhs.den.val hlrd_pos hld_pos hl_cross
          apply lc_bind_wp (reduce_rational_u128_spec rhs.num rhs.den)
          intro r1 hr1
          cases r1 with
          | Err _ => simp only [WP.spec_ok]
          | Ok rhs_red =>
            dsimp only at hr1 ⊢
            rcases hr1 with ⟨_, hrrd_pos, hr_cross, _⟩
            have hr_q : ratU128Q rhs_red = ratU128Q rhs := by
              unfold ratU128Q
              exact lc_ratU128Q_of_reduce rhs_red rhs.num.val rhs.den.val hrrd_pos hrd_pos hr_cross
            have hrrn_pos : 0 < rhs_red.num.val := by
              by_contra h0
              have hz : rhs_red.num.val = 0 := by omega
              rw [hz, zero_mul] at hr_cross
              have : 0 < rhs.num.val * rhs_red.den.val := Nat.mul_pos hrn_pos hrrd_pos
              omega
            by_cases hln0 : lhs_red.num = 0#u128
            · rw [if_pos hln0]; simp only [WP.spec_ok]
              have hl0 : ratU128Q lhs_red = 0 := by unfold ratU128Q; rw [hln0]; simp
              refine ⟨hld_pos, hrn_pos, hrd_pos, by simp, by simp, ?_⟩
              rw [← hl_q, hl0, zero_div]
              simp [ratU128Q]
            · rw [if_neg hln0]
              apply lc_bind_wp (gcd_u128_spec lhs_red.num rhs_red.num)
              intro g_num hgn
              have hgn_pos : 0 < g_num.val := by rw [hgn]; exact Nat.gcd_pos_of_pos_right _ hrrn_pos
              apply lc_bind_wp (gcd_u128_spec rhs_red.den lhs_red.den)
              intro g_den hgd
              have hgd_pos : 0 < g_den.val := by rw [hgd]; exact Nat.gcd_pos_of_pos_right _ hlrd_pos
              apply lc_bind_wp (U128.div_spec (x := lhs_red.num) (y := g_num) (by omega))
              intro ln hln
              apply lc_bind_wp (U128.div_spec (x := rhs_red.den) (y := g_den) (by omega))
              intro rd hrd_div
              apply lc_bind_wp (U128.div_spec (x := lhs_red.den) (y := g_den) (by omega))
              intro ld hld_div
              apply lc_bind_wp (U128.div_spec (x := rhs_red.num) (y := g_num) (by omega))
              intro rn hrn_div
              have hln_mul : ln.val * g_num.val = lhs_red.num.val := by
                rw [hln, hgn]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
              have hrn_mul : rn.val * g_num.val = rhs_red.num.val := by
                rw [hrn_div, hgn]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
              have hrd_mul : rd.val * g_den.val = rhs_red.den.val := by
                rw [hrd_div, hgd]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
              have hld_mul : ld.val * g_den.val = lhs_red.den.val := by
                rw [hld_div, hgd]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
              have hrn'_pos : 0 < rn.val := by
                by_contra h0; have hz : rn.val = 0 := by omega
                rw [hz, zero_mul] at hrn_mul; omega
              have hld'_pos : 0 < ld.val := by
                by_contra h0; have hz : ld.val = 0 := by omega
                rw [hz, zero_mul] at hld_mul; omega
              apply lc_bind_wp (lc_u128_checked_mul_wp ln rd)
              intro o ho
              cases o with
              | none => simp only [WP.spec_ok]
              | some num =>
                dsimp only at ho ⊢
                apply lc_bind_wp (lc_u128_checked_mul_wp ld rn)
                intro o1 ho1
                cases o1 with
                | none => simp only [WP.spec_ok]
                | some den =>
                  dsimp only at ho1 ⊢
                  have hden_pos : 0 < den.val := by
                    rw [ho1]; exact Nat.mul_pos hld'_pos hrn'_pos
                  apply lc_bind_wp (reduce_rational_u128_spec num den)
                  intro r2 hr2
                  cases r2 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok out =>
                    simp only [WP.spec_ok]
                    rcases hr2 with ⟨_, hout_pos, hout_cross, hout_cop⟩
                    refine ⟨hld_pos, hrn_pos, hrd_pos, hout_pos, hout_cop, ?_⟩
                    rw [← hl_q, ← hr_q]
                    rw [lc_ratU128Q_of_reduce out num.val den.val hout_pos hden_pos hout_cross]
                    unfold ratU128Q
                    have h1 : (lhs_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hlrd_pos)
                    have h2 : (rhs_red.num.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrrn_pos)
                    have h3 : (rhs_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrrd_pos)
                    have h4 : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
                    have hgn_q : (g_num.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hgn_pos)
                    have hgd_q : (g_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hgd_pos)
                    have hnum_q : (num.val : ℚ) = (ln.val : ℚ) * (rd.val : ℚ) := by exact_mod_cast ho
                    have hden_q : (den.val : ℚ) = (ld.val : ℚ) * (rn.val : ℚ) := by exact_mod_cast ho1
                    have hln_q : (ln.val : ℚ) * (g_num.val : ℚ) = (lhs_red.num.val : ℚ) := by
                      exact_mod_cast hln_mul
                    have hrn_q : (rn.val : ℚ) * (g_num.val : ℚ) = (rhs_red.num.val : ℚ) := by
                      exact_mod_cast hrn_mul
                    have hrd_q : (rd.val : ℚ) * (g_den.val : ℚ) = (rhs_red.den.val : ℚ) := by
                      exact_mod_cast hrd_mul
                    have hld_q : (ld.val : ℚ) * (g_den.val : ℚ) = (lhs_red.den.val : ℚ) := by
                      exact_mod_cast hld_mul
                    rw [hnum_q, hden_q]
                    field_simp [h1, h2, h3, h4, hgn_q, hgd_q]
                    have hmul1 :
                        ((ln.val : ℚ) * (rd.val : ℚ)) * ((lhs_red.den.val : ℚ) * (rhs_red.num.val : ℚ)) =
                        ((ld.val : ℚ) * (rn.val : ℚ)) * ((lhs_red.num.val : ℚ) * (rhs_red.den.val : ℚ)) := by
                      rw [← hln_q, ← hrn_q, ← hrd_q, ← hld_q]
                      ring
                    linarith

/-- Exact reduced-rational specification of `add_i128_and_rational_u128`. -/
@[step]
theorem add_i128_and_rational_u128_spec (lhs : Std.I128) (rhs : RationalU128) :
    add_i128_and_rational_u128 lhs rhs ⦃ res =>
      match res with
      | .Ok out =>
        0 < rhs.den.val ∧ 0 < out.den.val ∧
        Nat.Coprime out.num.val.natAbs out.den.val ∧
        ratVal out = (lhs.val : ℚ) + ratU128Q rhs
      | .Err _ => True ⦄ := by
  unfold add_i128_and_rational_u128
  apply lc_bind_wp (reduce_rational_u128_spec rhs.num rhs.den)
  intro r hr
  cases r with
  | Err _ => simp only [WP.spec_ok]
  | Ok rhs_red =>
    dsimp only at hr ⊢
    rcases hr with ⟨hrd_pos, hrrd_pos, hr_cross, _⟩
    have hr_q : ratU128Q rhs_red = ratU128Q rhs := by
      unfold ratU128Q
      exact lc_ratU128Q_of_reduce rhs_red rhs.num.val rhs.den.val hrrd_pos hrd_pos hr_cross
    apply lc_bind_wp (abs_i128_to_u128_spec lhs)
    intro lhs_mag hlhs_mag
    apply lc_bind_wp (mul_u128_wide_spec lhs_mag rhs_red.den)
    intro lhs_scaled hscaled
    have hrrd_q : (rhs_red.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrrd_pos)
    by_cases hlhs_ge : lhs >= 0#i128
    · rw [if_pos hlhs_ge]
      have hlhs_nn : 0 ≤ lhs.val := by
        have := (IScalar.le_equiv (x := 0#i128) (y := lhs)).mp hlhs_ge
        simpa using this
      have hlhs_mag_eq : (lhs_mag.val : Int) = lhs.val := by omega
      apply lc_bind_wp (add_u256_u128_spec lhs_scaled rhs_red.num)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some sum =>
        dsimp only at ho ⊢
        by_cases hhi : sum.hi != 0#u128
        · rw [if_pos hhi]; simp only [WP.spec_ok]
        · rw [if_neg hhi]
          have hhi0 : sum.hi.val = 0 := by
            simp only [bne_iff_ne, ne_eq, not_not] at hhi
            rw [hhi]; rfl
          have hsum_lo : sum.lo.val = lhs_mag.val * rhs_red.den.val + rhs_red.num.val := by
            have h1 := ho; simp only [u256Val, hhi0, zero_mul, zero_add] at h1
            rw [hscaled] at h1; exact h1
          by_cases hlo0 : sum.lo = 0#u128
          · rw [if_pos hlo0]; simp only [WP.spec_ok]
            have hlo_val : sum.lo.val = 0 := by rw [hlo0]; rfl
            have hzero_both : lhs_mag.val = 0 ∧ rhs_red.num.val = 0 := by
              have : lhs_mag.val * rhs_red.den.val = 0 := by omega
              have hlm : lhs_mag.val = 0 := (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hrrd_pos)
              exact ⟨hlm, by omega⟩
            refine ⟨hrd_pos, by simp, by simp, ?_⟩
            rw [← hr_q]
            have hl0 : lhs.val = 0 := by omega
            simp [ratVal, ratU128Q, hl0, hzero_both.2]
          · rw [if_neg hlo0]
            apply lc_bind_wp (gcd_u128_spec sum.lo rhs_red.den)
            intro g hg
            have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hrrd_pos
            apply lc_bind_wp (U128.div_spec (x := sum.lo) (y := g) (by omega))
            intro num_mag hnm
            apply lc_bind_wp (U128.div_spec (x := rhs_red.den) (y := g) (by omega))
            intro den_out hdo
            have hnm_mul : num_mag.val * g.val = sum.lo.val := by
              rw [hnm, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
            have hdo_mul : den_out.val * g.val = rhs_red.den.val := by
              rw [hdo, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
            have hdo_pos : 0 < den_out.val := by
              by_contra h0; have hz : den_out.val = 0 := by omega
              rw [hz, zero_mul] at hdo_mul; omega
            have hcop : Nat.Coprime num_mag.val den_out.val := by
              rw [hnm, hdo, hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hrrd_pos)
            apply lc_bind_wp (u128_to_non_negative_i128_spec num_mag)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some num =>
              simp only [WP.spec_ok]
              have hnum_abs : num.val.natAbs = num_mag.val := by omega
              refine ⟨hrd_pos, hdo_pos, by rw [hnum_abs]; exact hcop, ?_⟩
              rw [← hr_q]; unfold ratVal ratU128Q
              have hdo_q : (den_out.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdo_pos)
              have hg_q : (g.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg_pos)
              have hnum_q : (num.val : ℚ) * (g.val : ℚ) = (sum.lo.val : ℚ) := by
                have : num.val * (g.val : Int) = (sum.lo.val : Int) := by
                  have h1 : num.val = (num_mag.val : Int) := ho1.1
                  rw [h1]; exact_mod_cast hnm_mul
                exact_mod_cast this
              have hdo_mul_q : (den_out.val : ℚ) * (g.val : ℚ) = (rhs_red.den.val : ℚ) := by
                exact_mod_cast hdo_mul
              have hsum_q : (sum.lo.val : ℚ) = (lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ) := by
                have h1 : (sum.lo.val : Int) = lhs.val * (rhs_red.den.val : Int) + (rhs_red.num.val : Int) := by
                  rw [← hlhs_mag_eq]; exact_mod_cast hsum_lo
                exact_mod_cast h1
              field_simp [hdo_q, hrrd_q]
              have hmul_g : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                  ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                  (den_out.val : ℚ) * (g.val : ℚ) := by
                have hA : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                    ((num.val : ℚ) * (g.val : ℚ)) * (rhs_red.den.val : ℚ) := by ring
                have hB : ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                    (den_out.val : ℚ) * (g.val : ℚ) =
                    (sum.lo.val : ℚ) * ((den_out.val : ℚ) * (g.val : ℚ)) := by
                  rw [← hsum_q]; ring
                rw [hA, hB, hnum_q, hdo_mul_q]
              have hfin := mul_right_cancel₀ hg_q hmul_g
              linarith
    · rw [if_neg hlhs_ge]
      have hlhs_neg : lhs.val < 0 := by
        by_contra h
        apply hlhs_ge
        exact (IScalar.le_equiv (x := 0#i128) (y := lhs)).mpr (by simp; omega)
      have hlhs_mag_eq : (lhs_mag.val : Int) = -lhs.val := by omega
      apply lc_bind_wp (cmp_u256_spec lhs_scaled { hi := 0#u128, lo := rhs_red.num })
      intro ro hro
      have hru_val : u256Val { hi := 0#u128, lo := rhs_red.num } = rhs_red.num.val := by
        simp [u256Val]
      cases ro with
      | Less =>
        dsimp only
        have hlt : lhs_mag.val * rhs_red.den.val < rhs_red.num.val := by
          have h1 := hro.1.mp rfl
          dsimp only at h1
          have h0 : (0#u128 : Std.U128).val = 0 := by simp
          omega
        apply lc_bind_wp (sub_u256_to_u128_spec { hi := 0#u128, lo := rhs_red.num } lhs_scaled)
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only at ho ⊢
          have hdiff_val : diff.val = rhs_red.num.val - lhs_mag.val * rhs_red.den.val := by
            simp only [u256Val] at ho
            have h0 : (0#u128 : Std.U128).val = 0 := by simp
            rw [h0, zero_mul, zero_add, hscaled] at ho
            exact Nat.eq_sub_of_add_eq ho
          apply lc_bind_wp (gcd_u128_spec diff rhs_red.den)
          intro g hg
          have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hrrd_pos
          apply lc_bind_wp (U128.div_spec (x := diff) (y := g) (by omega))
          intro num_mag hnm
          apply lc_bind_wp (U128.div_spec (x := rhs_red.den) (y := g) (by omega))
          intro den_out hdo
          have hnm_mul : num_mag.val * g.val = diff.val := by
            rw [hnm, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          have hdo_mul : den_out.val * g.val = rhs_red.den.val := by
            rw [hdo, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
          have hdo_pos : 0 < den_out.val := by
            by_contra h0; have hz : den_out.val = 0 := by omega
            rw [hz, zero_mul] at hdo_mul; omega
          have hcop : Nat.Coprime num_mag.val den_out.val := by
            rw [hnm, hdo, hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hrrd_pos)
          apply lc_bind_wp (u128_to_non_negative_i128_spec num_mag)
          intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some num =>
            simp only [WP.spec_ok]
            have hnum_abs : num.val.natAbs = num_mag.val := by omega
            refine ⟨hrd_pos, hdo_pos, by rw [hnum_abs]; exact hcop, ?_⟩
            rw [← hr_q]; unfold ratVal ratU128Q
            have hdo_q : (den_out.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdo_pos)
            have hg_q : (g.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg_pos)
            have hnum_q : (num.val : ℚ) * (g.val : ℚ) = (diff.val : ℚ) := by
              have : num.val * (g.val : Int) = (diff.val : Int) := by
                rw [ho1.1]; exact_mod_cast hnm_mul
              exact_mod_cast this
            have hdo_mul_q : (den_out.val : ℚ) * (g.val : ℚ) = (rhs_red.den.val : ℚ) := by
              exact_mod_cast hdo_mul
            have hdiff_q : (diff.val : ℚ) = (lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ) := by
              have h1 : (diff.val : Int) = (rhs_red.num.val : Int) - (lhs_mag.val : Int) * (rhs_red.den.val : Int) := by
                omega
              rw [hlhs_mag_eq] at h1
              have h2 : (diff.val : Int) = lhs.val * (rhs_red.den.val : Int) + (rhs_red.num.val : Int) := by
                linarith
              exact_mod_cast h2
            field_simp [hdo_q, hrrd_q]
            have hmul_g : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                (den_out.val : ℚ) * (g.val : ℚ) := by
              have hA : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                  ((num.val : ℚ) * (g.val : ℚ)) * (rhs_red.den.val : ℚ) := by ring
              have hB : ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                  (den_out.val : ℚ) * (g.val : ℚ) =
                  (diff.val : ℚ) * ((den_out.val : ℚ) * (g.val : ℚ)) := by
                rw [← hdiff_q]; ring
              rw [hA, hB, hnum_q, hdo_mul_q]
            have hfin := mul_right_cancel₀ hg_q hmul_g
            linarith
      | Equal =>
        simp only [WP.spec_ok]
        have heq : lhs_mag.val * rhs_red.den.val = rhs_red.num.val := by
          have h1 := hro.2.1.mp rfl
          dsimp only at h1
          have h0 : (0#u128 : Std.U128).val = 0 := by simp
          omega
        refine ⟨hrd_pos, by simp, by simp, ?_⟩
        rw [← hr_q]; unfold ratVal ratU128Q
        have h1 : (lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ) = 0 := by
          have h2 : (lhs_mag.val : Int) * (rhs_red.den.val : Int) = (rhs_red.num.val : Int) := by
            exact_mod_cast heq
          rw [hlhs_mag_eq] at h2
          have h3 : lhs.val * (rhs_red.den.val : Int) + (rhs_red.num.val : Int) = 0 := by linarith
          exact_mod_cast h3
        have h0q : ((0#i128 : Std.I128).val : ℚ) / ((1#u128 : Std.U128).val : ℚ) = 0 := by simp
        rw [h0q]
        field_simp [hrrd_q]
        linarith
      | Greater =>
        dsimp only
        have hgt : rhs_red.num.val < lhs_mag.val * rhs_red.den.val := by
          have h1 := hro.2.2.mp rfl
          dsimp only at h1
          have h0 : (0#u128 : Std.U128).val = 0 := by simp
          omega
        apply lc_bind_wp (sub_u256_to_u128_spec lhs_scaled { hi := 0#u128, lo := rhs_red.num })
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only at ho ⊢
          have hdiff_val : diff.val = lhs_mag.val * rhs_red.den.val - rhs_red.num.val := by
            simp only [u256Val] at ho
            have h0 : (0#u128 : Std.U128).val = 0 := by simp
            rw [h0, zero_mul, zero_add, hscaled] at ho
            exact Nat.eq_sub_of_add_eq ho
          apply lc_bind_wp (gcd_u128_spec diff rhs_red.den)
          intro g hg
          have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hrrd_pos
          apply lc_bind_wp (U128.div_spec (x := diff) (y := g) (by omega))
          intro num_mag hnm
          apply lc_bind_wp (U128.div_spec (x := rhs_red.den) (y := g) (by omega))
          intro den_out hdo
          have hnm_mul : num_mag.val * g.val = diff.val := by
            rw [hnm, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
          have hdo_mul : den_out.val * g.val = rhs_red.den.val := by
            rw [hdo, hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
          have hdo_pos : 0 < den_out.val := by
            by_contra h0; have hz : den_out.val = 0 := by omega
            rw [hz, zero_mul] at hdo_mul; omega
          have hcop : Nat.Coprime num_mag.val den_out.val := by
            rw [hnm, hdo, hg]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hrrd_pos)
          apply lc_bind_wp (negate_u128_to_i128_spec num_mag)
          intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some num =>
            simp only [WP.spec_ok]
            have hnum_abs : num.val.natAbs = num_mag.val := by omega
            refine ⟨hrd_pos, hdo_pos, by rw [hnum_abs]; exact hcop, ?_⟩
            rw [← hr_q]; unfold ratVal ratU128Q
            have hdo_q : (den_out.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdo_pos)
            have hg_q : (g.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg_pos)
            have hnum_q : (num.val : ℚ) * (g.val : ℚ) = -(diff.val : ℚ) := by
              have : num.val * (g.val : Int) = -(diff.val : Int) := by
                have h1 : num.val = -(num_mag.val : Int) := ho1
                rw [h1]; have h2 : (num_mag.val : Int) * (g.val : Int) = (diff.val : Int) := by
                  exact_mod_cast hnm_mul
                linarith
              exact_mod_cast this
            have hdo_mul_q : (den_out.val : ℚ) * (g.val : ℚ) = (rhs_red.den.val : ℚ) := by
              exact_mod_cast hdo_mul
            have hdiff_q : -(diff.val : ℚ) = (lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ) := by
              have h1 : (diff.val : Int) = (lhs_mag.val : Int) * (rhs_red.den.val : Int) - (rhs_red.num.val : Int) := by
                omega
              rw [hlhs_mag_eq] at h1
              have h2 : -(diff.val : Int) = lhs.val * (rhs_red.den.val : Int) + (rhs_red.num.val : Int) := by
                linarith
              exact_mod_cast h2
            field_simp [hdo_q, hrrd_q]
            have hmul_g : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                (den_out.val : ℚ) * (g.val : ℚ) := by
              have hA : (num.val : ℚ) * (rhs_red.den.val : ℚ) * (g.val : ℚ) =
                  ((num.val : ℚ) * (g.val : ℚ)) * (rhs_red.den.val : ℚ) := by ring
              have hB : ((lhs.val : ℚ) * (rhs_red.den.val : ℚ) + (rhs_red.num.val : ℚ)) *
                  (den_out.val : ℚ) * (g.val : ℚ) =
                  (-(diff.val : ℚ)) * ((den_out.val : ℚ) * (g.val : ℚ)) := by
                rw [← hdiff_q]; ring
              rw [hA, hB, hnum_q, hdo_mul_q]
            have hfin := mul_right_cancel₀ hg_q hmul_g
            linarith

/-- Exact postcondition bundle for a successful `evaluate_lease_coverage` run. -/
structure LeaseCoverageOk (input : KernelLeaseCoverageInput)
    (a : KernelLeaseCoverageAudit) : Prop where
  equity_pos : 0 < input.common_book_equity.val
  incl_num_pos : 0 < input.rental_inclusion_num.val
  incl_den_pos : 0 < input.rental_inclusion_den.val
  incl_le_one : input.rental_inclusion_num.val ≤ input.rental_inclusion_den.val
  cap_num_pos : 0 < input.rental_cap_rate_num.val
  cap_den_pos : 0 < input.rental_cap_rate_den.val
  incl_charge_den_pos : 0 < a.included_rental_charge.den.val
  incl_charge_coprime :
    Nat.Coprime a.included_rental_charge.num.val a.included_rental_charge.den.val
  incl_charge_eq :
    ratU128Q a.included_rental_charge =
      (input.annual_rentals.val : ℚ) * (input.rental_inclusion_num.val : ℚ) /
      (input.rental_inclusion_den.val : ℚ)
  unadjusted_cov_spec :
    CoverageMatches input.earnings_after_rentals_before_charges
      input.direct_fixed_charges a.unadjusted_coverage
  adj_avail_den_pos : 0 < a.lease_adjusted_available.den.val
  adj_avail_coprime :
    Nat.Coprime a.lease_adjusted_available.num.val.natAbs a.lease_adjusted_available.den.val
  adj_avail_eq :
    ratVal a.lease_adjusted_available =
      (input.earnings_after_rentals_before_charges.val : ℚ) +
      ratU128Q a.included_rental_charge
  adj_chg_den_pos : 0 < a.lease_adjusted_charges.den.val
  adj_chg_coprime :
    Nat.Coprime a.lease_adjusted_charges.num.val a.lease_adjusted_charges.den.val
  adj_chg_eq :
    ratU128Q a.lease_adjusted_charges =
      (input.direct_fixed_charges.val : ℚ) + ratU128Q a.included_rental_charge
  deficit_iff : a.lease_adjusted_deficit = true ↔ ratVal a.lease_adjusted_available < 0
  cov_ratio_spec :
    match a.lease_adjusted_coverage_ratio with
    | none => ratU128Q a.lease_adjusted_charges = 0 ∨ ratVal a.lease_adjusted_available < 0
    | some r =>
      0 < ratU128Q a.lease_adjusted_charges ∧
      0 ≤ ratVal a.lease_adjusted_available ∧
      0 < r.den.val ∧
      Nat.Coprime r.num.val r.den.val ∧
      ratU128Q r = ratVal a.lease_adjusted_available / ratU128Q a.lease_adjusted_charges
  cap_lease_den_pos : 0 < a.capitalized_lease_liability.den.val
  cap_lease_coprime :
    Nat.Coprime a.capitalized_lease_liability.num.val a.capitalized_lease_liability.den.val
  cap_lease_eq :
    ratU128Q a.capitalized_lease_liability =
      ratU128Q a.included_rental_charge /
      ((input.rental_cap_rate_num.val : ℚ) / (input.rental_cap_rate_den.val : ℚ))
  eff_debt_den_pos : 0 < a.effective_total_debt.den.val
  eff_debt_coprime :
    Nat.Coprime a.effective_total_debt.num.val a.effective_total_debt.den.val
  eff_debt_eq :
    ratU128Q a.effective_total_debt =
      (input.reported_funded_debt.val : ℚ) + ratU128Q a.capitalized_lease_liability
  rep_dte_den_pos : 0 < a.reported_debt_to_equity.den.val
  rep_dte_coprime :
    Nat.Coprime a.reported_debt_to_equity.num.val a.reported_debt_to_equity.den.val
  rep_dte_eq :
    ratU128Q a.reported_debt_to_equity =
      (input.reported_funded_debt.val : ℚ) / (input.common_book_equity.val : ℚ)
  eff_dte_den_pos : 0 < a.effective_debt_to_equity.den.val
  eff_dte_coprime :
    Nat.Coprime a.effective_debt_to_equity.num.val a.effective_debt_to_equity.den.val
  eff_dte_eq :
    ratU128Q a.effective_debt_to_equity =
      ratU128Q a.effective_total_debt / (input.common_book_equity.val : ℚ)

/-- Shared capitalization and leverage tail across all 3 branches of `evaluate_lease_coverage`. -/
private def evalLeaseTail
    (input : KernelLeaseCoverageInput)
    (included_rental_charge : RationalU128)
    (unadjusted_coverage : KernelCoverageOutcome)
    (lease_adjusted_available : RationalI128)
    (lease_adjusted_charges : RationalU128)
    (lease_adjusted_deficit : Bool)
    (lease_adjusted_coverage_ratio : Option RationalU128) :
    Result (core.result.Result KernelLeaseCoverageAudit LeaseCoverageKernelError) := do
  let r4 ← antidilution.reduce_rational_u128 input.rental_cap_rate_num input.rental_cap_rate_den
  match r4 with
  | core.result.Result.Ok cap_rate =>
    let r5 ← lease_coverage.div_rational_u128 included_rental_charge cap_rate
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r6 ← participating.add_u128_and_rational input.reported_funded_debt val1
      match r6 with
      | core.result.Result.Ok effective_total_debt =>
        let r7 ← antidilution.reduce_rational_u128 input.reported_funded_debt input.common_book_equity
        match r7 with
        | core.result.Result.Ok reported_debt_to_equity =>
          let r8 ← participating.div_rational_by_u128 effective_total_debt input.common_book_equity
          match r8 with
          | core.result.Result.Ok effective_debt_to_equity =>
            ok (core.result.Result.Ok {
              included_rental_charge,
              unadjusted_coverage,
              lease_adjusted_available,
              lease_adjusted_charges,
              lease_adjusted_deficit,
              lease_adjusted_coverage_ratio,
              capitalized_lease_liability := val1,
              effective_total_debt,
              reported_debt_to_equity,
              effective_debt_to_equity
            })
          | core.result.Result.Err _ => ok (core.result.Result.Err LeaseCoverageKernelError.Overflow)
        | core.result.Result.Err _ => ok (core.result.Result.Err LeaseCoverageKernelError.Overflow)
      | core.result.Result.Err _ => ok (core.result.Result.Err LeaseCoverageKernelError.Overflow)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        KernelLeaseCoverageAudit (core.convert.FromSame LeaseCoverageKernelError) residual
  | core.result.Result.Err _ => ok (core.result.Result.Err LeaseCoverageKernelError.Overflow)

private theorem evalLeaseTail_spec
    (input : KernelLeaseCoverageInput)
    (irc : RationalU128) (uc : KernelCoverageOutcome)
    (avail : RationalI128) (chg : RationalU128)
    (def_flag : Bool) (cov : Option RationalU128)
    (heq_pos : 0 < input.common_book_equity.val)
    (hin_pos : 0 < input.rental_inclusion_num.val)
    (hid_pos : 0 < input.rental_inclusion_den.val)
    (hi_le : input.rental_inclusion_num.val ≤ input.rental_inclusion_den.val)
    (hcn_pos : 0 < input.rental_cap_rate_num.val)
    (hcd_pos : 0 < input.rental_cap_rate_den.val)
    (hirc_pos : 0 < irc.den.val) (hirc_cop : Nat.Coprime irc.num.val irc.den.val)
    (hirc_eq : ratU128Q irc =
      (input.annual_rentals.val : ℚ) * (input.rental_inclusion_num.val : ℚ) /
      (input.rental_inclusion_den.val : ℚ))
    (huc : CoverageMatches input.earnings_after_rentals_before_charges
      input.direct_fixed_charges uc)
    (hav_pos : 0 < avail.den.val) (hav_cop : Nat.Coprime avail.num.val.natAbs avail.den.val)
    (hav_eq : ratVal avail =
      (input.earnings_after_rentals_before_charges.val : ℚ) + ratU128Q irc)
    (hchg_pos : 0 < chg.den.val) (hchg_cop : Nat.Coprime chg.num.val chg.den.val)
    (hchg_eq : ratU128Q chg = (input.direct_fixed_charges.val : ℚ) + ratU128Q irc)
    (hdef : def_flag = true ↔ ratVal avail < 0)
    (hcov : match cov with
      | none => ratU128Q chg = 0 ∨ ratVal avail < 0
      | some r =>
        0 < ratU128Q chg ∧ 0 ≤ ratVal avail ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = ratVal avail / ratU128Q chg) :
    evalLeaseTail input irc uc avail chg def_flag cov ⦃ res =>
      match res with
      | .Ok a => LeaseCoverageOk input a
      | .Err _ => True ⦄ := by
  unfold evalLeaseTail
  apply lc_bind_wp (reduce_rational_u128_spec input.rental_cap_rate_num input.rental_cap_rate_den)
  intro r4 hr4
  cases r4 with
  | Err _ => simp only [WP.spec_ok]
  | Ok cap_rate =>
    dsimp only at hr4 ⊢
    rcases hr4 with ⟨_, hcr_pos, hcr_cross, _⟩
    have hcr_q : ratU128Q cap_rate =
        (input.rental_cap_rate_num.val : ℚ) / (input.rental_cap_rate_den.val : ℚ) :=
      lc_ratU128Q_of_reduce cap_rate input.rental_cap_rate_num.val input.rental_cap_rate_den.val
        hcr_pos hcd_pos hcr_cross
    apply lc_bind_wp (div_rational_u128_spec irc cap_rate)
    intro r5 hr5
    cases r5 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    | Ok val1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      dsimp only at hr5 ⊢
      rcases hr5 with ⟨_, _, _, hcll_pos, hcll_cop, hcll_eq⟩
      rw [hcr_q] at hcll_eq
      have hadd_spec := add_u128_and_rational_spec input.reported_funded_debt val1
      have hadd_cop := lc_add_u128_and_rational_coprime input.reported_funded_debt val1
      obtain ⟨r6, hr6_eq, hr6_spec⟩ := WP.spec_imp_exists hadd_spec
      obtain ⟨r6', hr6'_eq, hr6'_cop⟩ := WP.spec_imp_exists hadd_cop
      rw [hr6_eq] at hr6'_eq; cases hr6'_eq
      rw [hr6_eq, bind_tc_ok]
      cases r6 with
      | Err _ => simp only [WP.spec_ok]
      | Ok eff_debt =>
        dsimp only at hr6_spec hr6'_cop ⊢
        rcases hr6_spec with ⟨_, hed_pos, hed_eq⟩
        apply lc_bind_wp (reduce_rational_u128_spec input.reported_funded_debt input.common_book_equity)
        intro r7 hr7
        cases r7 with
        | Err _ => simp only [WP.spec_ok]
        | Ok rep_dte =>
          dsimp only at hr7 ⊢
          rcases hr7 with ⟨_, hrdte_pos, hrdte_cross, hrdte_cop⟩
          have hrdte_eq := lc_ratU128Q_of_reduce rep_dte input.reported_funded_debt.val
            input.common_book_equity.val hrdte_pos heq_pos hrdte_cross
          have hdiv_spec := div_rational_by_u128_spec eff_debt input.common_book_equity
          have hdiv_cop := lc_div_rational_by_u128_coprime eff_debt input.common_book_equity
          obtain ⟨r8, hr8_eq, hr8_spec⟩ := WP.spec_imp_exists hdiv_spec
          obtain ⟨r8', hr8'_eq, hr8'_cop⟩ := WP.spec_imp_exists hdiv_cop
          rw [hr8_eq] at hr8'_eq; cases hr8'_eq
          rw [hr8_eq, bind_tc_ok]
          cases r8 with
          | Err _ => simp only [WP.spec_ok]
          | Ok eff_dte =>
            simp only [WP.spec_ok]
            rcases hr8_spec with ⟨_, _, hedte_pos, hedte_eq⟩
            exact ⟨heq_pos, hin_pos, hid_pos, hi_le, hcn_pos, hcd_pos,
              hirc_pos, hirc_cop, hirc_eq,
              huc,
              hav_pos, hav_cop, hav_eq,
              hchg_pos, hchg_cop, hchg_eq,
              hdef, hcov,
              hcll_pos, hcll_cop, hcll_eq,
              hed_pos, hr6'_cop, hed_eq,
              hrdte_pos, hrdte_cop, hrdte_eq,
              hedte_pos, hr8'_cop, hedte_eq⟩

/-- Exact functional specification of `evaluate_lease_coverage`. -/
@[step]
theorem evaluate_lease_coverage_spec (input : KernelLeaseCoverageInput) :
    evaluate_lease_coverage input ⦃ res =>
      match res with
      | .Ok a => LeaseCoverageOk input a
      | .Err _ => True ⦄ := by
  unfold evaluate_lease_coverage
  by_cases heq0 : input.common_book_equity = 0#u128
  · rw [if_pos heq0]; simp only [WP.spec_ok]
  · rw [if_neg heq0]
    have heq_pos : 0 < input.common_book_equity.val := by
      by_contra h0; exact heq0 (UScalar.eq_of_val_eq (by simp; omega))
    by_cases hin0 : input.rental_inclusion_num = 0#u128
    · rw [if_pos hin0]; simp only [WP.spec_ok]
    · rw [if_neg hin0]
      have hin_pos : 0 < input.rental_inclusion_num.val := by
        by_contra h0; exact hin0 (UScalar.eq_of_val_eq (by simp; omega))
      by_cases hid0 : input.rental_inclusion_den = 0#u128
      · rw [if_pos hid0]; simp only [WP.spec_ok]
      · rw [if_neg hid0]
        have hid_pos : 0 < input.rental_inclusion_den.val := by
          by_contra h0; exact hid0 (UScalar.eq_of_val_eq (by simp; omega))
        by_cases hgt : input.rental_inclusion_num > input.rental_inclusion_den
        · rw [if_pos hgt]; simp only [WP.spec_ok]
        · rw [if_neg hgt]
          have hi_le : input.rental_inclusion_num.val ≤ input.rental_inclusion_den.val := by
            by_contra h
            apply hgt
            exact (UScalar.lt_equiv (x := input.rental_inclusion_den) (y := input.rental_inclusion_num)).mpr
              (by omega)
          by_cases hcn0 : input.rental_cap_rate_num = 0#u128
          · rw [if_pos hcn0]; simp only [WP.spec_ok]
          · rw [if_neg hcn0]
            have hcn_pos : 0 < input.rental_cap_rate_num.val := by
              by_contra h0; exact hcn0 (UScalar.eq_of_val_eq (by simp; omega))
            by_cases hcd0 : input.rental_cap_rate_den = 0#u128
            · rw [if_pos hcd0]; simp only [WP.spec_ok]
            · rw [if_neg hcd0]
              have hcd_pos : 0 < input.rental_cap_rate_den.val := by
                by_contra h0; exact hcd0 (UScalar.eq_of_val_eq (by simp; omega))
              have hsc_spec := scale_u128_by_ratio_spec input.annual_rentals
                input.rental_inclusion_num input.rental_inclusion_den
              have hsc_cop := lc_scale_u128_by_ratio_coprime input.annual_rentals
                input.rental_inclusion_num input.rental_inclusion_den
              obtain ⟨r, hr_eq, hr_spec⟩ := WP.spec_imp_exists hsc_spec
              obtain ⟨r', hr'_eq, hr'_cop⟩ := WP.spec_imp_exists hsc_cop
              rw [hr_eq] at hr'_eq; cases hr'_eq
              rw [hr_eq, bind_tc_ok]
              cases r with
              | Err _ => simp only [WP.spec_ok]
              | Ok irc =>
                dsimp only at hr_spec hr'_cop ⊢
                rcases hr_spec with ⟨_, hirc_pos, hirc_eq⟩
                apply lc_bind_wp (classify_coverage_spec
                  input.earnings_after_rentals_before_charges input.direct_fixed_charges)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok uc =>
                  dsimp only at hr1 ⊢
                  apply lc_bind_wp (add_i128_and_rational_u128_spec
                    input.earnings_after_rentals_before_charges irc)
                  intro r2 hr2
                  cases r2 with
                  | Err e =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                  | Ok avail =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                    dsimp only at hr2 ⊢
                    rcases hr2 with ⟨_, hav_pos, hav_cop, hav_eq⟩
                    have hchg_s := add_u128_and_rational_spec input.direct_fixed_charges irc
                    have hchg_c := lc_add_u128_and_rational_coprime input.direct_fixed_charges irc
                    obtain ⟨r3, hr3_eq, hr3_spec⟩ := WP.spec_imp_exists hchg_s
                    obtain ⟨r3', hr3'_eq, hr3'_cop⟩ := WP.spec_imp_exists hchg_c
                    rw [hr3_eq] at hr3'_eq; cases hr3'_eq
                    rw [hr3_eq, bind_tc_ok]
                    cases r3 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok chg =>
                      dsimp only at hr3_spec hr3'_cop ⊢
                      rcases hr3_spec with ⟨_, hchg_pos, hchg_eq⟩
                      have hav_den_q : (0 : ℚ) < (avail.den.val : ℚ) := by exact_mod_cast hav_pos
                      have hav_neg_iff : avail.num.val < 0 ↔ ratVal avail < 0 := by
                        unfold ratVal
                        rw [div_lt_iff₀ hav_den_q, zero_mul]
                        exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
                      by_cases hchg0 : chg.num = 0#u128
                      · rw [if_pos hchg0]
                        have hchg_q0 : ratU128Q chg = 0 := by
                          unfold ratU128Q; rw [hchg0]; simp
                        have hdef_b : (decide (avail.num < 0#i128)) = true ↔ ratVal avail < 0 := by
                          rw [decide_eq_true_eq, IScalar.lt_equiv]
                          simpa using hav_neg_iff
                        exact evalLeaseTail_spec input irc uc avail chg
                          (decide (avail.num < 0#i128)) none
                          heq_pos hin_pos hid_pos hi_le hcn_pos hcd_pos
                          hirc_pos hr'_cop hirc_eq hr1 hav_pos hav_cop hav_eq
                          hchg_pos hr3'_cop hchg_eq hdef_b (Or.inl hchg_q0)
                      · rw [if_neg hchg0]
                        have hchg_num_pos : 0 < chg.num.val := by
                          by_contra h0; exact hchg0 (UScalar.eq_of_val_eq (by simp; omega))
                        have hchg_q_pos : 0 < ratU128Q chg := by
                          unfold ratU128Q
                          exact div_pos (by exact_mod_cast hchg_num_pos) (by exact_mod_cast hchg_pos)
                        by_cases hdef_lt : avail.num < 0#i128
                        · rw [if_pos hdef_lt]
                          have hav_lt0 : ratVal avail < 0 := by
                            apply hav_neg_iff.mp
                            have := (IScalar.lt_equiv (x := avail.num) (y := 0#i128)).mp hdef_lt
                            simpa using this
                          exact evalLeaseTail_spec input irc uc avail chg true none
                            heq_pos hin_pos hid_pos hi_le hcn_pos hcd_pos
                            hirc_pos hr'_cop hirc_eq hr1 hav_pos hav_cop hav_eq
                            hchg_pos hr3'_cop hchg_eq
                            ⟨fun _ => hav_lt0, fun _ => rfl⟩ (Or.inr hav_lt0)
                        · rw [if_neg hdef_lt]
                          have hav_ge0_int : 0 ≤ avail.num.val := by
                            by_contra h
                            apply hdef_lt
                            exact (IScalar.lt_equiv (x := avail.num) (y := 0#i128)).mpr (by simp; omega)
                          have hav_ge0 : 0 ≤ ratVal avail := by
                            unfold ratVal
                            exact div_nonneg (by exact_mod_cast hav_ge0_int) (le_of_lt hav_den_q)
                          apply lc_bind_wp (non_negative_i128_to_u128_spec avail.num)
                          intro o ho
                          cases o with
                          | none => simp only [WP.spec_ok]
                          | some avail_u =>
                            dsimp only at ho ⊢
                            have hau_q : ratU128Q { num := avail_u, den := avail.den } = ratVal avail := by
                              unfold ratU128Q ratVal
                              have : (avail_u.val : ℚ) = (avail.num.val : ℚ) := by exact_mod_cast ho.1
                              rw [this]
                            apply lc_bind_wp (div_rational_u128_spec { num := avail_u, den := avail.den } chg)
                            intro r4 hr4
                            cases r4 with
                            | Err e =>
                              simp only [
                                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                                core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
                            | Ok cov_r =>
                              simp only [bind_tc_ok]
                              dsimp only at hr4 ⊢
                              rcases hr4 with ⟨_, _, _, hcov_pos, hcov_cop, hcov_eq⟩
                              rw [hau_q] at hcov_eq
                              exact evalLeaseTail_spec input irc uc avail chg false (some cov_r)
                                heq_pos hin_pos hid_pos hi_le hcn_pos hcd_pos
                                hirc_pos hr'_cop hirc_eq hr1 hav_pos hav_cop hav_eq
                                hchg_pos hr3'_cop hchg_eq
                                ⟨fun h => Bool.noConfusion h, fun h => absurd h (not_lt_of_ge hav_ge0)⟩
                                ⟨hchg_q_pos, hav_ge0, hcov_pos, hcov_cop, hcov_eq⟩

/-- **Lease-Coverage Conservation Law (Ch. 17)**: adding included rentals to
    both earnings available and fixed charges preserves the residual balance
    after fixed charges identically (`adjusted_available - adjusted_charges = EBIT - I`). -/
theorem lease_coverage_conservation
    (input : KernelLeaseCoverageInput) (a : KernelLeaseCoverageAudit)
    (hok : evaluate_lease_coverage input = ok (.Ok a)) :
    ratVal a.lease_adjusted_available - ratU128Q a.lease_adjusted_charges =
      (input.earnings_after_rentals_before_charges.val : ℚ) -
      (input.direct_fixed_charges.val : ℚ) := by
  have hspec := evaluate_lease_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  rw [hspec.adj_avail_eq, hspec.adj_chg_eq]
  ring

/-- **Graham & Dodd Simplified Lease-Coverage Formula (Ch. 17, p. 224)**:
    whenever `lease_adjusted_coverage_ratio = some r` on an `.Ok` outcome,
    `r = (EBIT - I) / (I + α R) + 1`, matching the exact text formula
    "(Balance for Stock / Adjusted Fixed Charges) + 1". -/
theorem lease_graham_dodd_simplified_formula
    (input : KernelLeaseCoverageInput) (a : KernelLeaseCoverageAudit)
    (r : RationalU128)
    (hok : evaluate_lease_coverage input = ok (.Ok a))
    (hcov : a.lease_adjusted_coverage_ratio = some r) :
    ratU128Q r =
      ((input.earnings_after_rentals_before_charges.val : ℚ) -
        (input.direct_fixed_charges.val : ℚ)) /
      ratU128Q a.lease_adjusted_charges + 1 := by
  have hspec := evaluate_lease_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  have hcs := hspec.cov_ratio_spec
  rw [hcov] at hcs
  rcases hcs with ⟨hchg_pos, _, _, _, hreq⟩
  have hchg_ne : ratU128Q a.lease_adjusted_charges ≠ 0 := ne_of_gt hchg_pos
  rw [hspec.adj_chg_eq] at hchg_ne
  rw [hreq, hspec.adj_avail_eq, hspec.adj_chg_eq]
  field_simp [hchg_ne]
  ring

/-- **Leasehold Coverage Compression ("Coverage Illusion") Theorem (Ch. 17,
    pp. 223-225)**: when direct fixed charges `I > 0`, annual rentals `R > 0`,
    and `EBIT ≥ 0` on an `.Ok` outcome, `lease_adjusted_coverage_ratio` is
    `some r`, and adding included rentals pulls coverage strictly toward `1`:
    - `EBIT > I → 1 < r < EBIT / I` (apparent coverage is compressed downward);
    - `EBIT = I → r = 1` (breakeven is fixed);
    - `EBIT < I → EBIT / I < r < 1` (sub-1x coverage is pulled upward toward 1). -/
theorem lease_coverage_compression_theorem
    (input : KernelLeaseCoverageInput) (a : KernelLeaseCoverageAudit)
    (hok : evaluate_lease_coverage input = ok (.Ok a))
    (hI : 0 < input.direct_fixed_charges.val)
    (hR : 0 < input.annual_rentals.val)
    (hE : 0 ≤ input.earnings_after_rentals_before_charges.val) :
    ∃ r,
      a.lease_adjusted_coverage_ratio = some r ∧
      ((input.direct_fixed_charges.val : Int) < input.earnings_after_rentals_before_charges.val →
        1 < ratU128Q r ∧
        ratU128Q r < (input.earnings_after_rentals_before_charges.val : ℚ) /
          (input.direct_fixed_charges.val : ℚ)) ∧
      (input.earnings_after_rentals_before_charges.val = (input.direct_fixed_charges.val : Int) →
        ratU128Q r = 1) ∧
      (input.earnings_after_rentals_before_charges.val < (input.direct_fixed_charges.val : Int) →
        (input.earnings_after_rentals_before_charges.val : ℚ) /
          (input.direct_fixed_charges.val : ℚ) < ratU128Q r ∧
        ratU128Q r < 1) := by
  have hspec := evaluate_lease_coverage_spec input
  rw [hok, WP.spec_ok] at hspec
  have hI_q : (0 : ℚ) < (input.direct_fixed_charges.val : ℚ) := by exact_mod_cast hI
  have hR_q : (0 : ℚ) < (input.annual_rentals.val : ℚ) := by exact_mod_cast hR
  have hE_q : (0 : ℚ) ≤ (input.earnings_after_rentals_before_charges.val : ℚ) := by exact_mod_cast hE
  have hin_q : (0 : ℚ) < (input.rental_inclusion_num.val : ℚ) := by exact_mod_cast hspec.incl_num_pos
  have hid_q : (0 : ℚ) < (input.rental_inclusion_den.val : ℚ) := by exact_mod_cast hspec.incl_den_pos
  have hirc_pos : 0 < ratU128Q a.included_rental_charge := by
    rw [hspec.incl_charge_eq]
    exact div_pos (mul_pos hR_q hin_q) hid_q
  have hchg_pos : 0 < ratU128Q a.lease_adjusted_charges := by
    rw [hspec.adj_chg_eq]; linarith
  have hav_nn : 0 ≤ ratVal a.lease_adjusted_available := by
    rw [hspec.adj_avail_eq]; linarith
  have hcs := hspec.cov_ratio_spec
  cases hcov : a.lease_adjusted_coverage_ratio with
  | none =>
    rw [hcov] at hcs
    rcases hcs with h0 | hlt
    · linarith
    · linarith
  | some r =>
    rw [hcov] at hcs
    have hreq : ratU128Q r =
        ((input.earnings_after_rentals_before_charges.val : ℚ) + ratU128Q a.included_rental_charge) /
        ((input.direct_fixed_charges.val : ℚ) + ratU128Q a.included_rental_charge) := by
      rw [hcs.2.2.2.2, hspec.adj_avail_eq, hspec.adj_chg_eq]
    have hden_pos : 0 < (input.direct_fixed_charges.val : ℚ) + ratU128Q a.included_rental_charge := by
      linarith
    refine ⟨r, rfl, ?_, ?_, ?_⟩
    · intro hgt
      have hgt_q : (input.direct_fixed_charges.val : ℚ) <
          (input.earnings_after_rentals_before_charges.val : ℚ) := by exact_mod_cast hgt
      constructor
      · rw [hreq, lt_div_iff₀ hden_pos, one_mul]; linarith
      · rw [hreq, div_lt_div_iff₀ hden_pos hI_q]; nlinarith
    · intro heq
      have heq_q : (input.earnings_after_rentals_before_charges.val : ℚ) =
          (input.direct_fixed_charges.val : ℚ) := by exact_mod_cast heq
      rw [hreq, heq_q, div_self (ne_of_gt hden_pos)]
    · intro hlt
      have hlt_q : (input.earnings_after_rentals_before_charges.val : ℚ) <
          (input.direct_fixed_charges.val : ℚ) := by exact_mod_cast hlt
      constructor
      · rw [hreq, div_lt_div_iff₀ hI_q hden_pos]; nlinarith
      · rw [hreq, div_lt_iff₀ hden_pos, one_mul]; linarith

/-- **Policy Parameter Monotonicity (Ch. 17)**:
    - Higher inclusion fraction (`α1 ≤ α2`) with identical financials and cap
      rate weakly increases `included_rental_charge`, `capitalized_lease_liability`,
      `effective_total_debt`, and `effective_debt_to_equity`, and when
      `0 < I < EBIT` weakly lowers `lease_adjusted_coverage_ratio`.
    - Lower capitalization rate (`c1 ≤ c2`, i.e. higher capitalization multiple)
      with identical financials and inclusion fraction weakly increases
      `capitalized_lease_liability`, `effective_total_debt`, and
      `effective_debt_to_equity`. -/
theorem lease_inclusion_and_cap_rate_monotonicity
    (in1 in2 : KernelLeaseCoverageInput)
    (a1 a2 : KernelLeaseCoverageAudit)
    (hok1 : evaluate_lease_coverage in1 = ok (.Ok a1))
    (hok2 : evaluate_lease_coverage in2 = ok (.Ok a2))
    (hE : in1.earnings_after_rentals_before_charges = in2.earnings_after_rentals_before_charges)
    (hI : in1.direct_fixed_charges = in2.direct_fixed_charges)
    (hR : in1.annual_rentals = in2.annual_rentals)
    (hD : in1.reported_funded_debt = in2.reported_funded_debt)
    (hEq : in1.common_book_equity = in2.common_book_equity)
    (hα_le : (in1.rental_inclusion_num.val : ℚ) / (in1.rental_inclusion_den.val : ℚ) ≤
      (in2.rental_inclusion_num.val : ℚ) / (in2.rental_inclusion_den.val : ℚ))
    (hc_ge : (in2.rental_cap_rate_num.val : ℚ) / (in2.rental_cap_rate_den.val : ℚ) ≤
      (in1.rental_cap_rate_num.val : ℚ) / (in1.rental_cap_rate_den.val : ℚ)) :
    ratU128Q a1.included_rental_charge ≤ ratU128Q a2.included_rental_charge ∧
    ratU128Q a1.capitalized_lease_liability ≤ ratU128Q a2.capitalized_lease_liability ∧
    ratU128Q a1.effective_total_debt ≤ ratU128Q a2.effective_total_debt ∧
    ratU128Q a1.effective_debt_to_equity ≤ ratU128Q a2.effective_debt_to_equity ∧
    (0 < in1.direct_fixed_charges.val →
      (in1.direct_fixed_charges.val : Int) < in1.earnings_after_rentals_before_charges.val →
      ∃ r1 r2,
        a1.lease_adjusted_coverage_ratio = some r1 ∧
        a2.lease_adjusted_coverage_ratio = some r2 ∧
        ratU128Q r2 ≤ ratU128Q r1) := by
  have hs1 := evaluate_lease_coverage_spec in1
  have hs2 := evaluate_lease_coverage_spec in2
  rw [hok1, WP.spec_ok] at hs1
  rw [hok2, WP.spec_ok] at hs2
  have hR_nn : (0 : ℚ) ≤ (in1.annual_rentals.val : ℚ) := Nat.cast_nonneg _
  have hirc_le : ratU128Q a1.included_rental_charge ≤ ratU128Q a2.included_rental_charge := by
    rw [hs1.incl_charge_eq, hs2.incl_charge_eq, ← hR, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hα_le hR_nn
  have hc1_pos : (0 : ℚ) < (in1.rental_cap_rate_num.val : ℚ) / (in1.rental_cap_rate_den.val : ℚ) :=
    div_pos (by exact_mod_cast hs1.cap_num_pos) (by exact_mod_cast hs1.cap_den_pos)
  have hc2_pos : (0 : ℚ) < (in2.rental_cap_rate_num.val : ℚ) / (in2.rental_cap_rate_den.val : ℚ) :=
    div_pos (by exact_mod_cast hs2.cap_num_pos) (by exact_mod_cast hs2.cap_den_pos)
  have hirc1_nn : 0 ≤ ratU128Q a1.included_rental_charge := by
    unfold ratU128Q; exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (by exact_mod_cast hs1.incl_charge_den_pos))
  have hcll_le : ratU128Q a1.capitalized_lease_liability ≤ ratU128Q a2.capitalized_lease_liability := by
    rw [hs1.cap_lease_eq, hs2.cap_lease_eq]
    have h1 := div_le_div_of_nonneg_left hirc1_nn hc2_pos hc_ge
    have h2 := div_le_div_of_nonneg_right hirc_le (le_of_lt hc2_pos)
    exact le_trans h1 h2
  have hed_le : ratU128Q a1.effective_total_debt ≤ ratU128Q a2.effective_total_debt := by
    rw [hs1.eff_debt_eq, hs2.eff_debt_eq, ← hD]; linarith
  have heq_q : (0 : ℚ) < (in1.common_book_equity.val : ℚ) := by exact_mod_cast hs1.equity_pos
  have hedte_le : ratU128Q a1.effective_debt_to_equity ≤ ratU128Q a2.effective_debt_to_equity := by
    rw [hs1.eff_dte_eq, hs2.eff_dte_eq, ← hEq]
    exact div_le_div_of_nonneg_right hed_le (le_of_lt heq_q)
  refine ⟨hirc_le, hcll_le, hed_le, hedte_le, ?_⟩
  intro hI_pos hgt
  have hI_q : (0 : ℚ) < (in1.direct_fixed_charges.val : ℚ) := by exact_mod_cast hI_pos
  have hgt_q : (in1.direct_fixed_charges.val : ℚ) <
      (in1.earnings_after_rentals_before_charges.val : ℚ) := by exact_mod_cast hgt
  have hchg1_pos : 0 < ratU128Q a1.lease_adjusted_charges := by
    rw [hs1.adj_chg_eq]; linarith
  have hchg2_pos : 0 < ratU128Q a2.lease_adjusted_charges := by
    rw [hs2.adj_chg_eq, ← hI]; linarith
  have hav1_nn : 0 ≤ ratVal a1.lease_adjusted_available := by
    rw [hs1.adj_avail_eq]; linarith
  have hav2_nn : 0 ≤ ratVal a2.lease_adjusted_available := by
    rw [hs2.adj_avail_eq, ← hE]; linarith
  have hc1 := hs1.cov_ratio_spec; have hc2 := hs2.cov_ratio_spec
  cases hcov1 : a1.lease_adjusted_coverage_ratio with
  | none => rw [hcov1] at hc1; rcases hc1 with h0 | hlt <;> linarith
  | some r1 =>
    cases hcov2 : a2.lease_adjusted_coverage_ratio with
    | none => rw [hcov2] at hc2; rcases hc2 with h0 | hlt <;> linarith
    | some r2 =>
      rw [hcov1] at hc1; rw [hcov2] at hc2
      refine ⟨r1, r2, rfl, rfl, ?_⟩
      rw [hc1.2.2.2.2, hc2.2.2.2.2, hs1.adj_avail_eq, hs1.adj_chg_eq,
        hs2.adj_avail_eq, hs2.adj_chg_eq, ← hE, ← hI]
      have hd1 : 0 < (in1.direct_fixed_charges.val : ℚ) + ratU128Q a1.included_rental_charge := by
        linarith
      have hd2 : 0 < (in1.direct_fixed_charges.val : ℚ) + ratU128Q a2.included_rental_charge := by
        linarith
      rw [div_le_div_iff₀ hd2 hd1]
      nlinarith

/-- **Effective Leverage Dominance & Zero-Rental Reduction (Ch. 17)**:
    - `reported_debt_to_equity ≤ effective_debt_to_equity` always holds, with
      strict inequality iff `annual_rentals > 0`.
    - When `annual_rentals = 0`, `capitalized_lease_liability = 0`,
      `effective_debt_to_equity = reported_debt_to_equity`, and whenever
      `0 < I` and `0 ≤ EBIT`, `lease_adjusted_coverage_ratio = some (EBIT / I)`. -/
theorem lease_effective_leverage_dominance_and_zero_rental
    (input : KernelLeaseCoverageInput) (a : KernelLeaseCoverageAudit)
    (hok : evaluate_lease_coverage input = ok (.Ok a)) :
    ratU128Q a.reported_debt_to_equity ≤ ratU128Q a.effective_debt_to_equity ∧
    (ratU128Q a.reported_debt_to_equity < ratU128Q a.effective_debt_to_equity ↔
      0 < input.annual_rentals.val) ∧
    (input.annual_rentals.val = 0 →
      ratU128Q a.capitalized_lease_liability = 0 ∧
      ratU128Q a.effective_debt_to_equity = ratU128Q a.reported_debt_to_equity ∧
      (0 < input.direct_fixed_charges.val →
        0 ≤ input.earnings_after_rentals_before_charges.val →
        ∃ r,
          a.lease_adjusted_coverage_ratio = some r ∧
          ratU128Q r =
            (input.earnings_after_rentals_before_charges.val : ℚ) /
            (input.direct_fixed_charges.val : ℚ))) := by
  have hs := evaluate_lease_coverage_spec input
  rw [hok, WP.spec_ok] at hs
  have heq_q : (0 : ℚ) < (input.common_book_equity.val : ℚ) := by exact_mod_cast hs.equity_pos
  have hin_q : (0 : ℚ) < (input.rental_inclusion_num.val : ℚ) := by exact_mod_cast hs.incl_num_pos
  have hid_q : (0 : ℚ) < (input.rental_inclusion_den.val : ℚ) := by exact_mod_cast hs.incl_den_pos
  have hc_pos : (0 : ℚ) < (input.rental_cap_rate_num.val : ℚ) / (input.rental_cap_rate_den.val : ℚ) :=
    div_pos (by exact_mod_cast hs.cap_num_pos) (by exact_mod_cast hs.cap_den_pos)
  have hcll_nn : 0 ≤ ratU128Q a.capitalized_lease_liability := by
    unfold ratU128Q
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (by exact_mod_cast hs.cap_lease_den_pos))
  refine ⟨?_, ?_, ?_⟩
  · rw [hs.rep_dte_eq, hs.eff_dte_eq, hs.eff_debt_eq]
    apply div_le_div_of_nonneg_right _ (le_of_lt heq_q)
    linarith
  · rw [hs.rep_dte_eq, hs.eff_dte_eq, hs.eff_debt_eq, div_lt_div_iff_of_pos_right heq_q]
    constructor
    · intro hlt
      have hcll_pos : 0 < ratU128Q a.capitalized_lease_liability := by linarith
      rw [hs.cap_lease_eq, hs.incl_charge_eq] at hcll_pos
      have hR_pos_q : (0 : ℚ) < (input.annual_rentals.val : ℚ) := by
        by_contra h
        have hR0 : (input.annual_rentals.val : ℚ) = 0 := by
          have : (0 : ℚ) ≤ (input.annual_rentals.val : ℚ) := Nat.cast_nonneg _
          linarith
        rw [hR0, zero_mul, zero_div, zero_div] at hcll_pos
        linarith
      exact_mod_cast hR_pos_q
    · intro hR_pos
      have hR_q : (0 : ℚ) < (input.annual_rentals.val : ℚ) := by exact_mod_cast hR_pos
      have hirc_pos : 0 < ratU128Q a.included_rental_charge := by
        rw [hs.incl_charge_eq]; exact div_pos (mul_pos hR_q hin_q) hid_q
      have hcll_pos : 0 < ratU128Q a.capitalized_lease_liability := by
        rw [hs.cap_lease_eq]; exact div_pos hirc_pos hc_pos
      linarith
  · intro hR0
    have hirc0 : ratU128Q a.included_rental_charge = 0 := by
      rw [hs.incl_charge_eq, hR0]; simp
    have hcll0 : ratU128Q a.capitalized_lease_liability = 0 := by
      rw [hs.cap_lease_eq, hirc0, zero_div]
    refine ⟨hcll0, ?_, ?_⟩
    · rw [hs.eff_dte_eq, hs.eff_debt_eq, hcll0, add_zero, hs.rep_dte_eq]
    · intro hI hE
      have hI_q : (0 : ℚ) < (input.direct_fixed_charges.val : ℚ) := by exact_mod_cast hI
      have hE_q : (0 : ℚ) ≤ (input.earnings_after_rentals_before_charges.val : ℚ) := by exact_mod_cast hE
      have hchg_eq : ratU128Q a.lease_adjusted_charges = (input.direct_fixed_charges.val : ℚ) := by
        rw [hs.adj_chg_eq, hirc0, add_zero]
      have hav_eq : ratVal a.lease_adjusted_available =
          (input.earnings_after_rentals_before_charges.val : ℚ) := by
        rw [hs.adj_avail_eq, hirc0, add_zero]
      have hcs := hs.cov_ratio_spec
      cases hcov : a.lease_adjusted_coverage_ratio with
      | none =>
        rw [hcov] at hcs
        rcases hcs with h0 | hlt <;> linarith
      | some r =>
        rw [hcov] at hcs
        refine ⟨r, rfl, ?_⟩
        rw [hcs.2.2.2.2, hav_eq, hchg_eq]

end SecurityAnalysis
