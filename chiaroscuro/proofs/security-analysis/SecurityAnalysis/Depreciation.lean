/-
  Machine-checked proofs of Ch. 34 depreciation normalization, three-way
  earnings-overstatement decomposition, earnings conservation, American
  Locomotive write-down artifice, Hall Printing surplus-charged depreciation
  bypass, rate monotonicity, and zero-distortion exact match
  (Graham and Dodd, Security Analysis, Ch. 34, pp. 453-471).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.participating
open SecurityAnalysis.Generated.depreciation

namespace SecurityAnalysis

private theorem dep_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dep_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem dep_ratVal_of_reduce (r : RationalI128) (n : Int) (d : ℕ)
    (hrd : 0 < r.den.val) (hd : 0 < d)
    (hcross : r.num.val * (d : Int) = n * (r.den.val : Int)) :
    ratVal r = (n : ℚ) / (d : ℚ) := by
  unfold ratVal
  have hrd_q : (r.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd)
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [div_eq_div_iff hrd_q hd_q]
  exact_mod_cast hcross

/-- Signed integer value of a sign-magnitude 256-bit pair `(neg, mag)`. -/
private def signedU256Val (neg : Bool) (mag : U256) : Int :=
  if neg then -(u256Val mag : Int) else (u256Val mag : Int)

private theorem u128_max_const_val : (core.num.U128.MAX : Std.U128).val = 2 ^ 128 - 1 := by
  decide

private theorem diff_u256_signed_spec (lhs rhs : U256) :
    diff_u256_signed lhs rhs ⦃ res =>
      signedU256Val res.1 res.2 = (u256Val lhs : Int) - (u256Val rhs : Int) ⦄ := by
  unfold diff_u256_signed
  have hmax : (core.num.U128.MAX : Std.U128).val = 2 ^ 128 - 1 := u128_max_const_val
  have hllo : lhs.lo.val < 2 ^ 128 := by scalar_tac
  have hrlo : rhs.lo.val < 2 ^ 128 := by scalar_tac
  apply dep_bind_wp (cmp_u256_spec lhs rhs)
  intro ro hro
  cases ro with
  | Less =>
    dsimp only
    have hlt : lhs.hi.val * 2 ^ 128 + lhs.lo.val < rhs.hi.val * 2 ^ 128 + rhs.lo.val :=
      hro.1.mp rfl
    by_cases hge : rhs.lo >= lhs.lo
    · rw [if_pos hge]
      have hlo_le : lhs.lo.val ≤ rhs.lo.val := by scalar_tac
      have hhi_le : lhs.hi.val ≤ rhs.hi.val := by omega
      apply dep_bind_wp (Std.U128.sub_spec (x := rhs.hi) (y := lhs.hi) hhi_le)
      intro i hi
      apply dep_bind_wp (Std.U128.sub_spec (x := rhs.lo) (y := lhs.lo) hlo_le)
      intro i1 hi1
      simp only [WP.spec_ok, signedU256Val, u256Val, ↓reduceIte]
      omega
    · rw [if_neg hge]
      have hlo_gt : rhs.lo.val < lhs.lo.val := by scalar_tac
      have hhi_lt : lhs.hi.val < rhs.hi.val := by omega
      apply dep_bind_wp (Std.U128.sub_spec (x := core.num.U128.MAX) (y := lhs.lo) (by omega))
      intro tail htail
      apply dep_bind_wp (Std.U128.sub_spec (x := rhs.hi) (y := lhs.hi) (by omega))
      intro i hi
      have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
      apply dep_bind_wp (Std.U128.sub_spec (x := i) (y := 1#u128) (by omega))
      intro i1 hi1
      apply dep_bind_wp (Std.U128.add_spec (x := tail) (y := rhs.lo) (by scalar_tac))
      intro i2 hi2
      apply dep_bind_wp (Std.U128.add_spec (x := i2) (y := 1#u128) (by scalar_tac))
      intro i3 hi3
      simp only [WP.spec_ok, signedU256Val, u256Val, ↓reduceIte]
      omega
  | Equal =>
    dsimp only
    have heq : lhs.hi.val * 2 ^ 128 + lhs.lo.val = rhs.hi.val * 2 ^ 128 + rhs.lo.val :=
      hro.2.1.mp rfl
    simp only [WP.spec_ok, signedU256Val, u256Val, Bool.false_eq_true, ↓reduceIte]
    have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
    omega
  | Greater =>
    dsimp only
    have hgt : lhs.hi.val * 2 ^ 128 + lhs.lo.val > rhs.hi.val * 2 ^ 128 + rhs.lo.val :=
      hro.2.2.mp rfl
    by_cases hge : lhs.lo >= rhs.lo
    · rw [if_pos hge]
      have hlo_le : rhs.lo.val ≤ lhs.lo.val := by scalar_tac
      have hhi_le : rhs.hi.val ≤ lhs.hi.val := by omega
      apply dep_bind_wp (Std.U128.sub_spec (x := lhs.hi) (y := rhs.hi) hhi_le)
      intro i hi
      apply dep_bind_wp (Std.U128.sub_spec (x := lhs.lo) (y := rhs.lo) hlo_le)
      intro i1 hi1
      simp only [WP.spec_ok, signedU256Val, u256Val, Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [if_neg hge]
      have hlo_gt : lhs.lo.val < rhs.lo.val := by scalar_tac
      have hhi_lt : rhs.hi.val < lhs.hi.val := by omega
      apply dep_bind_wp (Std.U128.sub_spec (x := core.num.U128.MAX) (y := rhs.lo) (by omega))
      intro tail htail
      apply dep_bind_wp (Std.U128.sub_spec (x := lhs.hi) (y := rhs.hi) (by omega))
      intro i hi
      have h1u : (1#u128 : Std.U128).val = 1 := by scalar_tac
      apply dep_bind_wp (Std.U128.sub_spec (x := i) (y := 1#u128) (by omega))
      intro i1 hi1
      apply dep_bind_wp (Std.U128.add_spec (x := tail) (y := lhs.lo) (by scalar_tac))
      intro i2 hi2
      apply dep_bind_wp (Std.U128.add_spec (x := i2) (y := 1#u128) (by scalar_tac))
      intro i3 hi3
      simp only [WP.spec_ok, signedU256Val, u256Val, Bool.false_eq_true, ↓reduceIte]
      omega

private def reduceSignedMag (neg : Bool) (mag den : Std.U128) :
    Result (core.result.Result RationalI128 DepreciationKernelError) := do
  let g ← wide.gcd_u128 mag den
  let num_mag ← mag / g
  let den_out ← den / g
  if neg
  then
    let o ← wide.negate_u128_to_i128 num_mag
    match o with
    | none => ok (core.result.Result.Err DepreciationKernelError.Overflow)
    | some num => ok (core.result.Result.Ok { num, den := den_out })
  else
    let o ← wide.u128_to_non_negative_i128 num_mag
    match o with
    | none => ok (core.result.Result.Err DepreciationKernelError.Overflow)
    | some num => ok (core.result.Result.Ok { num, den := den_out })

private theorem reduce_signed_mag_helper (neg : Bool) (mag den : Std.U128)
    (hd_pos : 0 < den.val) :
    reduceSignedMag neg mag den ⦃ res =>
      match res with
      | .Ok r =>
        0 < r.den.val ∧
        Nat.Coprime r.num.val.natAbs r.den.val ∧
        ratVal r = ((if neg then -(mag.val : Int) else (mag.val : Int)) : ℚ) / (den.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold reduceSignedMag
  apply dep_bind_wp (gcd_u128_spec mag den)
  intro g hg
  have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right mag.val hd_pos
  have hg_ne : g.val ≠ 0 := Nat.ne_of_gt hg_pos
  apply dep_bind_wp (Std.U128.div_spec (x := mag) (y := g) hg_ne)
  intro num_mag hnm
  apply dep_bind_wp (Std.U128.div_spec (x := den) (y := g) hg_ne)
  intro den_out hdo
  have hdvd_m : g.val ∣ mag.val := by rw [hg]; exact Nat.gcd_dvd_left _ _
  have hdvd_d : g.val ∣ den.val := by rw [hg]; exact Nat.gcd_dvd_right _ _
  have hdo_pos : 0 < den_out.val := by
    rw [hdo]; exact Nat.div_pos (Nat.le_of_dvd hd_pos hdvd_d) hg_pos
  have hnat : num_mag.val * den.val = mag.val * den_out.val := by
    have h1 : num_mag.val * g.val = mag.val := by rw [hnm]; exact Nat.div_mul_cancel hdvd_m
    have h2 : den_out.val * g.val = den.val := by rw [hdo]; exact Nat.div_mul_cancel hdvd_d
    calc num_mag.val * den.val
        = num_mag.val * (den_out.val * g.val) := by rw [h2]
      _ = (num_mag.val * g.val) * den_out.val := by ring
      _ = mag.val * den_out.val := by rw [h1]
  have hmul : (num_mag.val : Int) * (den.val : Int) = (mag.val : Int) * (den_out.val : Int) := by
    exact_mod_cast hnat
  by_cases hneg : neg = true
  · rw [if_pos hneg]
    apply dep_bind_wp (negate_u128_to_i128_spec num_mag)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some num =>
      simp only [WP.spec_ok, hneg, ↓reduceIte]
      have hcop : Nat.Coprime num.val.natAbs den_out.val := by
        have hna : num.val.natAbs = num_mag.val := by omega
        rw [hna, hnm, hdo, hg]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right mag.val hd_pos)
      have hcross : num.val * (den.val : Int) = (-(mag.val : Int)) * (den_out.val : Int) := by
        rw [ho]; linarith
      refine ⟨hdo_pos, hcop, ?_⟩
      simpa using dep_ratVal_of_reduce ⟨num, den_out⟩ (-(mag.val : Int)) den.val hdo_pos hd_pos hcross
  · rw [if_neg hneg]
    apply dep_bind_wp (u128_to_non_negative_i128_spec num_mag)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some num =>
      simp only [WP.spec_ok, hneg]
      have hcop : Nat.Coprime num.val.natAbs den_out.val := by
        have hna : num.val.natAbs = num_mag.val := by omega
        rw [hna, hnm, hdo, hg]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right mag.val hd_pos)
      have hcross : num.val * (den.val : Int) = (mag.val : Int) * (den_out.val : Int) := by
        rw [ho.1]; exact hmul
      refine ⟨hdo_pos, hcop, ?_⟩
      simpa using dep_ratVal_of_reduce ⟨num, den_out⟩ (mag.val : Int) den.val hdo_pos hd_pos hcross

private theorem signed_u256_diff_to_rational_spec
    (lhs_neg : Bool) (lhs : U256) (rhs_neg : Bool) (rhs : U256) (den : Std.U128) :
    signed_u256_diff_to_rational lhs_neg lhs rhs_neg rhs den ⦃ res =>
      match res with
      | .Ok r =>
        0 < den.val ∧
        0 < r.den.val ∧
        Nat.Coprime r.num.val.natAbs r.den.val ∧
        ratVal r =
          ((signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs : Int) : ℚ) / (den.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold signed_u256_diff_to_rational
  by_cases hd0 : den = 0#u128
  · rw [if_pos hd0]; simp only [WP.spec_ok]
  · rw [if_neg hd0]
    have hd_pos : 0 < den.val := by by_contra h; apply hd0; scalar_tac
    by_cases hsame : lhs_neg = rhs_neg
    · rw [if_pos hsame]
      apply dep_bind_wp (add_u256_u128_spec lhs rhs.lo)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some after_lo =>
        dsimp only
        apply dep_bind_wp (dep_u128_checked_add_wp after_lo.hi rhs.hi)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some sum_hi =>
          dsimp only
          by_cases hhi : sum_hi != 0#u128
          · rw [if_pos hhi]; simp only [WP.spec_ok]
          · rw [if_neg hhi]
            have hsum_hi0 : sum_hi.val = 0 := by
              simp only [bne_iff_ne, ne_eq, not_not] at hhi
              rw [hhi]; scalar_tac
            have htot : after_lo.lo.val = u256Val lhs + u256Val rhs := by
              simp only [u256Val] at ho ⊢
              omega
            by_cases hlo0 : after_lo.lo = 0#u128
            · rw [if_pos hlo0]; simp only [WP.spec_ok]
              have halo0 : after_lo.lo.val = 0 := by rw [hlo0]; scalar_tac
              have hl0 : u256Val lhs = 0 := by omega
              have hr0 : u256Val rhs = 0 := by omega
              refine ⟨hd_pos, by scalar_tac, by decide, ?_⟩
              simp [ratVal, signedU256Val, hl0, hr0]
            · rw [if_neg hlo0]
              have hred := reduce_signed_mag_helper lhs_neg after_lo.lo den hd_pos
              refine WP.spec_mono hred ?_
              intro res hres
              cases res with
              | Err _ => trivial
              | Ok r =>
                refine ⟨hd_pos, hres.1, hres.2.1, ?_⟩
                rw [hres.2.2]
                have hnum : (if lhs_neg then -(after_lo.lo.val : Int) else (after_lo.lo.val : Int)) =
                    signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs := by
                  subst hsame
                  cases lhs_neg <;> simp only [signedU256Val, Bool.false_eq_true, ↓reduceIte] <;> omega
                have hnum_q : ((if lhs_neg then -(after_lo.lo.val : Int)
                    else (after_lo.lo.val : Int)) : ℚ) =
                    ((signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs : Int) : ℚ) := by
                  exact_mod_cast hnum
                simpa using congrArg (· / (den.val : ℚ)) hnum_q
    · rw [if_neg hsame]
      apply dep_bind_wp (cmp_u256_spec lhs rhs)
      intro ro hro
      cases ro with
      | Less =>
        dsimp only
        have hlt : u256Val lhs < u256Val rhs := hro.1.mp rfl
        apply dep_bind_wp (sub_u256_to_u128_spec rhs lhs)
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only
          have hred := reduce_signed_mag_helper rhs_neg diff den hd_pos
          refine WP.spec_mono hred ?_
          intro res hres
          cases res with
          | Err _ => trivial
          | Ok r =>
            refine ⟨hd_pos, hres.1, hres.2.1, ?_⟩
            rw [hres.2.2]
            have hnum : (if rhs_neg then -(diff.val : Int) else (diff.val : Int)) =
                signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs := by
              dsimp only at ho
              cases lhs_neg <;> cases rhs_neg <;> simp_all [signedU256Val] <;> omega
            have hnum_q : ((if rhs_neg then -(diff.val : Int) else (diff.val : Int)) : ℚ) =
                ((signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs : Int) : ℚ) := by
              exact_mod_cast hnum
            simpa using congrArg (· / (den.val : ℚ)) hnum_q
      | Equal =>
        dsimp only
        have heq : u256Val lhs = u256Val rhs := hro.2.1.mp rfl
        simp only [WP.spec_ok]
        have hsum0 : signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs = 0 := by
          cases lhs_neg <;> cases rhs_neg <;> simp_all [signedU256Val]
        refine ⟨hd_pos, by scalar_tac, by decide, ?_⟩
        simp [ratVal, hsum0]
      | Greater =>
        dsimp only
        have hgt : u256Val lhs > u256Val rhs := hro.2.2.mp rfl
        apply dep_bind_wp (sub_u256_to_u128_spec lhs rhs)
        intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some diff =>
          dsimp only
          have hred := reduce_signed_mag_helper lhs_neg diff den hd_pos
          refine WP.spec_mono hred ?_
          intro res hres
          cases res with
          | Err _ => trivial
          | Ok r =>
            refine ⟨hd_pos, hres.1, hres.2.1, ?_⟩
            rw [hres.2.2]
            have hnum : (if lhs_neg then -(diff.val : Int) else (diff.val : Int)) =
                signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs := by
              dsimp only at ho
              cases lhs_neg <;> cases rhs_neg <;> simp_all [signedU256Val] <;> omega
            have hnum_q : ((if lhs_neg then -(diff.val : Int) else (diff.val : Int)) : ℚ) =
                ((signedU256Val lhs_neg lhs + signedU256Val rhs_neg rhs : Int) : ℚ) := by
              exact_mod_cast hnum
            simpa using congrArg (· / (den.val : ℚ)) hnum_q

/-- Exact rational specification of `scaled_u128_sub_two_u128` on `.Ok` outcomes:
    returns the reduced rational `base * (rate_num / rate_den) - sub1 - sub2`. -/
@[step]
theorem scaled_u128_sub_two_u128_spec
    (base rate_num rate_den sub1 sub2 : Std.U128) :
    scaled_u128_sub_two_u128 base rate_num rate_den sub1 sub2 ⦃ res =>
      match res with
      | .Ok r =>
        0 < rate_den.val ∧
        0 < r.den.val ∧
        Nat.Coprime r.num.val.natAbs r.den.val ∧
        ratVal r =
          (base.val : ℚ) * ((rate_num.val : ℚ) / (rate_den.val : ℚ)) -
            (sub1.val : ℚ) - (sub2.val : ℚ)
      | .Err _ => True ⦄ := by
  unfold scaled_u128_sub_two_u128
  by_cases hrd0 : rate_den = 0#u128
  · rw [if_pos hrd0]; simp only [WP.spec_ok]
  · rw [if_neg hrd0]
    have hrd_pos : 0 < rate_den.val := by by_contra h; apply hrd0; scalar_tac
    apply dep_bind_wp (gcd_u128_spec rate_num rate_den)
    intro g1 hg1
    have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hrd_pos
    apply dep_bind_wp (Std.U128.div_spec (x := rate_num) (y := g1) (Nat.ne_of_gt hg1_pos))
    intro rn hrn
    apply dep_bind_wp (Std.U128.div_spec (x := rate_den) (y := g1) (Nat.ne_of_gt hg1_pos))
    intro rd hrd
    have hdvd_rn : g1.val ∣ rate_num.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
    have hdvd_rd : g1.val ∣ rate_den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
    have hrd'_pos : 0 < rd.val := by
      rw [hrd]; exact Nat.div_pos (Nat.le_of_dvd hrd_pos hdvd_rd) hg1_pos
    apply dep_bind_wp (gcd_u128_spec base rd)
    intro g2 hg2
    have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hrd'_pos
    apply dep_bind_wp (Std.U128.div_spec (x := base) (y := g2) (Nat.ne_of_gt hg2_pos))
    intro b_red hbr
    apply dep_bind_wp (Std.U128.div_spec (x := rd) (y := g2) (Nat.ne_of_gt hg2_pos))
    intro d_red hdr
    have hdvd_b : g2.val ∣ base.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
    have hdvd_d : g2.val ∣ rd.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
    have hdr_pos : 0 < d_red.val := by
      rw [hdr]; exact Nat.div_pos (Nat.le_of_dvd hrd'_pos hdvd_d) hg2_pos
    apply dep_bind_wp (mul_u128_wide_spec b_red rn)
    intro scaled_base hsb
    apply dep_bind_wp (mul_u128_wide_spec sub1 d_red)
    intro scaled_sub1 hs1
    apply dep_bind_wp (mul_u128_wide_spec sub2 d_red)
    intro scaled_sub2 hs2
    apply dep_bind_wp (diff_u256_signed_spec scaled_base scaled_sub1)
    intro p1 hp1
    rcases p1 with ⟨neg_1, mag_1⟩
    dsimp only at hp1 ⊢
    refine WP.spec_mono (signed_u256_diff_to_rational_spec neg_1 mag_1 true scaled_sub2 d_red) ?_
    intro res hres
    cases res with
    | Err _ => trivial
    | Ok r =>
      refine ⟨hrd_pos, hres.2.1, hres.2.2.1, ?_⟩
      rw [hres.2.2.2]
      have hnum : signedU256Val neg_1 mag_1 + signedU256Val true scaled_sub2 =
          ((b_red.val * rn.val : ℕ) : Int) - ((sub1.val * d_red.val : ℕ) : Int) -
            ((sub2.val * d_red.val : ℕ) : Int) := by
        simp only [signedU256Val, ↓reduceIte] at hp1 ⊢
        have hsb' : u256Val scaled_base = b_red.val * rn.val := hsb
        have hs1' : u256Val scaled_sub1 = sub1.val * d_red.val := hs1
        have hs2' : u256Val scaled_sub2 = sub2.val * d_red.val := hs2
        omega
      rw [hnum]
      push_cast
      have h1 : (rn.val : ℚ) * (g1.val : ℚ) = (rate_num.val : ℚ) := by
        exact_mod_cast (by rw [hrn]; exact Nat.div_mul_cancel hdvd_rn)
      have h2 : (rd.val : ℚ) * (g1.val : ℚ) = (rate_den.val : ℚ) := by
        exact_mod_cast (by rw [hrd]; exact Nat.div_mul_cancel hdvd_rd)
      have h3 : (b_red.val : ℚ) * (g2.val : ℚ) = (base.val : ℚ) := by
        exact_mod_cast (by rw [hbr]; exact Nat.div_mul_cancel hdvd_b)
      have h4 : (d_red.val : ℚ) * (g2.val : ℚ) = (rd.val : ℚ) := by
        exact_mod_cast (by rw [hdr]; exact Nat.div_mul_cancel hdvd_d)
      have hrd_q : (rate_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
      have hdr_q : (d_red.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdr_pos)
      have hg1_q : (g1.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg1_pos)
      have hg2_q : (g2.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg2_pos)
      field_simp [hrd_q, hdr_q]
      have hcross : (b_red.val : ℚ) * (rn.val : ℚ) * (rate_den.val : ℚ) =
          (base.val : ℚ) * (rate_num.val : ℚ) * (d_red.val : ℚ) := by
        calc (b_red.val : ℚ) * (rn.val : ℚ) * (rate_den.val : ℚ)
            = (b_red.val : ℚ) * (rn.val : ℚ) * ((rd.val : ℚ) * (g1.val : ℚ)) := by rw [← h2]
          _ = (b_red.val : ℚ) * ((rn.val : ℚ) * (g1.val : ℚ)) * ((d_red.val : ℚ) * (g2.val : ℚ)) := by
                rw [← h4]; ring
          _ = ((b_red.val : ℚ) * (g2.val : ℚ)) * ((rn.val : ℚ) * (g1.val : ℚ)) * (d_red.val : ℚ) := by
                ring
          _ = (base.val : ℚ) * (rate_num.val : ℚ) * (d_red.val : ℚ) := by rw [h3, h1]
      linarith

/-- Exact rational specification of `normalized_earnings_rational` on `.Ok` outcomes:
    returns the reduced rational
    `reported_earnings + reported_dep - base * (rate_num / rate_den)`. -/
@[step]
theorem normalized_earnings_rational_spec
    (reported_earnings : Std.I128) (reported_dep base rate_num rate_den : Std.U128) :
    normalized_earnings_rational reported_earnings reported_dep base rate_num rate_den ⦃ res =>
      match res with
      | .Ok r =>
        0 < rate_den.val ∧
        0 < r.den.val ∧
        Nat.Coprime r.num.val.natAbs r.den.val ∧
        ratVal r =
          (reported_earnings.val : ℚ) + (reported_dep.val : ℚ) -
            (base.val : ℚ) * ((rate_num.val : ℚ) / (rate_den.val : ℚ))
      | .Err _ => True ⦄ := by
  unfold normalized_earnings_rational
  by_cases hrd0 : rate_den = 0#u128
  · rw [if_pos hrd0]; simp only [WP.spec_ok]
  · rw [if_neg hrd0]
    have hrd_pos : 0 < rate_den.val := by by_contra h; apply hrd0; scalar_tac
    apply dep_bind_wp (gcd_u128_spec rate_num rate_den)
    intro g1 hg1
    have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hrd_pos
    apply dep_bind_wp (Std.U128.div_spec (x := rate_num) (y := g1) (Nat.ne_of_gt hg1_pos))
    intro rn hrn
    apply dep_bind_wp (Std.U128.div_spec (x := rate_den) (y := g1) (Nat.ne_of_gt hg1_pos))
    intro rd hrd
    have hdvd_rn : g1.val ∣ rate_num.val := by rw [hg1]; exact Nat.gcd_dvd_left _ _
    have hdvd_rd : g1.val ∣ rate_den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
    have hrd'_pos : 0 < rd.val := by
      rw [hrd]; exact Nat.div_pos (Nat.le_of_dvd hrd_pos hdvd_rd) hg1_pos
    apply dep_bind_wp (gcd_u128_spec base rd)
    intro g2 hg2
    have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hrd'_pos
    apply dep_bind_wp (Std.U128.div_spec (x := base) (y := g2) (Nat.ne_of_gt hg2_pos))
    intro b_red hbr
    apply dep_bind_wp (Std.U128.div_spec (x := rd) (y := g2) (Nat.ne_of_gt hg2_pos))
    intro d_red hdr
    have hdvd_b : g2.val ∣ base.val := by rw [hg2]; exact Nat.gcd_dvd_left _ _
    have hdvd_d : g2.val ∣ rd.val := by rw [hg2]; exact Nat.gcd_dvd_right _ _
    have hdr_pos : 0 < d_red.val := by
      rw [hdr]; exact Nat.div_pos (Nat.le_of_dvd hrd'_pos hdvd_d) hg2_pos
    apply dep_bind_wp (mul_u128_wide_spec reported_dep d_red)
    intro rep_dep_scaled hrd_sc
    apply dep_bind_wp (mul_u128_wide_spec b_red rn)
    intro norm_dep_scaled hnd_sc
    apply dep_bind_wp (diff_u256_signed_spec rep_dep_scaled norm_dep_scaled)
    intro p1 hp1
    rcases p1 with ⟨dep_neg, dep_mag⟩
    dsimp only at hp1 ⊢
    apply dep_bind_wp (abs_i128_to_u128_spec reported_earnings)
    intro earn_mag hem
    apply dep_bind_wp (mul_u128_wide_spec earn_mag d_red)
    intro earn_scaled hes
    refine WP.spec_mono
      (signed_u256_diff_to_rational_spec dep_neg dep_mag
        (decide (reported_earnings < 0#i128)) earn_scaled d_red) ?_
    intro res hres
    cases res with
    | Err _ => trivial
    | Ok r =>
      refine ⟨hrd_pos, hres.2.1, hres.2.2.1, ?_⟩
      rw [hres.2.2.2]
      have hearn_signed : signedU256Val (decide (reported_earnings < 0#i128)) earn_scaled =
          reported_earnings.val * (d_red.val : Int) := by
        have hes' : u256Val earn_scaled = earn_mag.val * d_red.val := hes
        by_cases hneg : reported_earnings < 0#i128
        · have hlt : reported_earnings.val < 0 := by scalar_tac
          simp only [signedU256Val, hneg, decide_true, ↓reduceIte, hes']
          have hem_int : (earn_mag.val : Int) = -reported_earnings.val := by omega
          push_cast
          rw [hem_int]; ring
        · have hge : 0 ≤ reported_earnings.val := by scalar_tac
          simp only [signedU256Val, hneg, decide_false, Bool.false_eq_true, ↓reduceIte, hes']
          have hem_int : (earn_mag.val : Int) = reported_earnings.val := by omega
          push_cast
          rw [hem_int]
      have hnum : signedU256Val dep_neg dep_mag +
          signedU256Val (decide (reported_earnings < 0#i128)) earn_scaled =
          reported_earnings.val * (d_red.val : Int) +
            ((reported_dep.val * d_red.val : ℕ) : Int) -
            ((b_red.val * rn.val : ℕ) : Int) := by
        have hrd_sc' : u256Val rep_dep_scaled = reported_dep.val * d_red.val := hrd_sc
        have hnd_sc' : u256Val norm_dep_scaled = b_red.val * rn.val := hnd_sc
        rw [hp1, hearn_signed, hrd_sc', hnd_sc']
        omega
      rw [hnum]
      push_cast
      have h1 : (rn.val : ℚ) * (g1.val : ℚ) = (rate_num.val : ℚ) := by
        exact_mod_cast (by rw [hrn]; exact Nat.div_mul_cancel hdvd_rn)
      have h2 : (rd.val : ℚ) * (g1.val : ℚ) = (rate_den.val : ℚ) := by
        exact_mod_cast (by rw [hrd]; exact Nat.div_mul_cancel hdvd_rd)
      have h3 : (b_red.val : ℚ) * (g2.val : ℚ) = (base.val : ℚ) := by
        exact_mod_cast (by rw [hbr]; exact Nat.div_mul_cancel hdvd_b)
      have h4 : (d_red.val : ℚ) * (g2.val : ℚ) = (rd.val : ℚ) := by
        exact_mod_cast (by rw [hdr]; exact Nat.div_mul_cancel hdvd_d)
      have hrd_q : (rate_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
      have hdr_q : (d_red.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdr_pos)
      field_simp [hrd_q, hdr_q]
      have hcross : (b_red.val : ℚ) * (rn.val : ℚ) * (rate_den.val : ℚ) =
          (base.val : ℚ) * (rate_num.val : ℚ) * (d_red.val : ℚ) := by
        calc (b_red.val : ℚ) * (rn.val : ℚ) * (rate_den.val : ℚ)
            = (b_red.val : ℚ) * (rn.val : ℚ) * ((rd.val : ℚ) * (g1.val : ℚ)) := by rw [← h2]
          _ = (b_red.val : ℚ) * ((rn.val : ℚ) * (g1.val : ℚ)) * ((d_red.val : ℚ) * (g2.val : ℚ)) := by
                rw [← h4]; ring
          _ = ((b_red.val : ℚ) * (g2.val : ℚ)) * ((rn.val : ℚ) * (g1.val : ℚ)) * (d_red.val : ℚ) := by
                ring
          _ = (base.val : ℚ) * (rate_num.val : ℚ) * (d_red.val : ℚ) := by rw [h3, h1]
      linarith

/-- Exact integer sum of reported earnings across depreciation periods. -/
def depReportedSum : List KernelDepreciationPeriod → Int
  | [] => 0
  | p :: ps => p.reported_earnings.val + depReportedSum ps

/-- Exact natural-number sum of a `u128` field across depreciation periods. -/
def depNatSum (f : KernelDepreciationPeriod → ℕ) : List KernelDepreciationPeriod → ℕ
  | [] => 0
  | p :: ps => f p + depNatSum f ps

private theorem depReportedSum_take_succ (l : List KernelDepreciationPeriod)
    (k : ℕ) (hk : k < l.length) :
    depReportedSum (l.take (k + 1)) = depReportedSum (l.take k) + l[k].reported_earnings.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depReportedSum]
  | cons x xs ih => simp [depReportedSum, ih]; omega

private theorem depNatSum_take_succ (f : KernelDepreciationPeriod → ℕ)
    (l : List KernelDepreciationPeriod) (k : ℕ) (hk : k < l.length) :
    depNatSum f (l.take (k + 1)) = depNatSum f (l.take k) + f l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = pref
  induction pref with
  | nil => simp [depNatSum]
  | cons x xs ih => simp [depNatSum, ih]; omega

private structure DepLoopInv (periods : List KernelDepreciationPeriod)
    (state : DepreciationLoopState) (idx : ℕ) : Prop where
  idx_le : idx ≤ periods.length
  reported_eq : accVal state.reported_acc = depReportedSum (periods.take idx)
  gross_eq : state.total_gross_plant.val =
    depNatSum (fun p => p.gross_plant_original_cost.val) (periods.take idx)
  wd_eq : state.total_writedown.val =
    depNatSum (fun p => p.surplus_plant_writedown.val) (periods.take idx)
  rep_dep_eq : state.total_reported_dep.val =
    depNatSum (fun p => p.reported_income_depreciation.val) (periods.take idx)
  sur_dep_eq : state.total_surplus_dep.val =
    depNatSum (fun p => p.surplus_charged_depreciation.val) (periods.take idx)
  wd_le_gross : state.total_writedown.val ≤ state.total_gross_plant.val
  periods_valid : ∀ (k : ℕ) (hk : k < idx),
    (periods[k]'(by omega)).surplus_plant_writedown.val ≤
      (periods[k]'(by omega)).gross_plant_original_cost.val

private theorem step_depreciation_state_spec
    (periods : List KernelDepreciationPeriod)
    (state : DepreciationLoopState) (idx : Std.Usize)
    (hinv : DepLoopInv periods state idx.val)
    (hlt : idx.val < periods.length) :
    step_depreciation_state state (periods[idx.val]'hlt) idx ⦃ res =>
      match res with
      | .Ok next => DepLoopInv periods next (idx.val + 1)
      | .Err _ => True ⦄ := by
  unfold step_depreciation_state
  set period := periods[idx.val]'hlt
  by_cases hbad : period.surplus_plant_writedown > period.gross_plant_original_cost
  · rw [if_pos hbad]; simp only [WP.spec_ok]
  · rw [if_neg hbad]
    have hwd_ok : period.surplus_plant_writedown.val ≤ period.gross_plant_original_cost.val := by
      scalar_tac
    apply dep_bind_wp (acc_add_i128_spec state.reported_acc period.reported_earnings)
    intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some reported_acc =>
      dsimp only
      apply dep_bind_wp (dep_u128_checked_add_wp state.total_gross_plant period.gross_plant_original_cost)
      intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some total_gross_plant =>
        dsimp only
        apply dep_bind_wp (dep_u128_checked_add_wp state.total_writedown period.surplus_plant_writedown)
        intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some total_writedown =>
          dsimp only
          apply dep_bind_wp (dep_u128_checked_add_wp state.total_reported_dep period.reported_income_depreciation)
          intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some total_reported_dep =>
            dsimp only
            apply dep_bind_wp (dep_u128_checked_add_wp state.total_surplus_dep period.surplus_charged_depreciation)
            intro o4 ho4
            cases o4 with
            | none => simp only [WP.spec_ok]
            | some total_surplus_dep =>
              simp only [WP.spec_ok]
              have hwd_le_next : total_writedown.val ≤ total_gross_plant.val := by
                have := hinv.wd_le_gross; omega
              refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, hwd_le_next, ?_⟩
              · rw [ho, hinv.reported_eq, depReportedSum_take_succ periods idx.val hlt]
              · rw [ho1, hinv.gross_eq, depNatSum_take_succ _ periods idx.val hlt]
              · rw [ho2, hinv.wd_eq, depNatSum_take_succ _ periods idx.val hlt]
              · rw [ho3, hinv.rep_dep_eq, depNatSum_take_succ _ periods idx.val hlt]
              · rw [ho4, hinv.sur_dep_eq, depNatSum_take_succ _ periods idx.val hlt]
              · intro k hk
                by_cases hki : k < idx.val
                · exact hinv.periods_valid k hki
                · have hkeq : k = idx.val := by omega
                  subst hkeq; exact hwd_ok

private theorem accumulate_depreciation_periods_loop_spec :
    ∀ (rem : ℕ) (periods : Slice KernelDepreciationPeriod)
      (state : DepreciationLoopState) (idx : Std.Usize),
      rem = periods.val.length - idx.val →
      DepLoopInv periods.val state idx.val →
      accumulate_depreciation_periods_loop periods state idx ⦃ res =>
        match res with
        | .Ok final_state => DepLoopInv periods.val final_state periods.val.length
        | .Err _ => True ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro periods state idx hrem hinv
    have hidx_eq : idx.val = periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_depreciation_periods_loop
    rw [loop]
    have hbody :
        accumulate_depreciation_periods_loop.body periods state idx ⦃ cf =>
          cf = done (core.result.Result.Ok state) ⦄ := by
      unfold accumulate_depreciation_periods_loop.body
      have hnotlt : ¬ (idx < Slice.len periods) := by
        intro hlt
        have : idx.val < periods.val.length := by simpa [UScalar.lt_equiv, Slice.len] using hlt
        omega
      rw [if_neg hnotlt]; simp only [WP.spec_ok]
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq, hcf_prop]
    simp only [WP.spec_ok]
    simpa [hidx_eq] using hinv
  | succ rem' ih =>
    intro periods state idx hrem hinv
    have hlt : idx.val < periods.val.length := by have := hinv.idx_le; omega
    unfold accumulate_depreciation_periods_loop
    rw [loop]
    have hbody :
        accumulate_depreciation_periods_loop.body periods state idx ⦃ cf =>
          match cf with
          | cont (next_state, next_idx) =>
            next_idx.val = idx.val + 1 ∧
            DepLoopInv periods.val next_state next_idx.val
          | done res =>
            match res with
            | .Ok final_state => DepLoopInv periods.val final_state periods.val.length
            | .Err _ => True ⦄ := by
      unfold accumulate_depreciation_periods_loop.body
      have hlt_u : idx < Slice.len periods := by
        simpa [UScalar.lt_equiv, Slice.len] using hlt
      rw [if_pos hlt_u]
      apply dep_bind_wp (Slice.index_usize_spec periods idx (by scalar_tac))
      intro kdp hkdp
      have hkdp' : kdp = periods.val[idx.val]'hlt := by simpa using hkdp
      rw [hkdp']
      apply dep_bind_wp (step_depreciation_state_spec periods.val state idx hinv hlt)
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok next_state =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have hlen_max : periods.val.length ≤ Usize.max := periods.property
        apply dep_bind_wp (Std.Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
        intro idx1 hidx1
        simp only [WP.spec_ok]
        have h1u : (1#usize : Std.Usize).val = 1 := by scalar_tac
        have hidx1' : idx1.val = idx.val + 1 := by omega
        exact ⟨hidx1', by simpa [hidx1'] using hr⟩
    obtain ⟨cf, hcf_eq, hcf_prop⟩ := WP.spec_imp_exists hbody
    dsimp only
    rw [hcf_eq]
    cases cf with
    | done res =>
      simp only [WP.spec_ok]
      exact hcf_prop
    | cont next =>
      rcases next with ⟨next_state, next_idx⟩
      rcases hcf_prop with ⟨hidx_step, hinv_next⟩
      dsimp only
      exact ih periods next_state next_idx (by omega) hinv_next

private theorem scale_u128_by_ratio_coprime (amount weight_num weight_den : Std.U128) :
    scale_u128_by_ratio amount weight_num weight_den ⦃ res =>
      match res with
      | .Ok r =>
        0 < weight_den.val ∧ 0 < r.den.val ∧
        Nat.Coprime r.num.val r.den.val ∧
        ratU128Q r = (amount.val : ℚ) * ((weight_num.val : ℚ) / (weight_den.val : ℚ))
      | .Err _ => True ⦄ := by
  have hval := scale_u128_by_ratio_spec amount weight_num weight_den
  have hcop : scale_u128_by_ratio amount weight_num weight_den ⦃ res =>
      match res with
      | .Ok r => Nat.Coprime r.num.val r.den.val
      | .Err _ => True ⦄ := by
    unfold scale_u128_by_ratio
    by_cases hwd0 : weight_den = 0#u128
    · rw [if_pos hwd0]; simp only [WP.spec_ok]
    · rw [if_neg hwd0]
      have hwd_pos : 0 < weight_den.val := by by_contra h; apply hwd0; scalar_tac
      by_cases ha0 : amount = 0#u128
      · rw [if_pos ha0]; simp only [WP.spec_ok]; decide
      · rw [if_neg ha0]
        by_cases hwn0 : weight_num = 0#u128
        · rw [if_pos hwn0]; simp only [WP.spec_ok]; decide
        · rw [if_neg hwn0]
          apply dep_bind_wp (gcd_u128_spec weight_num weight_den)
          intro g1 hg1
          have hg1_pos : 0 < g1.val := by rw [hg1]; exact Nat.gcd_pos_of_pos_right _ hwd_pos
          apply dep_bind_wp (Std.U128.div_spec (x := weight_num) (y := g1) (Nat.ne_of_gt hg1_pos))
          intro wn _
          apply dep_bind_wp (Std.U128.div_spec (x := weight_den) (y := g1) (Nat.ne_of_gt hg1_pos))
          intro wd hwd
          have hdvd_wd : g1.val ∣ weight_den.val := by rw [hg1]; exact Nat.gcd_dvd_right _ _
          have hwd'_pos : 0 < wd.val := by
            rw [hwd]; exact Nat.div_pos (Nat.le_of_dvd hwd_pos hdvd_wd) hg1_pos
          apply dep_bind_wp (gcd_u128_spec amount wd)
          intro g2 hg2
          have hg2_pos : 0 < g2.val := by rw [hg2]; exact Nat.gcd_pos_of_pos_right _ hwd'_pos
          apply dep_bind_wp (Std.U128.div_spec (x := amount) (y := g2) (Nat.ne_of_gt hg2_pos))
          intro a_red _
          apply dep_bind_wp (Std.U128.div_spec (x := wd) (y := g2) (Nat.ne_of_gt hg2_pos))
          intro d_red _
          have hmul_wp : lift (U128.checked_mul a_red wn) ⦃ o =>
              match o with | some z => z.val = a_red.val * wn.val | none => True ⦄ := by
            have h := U128.checked_mul_bv_spec a_red wn
            simp only [lift, WP.spec_ok]
            cases hm : U128.checked_mul a_red wn with
            | none => trivial
            | some z => rw [hm] at h; exact h.2.1
          apply dep_bind_wp hmul_wp
          intro o _
          cases o with
          | none => simp only [WP.spec_ok]
          | some num =>
            dsimp only
            apply dep_bind_wp (reduce_rational_u128_spec num d_red)
            intro r hr
            cases r with
            | Err _ => simp only [WP.spec_ok]
            | Ok r1 => simp only [WP.spec_ok]; exact hr.2.2.2
  obtain ⟨res, hres_eq, hval_p⟩ := WP.spec_imp_exists hval
  rw [hres_eq, WP.spec_ok] at hcop ⊢
  cases res with
  | Err _ => trivial
  | Ok r =>
    refine ⟨hval_p.1, hval_p.2.1, hcop, ?_⟩
    rw [hval_p.2.2]; ring

/-- Complete postcondition for `evaluate_depreciation_normalization` on `.Ok` outcomes. -/
def DepreciationPost (periods : List KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128)
    (res : core.result.Result KernelDepreciationAudit DepreciationKernelError) : Prop :=
  match res with
  | .Ok out =>
    0 < periods.length ∧
    periods.length ≤ 256 ∧
    0 < rate_num.val ∧
    0 < rate_den.val ∧
    rate_num.val ≤ rate_den.val ∧
    (∀ (k : ℕ) (hk : k < periods.length),
      periods[k].surplus_plant_writedown.val ≤ periods[k].gross_plant_original_cost.val) ∧
    out.period_count.val = periods.length ∧
    out.normalized_rate_num = rate_num ∧
    out.normalized_rate_den = rate_den ∧
    out.total_reported_earnings.val = depReportedSum periods ∧
    out.total_gross_plant_original_cost.val =
      depNatSum (fun p => p.gross_plant_original_cost.val) periods ∧
    out.total_surplus_plant_writedown.val =
      depNatSum (fun p => p.surplus_plant_writedown.val) periods ∧
    out.total_surplus_plant_writedown.val ≤ out.total_gross_plant_original_cost.val ∧
    out.total_carrying_plant_base.val =
      out.total_gross_plant_original_cost.val - out.total_surplus_plant_writedown.val ∧
    out.total_reported_income_depreciation.val =
      depNatSum (fun p => p.reported_income_depreciation.val) periods ∧
    out.total_surplus_charged_depreciation.val =
      depNatSum (fun p => p.surplus_charged_depreciation.val) periods ∧
    (0 < out.total_normalized_depreciation.den.val ∧
      Nat.Coprime out.total_normalized_depreciation.num.val
        out.total_normalized_depreciation.den.val ∧
      ratU128Q out.total_normalized_depreciation =
        (out.total_gross_plant_original_cost.val : ℚ) *
          ((rate_num.val : ℚ) / (rate_den.val : ℚ))) ∧
    (0 < out.total_writedown_relief.den.val ∧
      Nat.Coprime out.total_writedown_relief.num.val
        out.total_writedown_relief.den.val ∧
      ratU128Q out.total_writedown_relief =
        (out.total_surplus_plant_writedown.val : ℚ) *
          ((rate_num.val : ℚ) / (rate_den.val : ℚ))) ∧
    (0 < out.total_residual_rate_deficiency.den.val ∧
      Nat.Coprime out.total_residual_rate_deficiency.num.val.natAbs
        out.total_residual_rate_deficiency.den.val ∧
      ratVal out.total_residual_rate_deficiency =
        (out.total_carrying_plant_base.val : ℚ) *
          ((rate_num.val : ℚ) / (rate_den.val : ℚ)) -
          (out.total_reported_income_depreciation.val : ℚ) -
          (out.total_surplus_charged_depreciation.val : ℚ)) ∧
    (0 < out.total_earnings_overstatement.den.val ∧
      Nat.Coprime out.total_earnings_overstatement.num.val.natAbs
        out.total_earnings_overstatement.den.val ∧
      ratVal out.total_earnings_overstatement =
        (out.total_gross_plant_original_cost.val : ℚ) *
          ((rate_num.val : ℚ) / (rate_den.val : ℚ)) -
          (out.total_reported_income_depreciation.val : ℚ)) ∧
    (0 < out.total_normalized_earnings.den.val ∧
      Nat.Coprime out.total_normalized_earnings.num.val.natAbs
        out.total_normalized_earnings.den.val ∧
      ratVal out.total_normalized_earnings =
        (out.total_reported_earnings.val : ℚ) +
          (out.total_reported_income_depreciation.val : ℚ) -
          (out.total_gross_plant_original_cost.val : ℚ) *
            ((rate_num.val : ℚ) / (rate_den.val : ℚ))) ∧
    (out.any_writedown_artifice = true ↔ 0 < out.total_surplus_plant_writedown.val) ∧
    (out.any_surplus_depreciation_bypass = true ↔
      0 < out.total_surplus_charged_depreciation.val)
  | .Err _ => True

/-- `evaluate_depreciation_normalization` aggregates multi-period plant,
    write-down, and depreciation flows and computes exact reduced rational
    normalized depreciation, write-down relief, residual rate deficiency,
    earnings overstatement, normalized earnings, and artifice flags on every
    `.Ok` outcome (Graham and Dodd, Ch. 34, pp. 453-471). -/
@[step]
theorem evaluate_depreciation_normalization_spec
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) :
    evaluate_depreciation_normalization periods rate_num rate_den ⦃ res =>
      DepreciationPost periods.val rate_num rate_den res ⦄ := by
  unfold evaluate_depreciation_normalization
  have his_empty : core.slice.Slice.is_empty periods ⦃ b => b = decide (periods.val.length = 0) ⦄ := by
    simp only [core.slice.Slice.is_empty, WP.spec_ok]
  apply dep_bind_wp his_empty
  intro b hb
  by_cases hne : b
  · rw [if_pos hne]; simp only [WP.spec_ok, DepreciationPost]
  · rw [if_neg hne]
    have hlen_pos : 0 < periods.val.length := by
      rw [hb] at hne
      have : periods.val.length ≠ 0 := by simpa using hne
      omega
    by_cases htoo : Slice.len periods > MAX_DEPRECIATION_PERIODS
    · rw [if_pos htoo]; simp only [WP.spec_ok, DepreciationPost]
    · rw [if_neg htoo]
      have hlen_le : periods.val.length ≤ 256 := by
        have hmax : (MAX_DEPRECIATION_PERIODS : Std.Usize).val = 256 := by
          unfold MAX_DEPRECIATION_PERIODS; scalar_tac
        have hle : (Slice.len periods).val ≤ (MAX_DEPRECIATION_PERIODS : Std.Usize).val := by
          scalar_tac
        simpa [Slice.len, hmax] using hle
      by_cases hrn0 : rate_num = 0#u128
      · rw [if_pos hrn0]; simp only [WP.spec_ok, DepreciationPost]
      · rw [if_neg hrn0]
        have hrn_pos : 0 < rate_num.val := by by_contra h; apply hrn0; scalar_tac
        by_cases hrd0 : rate_den = 0#u128
        · rw [if_pos hrd0]; simp only [WP.spec_ok, DepreciationPost]
        · rw [if_neg hrd0]
          have hrd_pos : 0 < rate_den.val := by by_contra h; apply hrd0; scalar_tac
          by_cases hgt : rate_num > rate_den
          · rw [if_pos hgt]; simp only [WP.spec_ok, DepreciationPost]
          · rw [if_neg hgt]
            have hr_le : rate_num.val ≤ rate_den.val := by scalar_tac
            have hinit : DepLoopInv periods.val
                { reported_acc := SignedAcc256.ZERO,
                  total_gross_plant := 0#u128,
                  total_writedown := 0#u128,
                  total_reported_dep := 0#u128,
                  total_surplus_dep := 0#u128 } 0 := by
              refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by scalar_tac, fun _ hk => by omega⟩
              · simpa [depReportedSum] using accVal_zero
              · simp [depNatSum]
              · simp [depNatSum]
              · simp [depNatSum]
              · simp [depNatSum]
            have hacc : accumulate_depreciation_periods periods ⦃ res =>
                match res with
                | .Ok final_state => DepLoopInv periods.val final_state periods.val.length
                | .Err _ => True ⦄ := by
              unfold accumulate_depreciation_periods
              exact accumulate_depreciation_periods_loop_spec periods.val.length periods _ 0#usize
                (by scalar_tac) hinit
            apply dep_bind_wp hacc
            intro r hr
            cases r with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok, WP.spec_ok, DepreciationPost]
            | Ok st =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              apply dep_bind_wp (acc_to_i128_spec st.reported_acc)
              intro o ho
              cases o with
              | none => simp only [WP.spec_ok, DepreciationPost]
              | some total_reported_earnings =>
                dsimp only
                apply dep_bind_wp (Std.U128.sub_spec (x := st.total_gross_plant)
                  (y := st.total_writedown) hr.wd_le_gross)
                intro total_carrying_plant_base hcarry
                apply dep_bind_wp (scale_u128_by_ratio_coprime st.total_gross_plant rate_num rate_den)
                intro r1 hr1
                cases r1 with
                | Err _ => simp only [WP.spec_ok, DepreciationPost]
                | Ok total_normalized_depreciation =>
                  dsimp only
                  apply dep_bind_wp (scale_u128_by_ratio_coprime st.total_writedown rate_num rate_den)
                  intro r2 hr2
                  cases r2 with
                  | Err _ => simp only [WP.spec_ok, DepreciationPost]
                  | Ok total_writedown_relief =>
                    dsimp only
                    apply dep_bind_wp (scaled_u128_sub_two_u128_spec total_carrying_plant_base
                      rate_num rate_den st.total_reported_dep st.total_surplus_dep)
                    intro r3 hr3
                    cases r3 with
                    | Err _ =>
                      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                        bind_tc_ok, WP.spec_ok, DepreciationPost]
                    | Ok residual =>
                      simp only [bind_tc_ok]
                      apply dep_bind_wp (scaled_u128_sub_two_u128_spec st.total_gross_plant
                        rate_num rate_den st.total_reported_dep 0#u128)
                      intro r4 hr4
                      cases r4 with
                      | Err _ =>
                        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                          bind_tc_ok, WP.spec_ok, DepreciationPost]
                      | Ok overstatement =>
                        simp only [bind_tc_ok]
                        apply dep_bind_wp (normalized_earnings_rational_spec total_reported_earnings
                          st.total_reported_dep st.total_gross_plant rate_num rate_den)
                        intro r5 hr5
                        cases r5 with
                        | Err _ =>
                          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                            bind_tc_ok, WP.spec_ok, DepreciationPost]
                        | Ok norm_earnings =>
                          simp only [bind_tc_ok, WP.spec_ok, DepreciationPost]
                          have hrep_eq : total_reported_earnings.val = depReportedSum periods.val := by
                            have := hr.reported_eq; rw [List.take_length] at this; omega
                          have hgross_eq : st.total_gross_plant.val =
                              depNatSum (fun p => p.gross_plant_original_cost.val) periods.val := by
                            have := hr.gross_eq; rwa [List.take_length] at this
                          have hwd_eq : st.total_writedown.val =
                              depNatSum (fun p => p.surplus_plant_writedown.val) periods.val := by
                            have := hr.wd_eq; rwa [List.take_length] at this
                          have hrepdep_eq : st.total_reported_dep.val =
                              depNatSum (fun p => p.reported_income_depreciation.val) periods.val := by
                            have := hr.rep_dep_eq; rwa [List.take_length] at this
                          have hsurdep_eq : st.total_surplus_dep.val =
                              depNatSum (fun p => p.surplus_charged_depreciation.val) periods.val := by
                            have := hr.sur_dep_eq; rwa [List.take_length] at this
                          have hover_q : ratVal overstatement =
                              (st.total_gross_plant.val : ℚ) *
                                ((rate_num.val : ℚ) / (rate_den.val : ℚ)) -
                                (st.total_reported_dep.val : ℚ) := by
                            rw [hr4.2.2.2]
                            have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
                            simp [h0u]
                          have hwd_flag : decide (st.total_writedown > 0#u128) = true ↔
                              0 < st.total_writedown.val := by
                            have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
                            simp [UScalar.lt_equiv, h0u]
                          have hsur_flag : decide (st.total_surplus_dep > 0#u128) = true ↔
                              0 < st.total_surplus_dep.val := by
                            have h0u : (0#u128 : Std.U128).val = 0 := by scalar_tac
                            simp [UScalar.lt_equiv, h0u]
                          exact ⟨hlen_pos, hlen_le, hrn_pos, hrd_pos, hr_le, hr.periods_valid,
                            rfl, trivial, trivial, hrep_eq, hgross_eq, hwd_eq, hr.wd_le_gross,
                            hcarry.1, hrepdep_eq, hsurdep_eq,
                            ⟨hr1.2.1, hr1.2.2.1, hr1.2.2.2⟩,
                            ⟨hr2.2.1, hr2.2.2.1, hr2.2.2.2⟩,
                            ⟨hr3.2.1, hr3.2.2.1, hr3.2.2.2⟩,
                            ⟨hr4.2.1, hr4.2.2.1, hover_q⟩,
                            ⟨hr5.2.1, hr5.2.2.1, hr5.2.2.2⟩,
                            hwd_flag, hsur_flag⟩

/-- **Three-way depreciation overstatement decomposition (Ch. 34, pp. 453-471)**:
    on any `.Ok` outcome, total earnings overstatement decomposes identically
    into write-down relief plus surplus-charged depreciation plus residual rate
    deficiency. -/
theorem depreciation_three_way_decomposition
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) (out : KernelDepreciationAudit)
    (hres : evaluate_depreciation_normalization periods rate_num rate_den = ok (.Ok out)) :
    ratVal out.total_earnings_overstatement =
      ratU128Q out.total_writedown_relief +
        (out.total_surplus_charged_depreciation.val : ℚ) +
        ratVal out.total_residual_rate_deficiency := by
  have hspec := evaluate_depreciation_normalization_spec periods rate_num rate_den
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwd_le, hcarry, _, _,
    _, ⟨_, _, hwd_rel⟩, ⟨_, _, hres_def⟩, ⟨_, _, hover⟩, _, _, _⟩
  rw [hover, hwd_rel, hres_def]
  have hcarry_q : (out.total_carrying_plant_base.val : ℚ) =
      (out.total_gross_plant_original_cost.val : ℚ) -
        (out.total_surplus_plant_writedown.val : ℚ) := by
    rw [hcarry, Nat.cast_sub hwd_le]
  rw [hcarry_q]
  ring

/-- **Depreciation earnings conservation (Ch. 34, pp. 453-471)**: on any `.Ok`
    outcome, pre-depreciation earnings are conserved identically:
    `normalized_earnings + normalized_depreciation = reported_earnings + reported_income_depreciation`. -/
theorem depreciation_earnings_conservation
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) (out : KernelDepreciationAudit)
    (hres : evaluate_depreciation_normalization periods rate_num rate_den = ok (.Ok out)) :
    ratVal out.total_normalized_earnings + ratU128Q out.total_normalized_depreciation =
      (out.total_reported_earnings.val : ℚ) +
        (out.total_reported_income_depreciation.val : ℚ) := by
  have hspec := evaluate_depreciation_normalization_spec periods rate_num rate_den
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, hnorm_dep⟩, _, _, _, ⟨_, _, hnorm_earn⟩, _, _⟩
  rw [hnorm_earn, hnorm_dep]
  ring

/-- **American Locomotive write-down artifice theorem (Ch. 34, pp. 453-456)**:
    on any `.Ok` outcome where management applies the exact normalized rate to
    the written-down carrying base (`reported_dep = carrying_base * r`) and
    charges no depreciation to surplus, earnings overstatement equals exactly
    the write-down relief `total_writedown * r`, which is non-negative and
    strictly positive iff `total_surplus_plant_writedown > 0`. -/
theorem depreciation_writedown_artifice_overstatement
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) (out : KernelDepreciationAudit)
    (hres : evaluate_depreciation_normalization periods rate_num rate_den = ok (.Ok out))
    (hcarry_rate : (out.total_reported_income_depreciation.val : ℚ) =
      (out.total_carrying_plant_base.val : ℚ) *
        ((rate_num.val : ℚ) / (rate_den.val : ℚ)))
    (hno_surplus : out.total_surplus_charged_depreciation.val = 0) :
    ratVal out.total_earnings_overstatement = ratU128Q out.total_writedown_relief ∧
    0 ≤ ratVal out.total_earnings_overstatement ∧
    (0 < ratVal out.total_earnings_overstatement ↔
      0 < out.total_surplus_plant_writedown.val) := by
  have hspec := evaluate_depreciation_normalization_spec periods rate_num rate_den
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, hrn_pos, hrd_pos, _, _, _, _, _, _, _, _, hwd_le, hcarry, _, _,
    _, ⟨_, _, hwd_rel⟩, ⟨_, _, hres_def⟩, ⟨_, _, hover⟩, _, _, _⟩
  have hdecomp := depreciation_three_way_decomposition periods rate_num rate_den out hres
  have hres0 : ratVal out.total_residual_rate_deficiency = 0 := by
    rw [hres_def, hcarry_rate, hno_surplus]; simp
  have heq : ratVal out.total_earnings_overstatement = ratU128Q out.total_writedown_relief := by
    rw [hdecomp, hres0, hno_surplus]; simp
  have hr_pos : (0 : ℚ) < (rate_num.val : ℚ) / (rate_den.val : ℚ) :=
    div_pos (by exact_mod_cast hrn_pos) (by exact_mod_cast hrd_pos)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, hwd_rel]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hr_pos)
  · rw [heq, hwd_rel]
    constructor
    · intro h
      have hwd_q : (0 : ℚ) < (out.total_surplus_plant_writedown.val : ℚ) :=
        pos_of_mul_pos_left h (le_of_lt hr_pos)
      exact_mod_cast hwd_q
    · intro h
      exact mul_pos (by exact_mod_cast h) hr_pos

/-- **Hall Printing surplus-charged depreciation bypass theorem (Ch. 34, pp. 466-467)**:
    on any `.Ok` outcome with zero plant write-downs where combined income-account
    and surplus-account depreciation equals the normalized requirement, earnings
    overstatement equals exactly the surplus-charged depreciation bypass. -/
theorem depreciation_hall_printing_surplus_bypass
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) (out : KernelDepreciationAudit)
    (hres : evaluate_depreciation_normalization periods rate_num rate_den = ok (.Ok out))
    (hno_wd : out.total_surplus_plant_writedown.val = 0)
    (hfull_charge : (out.total_reported_income_depreciation.val : ℚ) +
      (out.total_surplus_charged_depreciation.val : ℚ) =
      (out.total_gross_plant_original_cost.val : ℚ) *
        ((rate_num.val : ℚ) / (rate_den.val : ℚ))) :
    ratVal out.total_earnings_overstatement =
      (out.total_surplus_charged_depreciation.val : ℚ) ∧
    ratVal out.total_normalized_earnings =
      (out.total_reported_earnings.val : ℚ) -
        (out.total_surplus_charged_depreciation.val : ℚ) ∧
    ratU128Q out.total_writedown_relief = 0 ∧
    ratVal out.total_residual_rate_deficiency = 0 := by
  have hspec := evaluate_depreciation_normalization_spec periods rate_num rate_den
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcarry, _, _,
    _, ⟨_, _, hwd_rel⟩, ⟨_, _, hres_def⟩, ⟨_, _, hover⟩, ⟨_, _, hnorm_earn⟩, _, _⟩
  have hcarry_eq : out.total_carrying_plant_base.val = out.total_gross_plant_original_cost.val := by
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hover]; linarith
  · rw [hnorm_earn]; linarith
  · rw [hwd_rel, hno_wd]; simp
  · rw [hres_def, hcarry_eq]; linarith

/-- **Depreciation rate monotonicity (Ch. 34, pp. 453-471)**: across two `.Ok`
    evaluations on the same periods with `r1 ≤ r2`, the higher normalized rate
    produces weakly higher normalized depreciation and weakly lower normalized
    earnings. -/
theorem depreciation_rate_monotonicity
    (periods : Slice KernelDepreciationPeriod)
    (rn1 rd1 rn2 rd2 : Std.U128)
    (out1 out2 : KernelDepreciationAudit)
    (hres1 : evaluate_depreciation_normalization periods rn1 rd1 = ok (.Ok out1))
    (hres2 : evaluate_depreciation_normalization periods rn2 rd2 = ok (.Ok out2))
    (hr_le : (rn1.val : ℚ) / (rd1.val : ℚ) ≤ (rn2.val : ℚ) / (rd2.val : ℚ)) :
    ratU128Q out1.total_normalized_depreciation ≤ ratU128Q out2.total_normalized_depreciation ∧
    ratVal out2.total_normalized_earnings ≤ ratVal out1.total_normalized_earnings := by
  have h1 := evaluate_depreciation_normalization_spec periods rn1 rd1
  rw [hres1, WP.spec_ok] at h1
  rcases h1 with ⟨_, _, _, _, _, _, _, _, _, hrep1, hgross1, _, _, _, hrepdep1, _,
    ⟨_, _, hnd1⟩, _, _, _, ⟨_, _, hne1⟩, _, _⟩
  have h2 := evaluate_depreciation_normalization_spec periods rn2 rd2
  rw [hres2, WP.spec_ok] at h2
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, hrep2, hgross2, _, _, _, hrepdep2, _,
    ⟨_, _, hnd2⟩, _, _, _, ⟨_, _, hne2⟩, _, _⟩
  have hg_eq : out1.total_gross_plant_original_cost.val =
      out2.total_gross_plant_original_cost.val := by omega
  have hr_eq : out1.total_reported_earnings.val = out2.total_reported_earnings.val := by omega
  have hrd_eq : out1.total_reported_income_depreciation.val =
      out2.total_reported_income_depreciation.val := by omega
  have hmul_le : (out1.total_gross_plant_original_cost.val : ℚ) *
      ((rn1.val : ℚ) / (rd1.val : ℚ)) ≤
      (out1.total_gross_plant_original_cost.val : ℚ) *
        ((rn2.val : ℚ) / (rd2.val : ℚ)) :=
    mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)
  constructor
  · rw [hnd1, hnd2, ← hg_eq]; exact hmul_le
  · rw [hne1, hne2, ← hg_eq, ← hr_eq, ← hrd_eq]; linarith

/-- **Zero-distortion exact match (Ch. 34)**: on any `.Ok` outcome with zero
    plant write-downs, zero surplus-charged depreciation, and income-account
    depreciation matching `gross_plant * r`, earnings overstatement is `0` and
    normalized earnings equal reported earnings identically. -/
theorem depreciation_zero_distortion_exact_match
    (periods : Slice KernelDepreciationPeriod)
    (rate_num rate_den : Std.U128) (out : KernelDepreciationAudit)
    (hres : evaluate_depreciation_normalization periods rate_num rate_den = ok (.Ok out))
    (hno_wd : out.total_surplus_plant_writedown.val = 0)
    (hno_surplus : out.total_surplus_charged_depreciation.val = 0)
    (hmatch : (out.total_reported_income_depreciation.val : ℚ) =
      (out.total_gross_plant_original_cost.val : ℚ) *
        ((rate_num.val : ℚ) / (rate_den.val : ℚ))) :
    ratVal out.total_earnings_overstatement = 0 ∧
    ratVal out.total_normalized_earnings = (out.total_reported_earnings.val : ℚ) ∧
    out.any_writedown_artifice = false ∧
    out.any_surplus_depreciation_bypass = false := by
  have hspec := evaluate_depreciation_normalization_spec periods rate_num rate_den
  rw [hres, WP.spec_ok] at hspec
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, ⟨_, _, hover⟩, ⟨_, _, hnorm_earn⟩, hwd_flag, hsur_flag⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hover, hmatch]; ring
  · rw [hnorm_earn, hmatch]; ring
  · cases h : out.any_writedown_artifice with
    | false => rfl
    | true => have := hwd_flag.mp h; omega
  · cases h : out.any_surplus_depreciation_bypass with
    | false => rfl
    | true => have := hsur_flag.mp h; omega

end SecurityAnalysis
