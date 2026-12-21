/-
  Machine-checked proofs of Ch. 32 bond discount and debt-expense amortization
  restatement, earnings-interest conservation, surplus write-off artifice,
  interest-coverage illusion, par/premium laws, and proceeds/term monotonicity
  (Graham and Dodd, Security Analysis, Ch. 32, pp. 433-434: Associated Gas and
  Electric Company 1932 $5,892,000 surplus write-off; NYSE and SEC prohibition).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings
import SecurityAnalysis.Participating
import SecurityAnalysis.LeaseCoverage

open Aeneas Aeneas.Std Result ControlFlow
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.lease_coverage
open SecurityAnalysis.Generated.debt_discount

namespace SecurityAnalysis

private theorem dd_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem dd_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem dd_u128_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | some c => c.val = a.val + b.val
      | none => True ⦄ := by
  have h := U128.checked_add_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_add a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem dd_u128_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | some c => c.val = a.val * b.val
      | none => True ⦄ := by
  have h := U128.checked_mul_bv_spec a b
  simp only [lift, WP.spec_ok]
  cases hm : U128.checked_mul a b with
  | none => trivial
  | some c => rw [hm] at h; exact h.2.1

private theorem dd_u128_div_wp (x y : Std.U128) (hy : 0 < y.val) :
    x / y ⦃ z => z.val = x.val / y.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec x (Nat.ne_of_gt hy)
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem dd_u128_rem_wp (x y : Std.U128) (hy : 0 < y.val) :
    x % y ⦃ z => z.val = x.val % y.val ⦄ :=
  UScalar.rem_spec x (Nat.ne_of_gt hy)

/-- Signed rational value `(is_neg ? -mag : +mag)`. -/
def signedMagQ (mag : Nat) (is_neg : Bool) : ℚ :=
  if is_neg then -(mag : ℚ) else (mag : ℚ)

private theorem signedMagQ_zero (is_neg : Bool) : signedMagQ 0 is_neg = 0 := by
  cases is_neg <;> simp [signedMagQ]

private theorem signedMagQ_of_i128 (x : Std.I128) :
    signedMagQ x.val.natAbs (decide (x < 0#i128)) = (x.val : ℚ) := by
  by_cases hlt : x < 0#i128
  · have hx_neg : x.val < 0 := by scalar_tac
    have hdec : decide (x < 0#i128) = true := decide_eq_true hlt
    rw [hdec]; unfold signedMagQ; simp only [↓reduceIte]
    have hnat : (x.val.natAbs : Int) = -x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = -(x.val : ℚ) := by rw [hnat]; push_cast; rfl
    rw [Int.cast_natCast] at hq
    linarith
  · have hx_nn : 0 ≤ x.val := by scalar_tac
    have hdec : decide (x < 0#i128) = false := decide_eq_false hlt
    rw [hdec]; unfold signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnat : (x.val.natAbs : Int) = x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = (x.val : ℚ) := by rw [hnat]
    simpa [Int.cast_natCast] using hq

private theorem signedMagQ_neg_i128 (x : Std.I128) :
    signedMagQ x.val.natAbs (decide (x > 0#i128)) = -(x.val : ℚ) := by
  by_cases hgt : x > 0#i128
  · have hx_pos : 0 < x.val := by scalar_tac
    have hdec : decide (x > 0#i128) = true := decide_eq_true hgt
    rw [hdec]; unfold signedMagQ; simp only [↓reduceIte]
    have hnat : (x.val.natAbs : Int) = x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = (x.val : ℚ) := by rw [hnat]
    rw [Int.cast_natCast] at hq
    linarith
  · have hx_le : x.val ≤ 0 := by scalar_tac
    have hdec : decide (x > 0#i128) = false := decide_eq_false hgt
    rw [hdec]; unfold signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnat : (x.val.natAbs : Int) = -x.val := by omega
    have hq : ((x.val.natAbs : Int) : ℚ) = -(x.val : ℚ) := by rw [hnat]; push_cast; rfl
    simpa [Int.cast_natCast] using hq

private theorem reduce_signed_mag_ratio_spec (mag : Std.U128) (is_neg : Bool) (den : Std.U128) :
    reduce_signed_mag_ratio mag is_neg den ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < den.val ∧ 0 < r.den.val ∧
          Nat.Coprime r.num.val.natAbs r.den.val ∧
          ratVal r = signedMagQ mag.val is_neg / (den.val : ℚ) ⦄ := by
  unfold reduce_signed_mag_ratio
  by_cases hd0 : den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hden_pos : 0 < den.val := by
      by_contra hle; exact hd0 (by scalar_tac)
    by_cases hm0 : mag = 0#u128
    · simp only [hm0, ↓reduceIte, WP.spec_ok]
      have hm_val : mag.val = 0 := by rw [hm0]; rfl
      refine ⟨hden_pos, by decide, by decide, ?_⟩
      simp [ratVal, signedMagQ_zero]
    · simp only [hm0, ↓reduceIte]
      have hm_pos : 0 < mag.val := by
        by_contra hle; exact hm0 (by scalar_tac)
      step as ⟨g, hg⟩
      have hg_pos : 0 < g.val := by
        rw [hg]; exact Nat.gcd_pos_of_pos_right mag.val hden_pos
      have hg_ne0 : g ≠ 0#u128 := by
        intro h0; have : g.val = 0 := by rw [h0]; rfl
        omega
      step as ⟨red_mag, hrm⟩
      step as ⟨red_den, hrd⟩
      have hrm_eq : red_mag.val = mag.val / Nat.gcd mag.val den.val := by rw [hrm, hg]
      have hrd_eq : red_den.val = den.val / Nat.gcd mag.val den.val := by rw [hrd, hg]
      have hg_dvd_m : Nat.gcd mag.val den.val ∣ mag.val := Nat.gcd_dvd_left _ _
      have hg_dvd_d : Nat.gcd mag.val den.val ∣ den.val := Nat.gcd_dvd_right _ _
      have hrd_pos : 0 < red_den.val := by
        rw [hrd_eq]
        exact Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_d) (Nat.gcd_pos_of_pos_right _ hden_pos)
      have hcop_nat : Nat.Coprime red_mag.val red_den.val := by
        rw [hrm_eq, hrd_eq]
        exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hden_pos)
      have hmul_m : red_mag.val * Nat.gcd mag.val den.val = mag.val := by
        rw [hrm_eq]; exact Nat.div_mul_cancel hg_dvd_m
      have hmul_d : red_den.val * Nat.gcd mag.val den.val = den.val := by
        rw [hrd_eq]; exact Nat.div_mul_cancel hg_dvd_d
      have hratio_nat : (red_mag.val : ℚ) / (red_den.val : ℚ) = (mag.val : ℚ) / (den.val : ℚ) := by
        have h1 : (red_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
        have h2 : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
        rw [div_eq_div_iff h1 h2]
        have hcross : red_mag.val * den.val = mag.val * red_den.val := by
          calc
            red_mag.val * den.val
                = red_mag.val * (red_den.val * Nat.gcd mag.val den.val) := by rw [hmul_d]
            _ = (red_mag.val * Nat.gcd mag.val den.val) * red_den.val := by ring
            _ = mag.val * red_den.val := by rw [hmul_m]
        exact_mod_cast hcross
      by_cases hneg : is_neg = true
      · simp only [hneg, ↓reduceIte]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some neg =>
          dsimp only at ho
          have hneg_val : neg.val = -(red_mag.val : Int) := ho
          have habs : neg.val.natAbs = red_mag.val := by omega
          refine ⟨hden_pos, hrd_pos, by rw [habs]; exact hcop_nat, ?_⟩
          unfold ratVal signedMagQ
          simp only [↓reduceIte]
          rw [hneg_val]; push_cast; rw [neg_div, neg_div, hratio_nat]
      · have hneg_f : is_neg = false := Bool.eq_false_iff.mpr hneg
        simp only [hneg_f, Bool.false_eq_true, ↓reduceIte]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some pos =>
          dsimp only at ho
          have hpos_val : pos.val = (red_mag.val : Int) := ho.1
          have habs : pos.val.natAbs = red_mag.val := by omega
          refine ⟨hden_pos, hrd_pos, by rw [habs]; exact hcop_nat, ?_⟩
          unfold ratVal signedMagQ
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hpos_val]; push_cast; exact hratio_nat

/-- Exact specification of `combine_wide_int_and_ratio`. -/
@[step]
theorem combine_wide_int_and_ratio_spec
    (lhs_mag : Std.U128) (lhs_neg : Bool)
    (rhs_mag : Std.U128) (rhs_neg : Bool) (den : Std.U128) :
    combine_wide_int_and_ratio lhs_mag lhs_neg rhs_mag rhs_neg den ⦃ o =>
      match o with
      | none => True
      | some r =>
          0 < den.val ∧ 0 < r.den.val ∧
          Nat.Coprime r.num.val.natAbs r.den.val ∧
          ratVal r =
            signedMagQ lhs_mag.val lhs_neg +
              signedMagQ rhs_mag.val rhs_neg / (den.val : ℚ) ⦄ := by
  unfold combine_wide_int_and_ratio
  by_cases hd0 : den = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hden_pos : 0 < den.val := by by_contra hle; exact hd0 (by scalar_tac)
    by_cases hl0 : lhs_mag = 0#u128
    · simp only [hl0, ↓reduceIte]
      apply dd_mono_wp (reduce_signed_mag_ratio_spec rhs_mag rhs_neg den)
      intro o ho
      cases o with
      | none => trivial
      | some r =>
        rcases ho with ⟨_, hrd, hcop, heq⟩
        exact ⟨hden_pos, hrd, hcop, by rw [show (0#u128 : Std.U128).val = 0 from rfl, signedMagQ_zero, zero_add]; exact heq⟩
    · simp only [hl0, ↓reduceIte]
      by_cases hr0 : rhs_mag = 0#u128
      · simp only [hr0, ↓reduceIte]
        apply dd_mono_wp (reduce_signed_mag_ratio_spec lhs_mag lhs_neg 1#u128)
        intro o ho
        cases o with
        | none => trivial
        | some r =>
          rcases ho with ⟨_, hrd, hcop, heq⟩
          refine ⟨hden_pos, hrd, hcop, ?_⟩
          rw [show (0#u128 : Std.U128).val = 0 from rfl, signedMagQ_zero, zero_div, add_zero]
          have h1 : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
          rw [heq, h1, div_one]
      · simp only [hr0, ↓reduceIte]
        step as ⟨g_rhs, hg⟩
        have hg_pos : 0 < g_rhs.val := by
          rw [hg]; exact Nat.gcd_pos_of_pos_right rhs_mag.val hden_pos
        step as ⟨rhs_red_mag, hrr⟩
        step as ⟨den_red, hdr⟩
        have hg_dvd_r : Nat.gcd rhs_mag.val den.val ∣ rhs_mag.val := Nat.gcd_dvd_left _ _
        have hg_dvd_d : Nat.gcd rhs_mag.val den.val ∣ den.val := Nat.gcd_dvd_right _ _
        have hrr_mul : rhs_red_mag.val * g_rhs.val = rhs_mag.val := by
          rw [hrr, hg]; exact Nat.div_mul_cancel hg_dvd_r
        have hdr_mul : den_red.val * g_rhs.val = den.val := by
          rw [hdr, hg]; exact Nat.div_mul_cancel hg_dvd_d
        have hdr_pos : 0 < den_red.val := by
          rw [hdr, hg]
          exact Nat.div_pos (Nat.le_of_dvd hden_pos hg_dvd_d) (Nat.gcd_pos_of_pos_right _ hden_pos)
        have hrr_ratio :
            signedMagQ rhs_red_mag.val rhs_neg / (den_red.val : ℚ) =
              signedMagQ rhs_mag.val rhs_neg / (den.val : ℚ) := by
          have h1 : (den_red.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdr_pos)
          have h2 : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden_pos)
          have hcross : rhs_red_mag.val * den.val = rhs_mag.val * den_red.val := by
            calc
              rhs_red_mag.val * den.val
                  = rhs_red_mag.val * (den_red.val * g_rhs.val) := by rw [hdr_mul]
              _ = (rhs_red_mag.val * g_rhs.val) * den_red.val := by ring
              _ = rhs_mag.val * den_red.val := by rw [hrr_mul]
          have hq : (rhs_red_mag.val : ℚ) / (den_red.val : ℚ) = (rhs_mag.val : ℚ) / (den.val : ℚ) := by
            rw [div_eq_div_iff h1 h2]; exact_mod_cast hcross
          cases rhs_neg <;> simp [signedMagQ, neg_div, hq]
        step as ⟨lhs_scaled, hls⟩
        have hls_val : u256Val lhs_scaled = lhs_mag.val * den_red.val := hls
        have hdr_ne_q : (den_red.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdr_pos)
        by_cases hsame : lhs_neg = rhs_neg
        · simp only [hsame, ↓reduceIte]
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some sum =>
            by_cases hhi : sum.hi != 0#u128
            · simp only [hhi, ↓reduceIte, WP.spec_ok]
            · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
              have hhi0 : sum.hi.val = 0 := by
                have : sum.hi = 0#u128 := by
                  by_contra hne
                  have : (sum.hi != 0#u128) = true := bne_iff_ne.mpr hne
                  exact hhi this
                rw [this]; rfl
              have hsum_lo : sum.lo.val = lhs_mag.val * den_red.val + rhs_red_mag.val := by
                dsimp only at ho
                unfold u256Val at ho
                rw [hhi0, hls] at ho; omega
              apply dd_mono_wp (reduce_signed_mag_ratio_spec sum.lo rhs_neg den_red)
              intro o1 ho1
              cases o1 with
              | none => trivial
              | some r =>
                rcases ho1 with ⟨_, hrd, hcop, heq⟩
                refine ⟨hden_pos, hrd, hcop, ?_⟩
                rw [heq, ← hrr_ratio, hsum_lo]
                cases rhs_neg
                · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hdr_ne_q]
                · simp only [signedMagQ, ↓reduceIte]; push_cast; field_simp [hdr_ne_q]; ring
        · simp only [hsame, ↓reduceIte]
          step as ⟨ro, hro_lt, hro_eq, hro_gt⟩
          cases ro with
          | Less =>
            have hlt : lhs_mag.val * den_red.val < rhs_red_mag.val := by
              have h1 := hro_lt.mp rfl
              omega
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some diff =>
              have hdiff_val : diff.val = rhs_red_mag.val - lhs_mag.val * den_red.val := by
                dsimp only [u256Val] at ho
                have h0 : (0#u128 : Std.U128).val = 0 := rfl
                rw [h0] at ho; omega
              apply dd_mono_wp (reduce_signed_mag_ratio_spec diff rhs_neg den_red)
              intro o1 ho1
              cases o1 with
              | none => trivial
              | some r =>
                rcases ho1 with ⟨_, hrd, hcop, heq⟩
                refine ⟨hden_pos, hrd, hcop, ?_⟩
                rw [heq, ← hrr_ratio]
                have hdiff_q : (diff.val : ℚ) = (rhs_red_mag.val : ℚ) - (lhs_mag.val : ℚ) * (den_red.val : ℚ) := by
                  have hle : lhs_mag.val * den_red.val ≤ rhs_red_mag.val := Nat.le_of_lt hlt
                  rw [hdiff_val, Nat.cast_sub hle, Nat.cast_mul]
                cases lhs_neg <;> cases rhs_neg
                · exact absurd rfl hsame
                · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hdiff_q]; field_simp [hdr_ne_q]; ring
                · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hdiff_q]; field_simp [hdr_ne_q]; ring
                · exact absurd rfl hsame
          | Equal =>
            have heq_u : lhs_mag.val * den_red.val = rhs_red_mag.val := by
              have h1 := hro_eq.mp rfl
              omega
            simp only [WP.spec_ok]
            refine ⟨hden_pos, by decide, by decide, ?_⟩
            rw [← hrr_ratio]
            have hq : (rhs_red_mag.val : ℚ) = (lhs_mag.val : ℚ) * (den_red.val : ℚ) := by
              exact_mod_cast heq_u.symm
            have h0i : ((0#i128 : Std.I128).val : ℚ) = 0 := by norm_num
            have h1u : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
            cases lhs_neg <;> cases rhs_neg
            · exact absurd rfl hsame
            · simp only [ratVal, signedMagQ, Bool.false_eq_true, ↓reduceIte, hq, h0i, h1u]; field_simp [hdr_ne_q]; ring
            · simp only [ratVal, signedMagQ, Bool.false_eq_true, ↓reduceIte, hq, h0i, h1u]; field_simp [hdr_ne_q]; ring
            · exact absurd rfl hsame
          | Greater =>
            have hgt : rhs_red_mag.val < lhs_mag.val * den_red.val := by
              have h1 := hro_gt.mp rfl
              omega
            step as ⟨o, ho⟩
            cases o with
            | none => simp only [WP.spec_ok]
            | some diff =>
              have hdiff_val : diff.val = lhs_mag.val * den_red.val - rhs_red_mag.val := by
                dsimp only [u256Val] at ho
                have h0 : (0#u128 : Std.U128).val = 0 := rfl
                rw [h0] at ho; omega
              apply dd_mono_wp (reduce_signed_mag_ratio_spec diff lhs_neg den_red)
              intro o1 ho1
              cases o1 with
              | none => trivial
              | some r =>
                rcases ho1 with ⟨_, hrd, hcop, heq⟩
                refine ⟨hden_pos, hrd, hcop, ?_⟩
                rw [heq, ← hrr_ratio]
                have hdiff_q : (diff.val : ℚ) = (lhs_mag.val : ℚ) * (den_red.val : ℚ) - (rhs_red_mag.val : ℚ) := by
                  have hle : rhs_red_mag.val ≤ lhs_mag.val * den_red.val := Nat.le_of_lt hgt
                  rw [hdiff_val, Nat.cast_sub hle, Nat.cast_mul]
                cases lhs_neg <;> cases rhs_neg
                · exact absurd rfl hsame
                · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hdiff_q]; field_simp [hdr_ne_q]; ring
                · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hdiff_q]; field_simp [hdr_ne_q]; ring
                · exact absurd rfl hsame

-- Bucket and tranche aggregate definitions.

private def termBucketQ (b : TermBucket) : ℚ :=
  (accVal b.acc : ℚ) / (b.term.val : ℚ)

private def termBucketsSumQ : List TermBucket → ℚ
  | [] => 0
  | b :: bs => termBucketQ b + termBucketsSumQ bs

private def properFracQ (f : ProperFrac) : ℚ :=
  signedMagQ f.rem_mag.val f.rem_neg / (f.den.val : ℚ)

private def properFracsSumQ : List ProperFrac → ℚ
  | [] => 0
  | f :: fs => properFracQ f + properFracsSumQ fs

private def properFracsSumQ_perm {l₁ l₂ : List ProperFrac} (hp : l₁.Perm l₂) :
    properFracsSumQ l₁ = properFracsSumQ l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [properFracsSumQ, ih]
  | swap x y l => simp [properFracsSumQ]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def properFracsSumQ_append (l₁ l₂ : List ProperFrac) :
    properFracsSumQ (l₁ ++ l₂) = properFracsSumQ l₁ + properFracsSumQ l₂ := by
  induction l₁ with
  | nil => simp [properFracsSumQ]
  | cons x xs ih => simp [properFracsSumQ, ih]; ring

private def termBucketsSumQ_append (l₁ l₂ : List TermBucket) :
    termBucketsSumQ (l₁ ++ l₂) = termBucketsSumQ l₁ + termBucketsSumQ l₂ := by
  induction l₁ with
  | nil => simp [termBucketsSumQ]
  | cons x xs ih => simp [termBucketsSumQ, ih]; ring

private theorem termBucketsSumQ_set :
    ∀ (l : List TermBucket) (i : Nat) (hi : i < l.length) (x : TermBucket),
      termBucketsSumQ (l.set i x) + termBucketQ l[i] = termBucketsSumQ l + termBucketQ x := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    intro i hi x
    cases i with
    | zero => simp [termBucketsSumQ]; ring
    | succ i' =>
      have hi' : i' < bs.length := by simp at hi; omega
      have h := ih i' hi' x
      simp only [List.set_cons_succ, List.getElem_cons_succ, termBucketsSumQ]
      linarith

private theorem properFracsSumQ_set :
    ∀ (l : List ProperFrac) (i : Nat) (hi : i < l.length) (x : ProperFrac),
      properFracsSumQ (l.set i x) + properFracQ l[i] = properFracsSumQ l + properFracQ x := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons f fs ih =>
    intro i hi x
    cases i with
    | zero => simp [properFracsSumQ]; ring
    | succ i' =>
      have hi' : i' < fs.length := by simp at hi; omega
      have h := ih i' hi' x
      simp only [List.set_cons_succ, List.getElem_cons_succ, properFracsSumQ]
      linarith

/-- Aggregate face value across debt tranches. -/
def debtFaceSum : List KernelDebtDiscountTranche → Nat
  | [] => 0
  | t :: ts => t.face_value.val + debtFaceSum ts

/-- Aggregate net cash proceeds across debt tranches. -/
def debtProceedsSum : List KernelDebtDiscountTranche → Nat
  | [] => 0
  | t :: ts => t.net_proceeds.val + debtProceedsSum ts

/-- Aggregate nominal cash coupons across debt tranches. -/
def debtCouponSum : List KernelDebtDiscountTranche → Nat
  | [] => 0
  | t :: ts => t.annual_nominal_coupon.val + debtCouponSum ts

/-- Aggregate reported income-statement amortization across debt tranches. -/
def debtReportedAmortSum : List KernelDebtDiscountTranche → Int
  | [] => 0
  | t :: ts => t.reported_amortization_in_income.val + debtReportedAmortSum ts

/-- Aggregate direct-to-surplus bond discount write-offs across debt tranches. -/
def debtSurplusWriteoffSum : List KernelDebtDiscountTranche → Nat
  | [] => 0
  | t :: ts => t.discount_written_off_to_surplus.val + debtSurplusWriteoffSum ts

/-- Exact rational sum of straight-line `(face_value - net_proceeds) / term_periods`
    across all debt tranches. -/
def debtTrueAmortSumQ : List KernelDebtDiscountTranche → ℚ
  | [] => 0
  | t :: ts =>
      ((t.face_value.val : ℚ) - (t.net_proceeds.val : ℚ)) / (t.term_periods.val : ℚ) +
        debtTrueAmortSumQ ts

/-- Every tranche has strictly positive `term_periods`. -/
def AllPosTermPeriods (l : List KernelDebtDiscountTranche) : Prop :=
  ∀ t ∈ l, 0 < t.term_periods.val

private theorem debtFaceSum_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtFaceSum (l.take (k + 1)) = debtFaceSum (l.take k) + l[k].face_value.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtFaceSum]
  | cons x xs ih => simp [debtFaceSum, ih]; omega

private theorem debtProceedsSum_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtProceedsSum (l.take (k + 1)) = debtProceedsSum (l.take k) + l[k].net_proceeds.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtProceedsSum]
  | cons x xs ih => simp [debtProceedsSum, ih]; omega

private theorem debtCouponSum_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtCouponSum (l.take (k + 1)) = debtCouponSum (l.take k) + l[k].annual_nominal_coupon.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtCouponSum]
  | cons x xs ih => simp [debtCouponSum, ih]; omega

private theorem debtReportedAmortSum_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtReportedAmortSum (l.take (k + 1)) =
      debtReportedAmortSum (l.take k) + l[k].reported_amortization_in_income.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtReportedAmortSum]
  | cons x xs ih => simp [debtReportedAmortSum, ih]; omega

private theorem debtSurplusWriteoffSum_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtSurplusWriteoffSum (l.take (k + 1)) =
      debtSurplusWriteoffSum (l.take k) + l[k].discount_written_off_to_surplus.val := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtSurplusWriteoffSum]
  | cons x xs ih => simp [debtSurplusWriteoffSum, ih]; omega

private theorem debtTrueAmortSumQ_take_succ (l : List KernelDebtDiscountTranche) (k : Nat) (hk : k < l.length) :
    debtTrueAmortSumQ (l.take (k + 1)) =
      debtTrueAmortSumQ (l.take k) +
        ((l[k].face_value.val : ℚ) - (l[k].net_proceeds.val : ℚ)) / (l[k].term_periods.val : ℚ) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [debtTrueAmortSumQ]
  | cons x xs ih => simp [debtTrueAmortSumQ, ih]; ring

private theorem acc_add_signed_u128_spec (acc : SignedAcc256) (mag : Std.U128) (is_neg : Bool) :
    acc_add_signed_u128 acc mag is_neg ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok next =>
          (accVal next : ℚ) = (accVal acc : ℚ) + signedMagQ mag.val is_neg ⦄ := by
  unfold acc_add_signed_u128
  by_cases hneg : is_neg = true
  · simp only [hneg, ↓reduceIte]
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some next_neg =>
      dsimp only at ho
      simp only [WP.spec_ok, accVal, signedMagQ, ↓reduceIte]
      have h : (u256Val next_neg : ℚ) = (u256Val acc.neg : ℚ) + (mag.val : ℚ) := by
        exact_mod_cast ho
      push_cast; linarith
  · have hneg_f : is_neg = false := Bool.eq_false_iff.mpr hneg
    simp only [hneg_f, Bool.false_eq_true, ↓reduceIte]
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some next_pos =>
      dsimp only at ho
      simp only [WP.spec_ok, accVal, signedMagQ, Bool.false_eq_true, ↓reduceIte]
      have h : (u256Val next_pos : ℚ) = (u256Val acc.pos : ℚ) + (mag.val : ℚ) := by
        exact_mod_cast ho
      push_cast; linarith

private theorem add_to_term_bucket_body_push_spec
    (buckets : alloc.vec.Vec TermBucket) (term pos_add neg_add : Std.U128) (i : Std.Usize)
    (ht_pos : 0 < term.val)
    (hall : ∀ b ∈ buckets.val, 0 < b.term.val)
    (hlen_lt : buckets.val.length < Usize.max)
    (hnot : ¬(i < alloc.vec.Vec.len buckets)) :
    add_to_term_bucket_loop.body buckets term pos_add neg_add i ⦃ cf =>
      match cf with
      | done (core.result.Result.Err _, _) => True
      | done (core.result.Result.Ok (), out_b) =>
          (∀ b ∈ out_b.val, 0 < b.term.val) ∧
          out_b.val.length ≤ buckets.val.length + 1 ∧
          termBucketsSumQ out_b.val =
            termBucketsSumQ buckets.val +
              ((pos_add.val : ℚ) - (neg_add.val : ℚ)) / (term.val : ℚ)
      | cont _ => False ⦄ := by
  unfold add_to_term_bucket_loop.body
  simp only [hnot, ↓reduceIte]
  step as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]
  | some pos =>
    step as ⟨o1, ho1⟩
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some neg =>
      apply dd_bind_wp (alloc.vec.Vec.push_spec buckets ({ term, acc := { pos, neg } } : TermBucket) hlen_lt)
      intro buckets1 hb1
      simp only [WP.spec_ok]
      dsimp only at ho ho1
      have hpos_v : u256Val pos = pos_add.val := by simpa [u256Val] using ho
      have hneg_v : u256Val neg = neg_add.val := by simpa [u256Val] using ho1
      refine ⟨?_, by rw [hb1]; simp, ?_⟩
      · intro b hb
        rw [hb1, List.mem_append, List.mem_singleton] at hb
        rcases hb with h_old | h_new
        · exact hall b h_old
        · rw [h_new]; exact ht_pos
      · rw [hb1, termBucketsSumQ_append]
        simp only [termBucketsSumQ, termBucketQ, accVal, hpos_v, hneg_v, add_zero]
        push_cast; rfl

private theorem add_to_term_bucket_loop_aux :
    ∀ (fuel : Nat) (buckets : alloc.vec.Vec TermBucket)
      (term pos_add neg_add : Std.U128) (i : Std.Usize),
    0 < term.val →
    (∀ b ∈ buckets.val, 0 < b.term.val) →
    buckets.val.length < Usize.max →
    i.val ≤ buckets.val.length →
    buckets.val.length - i.val ≤ fuel →
    add_to_term_bucket_loop buckets term pos_add neg_add i ⦃ res =>
      match res.1 with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok () =>
          (∀ b ∈ res.2.val, 0 < b.term.val) ∧
          res.2.val.length ≤ buckets.val.length + 1 ∧
          termBucketsSumQ res.2.val =
            termBucketsSumQ buckets.val +
              ((pos_add.val : ℚ) - (neg_add.val : ℚ)) / (term.val : ℚ) ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro buckets term pos_add neg_add i ht_pos hall hlen_lt hle hfuel
    unfold add_to_term_bucket_loop
    rw [loop]
    have hnot : ¬(i < alloc.vec.Vec.len buckets) := by
      have : (alloc.vec.Vec.len buckets).val = buckets.val.length := by scalar_tac
      scalar_tac
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
      (add_to_term_bucket_body_push_spec buckets term pos_add neg_add i ht_pos hall hlen_lt hnot)
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res =>
      rcases res with ⟨r_ok, out_b⟩
      cases r_ok with
      | Err _ => simp only [WP.spec_ok]
      | Ok u => cases u; simp only [WP.spec_ok]; exact hcf_post
  | succ n ih =>
    intro buckets term pos_add neg_add i ht_pos hall hlen_lt hle hfuel
    unfold add_to_term_bucket_loop
    rw [loop]
    by_cases hlt : i < alloc.vec.Vec.len buckets
    · have hi_lt : i.val < buckets.val.length := by
        have : (alloc.vec.Vec.len buckets).val = buckets.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          add_to_term_bucket_loop.body buckets term pos_add neg_add i ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _, _) => True
            | done (core.result.Result.Ok (), out_b) =>
                (∀ b ∈ out_b.val, 0 < b.term.val) ∧
                out_b.val.length ≤ buckets.val.length + 1 ∧
                termBucketsSumQ out_b.val =
                  termBucketsSumQ buckets.val +
                    ((pos_add.val : ℚ) - (neg_add.val : ℚ)) / (term.val : ℚ)
            | cont i1 => i1.val = i.val + 1 ⦄ := by
        unfold add_to_term_bucket_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨b, hb⟩
        by_cases heq : b.term = term
        · simp only [heq, ↓reduceIte]
          step as ⟨o, ho⟩
          cases o with
          | none => simp only [WP.spec_ok]
          | some next_pos =>
            step as ⟨o1, ho1⟩
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some next_neg =>
              dsimp only at ho ho1
              step as ⟨_, back, _, hback⟩
              let new_b : TermBucket := { term := term, acc := { pos := next_pos, neg := next_neg } }
              have hb1_eq : (back new_b).val = buckets.val.set i.val new_b := by rw [hback]; simp
              refine ⟨?_, by rw [hb1_eq]; simp, ?_⟩
              · intro x hx
                rw [hb1_eq] at hx
                rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
                by_cases hidx_i : idx = i.val
                · subst hidx_i; rw [List.getElem_set_self]; exact ht_pos
                · rw [List.getElem_set_ne (Ne.symm hidx_i)]
                  exact hall _ (List.getElem_mem (by rw [List.length_set] at hidx; exact hidx))
              · have hset := termBucketsSumQ_set buckets.val i.val hi_lt new_b
                have hbi : buckets.val[i.val] = b := hb.symm
                change termBucketsSumQ (back new_b).val = _
                rw [hb1_eq]; rw [hbi] at hset
                have hdiff : termBucketQ new_b - termBucketQ b =
                    ((pos_add.val : ℚ) - (neg_add.val : ℚ)) / (term.val : ℚ) := by
                  unfold termBucketQ new_b accVal
                  rw [heq]
                  have hp : (u256Val next_pos : ℚ) = (u256Val b.acc.pos : ℚ) + (pos_add.val : ℚ) := by
                    exact_mod_cast ho
                  have hn : (u256Val next_neg : ℚ) = (u256Val b.acc.neg : ℚ) + (neg_add.val : ℚ) := by
                    exact_mod_cast ho1
                  have hne : (term.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht_pos)
                  push_cast
                  rw [hp, hn]
                  field_simp [hne]; ring
                linarith
        · simp only [heq, ↓reduceIte]
          have hi_bound : i.val < Usize.max := by omega
          step as ⟨i1, hi1⟩
          exact hi1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res =>
        rcases res with ⟨r_ok, out_b⟩
        cases r_ok with
        | Err _ => simp only [WP.spec_ok]
        | Ok u => cases u; simp only [WP.spec_ok]; exact hcf_post
      | cont i1 =>
        exact ih buckets term pos_add neg_add i1 ht_pos hall hlen_lt (by omega) (by omega)
    · obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
        (add_to_term_bucket_body_push_spec buckets term pos_add neg_add i ht_pos hall hlen_lt hlt)
      rw [hcf_eq]
      cases cf with
      | cont _ => exact False.elim hcf_post
      | done res =>
        rcases res with ⟨r_ok, out_b⟩
        cases r_ok with
        | Err _ => simp only [WP.spec_ok]
        | Ok u => cases u; simp only [WP.spec_ok]; exact hcf_post

private theorem add_to_term_bucket_spec (buckets : alloc.vec.Vec TermBucket)
    (term pos_add neg_add : Std.U128)
    (ht_pos : 0 < term.val)
    (hall : ∀ b ∈ buckets.val, 0 < b.term.val)
    (hlen_lt : buckets.val.length < Usize.max) :
    add_to_term_bucket buckets term pos_add neg_add ⦃ res =>
      match res.1 with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok () =>
          (∀ b ∈ res.2.val, 0 < b.term.val) ∧
          res.2.val.length ≤ buckets.val.length + 1 ∧
          termBucketsSumQ res.2.val =
            termBucketsSumQ buckets.val +
              ((pos_add.val : ℚ) - (neg_add.val : ℚ)) / (term.val : ℚ) ⦄ := by
  unfold add_to_term_bucket
  exact add_to_term_bucket_loop_aux buckets.val.length buckets term pos_add neg_add 0#usize
    ht_pos hall hlen_lt (Nat.zero_le _) (by scalar_tac)

private theorem add_same_den_proper_spec (int_acc : SignedAcc256)
    (lhs_mag : Std.U128) (lhs_neg : Bool)
    (rhs_mag : Std.U128) (rhs_neg : Bool) (den : Std.U128)
    (hden : 0 < den.val) (hl : lhs_mag.val < den.val) (hr : rhs_mag.val < den.val) :
    add_same_den_proper int_acc lhs_mag lhs_neg rhs_mag rhs_neg den ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (next_int, next_f) =>
          next_f.den = den ∧ next_f.rem_mag.val < den.val ∧
          (accVal next_int : ℚ) + properFracQ next_f =
            (accVal int_acc : ℚ) +
              signedMagQ lhs_mag.val lhs_neg / (den.val : ℚ) +
              signedMagQ rhs_mag.val rhs_neg / (den.val : ℚ) ⦄ := by
  unfold add_same_den_proper
  have hden_ne : (den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
  by_cases hsame : lhs_neg = rhs_neg
  · simp only [hsame, ↓reduceIte]
    step as ⟨headroom, hhr⟩
    by_cases hge : rhs_mag >= headroom
    · simp only [hge, ↓reduceIte]
      apply dd_bind_wp (acc_add_signed_u128_spec int_acc 1#u128 rhs_neg)
      intro r hr_acc
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok next_int =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        step as ⟨rem, hrem⟩
        have hrem_lt : rem.val < den.val := by scalar_tac
        have hrem_eq : rem.val + den.val = lhs_mag.val + rhs_mag.val := by scalar_tac
        have h1 : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
        by_cases hrem0 : rem.val = 0
        · have hrem_eq0 : rem = 0#u128 := by scalar_tac
          have hne_f : (rem != 0#u128) = false := by rw [hrem_eq0]; rfl
          simp only [hne_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          refine ⟨trivial, hrem_lt, ?_⟩
          rw [hr_acc]; unfold properFracQ
          have hsum_eq : (lhs_mag.val : ℚ) + (rhs_mag.val : ℚ) = (den.val : ℚ) := by
            have : lhs_mag.val + rhs_mag.val = den.val := by omega
            exact_mod_cast this
          cases rhs_neg <;> simp [hrem_eq0, signedMagQ] <;> field_simp [hden_ne] <;> linarith
        · have hne0 : (rem != 0#u128) = true := by
            apply bne_iff_ne.mpr; intro h; have : rem.val = 0 := by rw [h]; rfl
            exact hrem0 this
          simp only [hne0, ↓reduceIte, WP.spec_ok]
          refine ⟨trivial, hrem_lt, ?_⟩
          rw [hr_acc]; unfold properFracQ
          have hq : (rem.val : ℚ) + (den.val : ℚ) = (lhs_mag.val : ℚ) + (rhs_mag.val : ℚ) := by
            exact_mod_cast hrem_eq
          cases rhs_neg <;> simp [signedMagQ] <;> field_simp [hden_ne] <;> linarith
    · simp only [hge, ↓reduceIte]
      have hadd_lt : lhs_mag.val + rhs_mag.val < den.val := by scalar_tac
      have hadd_le : lhs_mag.val + rhs_mag.val ≤ U128.max := by
        have : den.val ≤ U128.max := by scalar_tac
        omega
      step as ⟨rem, hrem⟩
      by_cases hrem0 : rem.val = 0
      · have hrem_eq0 : rem = 0#u128 := by scalar_tac
        have hne_f : (rem != 0#u128) = false := by rw [hrem_eq0]; rfl
        simp only [hne_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨trivial, by omega, ?_⟩
        unfold properFracQ
        have hl0 : lhs_mag.val = 0 := by omega
        have hr0 : rhs_mag.val = 0 := by omega
        cases rhs_neg <;> simp [hrem_eq0, hl0, hr0, signedMagQ]
      · have hne0 : (rem != 0#u128) = true := by
          apply bne_iff_ne.mpr; intro h; have : rem.val = 0 := by rw [h]; rfl
          exact hrem0 this
        simp only [hne0, ↓reduceIte, WP.spec_ok]
        refine ⟨trivial, by omega, ?_⟩
        unfold properFracQ
        have hq : (rem.val : ℚ) = (lhs_mag.val : ℚ) + (rhs_mag.val : ℚ) := by exact_mod_cast hrem
        cases rhs_neg <;> simp [signedMagQ, hq] <;> field_simp [hden_ne] <;> ring
  · simp only [hsame, ↓reduceIte]
    by_cases hge : lhs_mag >= rhs_mag
    · simp only [hge, ↓reduceIte]
      step as ⟨diff, hdiff⟩
      have hq : (diff.val : ℚ) = (lhs_mag.val : ℚ) - (rhs_mag.val : ℚ) := by
        have hle : rhs_mag.val ≤ lhs_mag.val := by scalar_tac
        rw [hdiff, Nat.cast_sub hle]
      by_cases hd0 : diff.val = 0
      · have hd_eq0 : diff = 0#u128 := by scalar_tac
        have hne_f : (diff != 0#u128) = false := by rw [hd_eq0]; rfl
        simp only [hne_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨trivial, by omega, ?_⟩
        unfold properFracQ
        have hlr : (lhs_mag.val : ℚ) = (rhs_mag.val : ℚ) := by
          linarith [show (diff.val : ℚ) = 0 by exact_mod_cast hd0]
        cases lhs_neg <;> cases rhs_neg
        · exact absurd rfl hsame
        · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hd0, Nat.cast_zero, zero_div, add_zero, hlr]; ring
        · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hd0, Nat.cast_zero, zero_div, add_zero, hlr]; ring
        · exact absurd rfl hsame
      · have hne0 : (diff != 0#u128) = true := by
          apply bne_iff_ne.mpr; intro h; have : diff.val = 0 := by rw [h]; rfl
          exact hd0 this
        simp only [hne0, ↓reduceIte, WP.spec_ok]
        refine ⟨trivial, by omega, ?_⟩
        unfold properFracQ
        cases lhs_neg <;> cases rhs_neg
        · exact absurd rfl hsame
        · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hq]; field_simp [hden_ne]; ring
        · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hq]; field_simp [hden_ne]; ring
        · exact absurd rfl hsame
    · simp only [hge, ↓reduceIte]
      step as ⟨diff, hdiff⟩
      refine ⟨by omega, ?_⟩
      unfold properFracQ
      have hq : (diff.val : ℚ) = (rhs_mag.val : ℚ) - (lhs_mag.val : ℚ) := by
        have hle : lhs_mag.val ≤ rhs_mag.val := by scalar_tac
        rw [hdiff, Nat.cast_sub hle]
      cases lhs_neg <;> cases rhs_neg
      · exact absurd rfl hsame
      · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hq]; field_simp [hden_ne]; ring
      · simp only [signedMagQ, Bool.false_eq_true, ↓reduceIte, hq]; field_simp [hden_ne]; ring
      · exact absurd rfl hsame

private theorem add_proper_frac_body_push_spec
    (buckets : alloc.vec.Vec ProperFrac) (int_acc : SignedAcc256)
    (frac : ProperFrac) (i : Std.Usize)
    (hf_pos : 0 < frac.den.val)
    (hf_lt : frac.rem_mag.val < frac.den.val)
    (hall : ∀ f ∈ buckets.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val)
    (hlen_lt : buckets.val.length < Usize.max)
    (hnot : ¬(i < alloc.vec.Vec.len buckets)) :
    add_proper_frac_to_den_bucket_loop.body buckets int_acc frac i ⦃ cf =>
      match cf with
      | done (core.result.Result.Err _, _) => True
      | done (core.result.Result.Ok next_int, out_b) =>
          (∀ f ∈ out_b.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
          out_b.val.length ≤ buckets.val.length + 1 ∧
          (accVal next_int : ℚ) + properFracsSumQ out_b.val =
            (accVal int_acc : ℚ) + properFracsSumQ buckets.val + properFracQ frac
      | cont _ => False ⦄ := by
  unfold add_proper_frac_to_den_bucket_loop.body
  simp only [hnot, ↓reduceIte]
  apply dd_bind_wp (alloc.vec.Vec.push_spec buckets frac hlen_lt)
  intro buckets1 hb1
  simp only [WP.spec_ok]
  refine ⟨?_, by rw [hb1]; simp, ?_⟩
  · intro f hf
    rw [hb1, List.mem_append, List.mem_singleton] at hf
    rcases hf with h_old | h_new
    · exact hall f h_old
    · rw [h_new]; exact ⟨hf_pos, hf_lt⟩
  · rw [hb1, properFracsSumQ_append]; simp [properFracsSumQ]; ring

private theorem add_proper_frac_to_den_bucket_loop_aux :
    ∀ (fuel : Nat) (buckets : alloc.vec.Vec ProperFrac)
      (int_acc : SignedAcc256) (frac : ProperFrac) (i : Std.Usize),
    0 < frac.den.val →
    frac.rem_mag.val < frac.den.val →
    (∀ f ∈ buckets.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) →
    buckets.val.length < Usize.max →
    i.val ≤ buckets.val.length →
    buckets.val.length - i.val ≤ fuel →
    add_proper_frac_to_den_bucket_loop buckets int_acc frac i ⦃ res =>
      match res.1 with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok next_int =>
          (∀ f ∈ res.2.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
          res.2.val.length ≤ buckets.val.length + 1 ∧
          (accVal next_int : ℚ) + properFracsSumQ res.2.val =
            (accVal int_acc : ℚ) + properFracsSumQ buckets.val + properFracQ frac ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro buckets int_acc frac i hf_pos hf_lt hall hlen_lt hle hfuel
    unfold add_proper_frac_to_den_bucket_loop
    rw [loop]
    have hnot : ¬(i < alloc.vec.Vec.len buckets) := by
      have : (alloc.vec.Vec.len buckets).val = buckets.val.length := by scalar_tac
      scalar_tac
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
      (add_proper_frac_body_push_spec buckets int_acc frac i hf_pos hf_lt hall hlen_lt hnot)
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done res =>
      rcases res with ⟨r_ok, out_b⟩
      cases r_ok with
      | Err _ => simp only [WP.spec_ok]
      | Ok next_int => simp only [WP.spec_ok]; exact hcf_post
  | succ n ih =>
    intro buckets int_acc frac i hf_pos hf_lt hall hlen_lt hle hfuel
    unfold add_proper_frac_to_den_bucket_loop
    rw [loop]
    by_cases hlt : i < alloc.vec.Vec.len buckets
    · have hi_lt : i.val < buckets.val.length := by
        have : (alloc.vec.Vec.len buckets).val = buckets.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          add_proper_frac_to_den_bucket_loop.body buckets int_acc frac i ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _, _) => True
            | done (core.result.Result.Ok next_int, out_b) =>
                (∀ f ∈ out_b.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
                out_b.val.length ≤ buckets.val.length + 1 ∧
                (accVal next_int : ℚ) + properFracsSumQ out_b.val =
                  (accVal int_acc : ℚ) + properFracsSumQ buckets.val + properFracQ frac
            | cont i1 => i1.val = i.val + 1 ⦄ := by
        unfold add_proper_frac_to_den_bucket_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨b, hb⟩
        have hb_mem : b ∈ buckets.val := by rw [hb]; exact List.getElem_mem hi_lt
        have ⟨hb_pos, hb_lt⟩ := hall b hb_mem
        by_cases heq : b.den = frac.den
        · simp only [heq, ↓reduceIte]
          apply dd_bind_wp
            (add_same_den_proper_spec int_acc b.rem_mag b.rem_neg frac.rem_mag frac.rem_neg frac.den
              hf_pos (by rw [← heq]; exact hb_lt) hf_lt)
          intro r hr
          cases r with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok, WP.spec_ok]
          | Ok val =>
            rcases val with ⟨next_int, next_b⟩
            dsimp only at hr
            rcases hr with ⟨hnb_den, hnb_lt, hnb_sum⟩
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
            step as ⟨_, back, _, hback⟩
            have hb1 : (back next_b).val = buckets.val.set i.val next_b := by rw [hback]; simp
            refine ⟨?_, by rw [hb1]; simp, ?_⟩
            · intro f hf
              rw [hb1] at hf
              rcases List.mem_iff_getElem.mp hf with ⟨idx, hidx, rfl⟩
              by_cases hidx_i : idx = i.val
              · subst hidx_i; rw [List.getElem_set_self, hnb_den]; exact ⟨hf_pos, hnb_lt⟩
              · rw [List.getElem_set_ne (Ne.symm hidx_i)]
                exact hall _ (List.getElem_mem (by rw [List.length_set] at hidx; exact hidx))
            · have hset := properFracsSumQ_set buckets.val i.val hi_lt next_b
              have hbi : buckets.val[i.val] = b := hb.symm
              rw [hb1]; rw [hbi] at hset
              have hsum' : (accVal next_int : ℚ) + properFracQ next_b =
                  (accVal int_acc : ℚ) + properFracQ b + properFracQ frac := by
                unfold properFracQ; rw [heq]; exact hnb_sum
              linarith
        · simp only [heq, ↓reduceIte]
          have hi_bound : i.val < Usize.max := by omega
          step as ⟨i1, hi1⟩
          exact hi1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done res =>
        rcases res with ⟨r_ok, out_b⟩
        cases r_ok with
        | Err _ => simp only [WP.spec_ok]
        | Ok next_int => simp only [WP.spec_ok]; exact hcf_post
      | cont i1 =>
        exact ih buckets int_acc frac i1 hf_pos hf_lt hall hlen_lt (by omega) (by omega)
    · obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
        (add_proper_frac_body_push_spec buckets int_acc frac i hf_pos hf_lt hall hlen_lt hlt)
      rw [hcf_eq]
      cases cf with
      | cont _ => exact False.elim hcf_post
      | done res =>
        rcases res with ⟨r_ok, out_b⟩
        cases r_ok with
        | Err _ => simp only [WP.spec_ok]
        | Ok next_int => simp only [WP.spec_ok]; exact hcf_post

private theorem step_term_bucket_split_spec (b : TermBucket) (int_acc : SignedAcc256)
    (frac_buckets : alloc.vec.Vec ProperFrac)
    (hb_pos : 0 < b.term.val)
    (hall : ∀ f ∈ frac_buckets.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val)
    (hlen_lt : frac_buckets.val.length < Usize.max) :
    step_term_bucket_split b int_acc frac_buckets ⦃ res =>
      match res.1 with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok next_int =>
          (∀ f ∈ res.2.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
          res.2.val.length ≤ frac_buckets.val.length + 1 ∧
          (accVal next_int : ℚ) + properFracsSumQ res.2.val =
            (accVal int_acc : ℚ) + properFracsSumQ frac_buckets.val + termBucketQ b ⦄ := by
  unfold step_term_bucket_split
  have htb_ne : (b.term.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb_pos)
  step as ⟨ro, hro_lt, hro_eq, hro_gt⟩
  cases ro with
  | Equal =>
    have heq : u256Val b.acc.pos = u256Val b.acc.neg := hro_eq.mp rfl
    simp only [WP.spec_ok]
    refine ⟨hall, Nat.le_succ _, ?_⟩
    unfold termBucketQ accVal
    rw [heq]; simp
  | Less =>
    have hlt : u256Val b.acc.pos < u256Val b.acc.neg := hro_lt.mp rfl
    clear hro_lt hro_eq hro_gt
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some m =>
      dsimp only at ho
      have hm_q : (m.val : ℚ) = -(accVal b.acc : ℚ) := by
        have hq : ((m.val + u256Val b.acc.pos : Nat) : ℚ) = (u256Val b.acc.neg : ℚ) := by rw [ho]
        push_cast at hq
        unfold accVal; push_cast; linarith
      apply dd_bind_wp (dd_u128_div_wp m b.term hb_pos)
      intro quot hquot
      apply dd_bind_wp (dd_u128_rem_wp m b.term hb_pos)
      intro rem hrem
      have hdiv_mod : quot.val * b.term.val + rem.val = m.val := by
        rw [hquot, hrem, Nat.mul_comm]; exact Nat.div_add_mod m.val b.term.val
      have hrem_lt : rem.val < b.term.val := by rw [hrem]; exact Nat.mod_lt m.val hb_pos
      apply dd_bind_wp (acc_add_signed_u128_spec int_acc quot true)
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok val =>
        dsimp only at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        by_cases hrem0 : rem = 0#u128
        · simp only [hrem0, ↓reduceIte, WP.spec_ok]
          have hr0 : rem.val = 0 := by rw [hrem0]; rfl
          refine ⟨hall, Nat.le_succ _, ?_⟩
          rw [hr]; unfold termBucketQ signedMagQ; simp only [↓reduceIte]
          have hqm : (quot.val : ℚ) * (b.term.val : ℚ) = -(accVal b.acc : ℚ) := by
            have hnat : quot.val * b.term.val = m.val := by omega
            have hq : ((quot.val * b.term.val : Nat) : ℚ) = (m.val : ℚ) := by rw [hnat]
            push_cast at hq; linarith
          have hdiv : (accVal b.acc : ℚ) / (b.term.val : ℚ) = -(quot.val : ℚ) := by
            rw [div_eq_iff htb_ne]; linarith
          rw [hdiv]; ring
        · simp only [hrem0, ↓reduceIte]
          step as ⟨g, hg⟩
          have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right rem.val hb_pos
          apply dd_bind_wp (dd_u128_div_wp rem g hg_pos)
          intro red_rem hrr
          apply dd_bind_wp (dd_u128_div_wp b.term g hg_pos)
          intro red_den hrd
          have hg_dvd_r : Nat.gcd rem.val b.term.val ∣ rem.val := Nat.gcd_dvd_left _ _
          have hg_dvd_d : Nat.gcd rem.val b.term.val ∣ b.term.val := Nat.gcd_dvd_right _ _
          have hrr_mul : red_rem.val * g.val = rem.val := by rw [hrr, hg]; exact Nat.div_mul_cancel hg_dvd_r
          have hrd_mul : red_den.val * g.val = b.term.val := by rw [hrd, hg]; exact Nat.div_mul_cancel hg_dvd_d
          have hrd_pos : 0 < red_den.val := by
            rw [hrd, hg]; exact Nat.div_pos (Nat.le_of_dvd hb_pos hg_dvd_d) (Nat.gcd_pos_of_pos_right _ hb_pos)
          have hrr_lt : red_rem.val < red_den.val :=
            Nat.lt_of_mul_lt_mul_right (a := g.val) (by rw [hrr_mul, hrd_mul]; exact hrem_lt)
          unfold add_proper_frac_to_den_bucket
          apply dd_mono_wp
            (add_proper_frac_to_den_bucket_loop_aux frac_buckets.val.length frac_buckets val
              { rem_mag := red_rem, rem_neg := true, den := red_den } 0#usize
              hrd_pos hrr_lt hall hlen_lt (Nat.zero_le _) (Nat.sub_le _ _))
          intro res hres
          rcases res with ⟨r_ok, out_fb⟩
          cases r_ok with
          | Err _ => trivial
          | Ok next_int =>
            dsimp only at hres
            rcases hres with ⟨hall1, hlen1, hsum1⟩
            refine ⟨hall1, hlen1, ?_⟩
            rw [hsum1, hr]
            unfold properFracQ termBucketQ signedMagQ
            simp only [↓reduceIte]
            have hrd_ne : (red_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
            have hrr_ratio : (red_rem.val : ℚ) / (red_den.val : ℚ) = (rem.val : ℚ) / (b.term.val : ℚ) := by
              rw [div_eq_div_iff hrd_ne htb_ne]
              have : red_rem.val * b.term.val = rem.val * red_den.val := by
                calc
                  red_rem.val * b.term.val = red_rem.val * (red_den.val * g.val) := by rw [hrd_mul]
                  _ = (red_rem.val * g.val) * red_den.val := by ring
                  _ = rem.val * red_den.val := by rw [hrr_mul]
              exact_mod_cast this
            have hdm_q : (quot.val : ℚ) * (b.term.val : ℚ) + (rem.val : ℚ) = -(accVal b.acc : ℚ) := by
              have h1 : ((quot.val * b.term.val + rem.val : Nat) : ℚ) = (m.val : ℚ) := by rw [hdiv_mod]
              push_cast at h1; linarith
            have hdiv : -(quot.val : ℚ) + -((rem.val : ℚ) / (b.term.val : ℚ)) =
                (accVal b.acc : ℚ) / (b.term.val : ℚ) := by
              rw [eq_div_iff htb_ne, add_mul, neg_mul, neg_mul, div_mul_cancel₀ _ htb_ne]; linarith
            rw [neg_div, hrr_ratio]; linarith
  | Greater =>
    have hgt : u256Val b.acc.neg < u256Val b.acc.pos := hro_gt.mp rfl
    clear hro_lt hro_eq hro_gt
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some m =>
      dsimp only at ho
      have hm_q : (m.val : ℚ) = (accVal b.acc : ℚ) := by
        have hq : ((m.val + u256Val b.acc.neg : Nat) : ℚ) = (u256Val b.acc.pos : ℚ) := by rw [ho]
        push_cast at hq
        unfold accVal; push_cast; linarith
      apply dd_bind_wp (dd_u128_div_wp m b.term hb_pos)
      intro quot hquot
      apply dd_bind_wp (dd_u128_rem_wp m b.term hb_pos)
      intro rem hrem
      have hdiv_mod : quot.val * b.term.val + rem.val = m.val := by
        rw [hquot, hrem, Nat.mul_comm]; exact Nat.div_add_mod m.val b.term.val
      have hrem_lt : rem.val < b.term.val := by rw [hrem]; exact Nat.mod_lt m.val hb_pos
      apply dd_bind_wp (acc_add_signed_u128_spec int_acc quot false)
      intro r hr
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok, WP.spec_ok]
      | Ok val =>
        dsimp only at hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        by_cases hrem0 : rem = 0#u128
        · simp only [hrem0, ↓reduceIte, WP.spec_ok]
          have hr0 : rem.val = 0 := by rw [hrem0]; rfl
          refine ⟨hall, Nat.le_succ _, ?_⟩
          rw [hr]; unfold termBucketQ signedMagQ; simp only [Bool.false_eq_true, ↓reduceIte]
          have hqm : (quot.val : ℚ) * (b.term.val : ℚ) = (accVal b.acc : ℚ) := by
            have hnat : quot.val * b.term.val = m.val := by omega
            have hq : ((quot.val * b.term.val : Nat) : ℚ) = (m.val : ℚ) := by rw [hnat]
            push_cast at hq; linarith
          have hdiv : (accVal b.acc : ℚ) / (b.term.val : ℚ) = (quot.val : ℚ) := by
            rw [div_eq_iff htb_ne]; linarith
          rw [hdiv]; ring
        · simp only [hrem0, ↓reduceIte]
          step as ⟨g, hg⟩
          have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right rem.val hb_pos
          apply dd_bind_wp (dd_u128_div_wp rem g hg_pos)
          intro red_rem hrr
          apply dd_bind_wp (dd_u128_div_wp b.term g hg_pos)
          intro red_den hrd
          have hg_dvd_r : Nat.gcd rem.val b.term.val ∣ rem.val := Nat.gcd_dvd_left _ _
          have hg_dvd_d : Nat.gcd rem.val b.term.val ∣ b.term.val := Nat.gcd_dvd_right _ _
          have hrr_mul : red_rem.val * g.val = rem.val := by rw [hrr, hg]; exact Nat.div_mul_cancel hg_dvd_r
          have hrd_mul : red_den.val * g.val = b.term.val := by rw [hrd, hg]; exact Nat.div_mul_cancel hg_dvd_d
          have hrd_pos : 0 < red_den.val := by
            rw [hrd, hg]; exact Nat.div_pos (Nat.le_of_dvd hb_pos hg_dvd_d) (Nat.gcd_pos_of_pos_right _ hb_pos)
          have hrr_lt : red_rem.val < red_den.val :=
            Nat.lt_of_mul_lt_mul_right (a := g.val) (by rw [hrr_mul, hrd_mul]; exact hrem_lt)
          unfold add_proper_frac_to_den_bucket
          apply dd_mono_wp
            (add_proper_frac_to_den_bucket_loop_aux frac_buckets.val.length frac_buckets val
              { rem_mag := red_rem, rem_neg := false, den := red_den } 0#usize
              hrd_pos hrr_lt hall hlen_lt (Nat.zero_le _) (Nat.sub_le _ _))
          intro res hres
          rcases res with ⟨r_ok, out_fb⟩
          cases r_ok with
          | Err _ => trivial
          | Ok next_int =>
            dsimp only at hres
            rcases hres with ⟨hall1, hlen1, hsum1⟩
            refine ⟨hall1, hlen1, ?_⟩
            rw [hsum1, hr]
            unfold properFracQ termBucketQ signedMagQ
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hrd_ne : (red_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrd_pos)
            have hrr_ratio : (red_rem.val : ℚ) / (red_den.val : ℚ) = (rem.val : ℚ) / (b.term.val : ℚ) := by
              rw [div_eq_div_iff hrd_ne htb_ne]
              have : red_rem.val * b.term.val = rem.val * red_den.val := by
                calc
                  red_rem.val * b.term.val = red_rem.val * (red_den.val * g.val) := by rw [hrd_mul]
                  _ = (red_rem.val * g.val) * red_den.val := by ring
                  _ = rem.val * red_den.val := by rw [hrr_mul]
              exact_mod_cast this
            have hdm_q : (quot.val : ℚ) * (b.term.val : ℚ) + (rem.val : ℚ) = (accVal b.acc : ℚ) := by
              have h1 : ((quot.val * b.term.val + rem.val : Nat) : ℚ) = (m.val : ℚ) := by rw [hdiv_mod]
              push_cast at h1; linarith
            have hdiv : (quot.val : ℚ) + (rem.val : ℚ) / (b.term.val : ℚ) =
                (accVal b.acc : ℚ) / (b.term.val : ℚ) := by
              rw [eq_div_iff htb_ne, add_mul, div_mul_cancel₀ _ htb_ne]; exact hdm_q
            rw [hrr_ratio]; linarith

private theorem termBucketsSumQ_take_succ (l : List TermBucket) (k : Nat) (hk : k < l.length) :
    termBucketsSumQ (l.take (k + 1)) = termBucketsSumQ (l.take k) + termBucketQ l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  generalize l.take k = p
  induction p with
  | nil => simp [termBucketsSumQ]
  | cons x xs ih => simp [termBucketsSumQ, ih]; ring

private theorem split_term_buckets_loop_aux :
    ∀ (fuel : Nat) (term_buckets : Slice TermBucket)
      (int_acc : SignedAcc256) (frac_buckets : alloc.vec.Vec ProperFrac) (i : Std.Usize),
    (∀ b ∈ term_buckets.val, 0 < b.term.val) →
    term_buckets.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val →
    (∀ f ∈ frac_buckets.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) →
    frac_buckets.val.length ≤ i.val →
    i.val ≤ term_buckets.val.length →
    term_buckets.val.length - i.val ≤ fuel →
    (accVal int_acc : ℚ) + properFracsSumQ frac_buckets.val =
      termBucketsSumQ (term_buckets.val.take i.val) →
    split_term_buckets_loop term_buckets int_acc frac_buckets i ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (out_int, out_fracs) =>
          (∀ f ∈ out_fracs.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
          (accVal out_int : ℚ) + properFracsSumQ out_fracs.val =
            termBucketsSumQ term_buckets.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro term_buckets int_acc frac_buckets i _ _ hall_f _ hle hfuel hsum
    unfold split_term_buckets_loop
    rw [loop]
    dsimp only
    have hi_eq : i.val = term_buckets.val.length := by omega
    have hnot : ¬(i < Slice.len term_buckets) := by
      have : (Slice.len term_buckets).val = term_buckets.val.length := by scalar_tac
      scalar_tac
    unfold split_term_buckets_loop.body
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    rw [hi_eq, List.take_length] at hsum
    exact ⟨hall_f, hsum⟩
  | succ n ih =>
    intro term_buckets int_acc frac_buckets i hall_t hmax hall_f hflen hle hfuel hsum
    unfold split_term_buckets_loop
    rw [loop]
    dsimp only
    by_cases hlt : i < Slice.len term_buckets
    · have hi_lt : i.val < term_buckets.val.length := by
        have : (Slice.len term_buckets).val = term_buckets.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          split_term_buckets_loop.body term_buckets int_acc frac_buckets i ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _) => True
            | done (core.result.Result.Ok _) => False
            | cont (val, frac_buckets1, i2) =>
                i2.val = i.val + 1 ∧
                (∀ f ∈ frac_buckets1.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) ∧
                frac_buckets1.val.length ≤ i2.val ∧
                (accVal val : ℚ) + properFracsSumQ frac_buckets1.val =
                  termBucketsSumQ (term_buckets.val.take i2.val) ⦄ := by
        unfold split_term_buckets_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨tb, htb⟩
        have htb_pos : 0 < tb.term.val := hall_t tb (by rw [htb]; exact List.getElem_mem hi_lt)
        have hflen_lt : frac_buckets.val.length < Usize.max := by
          have : MAX_DEBT_DISCOUNT_TRANCHES.val < Usize.max := by
            unfold MAX_DEBT_DISCOUNT_TRANCHES; scalar_tac
          omega
        apply dd_bind_wp (step_term_bucket_split_spec tb int_acc frac_buckets htb_pos hall_f hflen_lt)
        intro res hres
        rcases res with ⟨r, frac_buckets1⟩
        dsimp at hres ⊢
        cases r with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok val =>
          rcases hres with ⟨hall1, hflen1, hsum1⟩
          change (do
            let i2 ← i + 1#usize
            ok (cont (val, frac_buckets1, i2))) ⦃ _ => _ ⦄
          have hi_bound : i.val < Usize.max := by
            have : term_buckets.val.length ≤ Usize.max := by scalar_tac
            omega
          step as ⟨i2, hi2⟩
          refine ⟨by omega, hall1, by omega, ?_⟩
          rw [hi2, termBucketsSumQ_take_succ term_buckets.val i.val hi_lt, ← hsum, ← htb]
          exact hsum1
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨val, frac_buckets1, i2⟩
        rcases hcf_post with ⟨hi2, hall1, hflen1, hsum1⟩
        exact ih term_buckets val frac_buckets1 i2 hall_t hmax hall1 hflen1 (by omega) (by omega) hsum1
    · have hi_eq : i.val = term_buckets.val.length := by
        have : (Slice.len term_buckets).val = term_buckets.val.length := by scalar_tac
        scalar_tac
      unfold split_term_buckets_loop.body
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [hi_eq, List.take_length] at hsum
      exact ⟨hall_f, hsum⟩

-- Permutation preservation of `sort_frac_buckets_by_den`.

private theorem frac_perm_swap_adj :
    ∀ (l : List ProperFrac) (i : Nat) (h : i + 1 < l.length),
      ((l.set i l[i + 1]).set (i + 1) l[i]).Perm l := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
        simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_zero,
          List.getElem_cons_succ]
        exact List.Perm.swap x y ys
    | succ i' =>
      simp only [List.set_cons_succ, List.getElem_cons_succ]
      have h' : i' + 1 < xs.length := by simp at h; omega
      exact (ih i' h').cons x

private theorem sift_frac_down_loop_aux :
    ∀ (fuel : Nat) (buckets : Slice ProperFrac) (j : Std.Usize),
    j.val < buckets.val.length →
    j.val ≤ fuel →
    sift_frac_down_loop buckets j ⦃ out => out.val.Perm buckets.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro buckets j _ hfuel
    unfold sift_frac_down_loop
    rw [loop]
    dsimp only
    have hnot : ¬(j > 0#usize) := by scalar_tac
    unfold sift_frac_down_loop.body
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    exact List.Perm.refl _
  | succ n ih =>
    intro buckets j hj_lt hfuel
    unfold sift_frac_down_loop
    rw [loop]
    dsimp only
    by_cases hgt : j > 0#usize
    · have hj_pos : 0 < j.val := by scalar_tac
      have hbody_spec :
          sift_frac_down_loop.body buckets j ⦃ cf =>
            match cf with
            | done out => out.val.Perm buckets.val
            | cont (s, i) => i.val + 1 = j.val ∧ s.val.Perm buckets.val ⦄ := by
        unfold sift_frac_down_loop.body
        simp only [hgt, ↓reduceIte]
        step as ⟨pf, hpf⟩
        step as ⟨i, hi⟩
        have hi_lt : i.val < buckets.val.length := by omega
        step as ⟨pf1, hpf1⟩
        by_cases hlt_d : pf.den < pf1.den
        · simp only [hlt_d, ↓reduceIte]
          step as ⟨prev, hprev⟩
          step as ⟨b1, hb1⟩
          step as ⟨s, hs⟩
          have hj_eq : j.val = i.val + 1 := by omega
          have hs_val : s.val = (buckets.val.set i.val pf).set j.val prev := by rw [hs, hb1]; rfl
          refine ⟨by omega, ?_⟩
          simp only [hs_val, hpf, hprev, hj_eq]
          exact frac_perm_swap_adj buckets.val i.val (by omega)
        · simp only [hlt_d, ↓reduceIte, WP.spec_ok]
          exact List.Perm.refl _
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done out => simpa using hcf_post
      | cont st =>
        rcases st with ⟨s, i⟩
        rcases hcf_post with ⟨hi_eq, hperm⟩
        have hlen : s.val.length = buckets.val.length := hperm.length_eq
        have hrec := ih s i (by omega) (by omega)
        obtain ⟨out, hout_eq, hout_perm⟩ := WP.spec_imp_exists hrec
        change sift_frac_down_loop s i ⦃ out => out.val.Perm buckets.val ⦄
        rw [hout_eq]; simp only [WP.spec_ok]
        exact hout_perm.trans hperm
    · unfold sift_frac_down_loop.body
      simp only [hgt, ↓reduceIte, WP.spec_ok]
      exact List.Perm.refl _

private theorem sort_frac_buckets_by_den_loop_aux :
    ∀ (fuel : Nat) (buckets : Slice ProperFrac) (i : Std.Usize),
    buckets.val.length - i.val ≤ fuel →
    sort_frac_buckets_by_den_loop buckets i ⦃ out => out.val.Perm buckets.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro buckets i hfuel
    unfold sort_frac_buckets_by_den_loop
    rw [loop]
    dsimp only
    have hnot : ¬(i < Slice.len buckets) := by
      have : (Slice.len buckets).val = buckets.val.length := by scalar_tac
      scalar_tac
    unfold sort_frac_buckets_by_den_loop.body
    simp only [hnot, ↓reduceIte, WP.spec_ok]
    exact List.Perm.refl _
  | succ n ih =>
    intro buckets i hfuel
    unfold sort_frac_buckets_by_den_loop
    rw [loop]
    dsimp only
    by_cases hlt : i < Slice.len buckets
    · have hi_lt : i.val < buckets.val.length := by
        have : (Slice.len buckets).val = buckets.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          sort_frac_buckets_by_den_loop.body buckets i ⦃ cf =>
            match cf with
            | done _ => False
            | cont (b1, i2) => i2.val = i.val + 1 ∧ b1.val.Perm buckets.val ⦄ := by
        unfold sort_frac_buckets_by_den_loop.body
        simp only [hlt, ↓reduceIte]
        apply dd_bind_wp (sift_frac_down_loop_aux i.val buckets i hi_lt (le_refl _))
        intro b1 hb1_perm
        have hi_bound : i.val < Usize.max := by
          have : buckets.val.length ≤ Usize.max := by scalar_tac
          omega
        step as ⟨i2, hi2⟩
        exact ⟨hi2, hb1_perm⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨b1, i2⟩
        rcases hcf_post with ⟨hi2, hb1_perm⟩
        have hlen : b1.val.length = buckets.val.length := hb1_perm.length_eq
        have hrec := ih b1 i2 (by omega)
        obtain ⟨out, hout_eq, hout_perm⟩ := WP.spec_imp_exists hrec
        change sort_frac_buckets_by_den_loop b1 i2 ⦃ out => out.val.Perm buckets.val ⦄
        rw [hout_eq]; simp only [WP.spec_ok]
        exact hout_perm.trans hb1_perm
    · unfold sort_frac_buckets_by_den_loop.body
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact List.Perm.refl _

private theorem add_proper_frac_running_spec
    (int_acc : SignedAcc256) (run item : ProperFrac)
    (hrun_pos : 0 < run.den.val) (hrun_lt : run.rem_mag.val < run.den.val)
    (hitem_pos : 0 < item.den.val) (hitem_lt : item.rem_mag.val < item.den.val) :
    add_proper_frac_running int_acc run item ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (next_int, next_run) =>
          0 < next_run.den.val ∧ next_run.rem_mag.val < next_run.den.val ∧
          (accVal next_int : ℚ) + properFracQ next_run =
            (accVal int_acc : ℚ) + properFracQ run + properFracQ item ⦄ := by
  unfold add_proper_frac_running
  by_cases hi0 : item.rem_mag = 0#u128
  · simp only [hi0, ↓reduceIte, WP.spec_ok]
    refine ⟨hrun_pos, hrun_lt, ?_⟩
    have h0 : item.rem_mag.val = 0 := by rw [hi0]; rfl
    simp [properFracQ, h0, signedMagQ_zero]
  · simp only [hi0, ↓reduceIte]
    step as ⟨g_item, hgi⟩
    have hgi_pos : 0 < g_item.val := by rw [hgi]; exact Nat.gcd_pos_of_pos_right _ hitem_pos
    apply dd_bind_wp (dd_u128_div_wp item.rem_mag g_item hgi_pos)
    intro item_mag him
    apply dd_bind_wp (dd_u128_div_wp item.den g_item hgi_pos)
    intro item_den hid
    have hgi_dvd_m : Nat.gcd item.rem_mag.val item.den.val ∣ item.rem_mag.val := Nat.gcd_dvd_left _ _
    have hgi_dvd_d : Nat.gcd item.rem_mag.val item.den.val ∣ item.den.val := Nat.gcd_dvd_right _ _
    have him_mul : item_mag.val * g_item.val = item.rem_mag.val := by rw [him, hgi]; exact Nat.div_mul_cancel hgi_dvd_m
    have hid_mul : item_den.val * g_item.val = item.den.val := by rw [hid, hgi]; exact Nat.div_mul_cancel hgi_dvd_d
    have hid_pos : 0 < item_den.val := by
      rw [hid, hgi]; exact Nat.div_pos (Nat.le_of_dvd hitem_pos hgi_dvd_d) (Nat.gcd_pos_of_pos_right _ hitem_pos)
    have him_lt : item_mag.val < item_den.val :=
      Nat.lt_of_mul_lt_mul_right (a := g_item.val) (by rw [him_mul, hid_mul]; exact hitem_lt)
    have hitem_eq : signedMagQ item_mag.val item.rem_neg / (item_den.val : ℚ) = properFracQ item := by
      unfold properFracQ
      have h1 : (item_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hid_pos)
      have h2 : (item.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hitem_pos)
      have hcross : item_mag.val * item.den.val = item.rem_mag.val * item_den.val := by
        calc
          item_mag.val * item.den.val = item_mag.val * (item_den.val * g_item.val) := by rw [hid_mul]
          _ = (item_mag.val * g_item.val) * item_den.val := by ring
          _ = item.rem_mag.val * item_den.val := by rw [him_mul]
      have hq : (item_mag.val : ℚ) / (item_den.val : ℚ) = (item.rem_mag.val : ℚ) / (item.den.val : ℚ) := by
        rw [div_eq_div_iff h1 h2]; exact_mod_cast hcross
      cases item.rem_neg <;> simp [signedMagQ, neg_div, hq]
    by_cases hr0 : run.rem_mag = 0#u128
    · simp only [hr0, ↓reduceIte, WP.spec_ok]
      refine ⟨hid_pos, him_lt, ?_⟩
      have h0 : run.rem_mag.val = 0 := by rw [hr0]; rfl
      unfold properFracQ at hitem_eq ⊢
      simp only [h0, signedMagQ_zero, zero_div, add_zero]
      rw [hitem_eq]
    · simp only [hr0, ↓reduceIte]
      step as ⟨g, hg⟩
      have hg_pos : 0 < g.val := by rw [hg]; exact Nat.gcd_pos_of_pos_right _ hid_pos
      apply dd_bind_wp (dd_u128_div_wp item_den g hg_pos)
      intro run_scale hrs
      apply dd_bind_wp (dd_u128_div_wp run.den g hg_pos)
      intro item_scale his
      have hg_dvd_r : Nat.gcd run.den.val item_den.val ∣ run.den.val := Nat.gcd_dvd_left _ _
      have hg_dvd_i : Nat.gcd run.den.val item_den.val ∣ item_den.val := Nat.gcd_dvd_right _ _
      have hrs_mul : run_scale.val * g.val = item_den.val := by rw [hrs, hg]; exact Nat.div_mul_cancel hg_dvd_i
      have his_mul : item_scale.val * g.val = run.den.val := by rw [his, hg]; exact Nat.div_mul_cancel hg_dvd_r
      have hrs_pos : 0 < run_scale.val := by
        rw [hrs, hg]; exact Nat.div_pos (Nat.le_of_dvd hid_pos hg_dvd_i) (Nat.gcd_pos_of_pos_right _ hid_pos)
      have his_pos : 0 < item_scale.val := by
        rw [his, hg]; exact Nat.div_pos (Nat.le_of_dvd hrun_pos hg_dvd_r) (Nat.gcd_pos_of_pos_right _ hid_pos)
      apply dd_bind_wp (dd_u128_checked_mul_wp run.den run_scale)
      intro o ho
      cases o with
      | none => simp only [WP.spec_ok]
      | some common_den =>
        have hcd_pos : 0 < common_den.val := by rw [ho]; exact Nat.mul_pos hrun_pos hrs_pos
        have hcd_alt : common_den.val = item_den.val * item_scale.val := by
          have hmul : common_den.val * g.val = (item_den.val * item_scale.val) * g.val := by
            calc
              common_den.val * g.val = (run.den.val * run_scale.val) * g.val := by rw [ho]
              _ = run.den.val * (run_scale.val * g.val) := by ring
              _ = (item_scale.val * g.val) * item_den.val := by rw [hrs_mul, his_mul]
              _ = (item_den.val * item_scale.val) * g.val := by ring
          exact Nat.eq_of_mul_eq_mul_right hg_pos hmul
        apply dd_bind_wp (dd_u128_checked_mul_wp run.rem_mag run_scale)
        intro o1 ho1
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some lhs =>
          apply dd_bind_wp (dd_u128_checked_mul_wp item_mag item_scale)
          intro o2 ho2
          cases o2 with
          | none => simp only [WP.spec_ok]
          | some rhs =>
            have hl_lt : lhs.val < common_den.val := by
              rw [ho1, ho]; exact Nat.mul_lt_mul_of_pos_right hrun_lt hrs_pos
            have hr_lt : rhs.val < common_den.val := by
              rw [ho2, hcd_alt]; exact Nat.mul_lt_mul_of_pos_right him_lt his_pos
            apply dd_bind_wp
              (add_same_den_proper_spec int_acc lhs run.rem_neg rhs item.rem_neg common_den
                hcd_pos hl_lt hr_lt)
            intro r hr
            cases r with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok, WP.spec_ok]
            | Ok val =>
              rcases val with ⟨next_int, raw1⟩
              dsimp only at hr
              rcases hr with ⟨hraw_den, hraw_lt, hraw_sum⟩
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              change (if raw1.rem_mag = 0#u128 then _ else _) ⦃ _ => _ ⦄
              have hrun_scaled : signedMagQ lhs.val run.rem_neg / (common_den.val : ℚ) = properFracQ run := by
                unfold properFracQ
                have h1 : (common_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcd_pos)
                have h2 : (run.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hrun_pos)
                have hq : (lhs.val : ℚ) / (common_den.val : ℚ) = (run.rem_mag.val : ℚ) / (run.den.val : ℚ) := by
                  rw [div_eq_div_iff h1 h2]
                  have : lhs.val * run.den.val = run.rem_mag.val * common_den.val := by
                    rw [ho1, ho]; ring
                  exact_mod_cast this
                cases run.rem_neg <;> simp [signedMagQ, neg_div, hq]
              have hitem_scaled : signedMagQ rhs.val item.rem_neg / (common_den.val : ℚ) = properFracQ item := by
                rw [← hitem_eq]
                have h1 : (common_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcd_pos)
                have h2 : (item_den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hid_pos)
                have hq : (rhs.val : ℚ) / (common_den.val : ℚ) = (item_mag.val : ℚ) / (item_den.val : ℚ) := by
                  rw [div_eq_div_iff h1 h2]
                  have : rhs.val * item_den.val = item_mag.val * common_den.val := by
                    rw [ho2, hcd_alt]; ring
                  exact_mod_cast this
                cases item.rem_neg <;> simp [signedMagQ, neg_div, hq]
              rw [hrun_scaled, hitem_scaled] at hraw_sum
              by_cases hraw0 : raw1.rem_mag = 0#u128
              · simp only [hraw0, ↓reduceIte, WP.spec_ok]
                refine ⟨by decide, by decide, ?_⟩
                have h0 : raw1.rem_mag.val = 0 := by rw [hraw0]; rfl
                have hraw_q : properFracQ raw1 = 0 := by simp [properFracQ, h0, signedMagQ_zero]
                rw [hraw_q] at hraw_sum
                simpa [properFracQ, signedMagQ_zero] using hraw_sum
              · simp only [hraw0, ↓reduceIte]
                have hraw_den_pos : 0 < raw1.den.val := by rw [hraw_den]; exact hcd_pos
                step as ⟨g_out, hgo⟩
                have hgo_pos : 0 < g_out.val := by rw [hgo]; exact Nat.gcd_pos_of_pos_right _ hraw_den_pos
                apply dd_bind_wp (dd_u128_div_wp raw1.rem_mag g_out hgo_pos)
                intro om hom
                apply dd_bind_wp (dd_u128_div_wp raw1.den g_out hgo_pos)
                intro od hod
                simp only [WP.spec_ok]
                have hgo_dvd_m : Nat.gcd raw1.rem_mag.val raw1.den.val ∣ raw1.rem_mag.val := Nat.gcd_dvd_left _ _
                have hgo_dvd_d : Nat.gcd raw1.rem_mag.val raw1.den.val ∣ raw1.den.val := Nat.gcd_dvd_right _ _
                have hom_mul : om.val * g_out.val = raw1.rem_mag.val := by rw [hom, hgo]; exact Nat.div_mul_cancel hgo_dvd_m
                have hod_mul : od.val * g_out.val = raw1.den.val := by rw [hod, hgo]; exact Nat.div_mul_cancel hgo_dvd_d
                have hod_pos : 0 < od.val := by
                  rw [hod, hgo]; exact Nat.div_pos (Nat.le_of_dvd hraw_den_pos hgo_dvd_d) (Nat.gcd_pos_of_pos_right _ hraw_den_pos)
                have hom_lt : om.val < od.val :=
                  Nat.lt_of_mul_lt_mul_right (a := g_out.val) (by rw [hom_mul, hod_mul, hraw_den]; exact hraw_lt)
                refine ⟨hod_pos, hom_lt, ?_⟩
                have hout_eq : properFracQ { raw1 with rem_mag := om, den := od } = properFracQ raw1 := by
                  unfold properFracQ
                  have h1 : (od.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hod_pos)
                  have h2 : (raw1.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hraw_den_pos)
                  have hcross : om.val * raw1.den.val = raw1.rem_mag.val * od.val := by
                    calc
                      om.val * raw1.den.val = om.val * (od.val * g_out.val) := by rw [hod_mul]
                      _ = (om.val * g_out.val) * od.val := by ring
                      _ = raw1.rem_mag.val * od.val := by rw [hom_mul]
                  have hq : (om.val : ℚ) / (od.val : ℚ) = (raw1.rem_mag.val : ℚ) / (raw1.den.val : ℚ) := by
                    rw [div_eq_div_iff h1 h2]; exact_mod_cast hcross
                  cases raw1.rem_neg <;> simp [signedMagQ, neg_div, hq]
                rw [hout_eq]; exact hraw_sum

private theorem properFracsSumQ_drop_succ (l : List ProperFrac) (i : Nat) (hi : i < l.length) :
    properFracsSumQ (l.drop i) = properFracQ l[i] + properFracsSumQ (l.drop (i + 1)) := by
  have hcons : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hcons]; rfl

private theorem fold_sorted_proper_fracs_body_done_spec
    (target : ℚ) (sorted : Slice ProperFrac)
    (int_acc : SignedAcc256) (run : ProperFrac) (i : Std.Usize)
    (hnot : ¬(i < Slice.len sorted))
    (hsum : (accVal int_acc : ℚ) + properFracQ run = target) :
    fold_sorted_proper_fracs_loop.body sorted int_acc run i ⦃ cf =>
      match cf with
      | cont _ => False
      | done (core.result.Result.Err _) => True
      | done (core.result.Result.Ok out) =>
          0 < out.den.val ∧ Nat.Coprime out.num.val.natAbs out.den.val ∧
          ratVal out = target ⦄ := by
  unfold fold_sorted_proper_fracs_loop.body
  simp only [hnot, ↓reduceIte]
  step as ⟨ro, hro_lt, hro_eq, hro_gt⟩
  cases ro with
  | Less =>
    have hlt : u256Val int_acc.pos < u256Val int_acc.neg := hro_lt.mp rfl
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some m =>
      dsimp only at ho
      step as ⟨o1, ho1⟩
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some out =>
        dsimp only at ho1
        rcases ho1 with ⟨_, hrd, hcop, heq⟩
        refine ⟨hrd, hcop, ?_⟩
        rw [heq, ← hsum]; unfold properFracQ signedMagQ accVal
        simp only [↓reduceIte]
        have hm : (m.val : ℚ) = (u256Val int_acc.neg : ℚ) - (u256Val int_acc.pos : ℚ) := by
          have hq : ((m.val + u256Val int_acc.pos : Nat) : ℚ) = (u256Val int_acc.neg : ℚ) := by rw [ho]
          push_cast at hq; linarith
        push_cast; linarith
  | Equal =>
    have heq_u : u256Val int_acc.pos = u256Val int_acc.neg := hro_eq.mp rfl
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some out =>
      dsimp only at ho
      rcases ho with ⟨_, hrd, hcop, heq⟩
      refine ⟨hrd, hcop, ?_⟩
      rw [heq, ← hsum]; unfold properFracQ accVal
      rw [heq_u, sub_self]; simp [signedMagQ_zero]
  | Greater =>
    have hgt : u256Val int_acc.neg < u256Val int_acc.pos := hro_gt.mp rfl
    step as ⟨o, ho⟩
    cases o with
    | none => simp only [WP.spec_ok]
    | some m =>
      dsimp only at ho
      step as ⟨o1, ho1⟩
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some out =>
        dsimp only at ho1
        rcases ho1 with ⟨_, hrd, hcop, heq⟩
        refine ⟨hrd, hcop, ?_⟩
        rw [heq, ← hsum]; unfold properFracQ signedMagQ accVal
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hm : (m.val : ℚ) = (u256Val int_acc.pos : ℚ) - (u256Val int_acc.neg : ℚ) := by
          have hq : ((m.val + u256Val int_acc.neg : Nat) : ℚ) = (u256Val int_acc.pos : ℚ) := by rw [ho]
          push_cast at hq; linarith
        push_cast; linarith

private theorem fold_sorted_proper_fracs_loop_aux :
    ∀ (fuel : Nat) (target : ℚ) (sorted : Slice ProperFrac)
      (int_acc : SignedAcc256) (run : ProperFrac) (i : Std.Usize),
    (∀ f ∈ sorted.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val) →
    0 < run.den.val →
    run.rem_mag.val < run.den.val →
    i.val ≤ sorted.val.length →
    sorted.val.length - i.val ≤ fuel →
    (accVal int_acc : ℚ) + properFracQ run + properFracsSumQ (sorted.val.drop i.val) = target →
    fold_sorted_proper_fracs_loop int_acc sorted run i ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok out =>
          0 < out.den.val ∧ Nat.Coprime out.num.val.natAbs out.den.val ∧
          ratVal out = target ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro target sorted int_acc run i _ _ _ hle hfuel hsum
    unfold fold_sorted_proper_fracs_loop
    rw [loop]; dsimp only
    have hi_eq : i.val = sorted.val.length := by omega
    have hnot : ¬(i < Slice.len sorted) := by
      have : (Slice.len sorted).val = sorted.val.length := by scalar_tac
      scalar_tac
    have hdrop0 : properFracsSumQ (sorted.val.drop i.val) = 0 := by
      rw [hi_eq, List.drop_length]; rfl
    rw [hdrop0, add_zero] at hsum
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
      (fold_sorted_proper_fracs_body_done_spec target sorted int_acc run i hnot hsum)
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done r =>
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok _ => simp only [WP.spec_ok]; exact hcf_post
  | succ n ih =>
    intro target sorted int_acc run i hall hrun_pos hrun_lt hle hfuel hsum
    unfold fold_sorted_proper_fracs_loop
    rw [loop]; dsimp only
    by_cases hlt : i < Slice.len sorted
    · have hi_lt : i.val < sorted.val.length := by
        have : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          fold_sorted_proper_fracs_loop.body sorted int_acc run i ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _) => True
            | done (core.result.Result.Ok _) => False
            | cont (next_int, next_run, i2) =>
                i2.val = i.val + 1 ∧
                0 < next_run.den.val ∧ next_run.rem_mag.val < next_run.den.val ∧
                (accVal next_int : ℚ) + properFracQ next_run +
                  properFracsSumQ (sorted.val.drop i2.val) = target ⦄ := by
        unfold fold_sorted_proper_fracs_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨pf, hpf⟩
        have ⟨hpf_pos, hpf_lt⟩ := hall pf (by rw [hpf]; exact List.getElem_mem hi_lt)
        apply dd_bind_wp
          (add_proper_frac_running_spec int_acc run pf hrun_pos hrun_lt hpf_pos hpf_lt)
        intro r hr
        cases r with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok, WP.spec_ok]
        | Ok val =>
          rcases val with ⟨next_int, next_run⟩
          dsimp only at hr
          rcases hr with ⟨hnr_pos, hnr_lt, hnr_sum⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          have hi_bound : i.val < Usize.max := by
            have : sorted.val.length ≤ Usize.max := by scalar_tac
            omega
          step as ⟨i2, hi2⟩
          refine ⟨hi2, hnr_pos, hnr_lt, ?_⟩
          have hdrop := properFracsSumQ_drop_succ sorted.val i.val hi_lt
          rw [← hpf] at hdrop
          rw [hi2]; linarith
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨next_int, next_run, i2⟩
        rcases hcf_post with ⟨hi2, hnr_pos, hnr_lt, hsum1⟩
        exact ih target sorted next_int next_run i2 hall hnr_pos hnr_lt (by omega) (by omega) hsum1
    · have hi_eq : i.val = sorted.val.length := by
        have : (Slice.len sorted).val = sorted.val.length := by scalar_tac
        scalar_tac
      have hdrop0 : properFracsSumQ (sorted.val.drop i.val) = 0 := by
        rw [hi_eq, List.drop_length]; rfl
      rw [hdrop0, add_zero] at hsum
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
        (fold_sorted_proper_fracs_body_done_spec target sorted int_acc run i hlt hsum)
      rw [hcf_eq]
      cases cf with
      | cont _ => exact False.elim hcf_post
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => simp only [WP.spec_ok]; exact hcf_post

/-- Exact postcondition bundle for a successful `evaluate_debt_discount` run. -/
structure DebtDiscountOk (reported_ebit reported_ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (a : KernelDebtDiscountAudit) : Prop where
  len_le_max : tranches.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val
  all_pos_terms : AllPosTermPeriods tranches.val
  tranche_count_eq : a.tranche_count.val = tranches.val.length
  total_face_eq : a.total_face_value.val = debtFaceSum tranches.val
  total_proceeds_eq : a.total_net_proceeds.val = debtProceedsSum tranches.val
  net_discount_eq :
    a.net_issuance_discount.val =
      (a.total_face_value.val : Int) - (a.total_net_proceeds.val : Int)
  total_coupon_eq : a.total_nominal_coupon.val = debtCouponSum tranches.val
  total_rep_amort_eq : a.total_reported_amortization.val = debtReportedAmortSum tranches.val
  total_rep_interest_eq :
    a.total_reported_interest_expense.val =
      (a.total_nominal_coupon.val : Int) + a.total_reported_amortization.val
  total_writeoffs_eq :
    a.total_surplus_discount_writeoffs.val = debtSurplusWriteoffSum tranches.val
  true_amort_den_pos : 0 < a.total_true_annual_amortization.den.val
  true_amort_coprime :
    Nat.Coprime a.total_true_annual_amortization.num.val.natAbs
      a.total_true_annual_amortization.den.val
  true_amort_eq :
    ratVal a.total_true_annual_amortization = debtTrueAmortSumQ tranches.val
  eff_interest_den_pos : 0 < a.total_effective_interest_cost.den.val
  eff_interest_coprime :
    Nat.Coprime a.total_effective_interest_cost.num.val.natAbs
      a.total_effective_interest_cost.den.val
  eff_interest_eq :
    ratVal a.total_effective_interest_cost =
      (a.total_nominal_coupon.val : ℚ) + ratVal a.total_true_annual_amortization
  understatement_den_pos : 0 < a.annual_interest_understatement.den.val
  understatement_coprime :
    Nat.Coprime a.annual_interest_understatement.num.val.natAbs
      a.annual_interest_understatement.den.val
  understatement_eq :
    ratVal a.annual_interest_understatement =
      ratVal a.total_true_annual_amortization - (a.total_reported_amortization.val : ℚ)
  restated_ni_den_pos : 0 < a.restated_net_income.den.val
  restated_ni_coprime :
    Nat.Coprime a.restated_net_income.num.val.natAbs a.restated_net_income.den.val
  restated_ni_eq :
    ratVal a.restated_net_income =
      (reported_ni.val : ℚ) - ratVal a.annual_interest_understatement
  artifice_iff :
    a.surplus_writeoff_artifice = true ↔
      0 < a.total_surplus_discount_writeoffs.val ∧ 0 < ratVal a.annual_interest_understatement
  reported_cov_spec :
    match a.reported_coverage_ratio with
    | none => reported_ebit.val < 0 ∨ a.total_reported_interest_expense.val ≤ 0
    | some cov =>
        0 ≤ reported_ebit.val ∧ 0 < a.total_reported_interest_expense.val ∧
        0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
        ratU128Q cov = (reported_ebit.val : ℚ) / (a.total_reported_interest_expense.val : ℚ)
  effective_cov_spec :
    match a.effective_coverage_ratio with
    | none => reported_ebit.val < 0 ∨ ratVal a.total_effective_interest_cost ≤ 0
    | some cov =>
        0 ≤ reported_ebit.val ∧ 0 < ratVal a.total_effective_interest_cost ∧
        0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
        ratU128Q cov = (reported_ebit.val : ℚ) / ratVal a.total_effective_interest_cost

private theorem compute_debt_discount_coverage_spec
    (ebit rep_int : Std.I128) (eff_int : RationalI128)
    (heff_den : 0 < eff_int.den.val) :
    compute_debt_discount_coverage ebit rep_int eff_int ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok (rep_cov, eff_cov) =>
          (match rep_cov with
          | none => ebit.val < 0 ∨ rep_int.val ≤ 0
          | some cov =>
              0 ≤ ebit.val ∧ 0 < rep_int.val ∧
              0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
              ratU128Q cov = (ebit.val : ℚ) / (rep_int.val : ℚ)) ∧
          (match eff_cov with
          | none => ebit.val < 0 ∨ ratVal eff_int ≤ 0
          | some cov =>
              0 ≤ ebit.val ∧ 0 < ratVal eff_int ∧
              0 < cov.den.val ∧ Nat.Coprime cov.num.val cov.den.val ∧
              ratU128Q cov = (ebit.val : ℚ) / ratVal eff_int) ⦄ := by
  unfold compute_debt_discount_coverage
  have heff_den_q : (0 : ℚ) < (eff_int.den.val : ℚ) := by exact_mod_cast heff_den
  by_cases hebit : ebit >= 0#i128
  · have hebit_nn : 0 ≤ ebit.val := by scalar_tac
    simp only [hebit, ↓reduceIte]
    by_cases hrep : rep_int > 0#i128
    · have hrep_pos : 0 < rep_int.val := by scalar_tac
      simp only [hrep, ↓reduceIte]
      step as ⟨o, ho⟩
      cases o with
      | none => simp only [WP.spec_ok]
      | some ebit_u =>
        dsimp only at ho
        have hebu : (ebit_u.val : Int) = ebit.val := ho.1
        step as ⟨o1, ho1⟩
        cases o1 with
        | none => simp only [WP.spec_ok]
        | some rep_int_u =>
          dsimp only at ho1
          have hriu : (rep_int_u.val : Int) = rep_int.val := ho1.1
          have hriu_pos : 0 < rep_int_u.val := by omega
          step as ⟨r, hr⟩
          cases r with
          | Err _ => simp only [WP.spec_ok]
          | Ok cov =>
            dsimp only at hr
            rcases hr with ⟨_, hcd, hcross, hcop⟩
            have hrcov_eq : ratU128Q cov = (ebit.val : ℚ) / (rep_int.val : ℚ) := by
              unfold ratU128Q
              have h1 : (cov.den.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcd)
              have h2 : (rep_int.val : ℚ) ≠ 0 := by exact_mod_cast (Int.ne_of_gt hrep_pos)
              rw [div_eq_div_iff h1 h2]
              have hq1 : (ebit_u.val : ℚ) = (ebit.val : ℚ) := by exact_mod_cast hebu
              have hq2 : (rep_int_u.val : ℚ) = (rep_int.val : ℚ) := by exact_mod_cast hriu
              rw [← hq1, ← hq2]; exact_mod_cast hcross
            by_cases heff : eff_int.num > 0#i128
            · have heff_pos_i : 0 < eff_int.num.val := by scalar_tac
              have heff_pos_q : 0 < ratVal eff_int := by
                unfold ratVal; exact div_pos (by exact_mod_cast heff_pos_i) heff_den_q
              simp only [heff, ↓reduceIte]
              step as ⟨o2, ho2⟩
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some eff_num_u =>
                dsimp only at ho2
                have henu : (eff_num_u.val : Int) = eff_int.num.val := ho2.1
                step as ⟨r1, hr1⟩
                cases r1 with
                | Err _ => simp only [WP.spec_ok]
                | Ok cov1 =>
                  dsimp only at hr1
                  rcases hr1 with ⟨_, _, _, hc1d, hc1_cop, hc1_eq⟩
                  refine ⟨⟨hebit_nn, hrep_pos, hcd, hcop, hrcov_eq⟩,
                    ⟨hebit_nn, heff_pos_q, hc1d, hc1_cop, ?_⟩⟩
                  rw [hc1_eq]; unfold ratU128Q ratVal
                  have hq1 : (ebit_u.val : ℚ) = (ebit.val : ℚ) := by exact_mod_cast hebu
                  have hq2 : (eff_num_u.val : ℚ) = (eff_int.num.val : ℚ) := by exact_mod_cast henu
                  have h1 : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
                  rw [hq1, hq2, h1, div_one]
            · have heff_le_i : eff_int.num.val ≤ 0 := by scalar_tac
              have heff_le_q : ratVal eff_int ≤ 0 := by
                unfold ratVal; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast heff_le_i) (le_of_lt heff_den_q)
              simp only [heff, ↓reduceIte, WP.spec_ok]
              exact ⟨⟨hebit_nn, hrep_pos, hcd, hcop, hrcov_eq⟩, Or.inr heff_le_q⟩
    · have hrep_le : rep_int.val ≤ 0 := by scalar_tac
      simp only [hrep, ↓reduceIte]
      by_cases heff : eff_int.num > 0#i128
      · have heff_pos_i : 0 < eff_int.num.val := by scalar_tac
        have heff_pos_q : 0 < ratVal eff_int := by
          unfold ratVal; exact div_pos (by exact_mod_cast heff_pos_i) heff_den_q
        simp only [heff, ↓reduceIte]
        step as ⟨o, ho⟩
        cases o with
        | none => simp only [WP.spec_ok]
        | some ebit_u =>
          dsimp only at ho
          have hebu : (ebit_u.val : Int) = ebit.val := ho.1
          step as ⟨o1, ho1⟩
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some eff_num_u =>
            dsimp only at ho1
            have henu : (eff_num_u.val : Int) = eff_int.num.val := ho1.1
            step as ⟨r, hr⟩
            cases r with
            | Err _ => simp only [WP.spec_ok]
            | Ok cov1 =>
              dsimp only at hr
              rcases hr with ⟨_, _, _, hc1d, hc1_cop, hc1_eq⟩
              refine ⟨Or.inr hrep_le, ⟨hebit_nn, heff_pos_q, hc1d, hc1_cop, ?_⟩⟩
              rw [hc1_eq]; unfold ratU128Q ratVal
              have hq1 : (ebit_u.val : ℚ) = (ebit.val : ℚ) := by exact_mod_cast hebu
              have hq2 : (eff_num_u.val : ℚ) = (eff_int.num.val : ℚ) := by exact_mod_cast henu
              have h1 : ((1#u128 : Std.U128).val : ℚ) = 1 := by norm_num
              rw [hq1, hq2, h1, div_one]
      · have heff_le_i : eff_int.num.val ≤ 0 := by scalar_tac
        have heff_le_q : ratVal eff_int ≤ 0 := by
          unfold ratVal; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast heff_le_i) (le_of_lt heff_den_q)
        simp only [heff, ↓reduceIte, WP.spec_ok]
        exact ⟨Or.inr hrep_le, Or.inr heff_le_q⟩
  · have hebit_neg : ebit.val < 0 := by scalar_tac
    simp only [hebit, ↓reduceIte, WP.spec_ok]
    exact ⟨Or.inl hebit_neg, Or.inl hebit_neg⟩

private theorem finalize_debt_discount_audit_spec
    (reported_ebit reported_ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche)
    (tranche_count : Std.Usize)
    (total_face total_proceeds total_coupon : Std.U128)
    (reported_amort_acc : SignedAcc256)
    (total_writeoffs : Std.U128)
    (total_true_amort : RationalI128)
    (hlen_max : tranches.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val)
    (hpos_terms : AllPosTermPeriods tranches.val)
    (htc : tranche_count.val = tranches.val.length)
    (hface : total_face.val = debtFaceSum tranches.val)
    (hproc : total_proceeds.val = debtProceedsSum tranches.val)
    (hcoup : total_coupon.val = debtCouponSum tranches.val)
    (hrep_am : accVal reported_amort_acc = debtReportedAmortSum tranches.val)
    (hwo : total_writeoffs.val = debtSurplusWriteoffSum tranches.val)
    (hta_den : 0 < total_true_amort.den.val)
    (hta_cop : Nat.Coprime total_true_amort.num.val.natAbs total_true_amort.den.val)
    (hta_eq : ratVal total_true_amort = debtTrueAmortSumQ tranches.val) :
    finalize_debt_discount_audit reported_ebit reported_ni tranche_count
      total_face total_proceeds total_coupon reported_amort_acc total_writeoffs
      total_true_amort ⦃ res =>
        match res with
        | core.result.Result.Err _ => True
        | core.result.Result.Ok a => DebtDiscountOk reported_ebit reported_ni tranches a ⦄ := by
  unfold finalize_debt_discount_audit
  step as ⟨o, ho⟩
  cases o with
  | none => simp only [WP.spec_ok]
  | some net_disc =>
    dsimp only at ho
    step as ⟨o1, ho1⟩
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some tot_rep_amort =>
      dsimp only at ho1
      step as ⟨o2, ho2⟩
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some rep_int_pos =>
        dsimp only at ho2
        step as ⟨o3, ho3⟩
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some tot_rep_int =>
          dsimp only at ho3
          have hrep_int_val : tot_rep_int.val = (total_coupon.val : Int) + tot_rep_amort.val := by
            dsimp only [accVal] at ho1 ho3
            omega
          step as ⟨i, hi⟩
          step as ⟨o4, ho4⟩
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some eff_int =>
            dsimp only at ho4
            rcases ho4 with ⟨_, heff_den, heff_cop, heff_raw⟩
            have heff_eq : ratVal eff_int =
                (total_coupon.val : ℚ) + ratVal total_true_amort := by
              rw [heff_raw, hi, signedMagQ_of_i128]
              unfold signedMagQ ratVal; simp only [Bool.false_eq_true, ↓reduceIte]
            step as ⟨i1, hi1⟩
            step as ⟨o5, ho5⟩
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some under =>
              dsimp only at ho5
              rcases ho5 with ⟨_, hund_den, hund_cop, hund_raw⟩
              have hund_eq : ratVal under =
                  ratVal total_true_amort - (tot_rep_amort.val : ℚ) := by
                rw [hund_raw, hi1, hi, signedMagQ_neg_i128, signedMagQ_of_i128]
                unfold ratVal; ring
              step as ⟨i2, hi2⟩
              step as ⟨i3, hi3⟩
              step as ⟨o6, ho6⟩
              cases o6 with
              | none => simp only [WP.spec_ok]
              | some rest_ni =>
                dsimp only at ho6
                rcases ho6 with ⟨_, hrni_den, hrni_cop, hrni_raw⟩
                have hrni_eq : ratVal rest_ni = (reported_ni.val : ℚ) - ratVal under := by
                  rw [hrni_raw, hi2, hi3, signedMagQ_of_i128, signedMagQ_neg_i128]
                  unfold ratVal; ring
                have hart_wp :
                    (if total_writeoffs > 0#u128 then ok (decide (under.num > 0#i128)) else ok false) ⦃ art =>
                      art = true ↔ 0 < total_writeoffs.val ∧ 0 < ratVal under ⦄ := by
                  have hund_den_q : (0 : ℚ) < (under.den.val : ℚ) := by exact_mod_cast hund_den
                  by_cases hwo_pos : total_writeoffs > 0#u128
                  · have hwv : 0 < total_writeoffs.val := by scalar_tac
                    simp only [hwo_pos, ↓reduceIte, WP.spec_ok]
                    constructor
                    · intro hdec
                      have hgt : under.num > 0#i128 := of_decide_eq_true hdec
                      have hpos_i : 0 < under.num.val := by scalar_tac
                      exact ⟨hwv, by unfold ratVal; exact div_pos (by exact_mod_cast hpos_i) hund_den_q⟩
                    · rintro ⟨_, hpos_q⟩
                      unfold ratVal at hpos_q
                      have hnum_q : (0 : ℚ) < (under.num.val : ℚ) := by
                        by_contra hle
                        have : (under.num.val : ℚ) / (under.den.val : ℚ) ≤ 0 :=
                          div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hund_den_q)
                        linarith
                      have hnum_i : 0 < under.num.val := by exact_mod_cast hnum_q
                      exact decide_eq_true (by scalar_tac)
                  · have hwv : total_writeoffs.val = 0 := by scalar_tac
                    simp only [hwo_pos, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
                    rintro ⟨h1, _⟩; omega
                apply dd_bind_wp hart_wp
                intro art hart
                apply dd_bind_wp
                  (compute_debt_discount_coverage_spec reported_ebit tot_rep_int eff_int heff_den)
                intro r hr
                cases r with
                | Err _ =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    bind_tc_ok, WP.spec_ok]
                | Ok covs =>
                  rcases covs with ⟨rep_cov, eff_cov⟩
                  rcases hr with ⟨hrcov, hecov⟩
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
                  refine {
                    len_le_max := hlen_max
                    all_pos_terms := hpos_terms
                    tranche_count_eq := htc
                    total_face_eq := hface
                    total_proceeds_eq := hproc
                    net_discount_eq := ho
                    total_coupon_eq := hcoup
                    total_rep_amort_eq := by rw [ho1, hrep_am]
                    total_rep_interest_eq := hrep_int_val
                    total_writeoffs_eq := hwo
                    true_amort_den_pos := hta_den
                    true_amort_coprime := hta_cop
                    true_amort_eq := hta_eq
                    eff_interest_den_pos := heff_den
                    eff_interest_coprime := heff_cop
                    eff_interest_eq := heff_eq
                    understatement_den_pos := hund_den
                    understatement_coprime := hund_cop
                    understatement_eq := hund_eq
                    restated_ni_den_pos := hrni_den
                    restated_ni_coprime := hrni_cop
                    restated_ni_eq := hrni_eq
                    artifice_iff := hart
                    reported_cov_spec := hrcov
                    effective_cov_spec := hecov
                  }

private structure DebtLoopInv (tranches : List KernelDebtDiscountTranche)
    (face proc coup : Nat) (rep_acc : SignedAcc256) (wo : Nat)
    (buckets : List TermBucket) (idx : Nat) : Prop where
  idx_le : idx ≤ tranches.length
  pos_prefix : AllPosTermPeriods (tranches.take idx)
  face_eq : face = debtFaceSum (tranches.take idx)
  proc_eq : proc = debtProceedsSum (tranches.take idx)
  coup_eq : coup = debtCouponSum (tranches.take idx)
  rep_eq : accVal rep_acc = debtReportedAmortSum (tranches.take idx)
  wo_eq : wo = debtSurplusWriteoffSum (tranches.take idx)
  buckets_pos : ∀ b ∈ buckets, 0 < b.term.val
  buckets_len : buckets.length ≤ idx
  buckets_sum : termBucketsSumQ buckets = debtTrueAmortSumQ (tranches.take idx)

private theorem evaluate_debt_discount_body_done_spec
    (ebit ni : Std.I128) (tranches : Slice KernelDebtDiscountTranche)
    (face proc coup : Std.U128) (rep_acc : SignedAcc256) (wo : Std.U128)
    (buckets : alloc.vec.Vec TermBucket) (idx : Std.Usize)
    (hmax : tranches.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val)
    (hnot : ¬(idx < Slice.len tranches))
    (hidx_eq : idx.val = tranches.val.length)
    (hinv : DebtLoopInv tranches.val face.val proc.val coup.val rep_acc wo.val buckets.val idx.val) :
    evaluate_debt_discount_loop.body ebit ni tranches face proc coup rep_acc wo buckets idx ⦃ cf =>
      match cf with
      | cont _ => False
      | done (core.result.Result.Err _) => True
      | done (core.result.Result.Ok a) => DebtDiscountOk ebit ni tranches a ⦄ := by
  unfold evaluate_debt_discount_loop.body
  simp only [hnot, ↓reduceIte]
  have htake : tranches.val.take idx.val = tranches.val := by rw [hidx_eq, List.take_length]
  have hpos_all : AllPosTermPeriods tranches.val := by rw [← htake]; exact hinv.pos_prefix
  have hface_all : face.val = debtFaceSum tranches.val := by rw [← htake]; exact hinv.face_eq
  have hproc_all : proc.val = debtProceedsSum tranches.val := by rw [← htake]; exact hinv.proc_eq
  have hcoup_all : coup.val = debtCouponSum tranches.val := by rw [← htake]; exact hinv.coup_eq
  have hrep_all : accVal rep_acc = debtReportedAmortSum tranches.val := by rw [← htake]; exact hinv.rep_eq
  have hwo_all : wo.val = debtSurplusWriteoffSum tranches.val := by rw [← htake]; exact hinv.wo_eq
  have hsum_all : termBucketsSumQ buckets.val = debtTrueAmortSumQ tranches.val := by
    rw [← htake]; exact hinv.buckets_sum
  have hblen_max : buckets.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val := by
    have := hinv.buckets_len; omega
  simp only [alloc.vec.Vec.deref]
  let s_tb : Slice TermBucket := ⟨buckets.val, buckets.property⟩
  apply dd_bind_wp
    (split_term_buckets_loop_aux s_tb.val.length s_tb SignedAcc256.ZERO
      (alloc.vec.Vec.new ProperFrac) 0#usize hinv.buckets_pos hblen_max
      (by intro f hf; simp at hf) (by simp) (Nat.zero_le _) (by scalar_tac)
      (by simp [accVal, SignedAcc256.ZERO, u256Val, properFracsSumQ, termBucketsSumQ]))
  intro r hr
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok, WP.spec_ok]
  | Ok val =>
    rcases val with ⟨int_acc, frac_buckets⟩
    dsimp only at hr
    rcases hr with ⟨hall_f, hsplit_sum⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, alloc.vec.Vec.deref_mut,
      bind_tc_ok]
    let s_fb : Slice ProperFrac := ⟨frac_buckets.val, frac_buckets.property⟩
    apply dd_bind_wp (sort_frac_buckets_by_den_loop_aux s_fb.val.length s_fb 1#usize (by omega))
    intro s2 hs2_perm
    have hs2_all : ∀ f ∈ s2.val, 0 < f.den.val ∧ f.rem_mag.val < f.den.val := by
      intro f hf; exact hall_f f (hs2_perm.mem_iff.mp hf)
    have hs2_sum : (accVal int_acc : ℚ) + properFracsSumQ s2.val = debtTrueAmortSumQ tranches.val := by
      rw [properFracsSumQ_perm hs2_perm, hsplit_sum, hsum_all]
    apply dd_bind_wp
      (fold_sorted_proper_fracs_loop_aux s2.val.length (debtTrueAmortSumQ tranches.val)
        ⟨s2.val, s2.property⟩ int_acc { rem_mag := 0#u128, rem_neg := false, den := 1#u128 }
        0#usize hs2_all (by decide) (by decide) (Nat.zero_le _) (by scalar_tac)
        (by simpa [properFracQ, signedMagQ_zero] using hs2_sum))
    intro r1 hr1
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok, WP.spec_ok]
    | Ok val1 =>
      dsimp only at hr1
      rcases hr1 with ⟨hta_den, hta_cop, hta_eq⟩
      simp only [bind_tc_ok]
      apply dd_bind_wp
        (finalize_debt_discount_audit_spec ebit ni tranches (Slice.len tranches)
          face proc coup rep_acc wo val1 hmax hpos_all (by scalar_tac)
          hface_all hproc_all hcoup_all hrep_all hwo_all hta_den hta_cop hta_eq)
      intro r2 hr2
      cases r2 with
      | Err _ => simp only [WP.spec_ok]
      | Ok _ => simp only [WP.spec_ok]; exact hr2

private theorem evaluate_debt_discount_loop_aux :
    ∀ (fuel : Nat) (ebit ni : Std.I128) (tranches : Slice KernelDebtDiscountTranche)
      (face proc coup : Std.U128) (rep_acc : SignedAcc256) (wo : Std.U128)
      (buckets : alloc.vec.Vec TermBucket) (idx : Std.Usize),
    tranches.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val →
    tranches.val.length - idx.val ≤ fuel →
    DebtLoopInv tranches.val face.val proc.val coup.val rep_acc wo.val buckets.val idx.val →
    evaluate_debt_discount_loop ebit ni tranches face proc coup rep_acc wo buckets idx ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok a => DebtDiscountOk ebit ni tranches a ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro ebit ni tranches face proc coup rep_acc wo buckets idx hmax hfuel hinv
    unfold evaluate_debt_discount_loop
    rw [loop]; dsimp only
    have hidx_eq : idx.val = tranches.val.length := by have := hinv.idx_le; omega
    have hnot : ¬(idx < Slice.len tranches) := by
      have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
      (evaluate_debt_discount_body_done_spec ebit ni tranches face proc coup rep_acc wo buckets idx hmax hnot hidx_eq hinv)
    rw [hcf_eq]
    cases cf with
    | cont _ => exact False.elim hcf_post
    | done r =>
      cases r with
      | Err _ => simp only [WP.spec_ok]
      | Ok _ => simp only [WP.spec_ok]; exact hcf_post
  | succ n ih =>
    intro ebit ni tranches face proc coup rep_acc wo buckets idx hmax hfuel hinv
    unfold evaluate_debt_discount_loop
    rw [loop]; dsimp only
    by_cases hlt : idx < Slice.len tranches
    · have hidx_lt : idx.val < tranches.val.length := by
        have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        scalar_tac
      have hbody_spec :
          evaluate_debt_discount_loop.body ebit ni tranches face proc coup rep_acc wo buckets idx ⦃ cf =>
            match cf with
            | done (core.result.Result.Err _) => True
            | done (core.result.Result.Ok _) => False
            | cont (nf, np, nc, nra, nwo, nb, nidx) =>
                nidx.val = idx.val + 1 ∧
                DebtLoopInv tranches.val nf.val np.val nc.val nra nwo.val nb.val nidx.val ⦄ := by
        unfold evaluate_debt_discount_loop.body
        simp only [hlt, ↓reduceIte]
        step as ⟨t, ht⟩
        by_cases ht0 : t.term_periods = 0#u128
        · simp only [ht0, ↓reduceIte, WP.spec_ok]
        · simp only [ht0, ↓reduceIte]
          have ht_pos : 0 < t.term_periods.val := by by_contra hle; exact ht0 (by scalar_tac)
          apply dd_bind_wp (dd_u128_checked_add_wp face t.face_value)
          intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some next_face =>
            apply dd_bind_wp (dd_u128_checked_add_wp proc t.net_proceeds)
            intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some next_proc =>
              apply dd_bind_wp (dd_u128_checked_add_wp coup t.annual_nominal_coupon)
              intro o2 ho2
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some next_coup =>
                step as ⟨o3, ho3⟩
                cases o3 with
                | none => simp only [WP.spec_ok]
                | some next_rep_acc =>
                  dsimp only at ho3
                  apply dd_bind_wp (dd_u128_checked_add_wp wo t.discount_written_off_to_surplus)
                  intro o4 ho4
                  cases o4 with
                  | none => simp only [WP.spec_ok]
                  | some next_wo =>
                    have hblen_lt : buckets.val.length < Usize.max := by
                      have : MAX_DEBT_DISCOUNT_TRANCHES.val < Usize.max := by
                        unfold MAX_DEBT_DISCOUNT_TRANCHES; scalar_tac
                      have := hinv.buckets_len; omega
                    apply dd_bind_wp
                      (add_to_term_bucket_spec buckets t.term_periods t.face_value t.net_proceeds
                        ht_pos hinv.buckets_pos hblen_lt)
                    intro res hres
                    rcases res with ⟨r, buckets1⟩
                    dsimp at hres ⊢
                    cases r with
                    | Err _ =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                    | Ok u =>
                      cases u
                      rcases hres with ⟨hb1_pos, hb1_len, hb1_sum⟩
                      change (do
                        let idx1 ← idx + 1#usize
                        ok (cont (next_face, next_proc, next_coup, next_rep_acc, next_wo, buckets1, idx1))) ⦃ _ => _ ⦄
                      have hidx_bound : idx.val < Usize.max := by
                        have : tranches.val.length ≤ Usize.max := by scalar_tac
                        omega
                      step as ⟨idx1, hidx1⟩
                      refine ⟨hidx1, {
                        idx_le := by omega
                        pos_prefix := by
                          intro x hx
                          rw [hidx1, List.take_add_one, List.getElem?_eq_getElem hidx_lt,
                            Option.toList_some, List.mem_append, List.mem_singleton] at hx
                          rcases hx with h_old | h_new
                          · exact hinv.pos_prefix x h_old
                          · rw [h_new, ← ht]; exact ht_pos
                        face_eq := by
                          rw [hidx1, debtFaceSum_take_succ tranches.val idx.val hidx_lt, ← hinv.face_eq, ← ht]
                          exact ho
                        proc_eq := by
                          rw [hidx1, debtProceedsSum_take_succ tranches.val idx.val hidx_lt, ← hinv.proc_eq, ← ht]
                          exact ho1
                        coup_eq := by
                          rw [hidx1, debtCouponSum_take_succ tranches.val idx.val hidx_lt, ← hinv.coup_eq, ← ht]
                          exact ho2
                        rep_eq := by
                          rw [hidx1, debtReportedAmortSum_take_succ tranches.val idx.val hidx_lt, ← hinv.rep_eq, ← ht]
                          exact ho3
                        wo_eq := by
                          rw [hidx1, debtSurplusWriteoffSum_take_succ tranches.val idx.val hidx_lt, ← hinv.wo_eq, ← ht]
                          exact ho4
                        buckets_pos := hb1_pos
                        buckets_len := by have := hinv.buckets_len; omega
                        buckets_sum := by
                          rw [hidx1, debtTrueAmortSumQ_take_succ tranches.val idx.val hidx_lt,
                            ← hinv.buckets_sum, ← ht]
                          exact hb1_sum
                      }⟩
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists hbody_spec
      rw [hcf_eq]
      cases cf with
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => exact False.elim hcf_post
      | cont st =>
        rcases st with ⟨nf, np, nc, nra, nwo, nb, nidx⟩
        rcases hcf_post with ⟨hnidx, hinv1⟩
        exact ih ebit ni tranches nf np nc nra nwo nb nidx hmax (by omega) hinv1
    · have hidx_eq : idx.val = tranches.val.length := by
        have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
        have := hinv.idx_le; scalar_tac
      obtain ⟨cf, hcf_eq, hcf_post⟩ := WP.spec_imp_exists
        (evaluate_debt_discount_body_done_spec ebit ni tranches face proc coup rep_acc wo buckets idx hmax hlt hidx_eq hinv)
      rw [hcf_eq]
      cases cf with
      | cont _ => exact False.elim hcf_post
      | done r =>
        cases r with
        | Err _ => simp only [WP.spec_ok]
        | Ok _ => simp only [WP.spec_ok]; exact hcf_post

/-- Exact specification of `evaluate_debt_discount`. -/
@[step]
theorem evaluate_debt_discount_spec (reported_ebit reported_ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) :
    evaluate_debt_discount reported_ebit reported_ni tranches ⦃ res =>
      match res with
      | core.result.Result.Err _ => True
      | core.result.Result.Ok a => DebtDiscountOk reported_ebit reported_ni tranches a ⦄ := by
  unfold evaluate_debt_discount
  by_cases hgt : Slice.len tranches > MAX_DEBT_DISCOUNT_TRANCHES
  · simp only [hgt, ↓reduceIte, WP.spec_ok]
  · simp only [hgt, ↓reduceIte]
    have hmax : tranches.val.length ≤ MAX_DEBT_DISCOUNT_TRANCHES.val := by
      have : (Slice.len tranches).val = tranches.val.length := by scalar_tac
      scalar_tac
    apply evaluate_debt_discount_loop_aux tranches.val.length reported_ebit reported_ni tranches
      0#u128 0#u128 0#u128 SignedAcc256.ZERO 0#u128 (alloc.vec.Vec.new TermBucket) 0#usize
      hmax (by scalar_tac)
    refine {
      idx_le := Nat.zero_le _
      pos_prefix := by intro t ht; simp at ht
      face_eq := by simp [debtFaceSum]
      proc_eq := by simp [debtProceedsSum]
      coup_eq := by simp [debtCouponSum]
      rep_eq := by simp [accVal, SignedAcc256.ZERO, u256Val, debtReportedAmortSum]
      wo_eq := by simp [debtSurplusWriteoffSum]
      buckets_pos := by intro b hb; simp at hb
      buckets_len := by simp
      buckets_sum := by simp [termBucketsSumQ, debtTrueAmortSumQ]
    }

/-- **Bond-Life Discount Amortization Conservation**:
    For a single funded debt tranche `[t]`, straight-line true annual
    amortization multiplied by `term_periods` conserves the exact total
    issuance discount `face_value - net_proceeds`. -/
theorem debt_discount_life_conservation (ebit ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (t : KernelDebtDiscountTranche)
    (a : KernelDebtDiscountAudit)
    (hsingle : tranches.val = [t])
    (hok : evaluate_debt_discount ebit ni tranches = ok (core.result.Result.Ok a)) :
    (t.term_periods.val : ℚ) * ratVal a.total_true_annual_amortization =
      (t.face_value.val : ℚ) - (t.net_proceeds.val : ℚ) := by
  have hspec := evaluate_debt_discount_spec ebit ni tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have ht_pos : 0 < t.term_periods.val := hspec.all_pos_terms t (by rw [hsingle]; simp)
  have ht_ne : (t.term_periods.val : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht_pos)
  rw [hspec.true_amort_eq, hsingle]
  simp only [debtTrueAmortSumQ, add_zero]
  exact mul_div_cancel₀ _ ht_ne

/-- **Earnings-Interest Restatement Conservation**:
    Restating omitted bond-discount amortization shifts expense between
    interest and net income while strictly conserving pre-interest income:
    `restated_net_income + total_effective_interest_cost =
      reported_net_income + total_reported_interest_expense`. -/
theorem debt_discount_earnings_interest_conservation (ebit ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (a : KernelDebtDiscountAudit)
    (hok : evaluate_debt_discount ebit ni tranches = ok (core.result.Result.Ok a)) :
    ratVal a.restated_net_income + ratVal a.total_effective_interest_cost =
      (ni.val : ℚ) + (a.total_reported_interest_expense.val : ℚ) := by
  have hspec := evaluate_debt_discount_spec ebit ni tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  rw [hspec.restated_ni_eq, hspec.eff_interest_eq, hspec.understatement_eq, hspec.total_rep_interest_eq]
  push_cast; ring

/-- **Associated Gas & Electric Surplus Write-Off Artifice Law** (Ch. 32, pp. 433-434):
    For a discount issue (`net_proceeds < face_value`) whose unamortized
    discount is written off directly to surplus (`discount_written_off_to_surplus > 0`)
    with zero reported amortization in income, `surplus_writeoff_artifice = true`,
    effective interest strictly exceeds the nominal coupon, and restated net
    income is strictly below reported net income. -/
theorem debt_discount_surplus_writeoff_artifice_law (ebit ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (t : KernelDebtDiscountTranche)
    (a : KernelDebtDiscountAudit)
    (hsingle : tranches.val = [t])
    (hdisc : t.net_proceeds.val < t.face_value.val)
    (hrep0 : t.reported_amortization_in_income.val = 0)
    (hwo : 0 < t.discount_written_off_to_surplus.val)
    (hok : evaluate_debt_discount ebit ni tranches = ok (core.result.Result.Ok a)) :
    a.surplus_writeoff_artifice = true ∧
    (a.total_nominal_coupon.val : ℚ) < ratVal a.total_effective_interest_cost ∧
    ratVal a.restated_net_income < (ni.val : ℚ) := by
  have hspec := evaluate_debt_discount_spec ebit ni tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have ht_pos : (0 : ℚ) < (t.term_periods.val : ℚ) := by
    exact_mod_cast hspec.all_pos_terms t (by rw [hsingle]; simp)
  have hta_pos : 0 < ratVal a.total_true_annual_amortization := by
    rw [hspec.true_amort_eq, hsingle]
    simp only [debtTrueAmortSumQ, add_zero]
    have hnum_pos : (0 : ℚ) < (t.face_value.val : ℚ) - (t.net_proceeds.val : ℚ) := by
      have : (t.net_proceeds.val : ℚ) < (t.face_value.val : ℚ) := by exact_mod_cast hdisc
      linarith
    exact div_pos hnum_pos ht_pos
  have hrep_zero : a.total_reported_amortization.val = 0 := by
    rw [hspec.total_rep_amort_eq, hsingle]; simp [debtReportedAmortSum, hrep0]
  have hund_pos : 0 < ratVal a.annual_interest_understatement := by
    rw [hspec.understatement_eq, hrep_zero]; simp [hta_pos]
  have hwo_pos : 0 < a.total_surplus_discount_writeoffs.val := by
    rw [hspec.total_writeoffs_eq, hsingle]; simp [debtSurplusWriteoffSum, hwo]
  refine ⟨hspec.artifice_iff.mpr ⟨hwo_pos, hund_pos⟩, ?_, ?_⟩
  · rw [hspec.eff_interest_eq]; linarith
  · rw [hspec.restated_ni_eq]; linarith

/-- **Interest-Coverage Illusion Law**:
    Whenever `EBIT > 0` and `0 < reported_interest < effective_interest`, both
    coverage ratios exist and effective interest coverage is strictly lower
    than reported interest coverage. -/
theorem debt_discount_coverage_illusion_law (ebit ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (a : KernelDebtDiscountAudit)
    (hebit : 0 < ebit.val)
    (hrep_pos : 0 < a.total_reported_interest_expense.val)
    (hunder : (a.total_reported_interest_expense.val : ℚ) < ratVal a.total_effective_interest_cost)
    (hok : evaluate_debt_discount ebit ni tranches = ok (core.result.Result.Ok a)) :
    ∃ rep_cov eff_cov,
      a.reported_coverage_ratio = some rep_cov ∧
      a.effective_coverage_ratio = some eff_cov ∧
      ratU128Q eff_cov < ratU128Q rep_cov := by
  have hspec := evaluate_debt_discount_spec ebit ni tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  have hrep_q : (0 : ℚ) < (a.total_reported_interest_expense.val : ℚ) := by exact_mod_cast hrep_pos
  have heff_q : (0 : ℚ) < ratVal a.total_effective_interest_cost := by linarith
  have hrc := hspec.reported_cov_spec
  have hec := hspec.effective_cov_spec
  cases hrc_eq : a.reported_coverage_ratio with
  | none =>
    rw [hrc_eq] at hrc; omega
  | some rep_cov =>
    cases hec_eq : a.effective_coverage_ratio with
    | none =>
      rw [hec_eq] at hec
      rcases hec with h1 | h2
      · omega
      · linarith
    | some eff_cov =>
      rw [hrc_eq] at hrc; rw [hec_eq] at hec
      refine ⟨rep_cov, eff_cov, rfl, rfl, ?_⟩
      rw [hrc.2.2.2.2, hec.2.2.2.2]
      have hebit_q : (0 : ℚ) < (ebit.val : ℚ) := by exact_mod_cast hebit
      rw [div_lt_div_iff₀ heff_q hrep_q]
      nlinarith

/-- **Par Issuance Identity and Pure Premium Benefit Law**:
    1. When every tranche is issued at par (`net_proceeds = face_value`) with
       zero reported amortization, true annual amortization and understatement
       are zero, effective interest equals the nominal coupon, restated net
       income equals reported net income, and `surplus_writeoff_artifice = false`.
    2. When `tranches` is non-empty and every tranche is issued at a strict
       premium (`face_value < net_proceeds`), true annual amortization is
       strictly negative and effective interest is strictly below the nominal
       coupon. -/
theorem debt_discount_par_issuance_and_premium_laws (ebit ni : Std.I128)
    (tranches : Slice KernelDebtDiscountTranche) (a : KernelDebtDiscountAudit)
    (hok : evaluate_debt_discount ebit ni tranches = ok (core.result.Result.Ok a)) :
    ((∀ t ∈ tranches.val, t.net_proceeds = t.face_value ∧ t.reported_amortization_in_income.val = 0) →
      ratVal a.total_true_annual_amortization = 0 ∧
      ratVal a.total_effective_interest_cost = (a.total_nominal_coupon.val : ℚ) ∧
      ratVal a.restated_net_income = (ni.val : ℚ) ∧
      a.surplus_writeoff_artifice = false) ∧
    ((tranches.val ≠ [] ∧ ∀ t ∈ tranches.val, t.face_value.val < t.net_proceeds.val) →
      ratVal a.total_true_annual_amortization < 0 ∧
      ratVal a.total_effective_interest_cost < (a.total_nominal_coupon.val : ℚ)) := by
  have hspec := evaluate_debt_discount_spec ebit ni tranches
  rw [hok] at hspec
  simp only [WP.spec_ok] at hspec
  constructor
  · intro hpar
    have hta0 : debtTrueAmortSumQ tranches.val = 0 := by
      have haux : ∀ l : List KernelDebtDiscountTranche,
          (∀ t ∈ l, t.net_proceeds = t.face_value) → debtTrueAmortSumQ l = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x (by simp)
          have hxs := ih (fun y hy => hl y (by simp [hy]))
          simp [debtTrueAmortSumQ, hx, hxs]
      exact haux tranches.val (fun t ht => (hpar t ht).1)
    have hrep0 : debtReportedAmortSum tranches.val = 0 := by
      have haux : ∀ l : List KernelDebtDiscountTranche,
          (∀ t ∈ l, t.reported_amortization_in_income.val = 0) → debtReportedAmortSum l = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx := hl x (by simp)
          have hxs := ih (fun y hy => hl y (by simp [hy]))
          simp [debtReportedAmortSum, hx, hxs]
      exact haux tranches.val (fun t ht => (hpar t ht).2)
    have hta : ratVal a.total_true_annual_amortization = 0 := by rw [hspec.true_amort_eq, hta0]
    have hrep : a.total_reported_amortization.val = 0 := by rw [hspec.total_rep_amort_eq, hrep0]
    have hund : ratVal a.annual_interest_understatement = 0 := by
      rw [hspec.understatement_eq, hta, hrep]; simp
    refine ⟨hta, by rw [hspec.eff_interest_eq, hta, add_zero],
      by rw [hspec.restated_ni_eq, hund, sub_zero], ?_⟩
    cases hart : a.surplus_writeoff_artifice with
    | false => rfl
    | true =>
      have ⟨_, hpos⟩ := hspec.artifice_iff.mp hart
      linarith
  · rintro ⟨hne, hprem⟩
    have hneg : debtTrueAmortSumQ tranches.val < 0 := by
      have haux : ∀ l : List KernelDebtDiscountTranche,
          l ≠ [] → AllPosTermPeriods l →
          (∀ t ∈ l, t.face_value.val < t.net_proceeds.val) →
          debtTrueAmortSumQ l < 0 := by
        intro l hne' hpos' hprem'
        induction l with
        | nil => exact False.elim (hne' rfl)
        | cons x xs ih =>
          have hxt : (0 : ℚ) < (x.term_periods.val : ℚ) := by
            exact_mod_cast hpos' x (by simp)
          have hxp : (x.face_value.val : ℚ) - (x.net_proceeds.val : ℚ) < 0 := by
            have : (x.face_value.val : ℚ) < (x.net_proceeds.val : ℚ) := by
              exact_mod_cast hprem' x (by simp)
            linarith
          have hx_neg : ((x.face_value.val : ℚ) - (x.net_proceeds.val : ℚ)) / (x.term_periods.val : ℚ) < 0 := by
            rw [div_lt_iff₀ hxt]; linarith
          cases xs with
          | nil => simp [debtTrueAmortSumQ, hx_neg]
          | cons y ys =>
            have htail := ih (by simp) (fun z hz => hpos' z (by simp [hz])) (fun z hz => hprem' z (by simp [hz]))
            simp only [debtTrueAmortSumQ] at htail ⊢
            linarith
      exact haux tranches.val hne hspec.all_pos_terms hprem
    have hta_neg : ratVal a.total_true_annual_amortization < 0 := by rw [hspec.true_amort_eq]; exact hneg
    exact ⟨hta_neg, by rw [hspec.eff_interest_eq]; linarith⟩

/-- **Proceeds and Term Monotonicity**:
    Comparing two single-tranche discount audits `[t₁]` and `[t₂]` with equal
    face value, coupon, reported amortization, and reported net income:
    lower net proceeds (`t₂.net_proceeds ≤ t₁.net_proceeds`) or shorter term
    (`t₂.term_periods ≤ t₁.term_periods`) raises effective interest cost and
    lowers restated net income. -/
theorem debt_discount_proceeds_and_term_monotonicity (ebit ni : Std.I128)
    (s₁ s₂ : Slice KernelDebtDiscountTranche) (t₁ t₂ : KernelDebtDiscountTranche)
    (a₁ a₂ : KernelDebtDiscountAudit)
    (hs₁ : s₁.val = [t₁]) (hs₂ : s₂.val = [t₂])
    (hface : t₁.face_value = t₂.face_value)
    (hcoup : t₁.annual_nominal_coupon = t₂.annual_nominal_coupon)
    (hrep : t₁.reported_amortization_in_income = t₂.reported_amortization_in_income)
    (hdisc₁ : t₁.net_proceeds.val ≤ t₁.face_value.val)
    (hproc_le : t₂.net_proceeds.val ≤ t₁.net_proceeds.val)
    (hterm_le : t₂.term_periods.val ≤ t₁.term_periods.val)
    (hok₁ : evaluate_debt_discount ebit ni s₁ = ok (core.result.Result.Ok a₁))
    (hok₂ : evaluate_debt_discount ebit ni s₂ = ok (core.result.Result.Ok a₂)) :
    ratVal a₁.total_effective_interest_cost ≤ ratVal a₂.total_effective_interest_cost ∧
    ratVal a₂.restated_net_income ≤ ratVal a₁.restated_net_income := by
  have h1 := evaluate_debt_discount_spec ebit ni s₁
  rw [hok₁] at h1; simp only [WP.spec_ok] at h1
  have h2 := evaluate_debt_discount_spec ebit ni s₂
  rw [hok₂] at h2; simp only [WP.spec_ok] at h2
  have ht1_pos : (0 : ℚ) < (t₁.term_periods.val : ℚ) := by
    exact_mod_cast h1.all_pos_terms t₁ (by rw [hs₁]; simp)
  have ht2_pos : (0 : ℚ) < (t₂.term_periods.val : ℚ) := by
    exact_mod_cast h2.all_pos_terms t₂ (by rw [hs₂]; simp)
  have hta_le : ratVal a₁.total_true_annual_amortization ≤ ratVal a₂.total_true_annual_amortization := by
    rw [h1.true_amort_eq, h2.true_amort_eq, hs₁, hs₂]
    simp only [debtTrueAmortSumQ, add_zero]
    rw [div_le_div_iff₀ ht1_pos ht2_pos, ← hface]
    have hd1 : (0 : ℚ) ≤ (t₁.face_value.val : ℚ) - (t₁.net_proceeds.val : ℚ) := by
      have : (t₁.net_proceeds.val : ℚ) ≤ (t₁.face_value.val : ℚ) := by exact_mod_cast hdisc₁
      linarith
    have hp : (t₂.net_proceeds.val : ℚ) ≤ (t₁.net_proceeds.val : ℚ) := by exact_mod_cast hproc_le
    have ht : (t₂.term_periods.val : ℚ) ≤ (t₁.term_periods.val : ℚ) := by exact_mod_cast hterm_le
    nlinarith
  have hc_eq : a₁.total_nominal_coupon.val = a₂.total_nominal_coupon.val := by
    rw [h1.total_coupon_eq, h2.total_coupon_eq, hs₁, hs₂]; simp [debtCouponSum, hcoup]
  have hr_eq : a₁.total_reported_amortization.val = a₂.total_reported_amortization.val := by
    rw [h1.total_rep_amort_eq, h2.total_rep_amort_eq, hs₁, hs₂]; simp [debtReportedAmortSum, hrep]
  constructor
  · rw [h1.eff_interest_eq, h2.eff_interest_eq, hc_eq]; linarith
  · rw [h1.restated_ni_eq, h2.restated_ni_eq, h1.understatement_eq, h2.understatement_eq, hr_eq]
    linarith

end SecurityAnalysis
