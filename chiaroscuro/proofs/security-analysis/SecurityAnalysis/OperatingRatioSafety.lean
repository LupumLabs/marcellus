/-
  Machine-checked proofs of Graham and Dodd Form I / II operating-ratio
  partition conservation, the cleared-denominator coverage-to-margin-of-safety
  polynomial identity `M * cov = (1 - op_ratio) * (cov - 1)` (yielding
  `M = (1 - op_ratio) * (1 - 1 / cov)` whenever `cov ≠ 0`), the
  high-operating-ratio illusion at equal coverage (Union Pacific vs. Rock
  Island), rigid-cost breakeven identity, variable-cost revenue-decline
  breakeven coverage equivalence, zero-shock identity, and cost-flexibility /
  senior-charge monotonicity (Graham and Dodd, Security Analysis, Ch. 15,
  pp. 190-201; Ch. 49, pp. 655-659).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide
import SecurityAnalysis.AntiDilution
import SecurityAnalysis.SubsidiaryEarnings

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.operating_ratio_safety

namespace SecurityAnalysis

/-- Exact natural-number interpretation of `operating_ratio_safety.U384`. -/
def orU384Val (u : operating_ratio_safety.U384) : ℕ :=
  u.hi.val * 2 ^ 256 + u.mid.val * 2 ^ 128 + u.lo.val

private theorem or_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem or_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem or_u128_div_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a / b) ⦃ z => z.val = a.val / b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := UScalar.div_spec (x := a) (y := b) h
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem or_u128_rem_wp (a b : Std.U128) (h : b.val ≠ 0) :
    (a % b) ⦃ z => z.val = a.val % b.val ⦄ := by
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists (UScalar.rem_spec (x := a) (y := b) h)
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem or_u128_add_wp (a b : Std.U128) (h : a.val + b.val ≤ UScalar.max UScalarTy.U128) :
    (a + b) ⦃ z => z.val = a.val + b.val ⦄ := by
  have hspec := UScalar.add_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val

private theorem or_u128_sub_wp (a b : Std.U128) (h : b.val ≤ a.val) :
    (a - b) ⦃ z => z.val = a.val - b.val ⦄ := by
  have hspec := UScalar.sub_spec (x := a) (y := b) h
  obtain ⟨z, hz_eq, hz_val⟩ := WP.spec_imp_exists hspec
  rw [hz_eq, WP.spec_ok]; exact hz_val.1

private theorem or_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem or_checked_sub_wp (a b : Std.U128) :
    lift (U128.checked_sub a b) ⦃ o =>
      match o with | none => True | some s => b.val ≤ a.val ∧ s.val = a.val - b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => constructor <;> scalar_tac

private theorem or_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with | none => True | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩; cases o with | none => trivial | some s => scalar_tac

private theorem or_mul_u128_wide_spec (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ u => u256Val u = a.val * b.val ⦄ := by
  obtain ⟨u, hu_eq, hu_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hu_eq, WP.spec_ok]; exact hu_val

private theorem or_cmp_u256_spec (a b : U256) :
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

private theorem or_zero_u256_val : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
  unfold u256Val; decide

private theorem or_u256_hi_eq_zero (m : U256) (h : ¬ (m.hi != 0#u128) = true) :
    u256Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h
  unfold u256Val; rw [hhi, zero_mul, zero_add]

private theorem or_u384_hi_mid_eq_zero (m : operating_ratio_safety.U384)
    (h1 : ¬ (m.hi != 0#u128) = true) (h2 : ¬ (m.mid != 0#u128) = true) :
    orU384Val m = m.lo.val := by
  have hhi : m.hi.val = 0 := by simpa [bne_iff_ne] using h1
  have hmid : m.mid.val = 0 := by simpa [bne_iff_ne] using h2
  unfold orU384Val; rw [hhi, hmid]; simp

private theorem or_nat_div_exact_mul {a g m r : ℕ}
    (hg : g ∣ a) (hr : r < g) (hdiv : m * g + r = a) : m * g = a := by
  have hmod : a % g = 0 := Nat.mod_eq_zero_of_dvd hg
  have hrem : a % g = r := by
    rw [← hdiv, mul_comm m g, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hr0 : r = 0 := hrem.symm.trans hmod
  rw [hr0, Nat.add_zero] at hdiv
  exact hdiv

private theorem or_add_u128_with_carry_spec (a b : Std.U128) :
    operating_ratio_safety.add_u128_with_carry a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.2.val * (2 ^ 128) + p.1.val = a.val + b.val ⦄ := by
  unfold operating_ratio_safety.add_u128_with_carry
  have hmax_val : core.num.U128.MAX.val = 2 ^ 128 - 1 := by decide
  have ha_le : a.val ≤ core.num.U128.MAX.val := by scalar_tac
  apply or_bind_wp (or_u128_sub_wp core.num.U128.MAX a ha_le); intro headroom hhead
  by_cases hle : b <= headroom
  · simp only [hle, ↓reduceIte]
    have hsum_le : a.val + b.val ≤ UScalar.max UScalarTy.U128 := by
      have hb_le : b.val ≤ headroom.val := by scalar_tac
      scalar_tac
    apply or_bind_wp (or_u128_add_wp a b hsum_le); intro s hs
    simp only [WP.spec_ok]
    refine ⟨by decide, ?_⟩
    have hz : (0#u128).val = 0 := by decide
    rw [hz, hs]; omega
  · simp only [hle, ↓reduceIte]
    have hgt : headroom.val < b.val := by scalar_tac
    apply or_bind_wp (or_u128_sub_wp b headroom (by omega)); intro i hi
    have h1 : (1#u128).val = 1 := by decide
    apply or_bind_wp (or_u128_sub_wp i 1#u128 (by omega)); intro i1 hi1
    simp only [WP.spec_ok]
    refine ⟨by rw [h1], ?_⟩
    rw [h1, hi1, hi, hhead, hmax_val]
    have h2 : (1 : ℕ) * 2 ^ 128 = 2 ^ 128 := by ring
    omega

private theorem or_sub_u128_with_borrow_spec (a b : Std.U128) :
    operating_ratio_safety.sub_u128_with_borrow a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.1.val + b.val = a.val + p.2.val * 2 ^ 128 ⦄ := by
  unfold operating_ratio_safety.sub_u128_with_borrow
  have hmax_val : core.num.U128.MAX.val = 2 ^ 128 - 1 := by decide
  by_cases hge : a >= b
  · simp only [hge, ↓reduceIte]
    have hle : b.val ≤ a.val := by scalar_tac
    apply or_bind_wp (or_u128_sub_wp a b hle); intro i hi
    simp only [WP.spec_ok]
    have hz : (0#u128).val = 0 := by decide
    refine ⟨by rw [hz]; omega, ?_⟩
    rw [hz, hi]; omega
  · simp only [hge, ↓reduceIte]
    have hlt : a.val < b.val := by scalar_tac
    apply or_bind_wp (or_u128_sub_wp b a (by omega)); intro i hi
    have h1 : (1#u128).val = 1 := by decide
    apply or_bind_wp (or_u128_sub_wp i 1#u128 (by omega)); intro i1 hi1
    have hi1_le : i1.val ≤ core.num.U128.MAX.val := by scalar_tac
    apply or_bind_wp (or_u128_sub_wp core.num.U128.MAX i1 hi1_le); intro i2 hi2
    simp only [WP.spec_ok]
    refine ⟨by rw [h1], ?_⟩
    rw [h1, hi2, hi1, hi, hmax_val]
    have hb_lt : b.val < 2 ^ 128 := by scalar_tac
    omega

private theorem or_mul_u256_u128_spec (a : U256) (b : Std.U128) :
    operating_ratio_safety.mul_u256_u128 a b ⦃ u =>
      orU384Val u = u256Val a * b.val ⦄ := by
  unfold operating_ratio_safety.mul_u256_u128
  apply or_bind_wp (or_mul_u128_wide_spec a.lo b); intro p_lo hp_lo
  apply or_bind_wp (or_mul_u128_wide_spec a.hi b); intro p_hi hp_hi
  apply or_bind_wp (or_add_u128_with_carry_spec p_lo.hi p_hi.lo); intro pm hpm
  rcases pm with ⟨mid, carry⟩; dsimp only at hpm ⊢
  have hphi_hi_le : p_hi.hi.val + carry.val ≤ UScalar.max UScalarTy.U128 := by
    have ha_lt : a.hi.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hb_lt : b.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hmax : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
    have hprod_le : a.hi.val * b.val ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) :=
      Nat.mul_le_mul ha_lt hb_lt
    unfold u256Val at hp_hi
    have hhi_bound : p_hi.hi.val ≤ 2 ^ 128 - 2 := by
      have h1 : p_hi.hi.val * 2 ^ 128 ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) := by omega
      have h2 : (2 ^ 128 - 1) * (2 ^ 128 - 1) < (2 ^ 128 - 1) * 2 ^ 128 := by norm_num
      have hlt : p_hi.hi.val * 2 ^ 128 < (2 ^ 128 - 1) * 2 ^ 128 := lt_of_le_of_lt h1 h2
      have hlt2 : p_hi.hi.val < 2 ^ 128 - 1 := Nat.lt_of_mul_lt_mul_right hlt
      omega
    omega
  apply or_bind_wp (or_u128_add_wp p_hi.hi carry hphi_hi_le); intro hi hhi
  simp only [WP.spec_ok]
  unfold orU384Val; unfold u256Val at hp_lo hp_hi ⊢
  rw [hhi]
  have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
  rw [hp256]
  nlinarith only [hp_lo, hp_hi, hpm.2]

private theorem or_cmp_u384_spec (a b : operating_ratio_safety.U384) :
    operating_ratio_safety.cmp_u384 a b ⦃ ord =>
      match ord with
      | RatioOrdering.Less => orU384Val a < orU384Val b
      | RatioOrdering.Equal => orU384Val a = orU384Val b
      | RatioOrdering.Greater => orU384Val b < orU384Val a ⦄ := by
  unfold operating_ratio_safety.cmp_u384
  have hbound : ∀ x : Std.U128, x.val < 2 ^ 128 := fun x => by
    have hle : x.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
    have hmax : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by scalar_tac
    omega
  have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
  have ha_mid := hbound a.mid; have ha_lo := hbound a.lo
  have hb_mid := hbound b.mid; have hb_lo := hbound b.lo
  by_cases h1 : a.hi < b.hi
  · simp only [h1, ↓reduceIte, WP.spec_ok]; unfold orU384Val
    have : a.hi.val < b.hi.val := by scalar_tac
    rw [hp256]; nlinarith only [this, ha_mid, ha_lo]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.hi > b.hi
    · simp only [h2, ↓reduceIte, WP.spec_ok]; unfold orU384Val
      have : b.hi.val < a.hi.val := by scalar_tac
      rw [hp256]; nlinarith only [this, hb_mid, hb_lo]
    · simp only [h2, ↓reduceIte]
      have hhi : a.hi.val = b.hi.val := by scalar_tac
      by_cases h3 : a.mid < b.mid
      · simp only [h3, ↓reduceIte, WP.spec_ok]; unfold orU384Val
        have : a.mid.val < b.mid.val := by scalar_tac
        rw [hhi]; nlinarith only [this, ha_lo]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : a.mid > b.mid
        · simp only [h4, ↓reduceIte, WP.spec_ok]; unfold orU384Val
          have : b.mid.val < a.mid.val := by scalar_tac
          rw [hhi]; nlinarith only [this, hb_lo]
        · simp only [h4, ↓reduceIte]
          have hmid : a.mid.val = b.mid.val := by scalar_tac
          by_cases h5 : a.lo < b.lo
          · simp only [h5, ↓reduceIte, WP.spec_ok]; unfold orU384Val
            have : a.lo.val < b.lo.val := by scalar_tac
            rw [hhi, hmid]; omega
          · simp only [h5, ↓reduceIte]
            by_cases h6 : a.lo > b.lo
            · simp only [h6, ↓reduceIte, WP.spec_ok]; unfold orU384Val
              have : b.lo.val < a.lo.val := by scalar_tac
              rw [hhi, hmid]; omega
            · simp only [h6, ↓reduceIte, WP.spec_ok]; unfold orU384Val
              have hlo : a.lo.val = b.lo.val := by scalar_tac
              rw [hhi, hmid, hlo]

private theorem or_sub_u384_ge_spec (a b : operating_ratio_safety.U384) :
    operating_ratio_safety.sub_u384_ge a b ⦃ opt =>
      match opt with
      | none => True
      | some d => orU384Val b ≤ orU384Val a ∧ orU384Val d + orU384Val b = orU384Val a ⦄ := by
  unfold operating_ratio_safety.sub_u384_ge
  apply or_bind_wp (or_sub_u128_with_borrow_spec a.lo b.lo); intro p1 hp1
  rcases p1 with ⟨lo, borrow_lo⟩; dsimp only at hp1 ⊢
  apply or_bind_wp (or_sub_u128_with_borrow_spec a.mid b.mid); intro p2 hp2
  rcases p2 with ⟨m1, borrow_m1⟩; dsimp only at hp2 ⊢
  apply or_bind_wp (or_sub_u128_with_borrow_spec m1 borrow_lo); intro p3 hp3
  rcases p3 with ⟨mid, borrow_m2⟩; dsimp only at hp3 ⊢
  have hsum_b : borrow_m1.val + borrow_m2.val ≤ UScalar.max UScalarTy.U128 := by scalar_tac
  apply or_bind_wp (or_u128_add_wp borrow_m1 borrow_m2 hsum_b); intro i hi
  apply or_bind_wp (or_checked_add_wp b.hi i); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some total_hi_sub =>
    apply or_bind_wp (or_checked_sub_wp a.hi total_hi_sub); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some hi_res =>
      simp only [WP.spec_ok]
      obtain ⟨hsub_le, hsub_eq⟩ := ho1
      have hadd : orU384Val { hi := hi_res, mid, lo } + orU384Val b = orU384Val a := by
        unfold orU384Val
        have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
        have hhi_add : hi_res.val + b.hi.val + borrow_m1.val + borrow_m2.val = a.hi.val := by
          omega
        rw [hp256]
        nlinarith only [hp1.2, hp2.2, hp3.2, hhi_add]
      exact ⟨by omega, hadd⟩

private theorem or_div_rem_u384_by_u128_spec
    (n : operating_ratio_safety.U384) (d : Std.U128) :
    operating_ratio_safety.div_rem_u384_by_u128 n d ⦃ opt =>
      match opt with
      | none => True
      | some (q, r) => 0 < d.val ∧ r.val < d.val ∧ orU384Val q * d.val + r.val = orU384Val n ⦄ := by
  unfold operating_ratio_safety.div_rem_u384_by_u128
  by_cases hd : d = 0#u128
  · simp only [hd, ↓reduceIte, WP.spec_ok]
  · simp only [hd, ↓reduceIte]
    have hd_pos : 0 < d.val := or_u128_pos hd
    have hd_ne : d.val ≠ 0 := Nat.ne_of_gt hd_pos
    apply or_bind_wp (or_u128_div_wp n.hi d hd_ne); intro q_hi hq_hi
    apply or_bind_wp (or_u128_rem_wp n.hi d hd_ne); intro r_hi hr_hi
    have hr_hi_lt : r_hi.val < d.val := by rw [hr_hi]; exact Nat.mod_lt _ hd_pos
    apply or_bind_wp (div_rem_u256_by_u128_spec { hi := r_hi, lo := n.mid } d); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some p =>
      rcases p with ⟨q_mid, r_mid⟩; dsimp only at ho ⊢
      obtain ⟨_, hrm_lt, hdiv_m⟩ := ho
      apply or_bind_wp (div_rem_u256_by_u128_spec { hi := r_mid, lo := n.lo } d); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p1 =>
        rcases p1 with ⟨q_lo, r_lo⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hrl_lt, hdiv_l⟩ := ho1
        change ok (some _) ⦃ _ => _ ⦄
        rw [WP.spec_ok]
        have hmid_lt : n.mid.val < 2 ^ 128 := by scalar_tac
        have hlo_lt : n.lo.val < 2 ^ 128 := by scalar_tac
        have hqm_hi0 : q_mid.hi.val = 0 := by
          unfold u256Val at hdiv_m
          dsimp only at hdiv_m
          by_contra hne
          have hge1 : 1 ≤ q_mid.hi.val := by omega
          have h1 : 2 ^ 128 * d.val ≤ (q_mid.hi.val * 2 ^ 128 + q_mid.lo.val) * d.val + r_mid.val := by
            nlinarith only [hge1, hd_pos]
          have h2 : r_hi.val * 2 ^ 128 + n.mid.val < d.val * 2 ^ 128 := by
            nlinarith only [hr_hi_lt, hmid_lt]
          nlinarith only [hdiv_m, h1, h2]
        have hql_hi0 : q_lo.hi.val = 0 := by
          unfold u256Val at hdiv_l
          dsimp only at hdiv_l
          by_contra hne
          have hge1 : 1 ≤ q_lo.hi.val := by omega
          have h1 : 2 ^ 128 * d.val ≤ (q_lo.hi.val * 2 ^ 128 + q_lo.lo.val) * d.val + r_lo.val := by
            nlinarith only [hge1, hd_pos]
          have h2 : r_mid.val * 2 ^ 128 + n.lo.val < d.val * 2 ^ 128 := by
            nlinarith only [hrm_lt, hlo_lt]
          nlinarith only [hdiv_l, h1, h2]
        have hdiv_hi : q_hi.val * d.val + r_hi.val = n.hi.val := by
          rw [hq_hi, hr_hi, mul_comm]; exact Nat.div_add_mod n.hi.val d.val
        unfold u256Val at hdiv_m hdiv_l
        rw [hqm_hi0, zero_mul, zero_add] at hdiv_m
        rw [hql_hi0, zero_mul, zero_add] at hdiv_l
        refine ⟨hd_pos, hrl_lt, ?_⟩
        unfold orU384Val
        have hp256 : (2 : ℕ) ^ 256 = (2 ^ 128) * (2 ^ 128) := by norm_num
        rw [hp256]
        nlinarith only [hdiv_hi, hdiv_m, hdiv_l]

private theorem or_gcd_u384_u128_spec (a : operating_ratio_safety.U384) (b : Std.U128) :
    operating_ratio_safety.gcd_u384_u128 a b ⦃ opt =>
      match opt with
      | none => True
      | some g => 0 < b.val ∧ 0 < g.val ∧ g.val = Nat.gcd (orU384Val a) b.val ⦄ := by
  unfold operating_ratio_safety.gcd_u384_u128
  by_cases hb : b = 0#u128
  · simp only [hb, ↓reduceIte, WP.spec_ok]
  · simp only [hb, ↓reduceIte]
    have hb_pos : 0 < b.val := or_u128_pos hb
    apply or_bind_wp (or_div_rem_u384_by_u128_spec a b); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some p =>
      rcases p with ⟨q, rem⟩; dsimp only at ho ⊢
      obtain ⟨_, hrem_lt, hdiv⟩ := ho
      apply or_bind_wp (gcd_u128_spec b rem); intro g hg
      simp only [WP.spec_ok]
      have hmod : orU384Val a % b.val = rem.val := by
        rw [← hdiv, mul_comm (orU384Val q) b.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hgcd_eq : Nat.gcd (orU384Val a) b.val = Nat.gcd b.val rem.val := by
        rw [Nat.gcd_comm (orU384Val a) b.val, Nat.gcd_rec, hmod, Nat.gcd_comm]
      refine ⟨hb_pos, ?_, ?_⟩
      · rw [hg]; exact Nat.gcd_pos_of_pos_left rem.val hb_pos
      · rw [hg, ← hgcd_eq]

private theorem or_reduce_u384_over_3_factors_spec
    (mag : operating_ratio_safety.U384) (d1 d2 d3 : Std.U128) :
    operating_ratio_safety.reduce_u384_over_3_factors mag d1 d2 d3 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧
          r.num.val * (d1.val * d2.val * d3.val) = orU384Val mag * r.den.val ⦄ := by
  unfold operating_ratio_safety.reduce_u384_over_3_factors
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := or_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := or_u128_pos hd2
      by_cases hd3 : d3 = 0#u128
      · simp only [hd3, ↓reduceIte, WP.spec_ok]
      · simp only [hd3, ↓reduceIte]
        have hd3_pos : 0 < d3.val := or_u128_pos hd3
        apply or_bind_wp (or_gcd_u384_u128_spec mag d1); intro o ho
        cases o with
        | none => simp only [WP.spec_ok]
        | some g1 =>
          obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
          apply or_bind_wp (or_div_rem_u384_by_u128_spec mag g1); intro o1 ho1
          cases o1 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨n1, r1⟩; dsimp only at ho1 ⊢
            obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
            have hn1_exact : orU384Val n1 * g1.val = orU384Val mag :=
              or_nat_div_exact_mul (hg1_eq ▸ Nat.gcd_dvd_left (orU384Val mag) d1.val) hr1_lt hdiv1
            apply or_bind_wp (or_u128_div_wp d1 g1 (Nat.ne_of_gt hg1_pos)); intro d1_red hd1_red
            have hd1_exact : d1_red.val * g1.val = d1.val := by
              rw [hd1_red]; exact Nat.div_mul_cancel (hg1_eq ▸ Nat.gcd_dvd_right (orU384Val mag) d1.val)
            have hd1_red_pos : 0 < d1_red.val := by
              by_contra h0; have : d1_red.val = 0 := by omega
              rw [this, zero_mul] at hd1_exact; omega
            apply or_bind_wp (or_gcd_u384_u128_spec n1 d2); intro o2 ho2
            cases o2 with
            | none => simp only [WP.spec_ok]
            | some g2 =>
              obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
              apply or_bind_wp (or_div_rem_u384_by_u128_spec n1 g2); intro o3 ho3
              cases o3 with
              | none => simp only [WP.spec_ok]
              | some p2 =>
                rcases p2 with ⟨n2, r2⟩; dsimp only at ho3 ⊢
                obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
                have hn2_exact : orU384Val n2 * g2.val = orU384Val n1 :=
                  or_nat_div_exact_mul (hg2_eq ▸ Nat.gcd_dvd_left (orU384Val n1) d2.val) hr2_lt hdiv2
                apply or_bind_wp (or_u128_div_wp d2 g2 (Nat.ne_of_gt hg2_pos)); intro d2_red hd2_red
                have hd2_exact : d2_red.val * g2.val = d2.val := by
                  rw [hd2_red]; exact Nat.div_mul_cancel (hg2_eq ▸ Nat.gcd_dvd_right (orU384Val n1) d2.val)
                have hd2_red_pos : 0 < d2_red.val := by
                  by_contra h0; have : d2_red.val = 0 := by omega
                  rw [this, zero_mul] at hd2_exact; omega
                apply or_bind_wp (or_gcd_u384_u128_spec n2 d3); intro o4 ho4
                cases o4 with
                | none => simp only [WP.spec_ok]
                | some g3 =>
                  obtain ⟨_, hg3_pos, hg3_eq⟩ := ho4
                  apply or_bind_wp (or_div_rem_u384_by_u128_spec n2 g3); intro o5 ho5
                  cases o5 with
                  | none => simp only [WP.spec_ok]
                  | some p3 =>
                    rcases p3 with ⟨n3, r3⟩; dsimp only at ho5 ⊢
                    obtain ⟨_, hr3_lt, hdiv3⟩ := ho5
                    have hn3_exact : orU384Val n3 * g3.val = orU384Val n2 :=
                      or_nat_div_exact_mul (hg3_eq ▸ Nat.gcd_dvd_left (orU384Val n2) d3.val) hr3_lt hdiv3
                    apply or_bind_wp (or_u128_div_wp d3 g3 (Nat.ne_of_gt hg3_pos)); intro d3_red hd3_red
                    have hd3_exact : d3_red.val * g3.val = d3.val := by
                      rw [hd3_red]; exact Nat.div_mul_cancel (hg3_eq ▸ Nat.gcd_dvd_right (orU384Val n2) d3.val)
                    have hd3_red_pos : 0 < d3_red.val := by
                      by_contra h0; have : d3_red.val = 0 := by omega
                      rw [this, zero_mul] at hd3_exact; omega
                    by_cases hhi : (n3.hi != 0#u128) = true
                    · simp only [hhi, ↓reduceIte, WP.spec_ok]
                    · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
                      by_cases hmid : (n3.mid != 0#u128) = true
                      · simp only [hmid, ↓reduceIte, WP.spec_ok]
                      · simp only [hmid, Bool.false_eq_true, ↓reduceIte]
                        apply or_bind_wp (or_checked_mul_wp d1_red d2_red); intro o6 ho6
                        cases o6 with
                        | none => simp only [WP.spec_ok]
                        | some d12 =>
                          apply or_bind_wp (or_checked_mul_wp d12 d3_red); intro o7 ho7
                          cases o7 with
                          | none => simp only [WP.spec_ok]
                          | some den =>
                            simp only [WP.spec_ok]
                            have hn3_lo : orU384Val n3 = n3.lo.val := or_u384_hi_mid_eq_zero n3 hhi hmid
                            refine ⟨hd1_pos, hd2_pos, hd3_pos, ?_, ?_⟩
                            · rw [ho7, ho6]; exact Nat.mul_pos (Nat.mul_pos hd1_red_pos hd2_red_pos) hd3_red_pos
                            · calc
                                n3.lo.val * (d1.val * d2.val * d3.val)
                                    = orU384Val n3 * ((d1_red.val * g1.val) * (d2_red.val * g2.val) *
                                        (d3_red.val * g3.val)) := by
                                        rw [← hn3_lo, hd1_exact, hd2_exact, hd3_exact]
                                _ = (((orU384Val n3 * g3.val) * g2.val) * g1.val) *
                                      ((d1_red.val * d2_red.val) * d3_red.val) := by ring
                                _ = orU384Val mag * den.val := by
                                      rw [hn3_exact, hn2_exact, hn1_exact, ← ho6, ← ho7]

private theorem or_reduce_signed_u384_over_3_factors_spec
    (pos neg : operating_ratio_safety.U384) (d1 d2 d3 : Std.U128) :
    operating_ratio_safety.reduce_signed_u384_over_3_factors pos neg d1 d2 d3 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < d3.val ∧ 0 < r.den.val ∧
          r.num.val * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) =
            ((orU384Val pos : ℤ) - (orU384Val neg : ℤ)) * (r.den.val : ℤ) ⦄ := by
  unfold operating_ratio_safety.reduce_signed_u384_over_3_factors
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := or_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := or_u128_pos hd2
      by_cases hd3 : d3 = 0#u128
      · simp only [hd3, ↓reduceIte, WP.spec_ok]
      · simp only [hd3, ↓reduceIte]
        have hd3_pos : 0 < d3.val := or_u128_pos hd3
        apply or_bind_wp (or_cmp_u384_spec pos neg); intro ro hro
        cases ro with
        | Less =>
          apply or_bind_wp (or_sub_u384_ge_spec neg pos); intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some diff =>
            obtain ⟨_, hdiff_add⟩ := ho
            apply or_bind_wp (or_reduce_u384_over_3_factors_spec diff d1 d2 d3); intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some red =>
              obtain ⟨_, _, _, hden_pos, hcross⟩ := ho1
              apply or_bind_wp (negate_u128_to_i128_spec red.num); intro o2 ho2
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some num =>
                simp only [WP.spec_ok]
                refine ⟨hd1_pos, hd2_pos, hd3_pos, hden_pos, ?_⟩
                have hdiff_z : (orU384Val diff : ℤ) = (orU384Val neg : ℤ) - (orU384Val pos : ℤ) := by
                  omega
                have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) =
                    (orU384Val diff : ℤ) * (red.den.val : ℤ) := by exact_mod_cast hcross
                rw [ho2, neg_mul, hcross_z, hdiff_z]; ring
        | Equal =>
          simp only [WP.spec_ok]
          have h1 : (1#u128).val = 1 := by decide
          have h0 : (0#i128).val = 0 := by decide
          refine ⟨hd1_pos, hd2_pos, hd3_pos, by omega, ?_⟩
          rw [h0, h1, hro]; ring
        | Greater =>
          apply or_bind_wp (or_sub_u384_ge_spec pos neg); intro o ho
          cases o with
          | none => simp only [WP.spec_ok]
          | some diff =>
            obtain ⟨_, hdiff_add⟩ := ho
            apply or_bind_wp (or_reduce_u384_over_3_factors_spec diff d1 d2 d3); intro o1 ho1
            cases o1 with
            | none => simp only [WP.spec_ok]
            | some red =>
              obtain ⟨_, _, _, hden_pos, hcross⟩ := ho1
              apply or_bind_wp (u128_to_non_negative_i128_spec red.num); intro o2 ho2
              cases o2 with
              | none => simp only [WP.spec_ok]
              | some num =>
                simp only [WP.spec_ok]
                refine ⟨hd1_pos, hd2_pos, hd3_pos, hden_pos, ?_⟩
                have hdiff_z : (orU384Val diff : ℤ) = (orU384Val pos : ℤ) - (orU384Val neg : ℤ) := by
                  omega
                have hcross_z : (red.num.val : ℤ) * ((d1.val : ℤ) * (d2.val : ℤ) * (d3.val : ℤ)) =
                    (orU384Val diff : ℤ) * (red.den.val : ℤ) := by exact_mod_cast hcross
                rw [ho2.1, hcross_z, hdiff_z]

private theorem or_reduce_breakeven_over_u256_spec
    (net_after_fixed_charges : Std.I128) (v_den : Std.U128) (cm_wide : U256) :
    operating_ratio_safety.reduce_breakeven_over_u256 net_after_fixed_charges v_den cm_wide ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < r.den.val ∧
          r.num.val * (u256Val cm_wide : ℤ) =
            net_after_fixed_charges.val * (v_den.val : ℤ) * (r.den.val : ℤ) ⦄ := by
  unfold operating_ratio_safety.reduce_breakeven_over_u256
  by_cases hnet0 : net_after_fixed_charges = 0#i128
  · simp only [hnet0, ↓reduceIte, WP.spec_ok]
    have h1 : (1#u128).val = 1 := by decide
    have h0 : (0#i128).val = 0 := by decide
    exact ⟨by omega, by rw [h0, h1]; ring⟩
  · simp only [hnet0, ↓reduceIte]
    have hnet_ne : net_after_fixed_charges.val ≠ 0 := by intro hv; apply hnet0; scalar_tac
    apply or_bind_wp (abs_i128_to_u128_spec net_after_fixed_charges); intro n1 hn1
    have hn1_pos : 0 < n1.val := by rw [hn1]; exact Int.natAbs_pos.mpr hnet_ne
    apply or_bind_wp (gcd_u256_u128_spec cm_wide n1); intro o ho
    cases o with
    | none => simp only [WP.spec_ok]
    | some g1 =>
      obtain ⟨_, hg1_pos, hg1_eq⟩ := ho
      apply or_bind_wp (div_rem_u256_by_u128_spec cm_wide g1); intro o1 ho1
      cases o1 with
      | none => simp only [WP.spec_ok]
      | some p =>
        rcases p with ⟨cm1, r1⟩; dsimp only at ho1 ⊢
        obtain ⟨_, hr1_lt, hdiv1⟩ := ho1
        have hcm1_exact : u256Val cm1 * g1.val = u256Val cm_wide :=
          or_nat_div_exact_mul (hg1_eq ▸ Nat.gcd_dvd_left (u256Val cm_wide) n1.val) hr1_lt hdiv1
        apply or_bind_wp (or_u128_div_wp n1 g1 (Nat.ne_of_gt hg1_pos)); intro n1_red hn1_red
        have hn1_exact : n1_red.val * g1.val = n1.val := by
          rw [hn1_red]; exact Nat.div_mul_cancel (hg1_eq ▸ Nat.gcd_dvd_right (u256Val cm_wide) n1.val)
        apply or_bind_wp (gcd_u256_u128_spec cm1 v_den); intro o2 ho2
        cases o2 with
        | none => simp only [WP.spec_ok]
        | some g2 =>
          obtain ⟨_, hg2_pos, hg2_eq⟩ := ho2
          apply or_bind_wp (div_rem_u256_by_u128_spec cm1 g2); intro o3 ho3
          cases o3 with
          | none => simp only [WP.spec_ok]
          | some p1 =>
            rcases p1 with ⟨cm2, r2⟩; dsimp only at ho3 ⊢
            obtain ⟨_, hr2_lt, hdiv2⟩ := ho3
            have hcm2_exact : u256Val cm2 * g2.val = u256Val cm1 :=
              or_nat_div_exact_mul (hg2_eq ▸ Nat.gcd_dvd_left (u256Val cm1) v_den.val) hr2_lt hdiv2
            apply or_bind_wp (or_u128_div_wp v_den g2 (Nat.ne_of_gt hg2_pos)); intro v_den_red hvd_red
            have hvd_exact : v_den_red.val * g2.val = v_den.val := by
              rw [hvd_red]; exact Nat.div_mul_cancel (hg2_eq ▸ Nat.gcd_dvd_right (u256Val cm1) v_den.val)
            by_cases hhi : (cm2.hi != 0#u128) = true
            · simp only [hhi, ↓reduceIte, WP.spec_ok]
            · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
              have hcm2_lo : u256Val cm2 = cm2.lo.val := or_u256_hi_eq_zero cm2 hhi
              apply or_bind_wp (or_mul_u128_wide_spec n1_red v_den_red); intro num_mag hnum_mag
              have hsign_branch :
                  (if net_after_fixed_charges < 0#i128 then
                    ok (({ hi := 0#u128, lo := 0#u128 } : U256), num_mag)
                   else
                    ok (num_mag, ({ hi := 0#u128, lo := 0#u128 } : U256))) ⦃ pn =>
                      ((u256Val pn.1 : ℤ) - (u256Val pn.2 : ℤ)) *
                        ((g1.val : ℤ) * (g2.val : ℤ)) =
                      net_after_fixed_charges.val * (v_den.val : ℤ) ⦄ := by
                by_cases hlt : net_after_fixed_charges < 0#i128
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have hneg : net_after_fixed_charges.val < 0 := by scalar_tac
                  have hn1_z : (n1.val : ℤ) = -net_after_fixed_charges.val := by
                    rw [hn1, Int.natCast_natAbs, abs_of_neg hneg]
                  have h1_z : (n1_red.val : ℤ) * (g1.val : ℤ) = (n1.val : ℤ) := by
                    exact_mod_cast hn1_exact
                  have h2_z : (v_den_red.val : ℤ) * (g2.val : ℤ) = (v_den.val : ℤ) := by
                    exact_mod_cast hvd_exact
                  rw [or_zero_u256_val, hnum_mag]
                  push_cast
                  calc
                    ((0 : ℤ) - (n1_red.val : ℤ) * (v_den_red.val : ℤ)) *
                        ((g1.val : ℤ) * (g2.val : ℤ))
                        = -(((n1_red.val : ℤ) * (g1.val : ℤ)) *
                            ((v_den_red.val : ℤ) * (g2.val : ℤ))) := by ring
                    _ = -((n1.val : ℤ) * (v_den.val : ℤ)) := by rw [h1_z, h2_z]
                    _ = net_after_fixed_charges.val * (v_den.val : ℤ) := by rw [hn1_z]; ring
                · simp only [hlt, ↓reduceIte, WP.spec_ok]
                  have hnn : 0 ≤ net_after_fixed_charges.val := by scalar_tac
                  have hn1_z : (n1.val : ℤ) = net_after_fixed_charges.val := by
                    rw [hn1, Int.natCast_natAbs, abs_of_nonneg hnn]
                  have h1_z : (n1_red.val : ℤ) * (g1.val : ℤ) = (n1.val : ℤ) := by
                    exact_mod_cast hn1_exact
                  have h2_z : (v_den_red.val : ℤ) * (g2.val : ℤ) = (v_den.val : ℤ) := by
                    exact_mod_cast hvd_exact
                  rw [or_zero_u256_val, hnum_mag]
                  push_cast
                  calc
                    ((n1_red.val : ℤ) * (v_den_red.val : ℤ) - 0) *
                        ((g1.val : ℤ) * (g2.val : ℤ))
                        = ((n1_red.val : ℤ) * (g1.val : ℤ)) *
                            ((v_den_red.val : ℤ) * (g2.val : ℤ)) := by ring
                    _ = (n1.val : ℤ) * (v_den.val : ℤ) := by rw [h1_z, h2_z]
                    _ = net_after_fixed_charges.val * (v_den.val : ℤ) := by rw [hn1_z]
              apply or_bind_wp hsign_branch; intro pn hpn
              rcases pn with ⟨pos, neg⟩; dsimp only at hpn ⊢
              apply or_bind_wp (reduce_signed_u256_over_u128_spec pos neg cm2.lo); intro o4 ho4
              cases o4 with
              | none => simp only [WP.spec_ok]
              | some p2 =>
                rcases p2 with ⟨bn, bd⟩; dsimp only at ho4 ⊢
                obtain ⟨_, hbd_pos, _, hbd_cross⟩ := ho4
                change ok (some _) ⦃ _ => _ ⦄
                rw [WP.spec_ok]
                refine ⟨hbd_pos, ?_⟩
                have hcm_eq : (cm2.lo.val : ℤ) * ((g1.val : ℤ) * (g2.val : ℤ)) =
                    (u256Val cm_wide : ℤ) := by
                  have hnat : cm2.lo.val * (g1.val * g2.val) = u256Val cm_wide := by
                    calc
                      cm2.lo.val * (g1.val * g2.val)
                          = (u256Val cm2 * g2.val) * g1.val := by rw [← hcm2_lo]; ring
                      _ = u256Val cm_wide := by rw [hcm2_exact, hcm1_exact]
                  exact_mod_cast hnat
                calc
                  bn.val * (u256Val cm_wide : ℤ)
                      = (bn.val * (cm2.lo.val : ℤ)) * ((g1.val : ℤ) * (g2.val : ℤ)) := by
                          rw [← hcm_eq]; ring
                  _ = (((u256Val pos : ℤ) - (u256Val neg : ℤ)) * ((g1.val : ℤ) * (g2.val : ℤ))) *
                        (bd.val : ℤ) := by rw [hbd_cross]; ring
                  _ = net_after_fixed_charges.val * (v_den.val : ℤ) * (bd.val : ℤ) := by rw [hpn]

private theorem or_compute_form_i_ratios_spec (input : KernelOperatingRatioInput) :
    operating_ratio_safety.compute_form_i_ratios input ⦃ opt =>
      match opt with
      | none => True
      | some f =>
          f.operating_income.val =
            (input.gross_revenues.val : ℤ) - (input.operating_expenses.val : ℤ) ∧
          f.net_after_fixed_charges.val =
            f.operating_income.val - (input.fixed_charges.val : ℤ) ∧
          f.balance_for_common.val =
            f.net_after_fixed_charges.val - (input.preferred_dividends.val : ℤ) ∧
          0 < f.operating_ratio.den.val ∧
          f.operating_ratio.num.val * input.gross_revenues.val =
            input.operating_expenses.val * f.operating_ratio.den.val ∧
          0 < f.operating_income_ratio.den.val ∧
          f.operating_income_ratio.num.val * (input.gross_revenues.val : ℤ) =
            f.operating_income.val * (f.operating_income_ratio.den.val : ℤ) ∧
          0 < f.fixed_charge_ratio.den.val ∧
          f.fixed_charge_ratio.num.val * input.gross_revenues.val =
            input.fixed_charges.val * f.fixed_charge_ratio.den.val ∧
          0 < f.preferred_dividend_ratio.den.val ∧
          f.preferred_dividend_ratio.num.val * input.gross_revenues.val =
            input.preferred_dividends.val * f.preferred_dividend_ratio.den.val ∧
          0 < f.net_to_gross_margin_of_safety.den.val ∧
          f.net_to_gross_margin_of_safety.num.val * (input.gross_revenues.val : ℤ) =
            f.net_after_fixed_charges.val * (f.net_to_gross_margin_of_safety.den.val : ℤ) ∧
          0 < f.common_balance_to_gross.den.val ∧
          f.common_balance_to_gross.num.val * (input.gross_revenues.val : ℤ) =
            f.balance_for_common.val * (f.common_balance_to_gross.den.val : ℤ) ∧
          0 < f.fixed_charge_coverage.den.val ∧
          f.fixed_charge_coverage.num.val * (input.fixed_charges.val : ℤ) =
            f.operating_income.val * (f.fixed_charge_coverage.den.val : ℤ) ∧
          0 < f.overall_senior_coverage.den.val ∧
          f.overall_senior_coverage.num.val *
              ((input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ)) =
            f.operating_income.val * (f.overall_senior_coverage.den.val : ℤ) ⦄ := by
  unfold operating_ratio_safety.compute_form_i_ratios
  apply or_bind_wp (checked_sub_u128_to_i128_spec input.gross_revenues input.operating_expenses)
  intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some oi =>
    apply or_bind_wp (checked_sub_i128_u128_spec oi input.fixed_charges); intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some net =>
      apply or_bind_wp (checked_sub_i128_u128_spec net input.preferred_dividends); intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some bal =>
        apply or_bind_wp (or_checked_add_wp input.fixed_charges input.preferred_dividends)
        intro o3 ho3
        cases o3 with
        | none => simp only [WP.spec_ok]
        | some total_sc =>
          apply or_bind_wp (reduce_rational_u128_spec input.operating_expenses input.gross_revenues)
          intro r hr
          cases r with
          | Err _ => simp only [WP.spec_ok]
          | Ok op_r =>
            obtain ⟨_, hop_d, hop_eq, _⟩ := hr
            apply or_bind_wp (reduce_rational_i128_spec oi input.gross_revenues); intro r1 hr1
            cases r1 with
            | Err _ => simp only [WP.spec_ok]
            | Ok oir =>
              obtain ⟨_, hoir_d, hoir_eq, _⟩ := hr1
              apply or_bind_wp (reduce_rational_u128_spec input.fixed_charges input.gross_revenues)
              intro r2 hr2
              cases r2 with
              | Err _ => simp only [WP.spec_ok]
              | Ok fcr =>
                obtain ⟨_, hfcr_d, hfcr_eq, _⟩ := hr2
                apply or_bind_wp (reduce_rational_u128_spec input.preferred_dividends input.gross_revenues)
                intro r3 hr3
                cases r3 with
                | Err _ => simp only [WP.spec_ok]
                | Ok pdr =>
                  obtain ⟨_, hpdr_d, hpdr_eq, _⟩ := hr3
                  apply or_bind_wp (reduce_rational_i128_spec net input.gross_revenues); intro r4 hr4
                  cases r4 with
                  | Err _ => simp only [WP.spec_ok]
                  | Ok mos =>
                    obtain ⟨_, hmos_d, hmos_eq, _⟩ := hr4
                    apply or_bind_wp (reduce_rational_i128_spec bal input.gross_revenues); intro r5 hr5
                    cases r5 with
                    | Err _ => simp only [WP.spec_ok]
                    | Ok cbg =>
                      obtain ⟨_, hcbg_d, hcbg_eq, _⟩ := hr5
                      apply or_bind_wp (reduce_rational_i128_spec oi input.fixed_charges); intro r6 hr6
                      cases r6 with
                      | Err _ => simp only [WP.spec_ok]
                      | Ok fcc =>
                        obtain ⟨_, hfcc_d, hfcc_eq, _⟩ := hr6
                        apply or_bind_wp (reduce_rational_i128_spec oi total_sc); intro r7 hr7
                        cases r7 with
                        | Err _ => simp only [WP.spec_ok]
                        | Ok osc =>
                          obtain ⟨_, hosc_d, hosc_eq, _⟩ := hr7
                          simp only [WP.spec_ok]
                          have htsc_z : (total_sc.val : ℤ) =
                              (input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ) := by
                            rw [ho3]; push_cast; rfl
                          rw [htsc_z] at hosc_eq
                          exact ⟨ho, ho1, ho2, hop_d, hop_eq, hoir_d, hoir_eq, hfcr_d, hfcr_eq,
                            hpdr_d, hpdr_eq, hmos_d, hmos_eq, hcbg_d, hcbg_eq,
                            hfcc_d, hfcc_eq, hosc_d, hosc_eq⟩

private theorem or_compute_shock_and_breakeven_spec
    (gross_revenues operating_expenses fixed_charges : Std.U128)
    (net_after_fixed_charges : Std.I128) (rates : ShockRates)
    (hd_lt : rates.d_num.val < rates.d_den.val) :
    operating_ratio_safety.compute_shock_and_breakeven
      gross_revenues operating_expenses fixed_charges net_after_fixed_charges rates ⦃ opt =>
      match opt with
      | none => True
      | some (soi, scov, dstar, covers) =>
          0 < soi.den.val ∧
          soi.num.val * ((rates.d_den.val : ℤ) * (rates.v_den.val : ℤ)) =
            ((gross_revenues.val : ℤ) * ((rates.d_den.val : ℤ) - (rates.d_num.val : ℤ)) *
                (rates.v_den.val : ℤ) -
              (operating_expenses.val : ℤ) *
                ((rates.d_den.val : ℤ) * (rates.v_den.val : ℤ) -
                  (rates.d_num.val : ℤ) * (rates.v_num.val : ℤ))) *
              (soi.den.val : ℤ) ∧
          0 < scov.den.val ∧
          scov.num.val * ((rates.d_den.val : ℤ) * (rates.v_den.val : ℤ) * (fixed_charges.val : ℤ)) =
            ((gross_revenues.val : ℤ) * ((rates.d_den.val : ℤ) - (rates.d_num.val : ℤ)) *
                (rates.v_den.val : ℤ) -
              (operating_expenses.val : ℤ) *
                ((rates.d_den.val : ℤ) * (rates.v_den.val : ℤ) -
                  (rates.d_num.val : ℤ) * (rates.v_num.val : ℤ))) *
              (scov.den.val : ℤ) ∧
          (covers = true ↔ (scov.den.val : ℤ) ≤ scov.num.val) ∧
          (match dstar with
           | none => gross_revenues.val * rates.v_den.val ≤ operating_expenses.val * rates.v_num.val
           | some b =>
               operating_expenses.val * rates.v_num.val < gross_revenues.val * rates.v_den.val ∧
               0 < b.den.val ∧
               b.num.val *
                 ((gross_revenues.val : ℤ) * (rates.v_den.val : ℤ) -
                   (operating_expenses.val : ℤ) * (rates.v_num.val : ℤ)) =
                 net_after_fixed_charges.val * (rates.v_den.val : ℤ) * (b.den.val : ℤ)) ⦄ := by
  unfold operating_ratio_safety.compute_shock_and_breakeven
  apply or_bind_wp (or_u128_sub_wp rates.d_den rates.d_num (le_of_lt hd_lt)); intro keep_rev hkr
  apply or_bind_wp (or_mul_u128_wide_spec gross_revenues keep_rev); intro u hu
  apply or_bind_wp (or_mul_u256_u128_spec u rates.v_den); intro rev_term hrev
  apply or_bind_wp (or_mul_u128_wide_spec rates.d_den rates.v_den); intro dv_den hdv_den
  apply or_bind_wp (or_mul_u128_wide_spec rates.d_num rates.v_num); intro dv_num hdv_num
  apply or_bind_wp (sub_u256_spec dv_den dv_num); intro o ho
  cases o with
  | none => simp only [WP.spec_ok]
  | some keep_opex =>
    dsimp only at ho
    apply or_bind_wp (or_mul_u256_u128_spec keep_opex operating_expenses); intro opex_term hopex
    have hrev_z : (orU384Val rev_term : ℤ) =
        (gross_revenues.val : ℤ) * ((rates.d_den.val : ℤ) - (rates.d_num.val : ℤ)) *
          (rates.v_den.val : ℤ) := by
      have hkr_z : (keep_rev.val : ℤ) = (rates.d_den.val : ℤ) - (rates.d_num.val : ℤ) := by omega
      rw [hrev, hu]; push_cast; rw [hkr_z]
    have hopex_z : (orU384Val opex_term : ℤ) =
        (operating_expenses.val : ℤ) *
          ((rates.d_den.val : ℤ) * (rates.v_den.val : ℤ) -
            (rates.d_num.val : ℤ) * (rates.v_num.val : ℤ)) := by
      have hko_z : (u256Val keep_opex : ℤ) =
          (rates.d_den.val : ℤ) * (rates.v_den.val : ℤ) -
            (rates.d_num.val : ℤ) * (rates.v_num.val : ℤ) := by
        have h1 : (u256Val keep_opex : ℤ) + (u256Val dv_num : ℤ) = (u256Val dv_den : ℤ) := by
          exact_mod_cast ho
        rw [hdv_den, hdv_num] at h1; push_cast at h1; omega
      rw [hopex]; push_cast; rw [hko_z]; ring
    apply or_bind_wp (or_reduce_signed_u384_over_3_factors_spec rev_term opex_term rates.d_den rates.v_den 1#u128)
    intro o1 ho1
    cases o1 with
    | none => simp only [WP.spec_ok]
    | some soi =>
      obtain ⟨_, _, _, hsoi_d, hsoi_eq⟩ := ho1
      have h1_val : (1#u128).val = 1 := by decide
      rw [h1_val, Nat.cast_one, mul_one, hrev_z, hopex_z] at hsoi_eq
      apply or_bind_wp (or_reduce_signed_u384_over_3_factors_spec rev_term opex_term rates.d_den rates.v_den fixed_charges)
      intro o2 ho2
      cases o2 with
      | none => simp only [WP.spec_ok]
      | some scov =>
        obtain ⟨_, _, _, hscov_d, hscov_eq⟩ := ho2
        rw [hrev_z, hopex_z] at hscov_eq
        apply or_bind_wp (non_negative_i128_to_u128_spec scov.num); intro o3 ho3
        have hcov_branch :
            (match o3 with
             | none => ok false
             | some cov_u => ok (decide (cov_u >= scov.den))) ⦃ covers =>
              covers = true ↔ (scov.den.val : ℤ) ≤ scov.num.val ⦄ := by
          cases o3 with
          | none =>
            simp only [WP.spec_ok]
            have hneg : scov.num.val < 0 := ho3
            constructor
            · intro h; cases h
            · intro hge; omega
          | some cov_u =>
            dsimp only at ho3
            simp only [WP.spec_ok]
            have hcu : (cov_u.val : ℤ) = scov.num.val := ho3.1
            constructor
            · intro h; simp only [decide_eq_true_eq] at h
              have : scov.den.val ≤ cov_u.val := by scalar_tac
              omega
            · intro hge; simp only [decide_eq_true_eq]
              have : scov.den.val ≤ cov_u.val := by omega
              scalar_tac
        apply or_bind_wp hcov_branch; intro covers hcovers
        apply or_bind_wp (or_mul_u128_wide_spec gross_revenues rates.v_den); intro gross_v hgv
        apply or_bind_wp (or_mul_u128_wide_spec operating_expenses rates.v_num); intro opex_v hov
        apply or_bind_wp (or_cmp_u256_spec gross_v opex_v); intro ro hro
        cases ro with
        | Less =>
          simp only [WP.spec_ok]
          rw [hgv, hov] at hro
          exact ⟨hsoi_d, hsoi_eq, hscov_d, hscov_eq, hcovers, le_of_lt hro⟩
        | Equal =>
          simp only [WP.spec_ok]
          rw [hgv, hov] at hro
          exact ⟨hsoi_d, hsoi_eq, hscov_d, hscov_eq, hcovers, le_of_eq hro⟩
        | Greater =>
          rw [hgv, hov] at hro
          apply or_bind_wp (sub_u256_spec gross_v opex_v); intro o4 ho4
          cases o4 with
          | none => simp only [WP.spec_ok]
          | some cm_wide =>
            dsimp only at ho4
            have hcm_z : (u256Val cm_wide : ℤ) =
                (gross_revenues.val : ℤ) * (rates.v_den.val : ℤ) -
                  (operating_expenses.val : ℤ) * (rates.v_num.val : ℤ) := by
              rw [hgv, hov] at ho4; omega
            apply or_bind_wp (or_reduce_breakeven_over_u256_spec net_after_fixed_charges rates.v_den cm_wide)
            intro o5 ho5
            cases o5 with
            | none => simp only [WP.spec_ok]
            | some b =>
              simp only [WP.spec_ok]
              obtain ⟨hb_d, hb_eq⟩ := ho5
              rw [hcm_z] at hb_eq
              exact ⟨hsoi_d, hsoi_eq, hscov_d, hscov_eq, hcovers, ⟨hro, hb_d, hb_eq⟩⟩

/-- **Theorem 1 (Full functional specification of `evaluate_operating_ratio_safety`)**.
    Establishes strict validation precedence (`ZeroGrossRevenues` before
    `ZeroFixedCharges` before `InvalidRevenueDecline` before
    `InvalidVariableExpenseShare` before `Overflow`) and exact cross-multiplied
    rational identities for all Form I ratios, coverage ratios, shocked
    operating income and coverage, optional breakeven revenue decline, and the
    `shocked_covers_fixed_charges` flag. -/
theorem evaluate_operating_ratio_safety_spec (input : KernelOperatingRatioInput) :
    evaluate_operating_ratio_safety input ⦃ r =>
      match r with
      | core.result.Result.Err OperatingRatioKernelError.ZeroGrossRevenues =>
          input.gross_revenues.val = 0
      | core.result.Result.Err OperatingRatioKernelError.ZeroFixedCharges =>
          0 < input.gross_revenues.val ∧ input.fixed_charges.val = 0
      | core.result.Result.Err OperatingRatioKernelError.InvalidRevenueDecline =>
          0 < input.gross_revenues.val ∧
          0 < input.fixed_charges.val ∧
          (input.revenue_decline_den.val = 0 ∨
            input.revenue_decline_den.val ≤ input.revenue_decline_num.val)
      | core.result.Result.Err OperatingRatioKernelError.InvalidVariableExpenseShare =>
          0 < input.gross_revenues.val ∧
          0 < input.fixed_charges.val ∧
          0 < input.revenue_decline_den.val ∧
          input.revenue_decline_num.val < input.revenue_decline_den.val ∧
          (input.variable_expense_share_den.val = 0 ∨
            input.variable_expense_share_den.val < input.variable_expense_share_num.val)
      | core.result.Result.Err OperatingRatioKernelError.Overflow =>
          0 < input.gross_revenues.val ∧
          0 < input.fixed_charges.val ∧
          0 < input.revenue_decline_den.val ∧
          input.revenue_decline_num.val < input.revenue_decline_den.val ∧
          0 < input.variable_expense_share_den.val ∧
          input.variable_expense_share_num.val ≤ input.variable_expense_share_den.val
      | core.result.Result.Ok a =>
          0 < input.gross_revenues.val ∧
          0 < input.fixed_charges.val ∧
          0 < input.revenue_decline_den.val ∧
          input.revenue_decline_num.val < input.revenue_decline_den.val ∧
          0 < input.variable_expense_share_den.val ∧
          input.variable_expense_share_num.val ≤ input.variable_expense_share_den.val ∧
          a.operating_income.val =
            (input.gross_revenues.val : ℤ) - (input.operating_expenses.val : ℤ) ∧
          a.net_after_fixed_charges.val =
            a.operating_income.val - (input.fixed_charges.val : ℤ) ∧
          a.balance_for_common.val =
            a.net_after_fixed_charges.val - (input.preferred_dividends.val : ℤ) ∧
          0 < a.operating_ratio.den.val ∧
          a.operating_ratio.num.val * input.gross_revenues.val =
            input.operating_expenses.val * a.operating_ratio.den.val ∧
          0 < a.operating_income_ratio.den.val ∧
          a.operating_income_ratio.num.val * (input.gross_revenues.val : ℤ) =
            a.operating_income.val * (a.operating_income_ratio.den.val : ℤ) ∧
          0 < a.fixed_charge_ratio.den.val ∧
          a.fixed_charge_ratio.num.val * input.gross_revenues.val =
            input.fixed_charges.val * a.fixed_charge_ratio.den.val ∧
          0 < a.preferred_dividend_ratio.den.val ∧
          a.preferred_dividend_ratio.num.val * input.gross_revenues.val =
            input.preferred_dividends.val * a.preferred_dividend_ratio.den.val ∧
          0 < a.net_to_gross_margin_of_safety.den.val ∧
          a.net_to_gross_margin_of_safety.num.val * (input.gross_revenues.val : ℤ) =
            a.net_after_fixed_charges.val * (a.net_to_gross_margin_of_safety.den.val : ℤ) ∧
          0 < a.common_balance_to_gross.den.val ∧
          a.common_balance_to_gross.num.val * (input.gross_revenues.val : ℤ) =
            a.balance_for_common.val * (a.common_balance_to_gross.den.val : ℤ) ∧
          0 < a.fixed_charge_coverage.den.val ∧
          a.fixed_charge_coverage.num.val * (input.fixed_charges.val : ℤ) =
            a.operating_income.val * (a.fixed_charge_coverage.den.val : ℤ) ∧
          0 < a.overall_senior_coverage.den.val ∧
          a.overall_senior_coverage.num.val *
              ((input.fixed_charges.val : ℤ) + (input.preferred_dividends.val : ℤ)) =
            a.operating_income.val * (a.overall_senior_coverage.den.val : ℤ) ∧
          0 < a.shocked_operating_income.den.val ∧
          a.shocked_operating_income.num.val *
              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) =
            ((input.gross_revenues.val : ℤ) *
                ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
                (input.variable_expense_share_den.val : ℤ) -
              (input.operating_expenses.val : ℤ) *
                ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                  (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ))) *
              (a.shocked_operating_income.den.val : ℤ) ∧
          0 < a.shocked_fixed_charge_coverage.den.val ∧
          a.shocked_fixed_charge_coverage.num.val *
              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                (input.fixed_charges.val : ℤ)) =
            ((input.gross_revenues.val : ℤ) *
                ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
                (input.variable_expense_share_den.val : ℤ) -
              (input.operating_expenses.val : ℤ) *
                ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                  (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ))) *
              (a.shocked_fixed_charge_coverage.den.val : ℤ) ∧
          (a.shocked_covers_fixed_charges = true ↔
            (a.shocked_fixed_charge_coverage.den.val : ℤ) ≤
              a.shocked_fixed_charge_coverage.num.val) ∧
          (match a.breakeven_revenue_decline with
           | none =>
               input.gross_revenues.val * input.variable_expense_share_den.val ≤
                 input.operating_expenses.val * input.variable_expense_share_num.val
           | some b =>
               input.operating_expenses.val * input.variable_expense_share_num.val <
                 input.gross_revenues.val * input.variable_expense_share_den.val ∧
               0 < b.den.val ∧
               b.num.val *
                 ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                   (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) =
                 a.net_after_fixed_charges.val * (input.variable_expense_share_den.val : ℤ) *
                   (b.den.val : ℤ)) ⦄ := by
  unfold operating_ratio_safety.evaluate_operating_ratio_safety
  by_cases hgr : input.gross_revenues = 0#u128
  · simp only [hgr, ↓reduceIte, WP.spec_ok]; decide
  · simp only [hgr, ↓reduceIte]
    have hgr_pos : 0 < input.gross_revenues.val := or_u128_pos hgr
    by_cases hfc : input.fixed_charges = 0#u128
    · simp only [hfc, ↓reduceIte, WP.spec_ok]; exact ⟨hgr_pos, by decide⟩
    · simp only [hfc, ↓reduceIte]
      have hfc_pos : 0 < input.fixed_charges.val := or_u128_pos hfc
      by_cases hdd : input.revenue_decline_den = 0#u128
      · simp only [hdd, ↓reduceIte, WP.spec_ok]; exact ⟨hgr_pos, hfc_pos, Or.inl (by decide)⟩
      · simp only [hdd, ↓reduceIte]
        have hdd_pos : 0 < input.revenue_decline_den.val := or_u128_pos hdd
        by_cases hdge : input.revenue_decline_num >= input.revenue_decline_den
        · simp only [hdge, ↓reduceIte, WP.spec_ok]
          have : input.revenue_decline_den.val ≤ input.revenue_decline_num.val := by scalar_tac
          exact ⟨hgr_pos, hfc_pos, Or.inr this⟩
        · simp only [hdge, ↓reduceIte]
          have hd_lt : input.revenue_decline_num.val < input.revenue_decline_den.val := by scalar_tac
          by_cases hvd : input.variable_expense_share_den = 0#u128
          · simp only [hvd, ↓reduceIte, WP.spec_ok]
            exact ⟨hgr_pos, hfc_pos, hdd_pos, hd_lt, Or.inl (by decide)⟩
          · simp only [hvd, ↓reduceIte]
            have hvd_pos : 0 < input.variable_expense_share_den.val := or_u128_pos hvd
            by_cases hvgt : input.variable_expense_share_num > input.variable_expense_share_den
            · simp only [hvgt, ↓reduceIte, WP.spec_ok]
              have : input.variable_expense_share_den.val < input.variable_expense_share_num.val := by
                scalar_tac
              exact ⟨hgr_pos, hfc_pos, hdd_pos, hd_lt, Or.inr this⟩
            · simp only [hvgt, ↓reduceIte]
              have hv_le : input.variable_expense_share_num.val ≤ input.variable_expense_share_den.val := by
                scalar_tac
              apply or_bind_wp (gcd_u128_spec input.revenue_decline_num input.revenue_decline_den)
              intro d_g hdg
              have hdg_pos : 0 < d_g.val := by
                rw [hdg]; exact Nat.gcd_pos_of_pos_right _ hdd_pos
              apply or_bind_wp (or_u128_div_wp input.revenue_decline_num d_g (Nat.ne_of_gt hdg_pos))
              intro d_num hdn
              apply or_bind_wp (or_u128_div_wp input.revenue_decline_den d_g (Nat.ne_of_gt hdg_pos))
              intro d_den hdd'
              have hdn_exact : d_num.val * d_g.val = input.revenue_decline_num.val := by
                rw [hdn]; exact Nat.div_mul_cancel (hdg ▸ Nat.gcd_dvd_left _ _)
              have hdd_exact : d_den.val * d_g.val = input.revenue_decline_den.val := by
                rw [hdd']; exact Nat.div_mul_cancel (hdg ▸ Nat.gcd_dvd_right _ _)
              have hdd'_pos : 0 < d_den.val := by
                by_contra h0; have : d_den.val = 0 := by omega
                rw [this, zero_mul] at hdd_exact; omega
              have hd'_lt : d_num.val < d_den.val := by
                by_contra hle
                have h1 : d_den.val * d_g.val ≤ d_num.val * d_g.val :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              apply or_bind_wp (gcd_u128_spec input.variable_expense_share_num input.variable_expense_share_den)
              intro v_g hvg
              have hvg_pos : 0 < v_g.val := by
                rw [hvg]; exact Nat.gcd_pos_of_pos_right _ hvd_pos
              apply or_bind_wp (or_u128_div_wp input.variable_expense_share_num v_g (Nat.ne_of_gt hvg_pos))
              intro v_num hvn
              apply or_bind_wp (or_u128_div_wp input.variable_expense_share_den v_g (Nat.ne_of_gt hvg_pos))
              intro v_den hvd'
              have hvn_exact : v_num.val * v_g.val = input.variable_expense_share_num.val := by
                rw [hvn]; exact Nat.div_mul_cancel (hvg ▸ Nat.gcd_dvd_left _ _)
              have hvd_exact : v_den.val * v_g.val = input.variable_expense_share_den.val := by
                rw [hvd']; exact Nat.div_mul_cancel (hvg ▸ Nat.gcd_dvd_right _ _)
              have hvd'_pos : 0 < v_den.val := by
                by_contra h0; have : v_den.val = 0 := by omega
                rw [this, zero_mul] at hvd_exact; omega
              have hv'_le : v_num.val ≤ v_den.val := by
                by_contra hgt
                have h1 : v_den.val * v_g.val < v_num.val * v_g.val :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hvg_pos
                omega
              apply or_bind_wp (or_compute_form_i_ratios_spec input); intro o ho
              cases o with
              | none =>
                simp only [WP.spec_ok]; exact ⟨hgr_pos, hfc_pos, hdd_pos, hd_lt, hvd_pos, hv_le⟩
              | some base =>
                obtain ⟨hoi, hnet, hbal, hop_d, hop_eq, hoir_d, hoir_eq, hfcr_d, hfcr_eq,
                  hpdr_d, hpdr_eq, hmos_d, hmos_eq, hcbg_d, hcbg_eq,
                  hfcc_d, hfcc_eq, hosc_d, hosc_eq⟩ := ho
                apply or_bind_wp (or_compute_shock_and_breakeven_spec
                  input.gross_revenues input.operating_expenses input.fixed_charges
                  base.net_after_fixed_charges { d_num, d_den, v_num, v_den }
                  hd'_lt)
                intro o1 ho1
                cases o1 with
                | none =>
                  simp only [WP.spec_ok]; exact ⟨hgr_pos, hfc_pos, hdd_pos, hd_lt, hvd_pos, hv_le⟩
                | some t =>
                  rcases t with ⟨soi, scov, dstar, covers⟩; dsimp only at ho1 ⊢
                  obtain ⟨hsoi_d, hsoi_eq, hscov_d, hscov_eq, hcovers, hdstar⟩ := ho1
                  change ok (core.result.Result.Ok _) ⦃ _ => _ ⦄
                  rw [WP.spec_ok]
                  have hdn_z : (d_num.val : ℤ) * (d_g.val : ℤ) = (input.revenue_decline_num.val : ℤ) := by
                    exact_mod_cast hdn_exact
                  have hdd_z : (d_den.val : ℤ) * (d_g.val : ℤ) = (input.revenue_decline_den.val : ℤ) := by
                    exact_mod_cast hdd_exact
                  have hvn_z : (v_num.val : ℤ) * (v_g.val : ℤ) = (input.variable_expense_share_num.val : ℤ) := by
                    exact_mod_cast hvn_exact
                  have hvd_z : (v_den.val : ℤ) * (v_g.val : ℤ) = (input.variable_expense_share_den.val : ℤ) := by
                    exact_mod_cast hvd_exact
                  refine ⟨hgr_pos, hfc_pos, hdd_pos, hd_lt, hvd_pos, hv_le,
                    hoi, hnet, hbal, hop_d, hop_eq, hoir_d, hoir_eq, hfcr_d, hfcr_eq,
                    hpdr_d, hpdr_eq, hmos_d, hmos_eq, hcbg_d, hcbg_eq,
                    hfcc_d, hfcc_eq, hosc_d, hosc_eq, hsoi_d, ?_, hscov_d, ?_, hcovers, ?_⟩
                  · calc
                      soi.num.val *
                          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ))
                          = (soi.num.val * ((d_den.val : ℤ) * (v_den.val : ℤ))) *
                              ((d_g.val : ℤ) * (v_g.val : ℤ)) := by rw [← hdd_z, ← hvd_z]; ring
                      _ = (((input.gross_revenues.val : ℤ) * ((d_den.val : ℤ) - (d_num.val : ℤ)) *
                              (v_den.val : ℤ) -
                            (input.operating_expenses.val : ℤ) *
                              ((d_den.val : ℤ) * (v_den.val : ℤ) -
                                (d_num.val : ℤ) * (v_num.val : ℤ))) *
                            (soi.den.val : ℤ)) * ((d_g.val : ℤ) * (v_g.val : ℤ)) := by rw [hsoi_eq]
                      _ = ((input.gross_revenues.val : ℤ) *
                              ((d_den.val : ℤ) * (d_g.val : ℤ) - (d_num.val : ℤ) * (d_g.val : ℤ)) *
                              ((v_den.val : ℤ) * (v_g.val : ℤ)) -
                            (input.operating_expenses.val : ℤ) *
                              (((d_den.val : ℤ) * (d_g.val : ℤ)) * ((v_den.val : ℤ) * (v_g.val : ℤ)) -
                                ((d_num.val : ℤ) * (d_g.val : ℤ)) * ((v_num.val : ℤ) * (v_g.val : ℤ)))) *
                            (soi.den.val : ℤ) := by ring
                      _ = ((input.gross_revenues.val : ℤ) *
                              ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
                              (input.variable_expense_share_den.val : ℤ) -
                            (input.operating_expenses.val : ℤ) *
                              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                                (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ))) *
                            (soi.den.val : ℤ) := by rw [hdd_z, hdn_z, hvd_z, hvn_z]
                  · calc
                      scov.num.val *
                          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                            (input.fixed_charges.val : ℤ))
                          = (scov.num.val *
                              ((d_den.val : ℤ) * (v_den.val : ℤ) * (input.fixed_charges.val : ℤ))) *
                              ((d_g.val : ℤ) * (v_g.val : ℤ)) := by rw [← hdd_z, ← hvd_z]; ring
                      _ = (((input.gross_revenues.val : ℤ) * ((d_den.val : ℤ) - (d_num.val : ℤ)) *
                              (v_den.val : ℤ) -
                            (input.operating_expenses.val : ℤ) *
                              ((d_den.val : ℤ) * (v_den.val : ℤ) -
                                (d_num.val : ℤ) * (v_num.val : ℤ))) *
                            (scov.den.val : ℤ)) * ((d_g.val : ℤ) * (v_g.val : ℤ)) := by rw [hscov_eq]
                      _ = ((input.gross_revenues.val : ℤ) *
                              ((d_den.val : ℤ) * (d_g.val : ℤ) - (d_num.val : ℤ) * (d_g.val : ℤ)) *
                              ((v_den.val : ℤ) * (v_g.val : ℤ)) -
                            (input.operating_expenses.val : ℤ) *
                              (((d_den.val : ℤ) * (d_g.val : ℤ)) * ((v_den.val : ℤ) * (v_g.val : ℤ)) -
                                ((d_num.val : ℤ) * (d_g.val : ℤ)) * ((v_num.val : ℤ) * (v_g.val : ℤ)))) *
                            (scov.den.val : ℤ) := by ring
                      _ = ((input.gross_revenues.val : ℤ) *
                              ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
                              (input.variable_expense_share_den.val : ℤ) -
                            (input.operating_expenses.val : ℤ) *
                              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                                (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ))) *
                            (scov.den.val : ℤ) := by rw [hdd_z, hdn_z, hvd_z, hvn_z]
                  · cases dstar with
                    | none =>
                      calc
                        input.gross_revenues.val * input.variable_expense_share_den.val
                            = (input.gross_revenues.val * v_den.val) * v_g.val := by
                                rw [← hvd_exact]; ring
                        _ ≤ (input.operating_expenses.val * v_num.val) * v_g.val :=
                              Nat.mul_le_mul_right _ hdstar
                        _ = input.operating_expenses.val * input.variable_expense_share_num.val := by
                              rw [← hvn_exact]; ring
                    | some b =>
                      obtain ⟨hcm_lt, hb_d, hb_eq⟩ := hdstar
                      refine ⟨?_, hb_d, ?_⟩
                      · calc
                          input.operating_expenses.val * input.variable_expense_share_num.val
                              = (input.operating_expenses.val * v_num.val) * v_g.val := by
                                  rw [← hvn_exact]; ring
                          _ < (input.gross_revenues.val * v_den.val) * v_g.val :=
                                Nat.mul_lt_mul_of_pos_right hcm_lt hvg_pos
                          _ = input.gross_revenues.val * input.variable_expense_share_den.val := by
                                rw [← hvd_exact]; ring
                      · calc
                          b.num.val *
                              ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                                (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ))
                              = (b.num.val *
                                  ((input.gross_revenues.val : ℤ) * (v_den.val : ℤ) -
                                    (input.operating_expenses.val : ℤ) * (v_num.val : ℤ))) *
                                  (v_g.val : ℤ) := by rw [← hvd_z, ← hvn_z]; ring
                          _ = (base.net_after_fixed_charges.val * (v_den.val : ℤ) * (b.den.val : ℤ)) *
                                (v_g.val : ℤ) := by rw [hb_eq]
                          _ = base.net_after_fixed_charges.val * ((v_den.val : ℤ) * (v_g.val : ℤ)) *
                                (b.den.val : ℤ) := by ring
                          _ = base.net_after_fixed_charges.val * (input.variable_expense_share_den.val : ℤ) *
                                (b.den.val : ℤ) := by rw [hvd_z]

/-- **Theorem 2 (Graham and Dodd Form I gross-revenue ratio partition conservation)**.
    The Form I percentages of gross revenue partition unity exactly:
    `operating_ratio + operating_income_ratio = 1`,
    `operating_ratio + fixed_charge_ratio + net_to_gross_margin_of_safety = 1`,
    and `operating_ratio + fixed_charge_ratio + preferred_dividend_ratio + common_balance_to_gross = 1`. -/
theorem operating_ratio_form_i_partition_conservation
    (input : KernelOperatingRatioInput) (a : KernelOperatingRatioAudit)
    (hok : evaluate_operating_ratio_safety input = ok (core.result.Result.Ok a)) :
    (a.operating_ratio.num.val : ℤ) * (a.operating_income_ratio.den.val : ℤ) +
      a.operating_income_ratio.num.val * (a.operating_ratio.den.val : ℤ) =
      (a.operating_ratio.den.val : ℤ) * (a.operating_income_ratio.den.val : ℤ) ∧
    (a.operating_ratio.num.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
        (a.net_to_gross_margin_of_safety.den.val : ℤ) +
      (a.fixed_charge_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
        (a.net_to_gross_margin_of_safety.den.val : ℤ) +
      a.net_to_gross_margin_of_safety.num.val * (a.operating_ratio.den.val : ℤ) *
        (a.fixed_charge_ratio.den.val : ℤ) =
      (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
        (a.net_to_gross_margin_of_safety.den.val : ℤ) ∧
    (a.operating_ratio.num.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
        (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
      (a.fixed_charge_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
        (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
      (a.preferred_dividend_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
        (a.fixed_charge_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
      a.common_balance_to_gross.num.val * (a.operating_ratio.den.val : ℤ) *
        (a.fixed_charge_ratio.den.val : ℤ) * (a.preferred_dividend_ratio.den.val : ℤ) =
      (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
        (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) := by
  have hspec := evaluate_operating_ratio_safety_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hgr_pos, _, _, _, _, _, hoi, hnet, hbal,
    _, hop_eq, _, hoir_eq, _, hfcr_eq, _, hpdr_eq, _, hmos_eq, _, hcbg_eq, _⟩ := hspec
  have hgr_ne : (input.gross_revenues.val : ℤ) ≠ 0 := by omega
  have hop_z : (a.operating_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ) =
      (input.operating_expenses.val : ℤ) * (a.operating_ratio.den.val : ℤ) := by
    exact_mod_cast hop_eq
  have hfcr_z : (a.fixed_charge_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ) =
      (input.fixed_charges.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) := by
    exact_mod_cast hfcr_eq
  have hpdr_z : (a.preferred_dividend_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ) =
      (input.preferred_dividends.val : ℤ) * (a.preferred_dividend_ratio.den.val : ℤ) := by
    exact_mod_cast hpdr_eq
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hgr_ne
    calc
      ((a.operating_ratio.num.val : ℤ) * (a.operating_income_ratio.den.val : ℤ) +
          a.operating_income_ratio.num.val * (a.operating_ratio.den.val : ℤ)) *
          (input.gross_revenues.val : ℤ)
          = ((a.operating_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.operating_income_ratio.den.val : ℤ) +
            (a.operating_income_ratio.num.val * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) := by ring
      _ = (a.operating_ratio.den.val : ℤ) * (a.operating_income_ratio.den.val : ℤ) *
            (input.gross_revenues.val : ℤ) := by rw [hop_z, hoir_eq, hoi]; ring
  · apply mul_right_cancel₀ hgr_ne
    calc
      ((a.operating_ratio.num.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) +
          (a.fixed_charge_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) +
          a.net_to_gross_margin_of_safety.num.val * (a.operating_ratio.den.val : ℤ) *
            (a.fixed_charge_ratio.den.val : ℤ)) * (input.gross_revenues.val : ℤ)
          = ((a.operating_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.fixed_charge_ratio.den.val : ℤ) * (a.net_to_gross_margin_of_safety.den.val : ℤ) +
            ((a.fixed_charge_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) * (a.net_to_gross_margin_of_safety.den.val : ℤ) +
            (a.net_to_gross_margin_of_safety.num.val * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) := by ring
      _ = (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) * (input.gross_revenues.val : ℤ) := by
            rw [hop_z, hfcr_z, hmos_eq, hnet, hoi]; ring
  · apply mul_right_cancel₀ hgr_ne
    calc
      ((a.operating_ratio.num.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
            (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
          (a.fixed_charge_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
            (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
          (a.preferred_dividend_ratio.num.val : ℤ) * (a.operating_ratio.den.val : ℤ) *
            (a.fixed_charge_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) +
          a.common_balance_to_gross.num.val * (a.operating_ratio.den.val : ℤ) *
            (a.fixed_charge_ratio.den.val : ℤ) * (a.preferred_dividend_ratio.den.val : ℤ)) *
          (input.gross_revenues.val : ℤ)
          = ((a.operating_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.fixed_charge_ratio.den.val : ℤ) * (a.preferred_dividend_ratio.den.val : ℤ) *
              (a.common_balance_to_gross.den.val : ℤ) +
            ((a.fixed_charge_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) * (a.preferred_dividend_ratio.den.val : ℤ) *
              (a.common_balance_to_gross.den.val : ℤ) +
            ((a.preferred_dividend_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
              (a.common_balance_to_gross.den.val : ℤ) +
            (a.common_balance_to_gross.num.val * (input.gross_revenues.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
              (a.preferred_dividend_ratio.den.val : ℤ) := by ring
      _ = (a.operating_ratio.den.val : ℤ) * (a.fixed_charge_ratio.den.val : ℤ) *
            (a.preferred_dividend_ratio.den.val : ℤ) * (a.common_balance_to_gross.den.val : ℤ) *
            (input.gross_revenues.val : ℤ) := by
            rw [hop_z, hfcr_z, hpdr_z, hcbg_eq, hbal, hnet, hoi]; ring

/-- **Theorem 3 (Coverage-to-margin-of-safety master identity)**.
    Unconditionally establishes the exact cleared-denominator polynomial
    identities `M * cov = (1 - op) * (cov - 1)` and `M * cov = oir * (cov - 1)`
    relating net-to-gross margin of safety `M`, operating ratio `op`, operating
    income ratio `oir = 1 - op`, and fixed-charge coverage `cov`. Whenever
    coverage is nonzero (`fixed_charge_coverage.num ≠ 0`, equivalently
    `operating_income ≠ 0`), dividing through by `cov` yields Graham and Dodd's
    reciprocal formula `M = (1 - op) * (1 - 1 / cov)`; at zero operating income
    (`cov = 0`), the reciprocal form is undefined and both polynomial
    identities reduce to `0 = 0`. -/
theorem operating_ratio_coverage_margin_master_identity
    (input : KernelOperatingRatioInput) (a : KernelOperatingRatioAudit)
    (hok : evaluate_operating_ratio_safety input = ok (core.result.Result.Ok a)) :
    a.net_to_gross_margin_of_safety.num.val * a.fixed_charge_coverage.num.val *
        (a.operating_ratio.den.val : ℤ) =
      ((a.operating_ratio.den.val : ℤ) - (a.operating_ratio.num.val : ℤ)) *
        (a.fixed_charge_coverage.num.val - (a.fixed_charge_coverage.den.val : ℤ)) *
        (a.net_to_gross_margin_of_safety.den.val : ℤ) ∧
    a.net_to_gross_margin_of_safety.num.val * a.fixed_charge_coverage.num.val *
        (a.operating_income_ratio.den.val : ℤ) =
      a.operating_income_ratio.num.val *
        (a.fixed_charge_coverage.num.val - (a.fixed_charge_coverage.den.val : ℤ)) *
        (a.net_to_gross_margin_of_safety.den.val : ℤ) := by
  have hspec := evaluate_operating_ratio_safety_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hgr_pos, hfc_pos, _, _, _, _, hoi, hnet, _,
    _, hop_eq, _, hoir_eq, _, _, _, _, _, hmos_eq, _, _, _, hfcc_eq, _⟩ := hspec
  have hrf_ne : (input.gross_revenues.val : ℤ) * (input.fixed_charges.val : ℤ) ≠ 0 :=
    mul_ne_zero (by omega) (by omega)
  have hop_z : (a.operating_ratio.num.val : ℤ) * (input.gross_revenues.val : ℤ) =
      (input.operating_expenses.val : ℤ) * (a.operating_ratio.den.val : ℤ) := by
    exact_mod_cast hop_eq
  have h1m_op : ((a.operating_ratio.den.val : ℤ) - (a.operating_ratio.num.val : ℤ)) *
      (input.gross_revenues.val : ℤ) =
      a.operating_income.val * (a.operating_ratio.den.val : ℤ) := by
    rw [sub_mul, hop_z, hoi]; ring
  have hcov_m1 : (a.fixed_charge_coverage.num.val - (a.fixed_charge_coverage.den.val : ℤ)) *
      (input.fixed_charges.val : ℤ) =
      a.net_after_fixed_charges.val * (a.fixed_charge_coverage.den.val : ℤ) := by
    rw [sub_mul, hfcc_eq, hnet]; ring
  constructor
  · apply mul_right_cancel₀ hrf_ne
    calc
      a.net_to_gross_margin_of_safety.num.val * a.fixed_charge_coverage.num.val *
          (a.operating_ratio.den.val : ℤ) *
          ((input.gross_revenues.val : ℤ) * (input.fixed_charges.val : ℤ))
          = (a.net_to_gross_margin_of_safety.num.val * (input.gross_revenues.val : ℤ)) *
              (a.fixed_charge_coverage.num.val * (input.fixed_charges.val : ℤ)) *
              (a.operating_ratio.den.val : ℤ) := by ring
      _ = (a.operating_income.val * (a.operating_ratio.den.val : ℤ)) *
            (a.net_after_fixed_charges.val * (a.fixed_charge_coverage.den.val : ℤ)) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) := by rw [hmos_eq, hfcc_eq]; ring
      _ = ((a.operating_ratio.den.val : ℤ) - (a.operating_ratio.num.val : ℤ)) *
            (a.fixed_charge_coverage.num.val - (a.fixed_charge_coverage.den.val : ℤ)) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) *
            ((input.gross_revenues.val : ℤ) * (input.fixed_charges.val : ℤ)) := by
            rw [← h1m_op, ← hcov_m1]; ring
  · apply mul_right_cancel₀ hrf_ne
    calc
      a.net_to_gross_margin_of_safety.num.val * a.fixed_charge_coverage.num.val *
          (a.operating_income_ratio.den.val : ℤ) *
          ((input.gross_revenues.val : ℤ) * (input.fixed_charges.val : ℤ))
          = (a.net_to_gross_margin_of_safety.num.val * (input.gross_revenues.val : ℤ)) *
              (a.fixed_charge_coverage.num.val * (input.fixed_charges.val : ℤ)) *
              (a.operating_income_ratio.den.val : ℤ) := by ring
      _ = (a.operating_income.val * (a.operating_income_ratio.den.val : ℤ)) *
            (a.net_after_fixed_charges.val * (a.fixed_charge_coverage.den.val : ℤ)) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) := by rw [hmos_eq, hfcc_eq]; ring
      _ = a.operating_income_ratio.num.val *
            (a.fixed_charge_coverage.num.val - (a.fixed_charge_coverage.den.val : ℤ)) *
            (a.net_to_gross_margin_of_safety.den.val : ℤ) *
            ((input.gross_revenues.val : ℤ) * (input.fixed_charges.val : ℤ)) := by
            rw [← hoir_eq, ← hcov_m1]; ring

/-- **Theorem 4 (High-operating-ratio illusion at equal fixed-charge coverage)**.
    Graham and Dodd Ch. 15 (pp. 190-191, Union Pacific vs. Rock Island): when
    two issuers earn the same fixed-charge coverage strictly above `1x`, the
    issuer with the strictly lower operating ratio commands a strictly wider
    net-to-gross margin of safety (`M2 < M1`). -/
theorem operating_ratio_high_op_ratio_illusion_law
    (input1 input2 : KernelOperatingRatioInput) (a1 a2 : KernelOperatingRatioAudit)
    (hok1 : evaluate_operating_ratio_safety input1 = ok (core.result.Result.Ok a1))
    (hok2 : evaluate_operating_ratio_safety input2 = ok (core.result.Result.Ok a2))
    (hcov_eq : a1.fixed_charge_coverage.num.val * (a2.fixed_charge_coverage.den.val : ℤ) =
      a2.fixed_charge_coverage.num.val * (a1.fixed_charge_coverage.den.val : ℤ))
    (hcov_gt1 : (a1.fixed_charge_coverage.den.val : ℤ) < a1.fixed_charge_coverage.num.val)
    (hop_lt : a1.operating_ratio.num.val * a2.operating_ratio.den.val <
      a2.operating_ratio.num.val * a1.operating_ratio.den.val) :
    a2.net_to_gross_margin_of_safety.num.val * (a1.net_to_gross_margin_of_safety.den.val : ℤ) <
      a1.net_to_gross_margin_of_safety.num.val * (a2.net_to_gross_margin_of_safety.den.val : ℤ) := by
  have hm1 := (operating_ratio_coverage_margin_master_identity input1 a1 hok1).1
  have hm2 := (operating_ratio_coverage_margin_master_identity input2 a2 hok2).1
  have h1 := evaluate_operating_ratio_safety_spec input1
  have h2 := evaluate_operating_ratio_safety_spec input2
  rw [hok1, WP.spec_ok] at h1
  rw [hok2, WP.spec_ok] at h2
  obtain ⟨_, _, _, _, _, _, _, _, _, hop1_d, _, _, _, _, _, _, _, hmos1_d, _, _, _, hfcc1_d, _, _⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, hop2_d, _, _, _, _, _, _, _, hmos2_d, _, _, _, hfcc2_d, _, _⟩ := h2
  have hcov1_pos : (0 : ℤ) < a1.fixed_charge_coverage.num.val := by omega
  have hcov2_pos : (0 : ℤ) < a2.fixed_charge_coverage.num.val := by
    have hmul : 0 < a2.fixed_charge_coverage.num.val * (a1.fixed_charge_coverage.den.val : ℤ) := by
      rw [← hcov_eq]; exact mul_pos hcov1_pos (by omega)
    exact pos_of_mul_pos_left hmul (by omega)
  have hfac_pos :
      (0 : ℤ) < a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val *
        (a1.operating_ratio.den.val : ℤ) * (a2.operating_ratio.den.val : ℤ) :=
    mul_pos (mul_pos (mul_pos hcov1_pos hcov2_pos) (by omega)) (by omega)
  have hop_lt_z :
      (a1.operating_ratio.num.val : ℤ) * (a2.operating_ratio.den.val : ℤ) <
        (a2.operating_ratio.num.val : ℤ) * (a1.operating_ratio.den.val : ℤ) := by
    exact_mod_cast hop_lt
  have hdiff_id :
      (a1.net_to_gross_margin_of_safety.num.val * (a2.net_to_gross_margin_of_safety.den.val : ℤ) -
        a2.net_to_gross_margin_of_safety.num.val * (a1.net_to_gross_margin_of_safety.den.val : ℤ)) *
        (a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val *
          (a1.operating_ratio.den.val : ℤ) * (a2.operating_ratio.den.val : ℤ)) =
      ((a2.operating_ratio.num.val : ℤ) * (a1.operating_ratio.den.val : ℤ) -
        (a1.operating_ratio.num.val : ℤ) * (a2.operating_ratio.den.val : ℤ)) *
        (a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
        a2.fixed_charge_coverage.num.val *
        (a1.net_to_gross_margin_of_safety.den.val : ℤ) *
        (a2.net_to_gross_margin_of_safety.den.val : ℤ) := by
    calc
      (a1.net_to_gross_margin_of_safety.num.val * (a2.net_to_gross_margin_of_safety.den.val : ℤ) -
          a2.net_to_gross_margin_of_safety.num.val * (a1.net_to_gross_margin_of_safety.den.val : ℤ)) *
          (a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val *
            (a1.operating_ratio.den.val : ℤ) * (a2.operating_ratio.den.val : ℤ))
          = (a1.net_to_gross_margin_of_safety.num.val * a1.fixed_charge_coverage.num.val *
                (a1.operating_ratio.den.val : ℤ)) *
              a2.fixed_charge_coverage.num.val * (a2.operating_ratio.den.val : ℤ) *
              (a2.net_to_gross_margin_of_safety.den.val : ℤ) -
            (a2.net_to_gross_margin_of_safety.num.val * a2.fixed_charge_coverage.num.val *
                (a2.operating_ratio.den.val : ℤ)) *
              a1.fixed_charge_coverage.num.val * (a1.operating_ratio.den.val : ℤ) *
              (a1.net_to_gross_margin_of_safety.den.val : ℤ) := by ring
      _ = (((a1.operating_ratio.den.val : ℤ) - (a1.operating_ratio.num.val : ℤ)) *
              (a2.operating_ratio.den.val : ℤ) *
              (a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
              a2.fixed_charge_coverage.num.val -
            ((a2.operating_ratio.den.val : ℤ) - (a2.operating_ratio.num.val : ℤ)) *
              (a1.operating_ratio.den.val : ℤ) *
              (a2.fixed_charge_coverage.num.val - (a2.fixed_charge_coverage.den.val : ℤ)) *
              a1.fixed_charge_coverage.num.val) *
            (a1.net_to_gross_margin_of_safety.den.val : ℤ) *
            (a2.net_to_gross_margin_of_safety.den.val : ℤ) := by rw [hm1, hm2]; ring
      _ = ((a2.operating_ratio.num.val : ℤ) * (a1.operating_ratio.den.val : ℤ) -
            (a1.operating_ratio.num.val : ℤ) * (a2.operating_ratio.den.val : ℤ)) *
            (a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
            a2.fixed_charge_coverage.num.val *
            (a1.net_to_gross_margin_of_safety.den.val : ℤ) *
            (a2.net_to_gross_margin_of_safety.den.val : ℤ) := by
            have hcross_sub :
                (a2.fixed_charge_coverage.num.val - (a2.fixed_charge_coverage.den.val : ℤ)) *
                  a1.fixed_charge_coverage.num.val =
                (a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
                  a2.fixed_charge_coverage.num.val := by
              calc
                (a2.fixed_charge_coverage.num.val - (a2.fixed_charge_coverage.den.val : ℤ)) *
                    a1.fixed_charge_coverage.num.val
                    = a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val -
                        a1.fixed_charge_coverage.num.val * (a2.fixed_charge_coverage.den.val : ℤ) := by
                        ring
                _ = a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val -
                        a2.fixed_charge_coverage.num.val * (a1.fixed_charge_coverage.den.val : ℤ) := by
                        rw [hcov_eq]
                _ = (a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
                      a2.fixed_charge_coverage.num.val := by ring
            have hterm2 :
                ((a2.operating_ratio.den.val : ℤ) - (a2.operating_ratio.num.val : ℤ)) *
                  (a1.operating_ratio.den.val : ℤ) *
                  (a2.fixed_charge_coverage.num.val - (a2.fixed_charge_coverage.den.val : ℤ)) *
                  a1.fixed_charge_coverage.num.val =
                ((a2.operating_ratio.den.val : ℤ) - (a2.operating_ratio.num.val : ℤ)) *
                  (a1.operating_ratio.den.val : ℤ) *
                  ((a1.fixed_charge_coverage.num.val - (a1.fixed_charge_coverage.den.val : ℤ)) *
                    a2.fixed_charge_coverage.num.val) := by
              rw [mul_assoc _ _ a1.fixed_charge_coverage.num.val, hcross_sub]
            rw [hterm2]; ring
  have hpos_rhs :
      0 < (a1.net_to_gross_margin_of_safety.num.val * (a2.net_to_gross_margin_of_safety.den.val : ℤ) -
            a2.net_to_gross_margin_of_safety.num.val * (a1.net_to_gross_margin_of_safety.den.val : ℤ)) *
            (a1.fixed_charge_coverage.num.val * a2.fixed_charge_coverage.num.val *
              (a1.operating_ratio.den.val : ℤ) * (a2.operating_ratio.den.val : ℤ)) := by
    rw [hdiff_id]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by omega) (by omega)) hcov2_pos) (by omega)) (by omega)
  have hdiff_pos := pos_of_mul_pos_left hpos_rhs (le_of_lt hfac_pos)
  omega

/-- **Theorem 5 (Rigid-cost breakeven equals net-to-gross margin of safety)**.
    When operating expenses are completely rigid (`variable_expense_share_num = 0`),
    the breakeven revenue decline is always defined and equals the net-to-gross
    margin of safety `net_after_fixed_charges / gross_revenues`. -/
theorem operating_ratio_rigid_cost_breakeven_identity
    (input : KernelOperatingRatioInput) (a : KernelOperatingRatioAudit)
    (hok : evaluate_operating_ratio_safety input = ok (core.result.Result.Ok a))
    (hrigid : input.variable_expense_share_num.val = 0) :
    ∃ b : RationalI128,
      a.breakeven_revenue_decline = some b ∧
      b.num.val * (a.net_to_gross_margin_of_safety.den.val : ℤ) =
        a.net_to_gross_margin_of_safety.num.val * (b.den.val : ℤ) := by
  have hspec := evaluate_operating_ratio_safety_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨hgr_pos, _, _, _, hvd_pos, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hmos_eq, _, _, _, _, _, _, _, _, _, _, _, hdstar⟩ := hspec
  cases hb : a.breakeven_revenue_decline with
  | none =>
    rw [hb, hrigid, mul_zero] at hdstar
    have : 0 < input.gross_revenues.val * input.variable_expense_share_den.val :=
      Nat.mul_pos hgr_pos hvd_pos
    omega
  | some b =>
    rw [hb] at hdstar
    obtain ⟨_, _, hb_eq⟩ := hdstar
    rw [hrigid] at hb_eq
    have hrv_ne : (input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) ≠ 0 :=
      mul_ne_zero (by omega) (by omega)
    refine ⟨b, rfl, ?_⟩
    apply mul_right_cancel₀ hrv_ne
    calc
      b.num.val * (a.net_to_gross_margin_of_safety.den.val : ℤ) *
          ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ))
          = (b.num.val *
              ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                (input.operating_expenses.val : ℤ) * (0 : ℕ))) *
              (a.net_to_gross_margin_of_safety.den.val : ℤ) := by simp; ring
      _ = (a.net_after_fixed_charges.val * (a.net_to_gross_margin_of_safety.den.val : ℤ)) *
            (input.variable_expense_share_den.val : ℤ) * (b.den.val : ℤ) := by rw [hb_eq]; ring
      _ = a.net_to_gross_margin_of_safety.num.val * (b.den.val : ℤ) *
            ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) := by
            rw [← hmos_eq]; ring

/-- **Theorem 6 (Revenue-shock breakeven coverage equivalence)**.
    Shocked earnings cover fixed charges (`shocked_covers_fixed_charges = true`)
    if and only if shocked operating income is at least fixed charges, and
    whenever unit contribution margin is positive (`breakeven_revenue_decline = some b`),
    if and only if the revenue decline `d` does not exceed the breakeven
    revenue decline `b`. -/
theorem operating_ratio_revenue_shock_breakeven_law
    (input : KernelOperatingRatioInput) (a : KernelOperatingRatioAudit)
    (hok : evaluate_operating_ratio_safety input = ok (core.result.Result.Ok a)) :
    (a.shocked_covers_fixed_charges = true ↔
      (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ) ≤
        a.shocked_operating_income.num.val) ∧
    (∀ b : RationalI128, a.breakeven_revenue_decline = some b →
      (a.shocked_covers_fixed_charges = true ↔
        (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ) ≤
          b.num.val * (input.revenue_decline_den.val : ℤ))) := by
  have hspec := evaluate_operating_ratio_safety_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, hfc_pos, hdd_pos, _, hvd_pos, _, hoi, hnet, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsoi_d, hsoi_eq, hscov_d, hscov_eq,
    hcovers, hdstar⟩ := hspec
  have hdv_pos : (0 : ℤ) < (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) :=
    mul_pos (by omega) (by omega)
  have hdvf_pos : (0 : ℤ) <
      (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
        (input.fixed_charges.val : ℤ) :=
    mul_pos hdv_pos (by omega)
  have hshock_rewrite :
      (input.gross_revenues.val : ℤ) *
          ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
          (input.variable_expense_share_den.val : ℤ) -
        (input.operating_expenses.val : ℤ) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
            (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) -
        (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
          (input.fixed_charges.val : ℤ) =
      a.net_after_fixed_charges.val * (input.revenue_decline_den.val : ℤ) *
          (input.variable_expense_share_den.val : ℤ) -
        (input.revenue_decline_num.val : ℤ) *
          ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
            (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) := by
    rw [hnet, hoi]; ring
  constructor
  · rw [hcovers]
    have hrel :
        (a.shocked_fixed_charge_coverage.num.val - (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ)) * (a.shocked_operating_income.den.val : ℤ) =
        (a.shocked_operating_income.num.val -
            (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ)) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) *
          (a.shocked_fixed_charge_coverage.den.val : ℤ) := by
      calc
        (a.shocked_fixed_charge_coverage.num.val - (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
              (input.fixed_charges.val : ℤ)) * (a.shocked_operating_income.den.val : ℤ)
            = (a.shocked_fixed_charge_coverage.num.val *
                  ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                    (input.fixed_charges.val : ℤ)) -
                (a.shocked_fixed_charge_coverage.den.val : ℤ) *
                  ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                    (input.fixed_charges.val : ℤ))) * (a.shocked_operating_income.den.val : ℤ) := by
                ring
        _ = (a.shocked_operating_income.num.val *
                ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) -
              (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ) *
                ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ))) *
              (a.shocked_fixed_charge_coverage.den.val : ℤ) := by rw [hscov_eq, hsoi_eq]; ring
        _ = (a.shocked_operating_income.num.val -
                (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ)) *
              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) *
              (a.shocked_fixed_charge_coverage.den.val : ℤ) := by ring
    constructor
    · intro hle
      have hnn : 0 ≤ (a.shocked_operating_income.num.val -
            (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ)) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ)) := by
        have h1 : 0 ≤ (a.shocked_fixed_charge_coverage.num.val -
              (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
              (input.fixed_charges.val : ℤ)) * (a.shocked_operating_income.den.val : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (le_of_lt hdvf_pos)) (by omega)
        linarith only [h1, hrel]
      have hd_pos : 0 < (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
          (a.shocked_fixed_charge_coverage.den.val : ℤ) := mul_pos hdv_pos (by omega)
      have hsub := nonneg_of_mul_nonneg_left hnn hd_pos
      omega
    · intro hle
      have hnn : 0 ≤ (a.shocked_fixed_charge_coverage.num.val -
            (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ)) := by
        have h1 : 0 ≤ (a.shocked_operating_income.num.val -
              (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (le_of_lt hdv_pos)) (by omega)
        linarith only [h1, hrel]
      have hd_pos : 0 < (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
          (input.fixed_charges.val : ℤ) * (a.shocked_operating_income.den.val : ℤ) :=
        mul_pos hdvf_pos (by omega)
      have hsub := nonneg_of_mul_nonneg_left hnn hd_pos
      omega
  · intro b hb
    rw [hb] at hdstar
    obtain ⟨hcm_lt, hb_d, hb_eq⟩ := hdstar
    rw [hcovers]
    have hcm_pos :
        (0 : ℤ) < (input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
          (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ) := by
      have : (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ) <
          (input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) := by
        exact_mod_cast hcm_lt
      omega
    have hrel :
        (a.shocked_fixed_charge_coverage.num.val - (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ)) * (b.den.val : ℤ) =
        (b.num.val * (input.revenue_decline_den.val : ℤ) -
            (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ)) *
          ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
            (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) *
          (a.shocked_fixed_charge_coverage.den.val : ℤ) := by
      calc
        (a.shocked_fixed_charge_coverage.num.val - (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
              (input.fixed_charges.val : ℤ)) * (b.den.val : ℤ)
            = ((input.gross_revenues.val : ℤ) *
                  ((input.revenue_decline_den.val : ℤ) - (input.revenue_decline_num.val : ℤ)) *
                  (input.variable_expense_share_den.val : ℤ) -
                (input.operating_expenses.val : ℤ) *
                  ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                    (input.revenue_decline_num.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) -
                (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                  (input.fixed_charges.val : ℤ)) *
              (b.den.val : ℤ) * (a.shocked_fixed_charge_coverage.den.val : ℤ) := by
              rw [sub_mul, hscov_eq]; ring
        _ = (a.net_after_fixed_charges.val * (input.variable_expense_share_den.val : ℤ) * (b.den.val : ℤ) *
                (input.revenue_decline_den.val : ℤ) -
              (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ) *
                ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                  (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ))) *
              (a.shocked_fixed_charge_coverage.den.val : ℤ) := by rw [hshock_rewrite]; ring
        _ = (b.num.val * (input.revenue_decline_den.val : ℤ) -
              (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ)) *
              ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
                (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) *
              (a.shocked_fixed_charge_coverage.den.val : ℤ) := by rw [← hb_eq]; ring
    constructor
    · intro hle
      have hnn : 0 ≤ (b.num.val * (input.revenue_decline_den.val : ℤ) -
            (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ)) *
          (((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
            (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ)) := by
        have h1 : 0 ≤ (a.shocked_fixed_charge_coverage.num.val -
              (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
              (input.fixed_charges.val : ℤ)) * (b.den.val : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (le_of_lt hdvf_pos)) (by omega)
        linarith only [h1, hrel]
      have hd_pos : 0 <
          ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
            (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ) :=
        mul_pos hcm_pos (by omega)
      have hsub := nonneg_of_mul_nonneg_left hnn hd_pos
      omega
    · intro hle
      have hnn : 0 ≤ (a.shocked_fixed_charge_coverage.num.val -
            (a.shocked_fixed_charge_coverage.den.val : ℤ)) *
          (((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ)) * (b.den.val : ℤ)) := by
        have h1 : 0 ≤ (b.num.val * (input.revenue_decline_den.val : ℤ) -
              (input.revenue_decline_num.val : ℤ) * (b.den.val : ℤ)) *
            ((input.gross_revenues.val : ℤ) * (input.variable_expense_share_den.val : ℤ) -
              (input.operating_expenses.val : ℤ) * (input.variable_expense_share_num.val : ℤ)) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ) :=
          mul_nonneg (mul_nonneg (by omega) (le_of_lt hcm_pos)) (by omega)
        linarith only [h1, hrel]
      have hd_pos : 0 <
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ)) * (b.den.val : ℤ) :=
        mul_pos hdvf_pos (by omega)
      have hsub := nonneg_of_mul_nonneg_left hnn hd_pos
      omega

/-- **Theorem 7 (Zero-shock identity)**.
    At zero revenue decline (`revenue_decline_num = 0`), shocked operating
    income equals baseline operating income, shocked fixed-charge coverage
    equals baseline fixed-charge coverage, and `shocked_covers_fixed_charges`
    holds if and only if `0 ≤ net_after_fixed_charges`. -/
theorem operating_ratio_zero_shock_identity
    (input : KernelOperatingRatioInput) (a : KernelOperatingRatioAudit)
    (hok : evaluate_operating_ratio_safety input = ok (core.result.Result.Ok a))
    (hd0 : input.revenue_decline_num.val = 0) :
    a.shocked_operating_income.num.val =
      a.operating_income.val * (a.shocked_operating_income.den.val : ℤ) ∧
    a.shocked_fixed_charge_coverage.num.val * (a.fixed_charge_coverage.den.val : ℤ) =
      a.fixed_charge_coverage.num.val * (a.shocked_fixed_charge_coverage.den.val : ℤ) ∧
    (a.shocked_covers_fixed_charges = true ↔ 0 ≤ a.net_after_fixed_charges.val) := by
  have hspec := evaluate_operating_ratio_safety_spec input
  rw [hok, WP.spec_ok] at hspec
  obtain ⟨_, hfc_pos, hdd_pos, _, hvd_pos, _, hoi, hnet, _,
    _, _, _, _, _, _, _, _, _, _, _, _, hfcc_d, hfcc_eq, _, _, hsoi_d, hsoi_eq,
    hscov_d, hscov_eq, hcovers, _⟩ := hspec
  have hdv_ne : (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) ≠ 0 :=
    mul_ne_zero (by omega) (by omega)
  have hdvf_ne : (input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
      (input.fixed_charges.val : ℤ) ≠ 0 :=
    mul_ne_zero hdv_ne (by omega)
  have hsoi_id : a.shocked_operating_income.num.val =
      a.operating_income.val * (a.shocked_operating_income.den.val : ℤ) := by
    apply mul_right_cancel₀ hdv_ne
    rw [hsoi_eq, hd0, hoi]; simp; ring
  have hscov_id : a.shocked_fixed_charge_coverage.num.val * (a.fixed_charge_coverage.den.val : ℤ) =
      a.fixed_charge_coverage.num.val * (a.shocked_fixed_charge_coverage.den.val : ℤ) := by
    apply mul_right_cancel₀ hdvf_ne
    calc
      a.shocked_fixed_charge_coverage.num.val * (a.fixed_charge_coverage.den.val : ℤ) *
          ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
            (input.fixed_charges.val : ℤ))
          = (a.shocked_fixed_charge_coverage.num.val *
              ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
                (input.fixed_charges.val : ℤ))) * (a.fixed_charge_coverage.den.val : ℤ) := by ring
      _ = (a.operating_income.val * (a.fixed_charge_coverage.den.val : ℤ)) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ)) *
            (a.shocked_fixed_charge_coverage.den.val : ℤ) := by rw [hscov_eq, hd0, hoi]; simp; ring
      _ = a.fixed_charge_coverage.num.val * (a.shocked_fixed_charge_coverage.den.val : ℤ) *
            ((input.revenue_decline_den.val : ℤ) * (input.variable_expense_share_den.val : ℤ) *
              (input.fixed_charges.val : ℤ)) := by rw [← hfcc_eq]; ring
  have hcov_iff : a.shocked_covers_fixed_charges = true ↔ 0 ≤ a.net_after_fixed_charges.val := by
    have hlaw := (operating_ratio_revenue_shock_breakeven_law input a hok).1
    rw [hlaw, hsoi_id]
    have hd_pos : (0 : ℤ) < (a.shocked_operating_income.den.val : ℤ) := by omega
    constructor
    · intro hle
      have hnn : 0 ≤ a.net_after_fixed_charges.val * (a.shocked_operating_income.den.val : ℤ) := by
        rw [hnet]; linarith only [hle]
      exact nonneg_of_mul_nonneg_left hnn hd_pos
    · intro hnn
      have hmul : 0 ≤ a.net_after_fixed_charges.val * (a.shocked_operating_income.den.val : ℤ) :=
        mul_nonneg hnn (le_of_lt hd_pos)
      rw [hnet] at hmul; linarith only [hmul]
  exact ⟨hsoi_id, hscov_id, hcov_iff⟩

/-- **Theorem 8 (Cost-flexibility cushioning and senior-charge dilution monotonicity)**.
    Holding revenues, operating expenses, fixed charges, and revenue decline
    fixed: (a) raising the variable expense share (`v1 ≤ v2`) weakly increases
    shocked operating income and shocked fixed-charge coverage and preserves
    `shocked_covers_fixed_charges`; (b) whenever operating income is
    non-negative, raising preferred dividends (`P1 ≤ P2`) weakly lowers
    overall senior coverage. -/
theorem operating_ratio_cost_flexibility_and_senior_charge_monotonicity
    (input1 input2 : KernelOperatingRatioInput) (a1 a2 : KernelOperatingRatioAudit)
    (hok1 : evaluate_operating_ratio_safety input1 = ok (core.result.Result.Ok a1))
    (hok2 : evaluate_operating_ratio_safety input2 = ok (core.result.Result.Ok a2))
    (hgr : input1.gross_revenues = input2.gross_revenues)
    (hopex : input1.operating_expenses = input2.operating_expenses)
    (hfc : input1.fixed_charges = input2.fixed_charges)
    (hdn : input1.revenue_decline_num = input2.revenue_decline_num)
    (hdd : input1.revenue_decline_den = input2.revenue_decline_den)
    (hv_le : input1.variable_expense_share_num.val * input2.variable_expense_share_den.val ≤
      input2.variable_expense_share_num.val * input1.variable_expense_share_den.val)
    (hpref_le : input1.preferred_dividends.val ≤ input2.preferred_dividends.val) :
    a1.shocked_operating_income.num.val * (a2.shocked_operating_income.den.val : ℤ) ≤
      a2.shocked_operating_income.num.val * (a1.shocked_operating_income.den.val : ℤ) ∧
    a1.shocked_fixed_charge_coverage.num.val * (a2.shocked_fixed_charge_coverage.den.val : ℤ) ≤
      a2.shocked_fixed_charge_coverage.num.val * (a1.shocked_fixed_charge_coverage.den.val : ℤ) ∧
    (a1.shocked_covers_fixed_charges = true → a2.shocked_covers_fixed_charges = true) ∧
    (0 ≤ a1.operating_income.val →
      a2.overall_senior_coverage.num.val * (a1.overall_senior_coverage.den.val : ℤ) ≤
        a1.overall_senior_coverage.num.val * (a2.overall_senior_coverage.den.val : ℤ)) := by
  have h1 := evaluate_operating_ratio_safety_spec input1
  have h2 := evaluate_operating_ratio_safety_spec input2
  rw [hok1, WP.spec_ok] at h1
  rw [hok2, WP.spec_ok] at h2
  obtain ⟨_, hfc1, hdd1, _, hvd1, _, hoi1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hosc1_d, hosc1_eq, hsoi1_d, hsoi1_eq, hscov1_d, hscov1_eq, hcovers1, _⟩ := h1
  obtain ⟨_, hfc2, hdd2, _, hvd2, _, hoi2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hosc2_d, hosc2_eq, hsoi2_d, hsoi2_eq, hscov2_d, hscov2_eq, hcovers2, _⟩ := h2
  have hv_le_z :
      (input1.variable_expense_share_num.val : ℤ) * (input2.variable_expense_share_den.val : ℤ) ≤
        (input2.variable_expense_share_num.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) := by
    exact_mod_cast hv_le
  have hdd_v1_v2_pos :
      (0 : ℤ) < (input1.revenue_decline_den.val : ℤ) *
        (input1.variable_expense_share_den.val : ℤ) *
        (input2.variable_expense_share_den.val : ℤ) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hsoi_le :
      a1.shocked_operating_income.num.val * (a2.shocked_operating_income.den.val : ℤ) ≤
        a2.shocked_operating_income.num.val * (a1.shocked_operating_income.den.val : ℤ) := by
    have hdiff :
        (a2.shocked_operating_income.num.val * (a1.shocked_operating_income.den.val : ℤ) -
          a1.shocked_operating_income.num.val * (a2.shocked_operating_income.den.val : ℤ)) *
          ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
            (input2.variable_expense_share_den.val : ℤ)) =
        (input1.operating_expenses.val : ℤ) * (input1.revenue_decline_num.val : ℤ) *
          ((input2.variable_expense_share_num.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) -
            (input1.variable_expense_share_num.val : ℤ) * (input2.variable_expense_share_den.val : ℤ)) *
          (a1.shocked_operating_income.den.val : ℤ) * (a2.shocked_operating_income.den.val : ℤ) := by
      calc
        (a2.shocked_operating_income.num.val * (a1.shocked_operating_income.den.val : ℤ) -
            a1.shocked_operating_income.num.val * (a2.shocked_operating_income.den.val : ℤ)) *
            ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
              (input2.variable_expense_share_den.val : ℤ))
            = (a2.shocked_operating_income.num.val *
                  ((input2.revenue_decline_den.val : ℤ) * (input2.variable_expense_share_den.val : ℤ))) *
                (input1.variable_expense_share_den.val : ℤ) *
                (a1.shocked_operating_income.den.val : ℤ) -
              (a1.shocked_operating_income.num.val *
                  ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ))) *
                (input2.variable_expense_share_den.val : ℤ) *
                (a2.shocked_operating_income.den.val : ℤ) := by rw [← hdd]; ring
        _ = (input1.operating_expenses.val : ℤ) * (input1.revenue_decline_num.val : ℤ) *
              ((input2.variable_expense_share_num.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) -
                (input1.variable_expense_share_num.val : ℤ) * (input2.variable_expense_share_den.val : ℤ)) *
              (a1.shocked_operating_income.den.val : ℤ) *
              (a2.shocked_operating_income.den.val : ℤ) := by
              rw [hsoi2_eq, hsoi1_eq, ← hgr, ← hopex, ← hdn, ← hdd]; ring
    have hnn_rhs :
        0 ≤ (a2.shocked_operating_income.num.val * (a1.shocked_operating_income.den.val : ℤ) -
              a1.shocked_operating_income.num.val * (a2.shocked_operating_income.den.val : ℤ)) *
            ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
              (input2.variable_expense_share_den.val : ℤ)) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
        (by omega)) (by omega)
    have hnn := nonneg_of_mul_nonneg_left hnn_rhs hdd_v1_v2_pos
    omega
  have hscov_le :
      a1.shocked_fixed_charge_coverage.num.val * (a2.shocked_fixed_charge_coverage.den.val : ℤ) ≤
        a2.shocked_fixed_charge_coverage.num.val * (a1.shocked_fixed_charge_coverage.den.val : ℤ) := by
    have hfac_pos :
        (0 : ℤ) < (input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
          (input2.variable_expense_share_den.val : ℤ) * (input1.fixed_charges.val : ℤ) :=
      mul_pos hdd_v1_v2_pos (by omega)
    have hdiff :
        (a2.shocked_fixed_charge_coverage.num.val * (a1.shocked_fixed_charge_coverage.den.val : ℤ) -
          a1.shocked_fixed_charge_coverage.num.val * (a2.shocked_fixed_charge_coverage.den.val : ℤ)) *
          ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
            (input2.variable_expense_share_den.val : ℤ) * (input1.fixed_charges.val : ℤ)) =
        (input1.operating_expenses.val : ℤ) * (input1.revenue_decline_num.val : ℤ) *
          ((input2.variable_expense_share_num.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) -
            (input1.variable_expense_share_num.val : ℤ) * (input2.variable_expense_share_den.val : ℤ)) *
          (a1.shocked_fixed_charge_coverage.den.val : ℤ) *
          (a2.shocked_fixed_charge_coverage.den.val : ℤ) := by
      calc
        (a2.shocked_fixed_charge_coverage.num.val * (a1.shocked_fixed_charge_coverage.den.val : ℤ) -
            a1.shocked_fixed_charge_coverage.num.val * (a2.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
              (input2.variable_expense_share_den.val : ℤ) * (input1.fixed_charges.val : ℤ))
            = (a2.shocked_fixed_charge_coverage.num.val *
                  ((input2.revenue_decline_den.val : ℤ) * (input2.variable_expense_share_den.val : ℤ) *
                    (input2.fixed_charges.val : ℤ))) *
                (input1.variable_expense_share_den.val : ℤ) *
                (a1.shocked_fixed_charge_coverage.den.val : ℤ) -
              (a1.shocked_fixed_charge_coverage.num.val *
                  ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
                    (input1.fixed_charges.val : ℤ))) *
                (input2.variable_expense_share_den.val : ℤ) *
                (a2.shocked_fixed_charge_coverage.den.val : ℤ) := by rw [← hdd, ← hfc]; ring
        _ = (input1.operating_expenses.val : ℤ) * (input1.revenue_decline_num.val : ℤ) *
              ((input2.variable_expense_share_num.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) -
                (input1.variable_expense_share_num.val : ℤ) * (input2.variable_expense_share_den.val : ℤ)) *
              (a1.shocked_fixed_charge_coverage.den.val : ℤ) *
              (a2.shocked_fixed_charge_coverage.den.val : ℤ) := by
              rw [hscov2_eq, hscov1_eq, ← hgr, ← hopex, ← hdn, ← hdd]; ring
    have hnn_rhs :
        0 ≤ (a2.shocked_fixed_charge_coverage.num.val * (a1.shocked_fixed_charge_coverage.den.val : ℤ) -
              a1.shocked_fixed_charge_coverage.num.val * (a2.shocked_fixed_charge_coverage.den.val : ℤ)) *
            ((input1.revenue_decline_den.val : ℤ) * (input1.variable_expense_share_den.val : ℤ) *
              (input2.variable_expense_share_den.val : ℤ) * (input1.fixed_charges.val : ℤ)) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
        (by omega)) (by omega)
    have hnn := nonneg_of_mul_nonneg_left hnn_rhs hfac_pos
    omega
  refine ⟨hsoi_le, hscov_le, ?_, ?_⟩
  · intro hc1
    apply hcovers2.mpr
    have hge1 := hcovers1.mp hc1
    have hprod_ge :
        (a1.shocked_fixed_charge_coverage.den.val : ℤ) *
          (a2.shocked_fixed_charge_coverage.den.val : ℤ) ≤
        a2.shocked_fixed_charge_coverage.num.val *
          (a1.shocked_fixed_charge_coverage.den.val : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right hge1 (by omega)) hscov_le
    have hnn : 0 ≤ (a2.shocked_fixed_charge_coverage.num.val -
          (a2.shocked_fixed_charge_coverage.den.val : ℤ)) *
        (a1.shocked_fixed_charge_coverage.den.val : ℤ) := by
      linarith only [hprod_ge]
    have hsub := nonneg_of_mul_nonneg_left hnn (by omega)
    omega
  · intro hoi_nn
    have hoi_eq : a1.operating_income.val = a2.operating_income.val := by
      rw [hoi1, hoi2, hgr, hopex]
    have hs1_pos : (0 : ℤ) < (input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ) := by
      omega
    have hs2_pos : (0 : ℤ) < (input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ) := by
      omega
    have hfac_pos : (0 : ℤ) <
        ((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ)) *
        ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ)) :=
      mul_pos hs1_pos hs2_pos
    have hdiff :
        (a1.overall_senior_coverage.num.val * (a2.overall_senior_coverage.den.val : ℤ) -
          a2.overall_senior_coverage.num.val * (a1.overall_senior_coverage.den.val : ℤ)) *
          (((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ)) *
            ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ))) =
        a1.operating_income.val *
          ((input2.preferred_dividends.val : ℤ) - (input1.preferred_dividends.val : ℤ)) *
          (a1.overall_senior_coverage.den.val : ℤ) * (a2.overall_senior_coverage.den.val : ℤ) := by
      calc
        (a1.overall_senior_coverage.num.val * (a2.overall_senior_coverage.den.val : ℤ) -
            a2.overall_senior_coverage.num.val * (a1.overall_senior_coverage.den.val : ℤ)) *
            (((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ)) *
              ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ)))
            = (a1.overall_senior_coverage.num.val *
                  ((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ))) *
                ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ)) *
                (a2.overall_senior_coverage.den.val : ℤ) -
              (a2.overall_senior_coverage.num.val *
                  ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ))) *
                ((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ)) *
                (a1.overall_senior_coverage.den.val : ℤ) := by ring
        _ = a1.operating_income.val *
              ((input2.preferred_dividends.val : ℤ) - (input1.preferred_dividends.val : ℤ)) *
              (a1.overall_senior_coverage.den.val : ℤ) *
              (a2.overall_senior_coverage.den.val : ℤ) := by
              rw [hosc1_eq, hosc2_eq, ← hoi_eq, ← hfc]; ring
    have hnn_rhs :
        0 ≤ (a1.overall_senior_coverage.num.val * (a2.overall_senior_coverage.den.val : ℤ) -
              a2.overall_senior_coverage.num.val * (a1.overall_senior_coverage.den.val : ℤ)) *
            (((input1.fixed_charges.val : ℤ) + (input1.preferred_dividends.val : ℤ)) *
              ((input2.fixed_charges.val : ℤ) + (input2.preferred_dividends.val : ℤ))) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg (mul_nonneg hoi_nn (by omega)) (by omega)) (by omega)
    have hnn := nonneg_of_mul_nonneg_left hnn_rhs hfac_pos
    omega

end SecurityAnalysis
