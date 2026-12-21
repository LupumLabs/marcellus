/-
  Machine-checked proofs of open-end mortgage additional-bonds issuance
  capacity across three simultaneous indenture ceilings: lower-of-cost-or-fair-
  value property additions (Pere Marquette / New York Edison / Youngstown Sheet
  & Tube), consolidated earnings coverage (New York Edison 1.75x / Wheeling
  Steel 2.0x), and debt-to-capital-stock ratio (Baltimore & Ohio / Northern
  Pacific) (Graham and Dodd, Security Analysis, Ch. 19, pp. 243-244).
-/
import Aeneas
import SecurityAnalysis.Generated.Types
import SecurityAnalysis.Generated.Funs
import SecurityAnalysis.Wide

open Aeneas Aeneas.Std Result
open SecurityAnalysis.Generated
open SecurityAnalysis.Generated.wide
open SecurityAnalysis.Generated.antidilution
open SecurityAnalysis.Generated.subsidiary_earnings
open SecurityAnalysis.Generated.additional_bonds_capacity

namespace SecurityAnalysis

/-- Exact natural-number value of a 384-bit unsigned integer (`w2 * 2^256 + w1 * 2^128 + w0`). -/
def abcU384Val (u : additional_bonds_capacity.U384) : ℕ :=
  u.w2.val * 2 ^ 256 + u.w1.val * 2 ^ 128 + u.w0.val

private theorem abc_bind_wp {α β : Type} {m : Result α} {R : α → Prop}
    (hm : m ⦃ x => R x ⦄) {k : α → Result β} {P : β → Prop}
    (hk : ∀ x, R x → k x ⦃ y => P y ⦄) :
    (do let x ← m; k x) ⦃ y => P y ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, bind_tc_ok]
  exact hk x hx_prop

private theorem abc_mono_wp {α : Type} {m : Result α} {R P : α → Prop}
    (hm : m ⦃ x => R x ⦄) (himp : ∀ x, R x → P x) :
    m ⦃ x => P x ⦄ := by
  obtain ⟨x, hx_eq, hx_prop⟩ := WP.spec_imp_exists hm
  rw [hx_eq, WP.spec_ok]
  exact himp x hx_prop

private theorem abc_u128_max_val : UScalar.max .U128 = 2 ^ 128 - 1 := by
  scalar_tac

private theorem abc_u128_pos {x : Std.U128} (h : x ≠ 0#u128) : 0 < x.val := by
  have hne : x.val ≠ 0 := by intro hv; apply h; scalar_tac
  omega

private theorem abc_mul_u128_wide_wp (a b : Std.U128) :
    wide.mul_u128_wide a b ⦃ out => u256Val out = a.val * b.val ⦄ := by
  obtain ⟨out, hout_eq, hout_val⟩ := WP.spec_imp_exists (mul_u128_wide_spec a b)
  rw [hout_eq, WP.spec_ok]; unfold u256Val; exact hout_val

private theorem abc_u128_div_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a / b) ⦃ q => q.val = a.val / b.val ⦄ := by
  obtain ⟨q, hq_eq, hq_val⟩ := UScalar.div_spec (x := a) (y := b) (Nat.ne_of_gt hb)
  rw [hq_eq, WP.spec_ok]; exact hq_val

private theorem abc_u128_rem_wp (a b : Std.U128) (hb : 0 < b.val) :
    (a % b) ⦃ r => r.val = a.val % b.val ⦄ :=
  UScalar.rem_spec (x := a) (y := b) (Nat.ne_of_gt hb)

private theorem abc_checked_add_wp (a b : Std.U128) :
    lift (U128.checked_add a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val + b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem abc_checked_mul_wp (a b : Std.U128) :
    lift (U128.checked_mul a b) ⦃ o =>
      match o with
      | none => True
      | some s => s.val = a.val * b.val ⦄ := by
  step as ⟨o, h⟩
  cases o with
  | none => trivial
  | some s => scalar_tac

private theorem abc_ratio_ord_eq_wp (a b : RatioOrdering) :
    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq
  rw [WP.spec_ok]
  cases a <;> cases b <;> simp [wide.RatioOrdering.read_discriminant]

private theorem abc_ratio_ord_ne_wp (a b : RatioOrdering) :
    core.cmp.PartialEq.ne.trait_default
      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering a b ⦃ r => r = true ↔ a ≠ b ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default
  dsimp only [RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering]
  apply abc_bind_wp (abc_ratio_ord_eq_wp a b); intro eq_res heq
  rw [WP.spec_ok]
  cases eq_res with
  | true =>
    have hab : a = b := heq.mp rfl
    simp [hab]
  | false =>
    have hne : a ≠ b := fun h => Bool.false_ne_true (heq.mpr h)
    simp [hne]

private theorem abc_add_u128_with_carry_spec (a b : Std.U128) :
    additional_bonds_capacity.add_u128_with_carry a b ⦃ p =>
      p.2.val ≤ 1 ∧ p.1.val + p.2.val * 2 ^ 128 = a.val + b.val ⦄ := by
  unfold additional_bonds_capacity.add_u128_with_carry
  have hmax : (core.num.U128.MAX : Std.U128).val = 2 ^ 128 - 1 := by decide
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  have hsub_le : a.val ≤ (core.num.U128.MAX : Std.U128).val := by omega
  obtain ⟨headroom, hhead_eq, hhead⟩ :=
    WP.spec_imp_exists (UScalar.sub_spec (x := core.num.U128.MAX) (y := a) hsub_le)
  rw [hhead_eq, bind_tc_ok]
  have hhead_val : headroom.val = 2 ^ 128 - 1 - a.val := by omega
  by_cases hle : b ≤ headroom
  · simp only [hle, ↓reduceIte]
    have hbv : b.val ≤ headroom.val := by scalar_tac
    have hsum_le : a.val + b.val ≤ UScalar.max .U128 := by rw [abc_u128_max_val]; omega
    obtain ⟨s, hs_eq, hs⟩ := WP.spec_imp_exists (UScalar.add_spec (x := a) (y := b) hsum_le)
    rw [hs_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    have h0 : (0#u128 : Std.U128).val = 0 := by decide
    refine ⟨by rw [h0]; omega, by rw [h0, zero_mul, add_zero]; exact hs⟩
  · simp only [hle, ↓reduceIte]
    have hbv : headroom.val < b.val := by scalar_tac
    obtain ⟨d1, hd1_eq, hd1⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := b) (y := headroom) (by omega))
    rw [hd1_eq, bind_tc_ok]
    have h1 : (1#u128 : Std.U128).val = 1 := by decide
    have hd1_pos : (1#u128 : Std.U128).val ≤ d1.val := by omega
    obtain ⟨d2, hd2_eq, hd2⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := d1) (y := 1#u128) hd1_pos)
    rw [hd2_eq, bind_tc_ok, WP.spec_ok]
    dsimp only
    refine ⟨by rw [h1], by rw [h1, one_mul]; omega⟩

private theorem abc_mul_u256_u128_spec (a : U256) (b : Std.U128) :
    additional_bonds_capacity.mul_u256_u128 a b ⦃ out =>
      abcU384Val out = u256Val a * b.val ⦄ := by
  unfold additional_bonds_capacity.mul_u256_u128
  apply abc_bind_wp (abc_mul_u128_wide_wp a.lo b); intro lo_prod hlo
  apply abc_bind_wp (abc_mul_u128_wide_wp a.hi b); intro hi_prod hhi
  apply abc_bind_wp (abc_add_u128_with_carry_spec lo_prod.hi hi_prod.lo); intro p hp
  rcases p with ⟨w1, c1⟩
  rcases hp with ⟨hc1_le, hcarry⟩
  dsimp only at hc1_le hcarry
  have hhi_hi_lt : hi_prod.hi.val < 2 ^ 128 - 1 := by
    have ha_hi : a.hi.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hb_le : b.val ≤ 2 ^ 128 - 1 := by scalar_tac
    have hprod_le : u256Val hi_prod ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) := by
      rw [hhi]; exact Nat.mul_le_mul ha_hi hb_le
    unfold u256Val at hprod_le
    have h1 : hi_prod.hi.val * 2 ^ 128 ≤ (2 ^ 128 - 1) * (2 ^ 128 - 1) :=
      Nat.le_trans (Nat.le_add_right _ _) hprod_le
    by_contra hge
    have hge' : 2 ^ 128 - 1 ≤ hi_prod.hi.val := by omega
    have h2 : (2 ^ 128 - 1) * 2 ^ 128 ≤ hi_prod.hi.val * 2 ^ 128 :=
      Nat.mul_le_mul_right _ hge'
    have h3 : (2 ^ 128 - 1) * (2 ^ 128 - 1) < (2 ^ 128 - 1) * 2 ^ 128 := by norm_num
    exact Nat.not_lt_of_ge (Nat.le_trans h2 h1) h3
  have hw2_le : hi_prod.hi.val + c1.val ≤ UScalar.max .U128 := by rw [abc_u128_max_val]; omega
  apply abc_bind_wp (UScalar.add_spec (x := hi_prod.hi) (y := c1) hw2_le); intro w2 hw2
  rw [WP.spec_ok]
  unfold abcU384Val u256Val at *
  have hlo' : lo_prod.hi.val * 2 ^ 128 + lo_prod.lo.val = a.lo.val * b.val := hlo
  have hhi' : hi_prod.hi.val * 2 ^ 128 + hi_prod.lo.val = a.hi.val * b.val := hhi
  calc w2.val * 2 ^ 256 + w1.val * 2 ^ 128 + lo_prod.lo.val
      = (hi_prod.hi.val + c1.val) * 2 ^ 256 + w1.val * 2 ^ 128 + lo_prod.lo.val := by rw [hw2]
    _ = hi_prod.hi.val * 2 ^ 256 + (w1.val + c1.val * 2 ^ 128) * 2 ^ 128 + lo_prod.lo.val := by ring
    _ = hi_prod.hi.val * 2 ^ 256 + (lo_prod.hi.val + hi_prod.lo.val) * 2 ^ 128 + lo_prod.lo.val := by
          rw [hcarry]
    _ = (hi_prod.hi.val * 2 ^ 128 + hi_prod.lo.val) * 2 ^ 128 +
        (lo_prod.hi.val * 2 ^ 128 + lo_prod.lo.val) := by ring
    _ = (a.hi.val * b.val) * 2 ^ 128 + a.lo.val * b.val := by rw [hhi', hlo']
    _ = (a.hi.val * 2 ^ 128 + a.lo.val) * b.val := by ring

private theorem abc_div_rem_u384_by_u128_spec (n : additional_bonds_capacity.U384) (d : Std.U128) :
    additional_bonds_capacity.div_rem_u384_by_u128 n d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some (q, r) =>
          0 < d.val ∧ r.val < d.val ∧ abcU384Val q * d.val + r.val = abcU384Val n ⦄ := by
  unfold additional_bonds_capacity.div_rem_u384_by_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := abc_u128_pos hd0
    apply abc_bind_wp (abc_u128_div_wp n.w2 d hd_pos); intro q2 hq2
    apply abc_bind_wp (abc_u128_rem_wp n.w2 d hd_pos); intro r2 hr2
    apply abc_bind_wp (div_rem_u256_by_u128_spec { hi := r2, lo := n.w1 } d); intro o1 ho1
    cases o1 with
    | none => rw [WP.spec_ok]; exact ho1
    | some p1 =>
      rcases p1 with ⟨q1_u256, r1⟩
      rcases ho1 with ⟨_, hr1_lt, hq1_id⟩
      apply abc_bind_wp (div_rem_u256_by_u128_spec { hi := r1, lo := n.w0 } d); intro o0 ho0
      cases o0 with
      | none => rw [WP.spec_ok]; exact ho0
      | some p0 =>
        rcases p0 with ⟨q0_u256, r0⟩
        rcases ho0 with ⟨_, hr0_lt, hq0_id⟩
        simp only []
        refine ⟨hd_pos, hr0_lt, ?_⟩
        have hr2_lt : r2.val < d.val := by rw [hr2]; exact Nat.mod_lt _ hd_pos
        have hw1_lt : n.w1.val < 2 ^ 128 := by scalar_tac
        have hw0_lt : n.w0.val < 2 ^ 128 := by scalar_tac
        have hq1_hi0 : q1_u256.hi.val = 0 := by
          unfold u256Val at hq1_id
          have : q1_u256.hi.val * 2 ^ 128 * d.val < 2 ^ 128 * d.val := by nlinarith
          have : q1_u256.hi.val < 1 := by nlinarith
          omega
        have hq0_hi0 : q0_u256.hi.val = 0 := by
          unfold u256Val at hq0_id
          have : q0_u256.hi.val * 2 ^ 128 * d.val < 2 ^ 128 * d.val := by nlinarith
          have : q0_u256.hi.val < 1 := by nlinarith
          omega
        have h2_id : q2.val * d.val + r2.val = n.w2.val := by
          rw [hq2, hr2]; exact (Nat.div_add_mod' n.w2.val d.val)
        have h1_id : q1_u256.lo.val * d.val + r1.val = r2.val * 2 ^ 128 + n.w1.val := by
          unfold u256Val at hq1_id; rw [hq1_hi0] at hq1_id; simpa using hq1_id
        have h0_id : q0_u256.lo.val * d.val + r0.val = r1.val * 2 ^ 128 + n.w0.val := by
          unfold u256Val at hq0_id; rw [hq0_hi0] at hq0_id; simpa using hq0_id
        unfold abcU384Val
        nlinarith

private theorem abc_gcd_u384_u128_spec (a : additional_bonds_capacity.U384) (d : Std.U128) :
    additional_bonds_capacity.gcd_u384_u128 a d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some g => 0 < d.val ∧ 0 < g.val ∧ g.val = Nat.gcd (abcU384Val a) d.val ⦄ := by
  unfold additional_bonds_capacity.gcd_u384_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := abc_u128_pos hd0
    apply abc_bind_wp (abc_div_rem_u384_by_u128_spec a d); intro od hod
    cases od with
    | none => rw [WP.spec_ok]; exact hod
    | some p =>
      rcases p with ⟨q, rem⟩
      rcases hod with ⟨_, hrem_lt, hdiv_id⟩
      apply abc_bind_wp (gcd_u128_spec d rem); intro g hg
      rw [WP.spec_ok]
      have hrem_mod : rem.val = abcU384Val a % d.val := by
        rw [← hdiv_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hg_eq : g.val = Nat.gcd (abcU384Val a) d.val := by
        rw [hg, hrem_mod, Nat.gcd_comm, ← Nat.gcd_rec]
        exact Nat.gcd_comm _ _
      refine ⟨hd_pos, ?_, hg_eq⟩
      rw [hg_eq]; exact Nat.gcd_pos_of_pos_right _ hd_pos

private theorem abc_reduce_u384_body_spec
    (n : additional_bonds_capacity.U384) (d1 d2 : Std.U128)
    (hd1 : 0 < d1.val) (hd2 : 0 < d2.val) :
    (do
      let o ← additional_bonds_capacity.gcd_u384_u128 n d1
      match o with
      | none => ok none
      | some g1 =>
        let o1 ← additional_bonds_capacity.div_rem_u384_by_u128 n g1
        match o1 with
        | none => ok none
        | some p =>
          let (n1, _) := p
          let d1_red ← d1 / g1
          let o2 ← additional_bonds_capacity.gcd_u384_u128 n1 d2
          match o2 with
          | none => ok none
          | some g2 =>
            let o3 ← additional_bonds_capacity.div_rem_u384_by_u128 n1 g2
            match o3 with
            | none => ok none
            | some p1 =>
              let (n2, _) := p1
              let d2_red ← d2 / g2
              if n2.w2 != 0#u128 then ok none
              else if n2.w1 != 0#u128 then ok none
              else
                let o4 ← lift (U128.checked_mul d1_red d2_red)
                match o4 with
                | none => ok none
                | some den => ok (some ({ num := n2.w0, den } : RationalU128))) ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
          r.num.val * (d1.val * d2.val) = abcU384Val n * r.den.val ⦄ := by
  apply abc_bind_wp (abc_gcd_u384_u128_spec n d1); intro og1 hg1
  cases og1 with
  | none => rw [WP.spec_ok]; trivial
  | some g1 =>
    rcases hg1 with ⟨_, hg1_pos, hg1_eq⟩
    apply abc_bind_wp (abc_div_rem_u384_by_u128_spec n g1); intro on1 hn1
    cases on1 with
    | none => rw [WP.spec_ok]; trivial
    | some p =>
      rcases p with ⟨n1, r1⟩
      rcases hn1 with ⟨_, hr1_lt, hn1_id⟩
      apply abc_bind_wp (abc_u128_div_wp d1 g1 hg1_pos); intro d1_red hd1_red
      apply abc_bind_wp (abc_gcd_u384_u128_spec n1 d2); intro og2 hg2
      cases og2 with
      | none => rw [WP.spec_ok]; trivial
      | some g2 =>
        rcases hg2 with ⟨_, hg2_pos, hg2_eq⟩
        apply abc_bind_wp (abc_div_rem_u384_by_u128_spec n1 g2); intro on2 hn2
        cases on2 with
        | none => rw [WP.spec_ok]; trivial
        | some p1 =>
          rcases p1 with ⟨n2, r2⟩
          rcases hn2 with ⟨_, hr2_lt, hn2_id⟩
          apply abc_bind_wp (abc_u128_div_wp d2 g2 hg2_pos); intro d2_red hd2_red
          by_cases hw2 : (n2.w2 != 0#u128) = true
          · simp only [hw2, ↓reduceIte, WP.spec_ok]
          · simp only [hw2, Bool.false_eq_true, ↓reduceIte]
            by_cases hw1 : (n2.w1 != 0#u128) = true
            · simp only [hw1, ↓reduceIte, WP.spec_ok]
            · simp only [hw1, Bool.false_eq_true, ↓reduceIte]
              apply abc_bind_wp (abc_checked_mul_wp d1_red d2_red); intro oden hden
              cases oden with
              | none => rw [WP.spec_ok]; trivial
              | some den =>
                rw [WP.spec_ok]
                have hw2_0 : n2.w2.val = 0 := by
                  have : n2.w2 = 0#u128 := by
                    by_contra hne; apply hw2; simp [bne_iff_ne, hne]
                  rw [this]; decide
                have hw1_0 : n2.w1.val = 0 := by
                  have : n2.w1 = 0#u128 := by
                    by_contra hne; apply hw1; simp [bne_iff_ne, hne]
                  rw [this]; decide
                have hn2_val : abcU384Val n2 = n2.w0.val := by
                  unfold abcU384Val; rw [hw2_0, hw1_0]; simp
                have hg1_dvd_n : g1.val ∣ abcU384Val n := by
                  rw [hg1_eq]; exact Nat.gcd_dvd_left _ _
                have hg1_dvd_d1 : g1.val ∣ d1.val := by
                  rw [hg1_eq]; exact Nat.gcd_dvd_right _ _
                have hr1_0 : r1.val = 0 := by
                  have hm : abcU384Val n % g1.val = 0 := Nat.mod_eq_zero_of_dvd hg1_dvd_n
                  have : r1.val = abcU384Val n % g1.val := by
                    rw [← hn1_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
                  rw [this, hm]
                have hn1_mul : abcU384Val n1 * g1.val = abcU384Val n := by
                  rw [hr1_0, add_zero] at hn1_id; exact hn1_id
                have hn1_div : abcU384Val n1 = abcU384Val n / g1.val := by
                  rw [← hn1_mul, Nat.mul_div_cancel _ hg1_pos]
                have hd1_mul : d1_red.val * g1.val = d1.val := by
                  rw [hd1_red, Nat.div_mul_cancel hg1_dvd_d1]
                have hg2_dvd_n1 : g2.val ∣ abcU384Val n1 := by
                  rw [hg2_eq]; exact Nat.gcd_dvd_left _ _
                have hg2_dvd_d2 : g2.val ∣ d2.val := by
                  rw [hg2_eq]; exact Nat.gcd_dvd_right _ _
                have hr2_0 : r2.val = 0 := by
                  have hm : abcU384Val n1 % g2.val = 0 := Nat.mod_eq_zero_of_dvd hg2_dvd_n1
                  have : r2.val = abcU384Val n1 % g2.val := by
                    rw [← hn2_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
                  rw [this, hm]
                have hn2_mul : n2.w0.val * g2.val = abcU384Val n1 := by
                  rw [hr2_0, add_zero, hn2_val] at hn2_id; exact hn2_id
                have hn2_div : n2.w0.val = abcU384Val n1 / g2.val := by
                  rw [← hn2_mul, Nat.mul_div_cancel _ hg2_pos]
                have hd2_mul : d2_red.val * g2.val = d2.val := by
                  rw [hd2_red, Nat.div_mul_cancel hg2_dvd_d2]
                have hd1_red_pos : 0 < d1_red.val := by
                  apply Nat.pos_of_ne_zero; intro h
                  rw [h, zero_mul] at hd1_mul; omega
                have hd2_red_pos : 0 < d2_red.val := by
                  apply Nat.pos_of_ne_zero; intro h
                  rw [h, zero_mul] at hd2_mul; omega
                have hcop1 : Nat.Coprime (abcU384Val n1) d1_red.val := by
                  rw [hn1_div, hd1_red, hg1_eq]
                  exact Nat.coprime_div_gcd_div_gcd (by rw [← hg1_eq]; exact hg1_pos)
                have hcop1' : Nat.Coprime n2.w0.val d1_red.val := by
                  have hdvd : n2.w0.val ∣ abcU384Val n1 := ⟨g2.val, hn2_mul.symm⟩
                  exact Nat.Coprime.coprime_dvd_left hdvd hcop1
                have hcop2 : Nat.Coprime n2.w0.val d2_red.val := by
                  rw [hn2_div, hd2_red, hg2_eq]
                  exact Nat.coprime_div_gcd_div_gcd (by rw [← hg2_eq]; exact hg2_pos)
                have hcop : Nat.Coprime n2.w0.val den.val := by
                  rw [hden]; exact Nat.Coprime.mul_right hcop1' hcop2
                refine ⟨by rw [hden]; exact Nat.mul_pos hd1_red_pos hd2_red_pos, hcop, ?_⟩
                calc
                  n2.w0.val * (d1.val * d2.val)
                      = n2.w0.val * ((d1_red.val * g1.val) * (d2_red.val * g2.val)) := by
                          rw [hd1_mul, hd2_mul]
                  _ = ((n2.w0.val * g2.val) * g1.val) * (d1_red.val * d2_red.val) := by ring
                  _ = (abcU384Val n1 * g1.val) * den.val := by rw [hn2_mul, hden]
                  _ = abcU384Val n * den.val := by rw [hn1_mul]

private theorem abc_reduce_u384_over_2_factors_spec
    (n : additional_bonds_capacity.U384) (d1 d2 : Std.U128) :
    additional_bonds_capacity.reduce_u384_over_2_factors n d1 d2 ⦃ opt =>
      match opt with
      | none => True
      | some r =>
          0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
          r.num.val * (d1.val * d2.val) = abcU384Val n * r.den.val ⦄ := by
  unfold additional_bonds_capacity.reduce_u384_over_2_factors
  by_cases hd1 : d1 = 0#u128
  · simp only [hd1, ↓reduceIte, WP.spec_ok]
  · simp only [hd1, ↓reduceIte]
    have hd1_pos : 0 < d1.val := abc_u128_pos hd1
    by_cases hd2 : d2 = 0#u128
    · simp only [hd2, ↓reduceIte, WP.spec_ok]
    · simp only [hd2, ↓reduceIte]
      have hd2_pos : 0 < d2.val := abc_u128_pos hd2
      have hbody := abc_reduce_u384_body_spec n d1 d2 hd1_pos hd2_pos
      have hmono : ∀ (opt : Option RationalU128),
          (match opt with
            | none => True
            | some r =>
                0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
                r.num.val * (d1.val * d2.val) = abcU384Val n * r.den.val) →
          (match opt with
            | none => True
            | some r =>
                0 < d1.val ∧ 0 < d2.val ∧ 0 < r.den.val ∧ Nat.Coprime r.num.val r.den.val ∧
                r.num.val * (d1.val * d2.val) = abcU384Val n * r.den.val) := by
        intro opt ho
        cases opt with
        | none => trivial
        | some r => exact ⟨hd1_pos, hd2_pos, ho⟩
      by_cases hw2 : n.w2 = 0#u128
      · simp only [hw2, ↓reduceIte]
        by_cases hw1 : n.w1 = 0#u128
        · simp only [hw1, ↓reduceIte]
          by_cases hw0 : n.w0 = 0#u128
          · simp only [hw0, ↓reduceIte, WP.spec_ok]
            have hz : abcU384Val n = 0 := by
              unfold abcU384Val; rw [hw2, hw1, hw0]; decide
            refine ⟨hd1_pos, hd2_pos, by decide, ?_, ?_⟩
            · simp
            · rw [hz]; simp
          · simp only [hw0, ↓reduceIte]
            exact abc_mono_wp hbody hmono
        · simp only [hw1, ↓reduceIte]
          exact abc_mono_wp hbody hmono
      · simp only [hw2, ↓reduceIte]
        exact abc_mono_wp hbody hmono

private theorem abc_cmp_u384_spec (a b : additional_bonds_capacity.U384) :
    additional_bonds_capacity.cmp_u384 a b ⦃ res =>
      (res = RatioOrdering.Less ↔ abcU384Val a < abcU384Val b) ∧
      (res = RatioOrdering.Equal ↔ abcU384Val a = abcU384Val b) ∧
      (res = RatioOrdering.Greater ↔ abcU384Val b < abcU384Val a) ⦄ := by
  unfold additional_bonds_capacity.cmp_u384
  have ha0 : a.w0.val < 2 ^ 128 := by scalar_tac
  have ha1 : a.w1.val < 2 ^ 128 := by scalar_tac
  have hb0 : b.w0.val < 2 ^ 128 := by scalar_tac
  have hb1 : b.w1.val < 2 ^ 128 := by scalar_tac
  unfold abcU384Val
  by_cases h2lt : a.w2 < b.w2
  · simp only [h2lt, ↓reduceIte, WP.spec_ok]
    have hlt : a.w2.val < b.w2.val := by scalar_tac
    refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
  · simp only [h2lt, ↓reduceIte]
    have h2ge : b.w2.val ≤ a.w2.val := by scalar_tac
    by_cases h2gt : a.w2 > b.w2
    · simp only [h2gt, ↓reduceIte, WP.spec_ok]
      have hgt : b.w2.val < a.w2.val := by scalar_tac
      refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
    · simp only [h2gt, ↓reduceIte]
      have h2eq : a.w2.val = b.w2.val := by
        have : a.w2.val ≤ b.w2.val := by scalar_tac
        omega
      by_cases h1lt : a.w1 < b.w1
      · simp only [h1lt, ↓reduceIte, WP.spec_ok]
        have hlt : a.w1.val < b.w1.val := by scalar_tac
        refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
      · simp only [h1lt, ↓reduceIte]
        have h1ge : b.w1.val ≤ a.w1.val := by scalar_tac
        by_cases h1gt : a.w1 > b.w1
        · simp only [h1gt, ↓reduceIte, WP.spec_ok]
          have hgt : b.w1.val < a.w1.val := by scalar_tac
          refine ⟨by simp; nlinarith, by simp; nlinarith, by simp; nlinarith⟩
        · simp only [h1gt, ↓reduceIte]
          have h1eq : a.w1.val = b.w1.val := by
            have : a.w1.val ≤ b.w1.val := by scalar_tac
            omega
          by_cases h0lt : a.w0 < b.w0
          · simp only [h0lt, ↓reduceIte, WP.spec_ok]
            have hlt : a.w0.val < b.w0.val := by scalar_tac
            refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
          · simp only [h0lt, ↓reduceIte]
            have h0ge : b.w0.val ≤ a.w0.val := by scalar_tac
            by_cases h0gt : a.w0 > b.w0
            · simp only [h0gt, ↓reduceIte, WP.spec_ok]
              have hgt : b.w0.val < a.w0.val := by scalar_tac
              refine ⟨by simp; omega, by simp; omega, by simp; omega⟩
            · simp only [h0gt, ↓reduceIte, WP.spec_ok]
              have h0eq : a.w0.val = b.w0.val := by
                have : a.w0.val ≤ b.w0.val := by scalar_tac
                omega
              refine ⟨by simp; omega, by simp; omega, by simp; omega⟩

/-- Exact relational specification of a `KernelAdditionalBondsAudit` output for
    a validated `KernelAdditionalBondsInput`. -/
def AdditionalBondsAuditSpec (input : KernelAdditionalBondsInput)
    (a : KernelAdditionalBondsAudit) : Prop :=
  0 < input.new_bond_coupon_num.val ∧
  0 < input.new_bond_coupon_den.val ∧
  0 < input.property_advance_num.val ∧
  input.property_advance_num.val ≤ input.property_advance_den.val ∧
  0 < input.min_coverage_den.val ∧
  input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
  0 < input.max_debt_to_stock_num.val ∧
  0 < input.max_debt_to_stock_den.val ∧
  a.eligible_property_base.val =
    min input.property_additions_cost.val input.property_additions_fair_value.val ∧
  0 < a.property_additions_capacity.den.val ∧
  Nat.Coprime a.property_additions_capacity.num.val a.property_additions_capacity.den.val ∧
  a.property_additions_capacity.num.val * input.property_advance_den.val =
    a.eligible_property_base.val * input.property_advance_num.val *
      a.property_additions_capacity.den.val ∧
  0 < a.earnings_coverage_capacity.den.val ∧
  Nat.Coprime a.earnings_coverage_capacity.num.val a.earnings_coverage_capacity.den.val ∧
  ((input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) <
      input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) →
    (a.earnings_coverage_capacity.num.val : ℤ) *
        ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) =
      (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
        (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
        (input.new_bond_coupon_den.val : ℤ) * (a.earnings_coverage_capacity.den.val : ℤ)) ∧
  (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
      (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) →
    a.earnings_coverage_capacity.num.val = 0 ∧ a.earnings_coverage_capacity.den.val = 1) ∧
  0 < a.debt_to_stock_capacity.den.val ∧
  Nat.Coprime a.debt_to_stock_capacity.num.val a.debt_to_stock_capacity.den.val ∧
  (input.existing_funded_debt.val * input.max_debt_to_stock_den.val <
      input.capital_stock_base.val * input.max_debt_to_stock_num.val →
    a.debt_to_stock_capacity.num.val * input.max_debt_to_stock_den.val =
      (input.capital_stock_base.val * input.max_debt_to_stock_num.val -
        input.existing_funded_debt.val * input.max_debt_to_stock_den.val) *
        a.debt_to_stock_capacity.den.val) ∧
  (input.capital_stock_base.val * input.max_debt_to_stock_num.val ≤
      input.existing_funded_debt.val * input.max_debt_to_stock_den.val →
    a.debt_to_stock_capacity.num.val = 0 ∧ a.debt_to_stock_capacity.den.val = 1) ∧
  0 < a.effective_issuance_capacity.den.val ∧
  Nat.Coprime a.effective_issuance_capacity.num.val a.effective_issuance_capacity.den.val ∧
  a.effective_issuance_capacity.num.val * a.property_additions_capacity.den.val ≤
    a.property_additions_capacity.num.val * a.effective_issuance_capacity.den.val ∧
  a.effective_issuance_capacity.num.val * a.earnings_coverage_capacity.den.val ≤
    a.earnings_coverage_capacity.num.val * a.effective_issuance_capacity.den.val ∧
  a.effective_issuance_capacity.num.val * a.debt_to_stock_capacity.den.val ≤
    a.debt_to_stock_capacity.num.val * a.effective_issuance_capacity.den.val ∧
  (match a.binding_constraint with
    | AdditionalBondsConstraint.PropertyAdditions =>
        a.effective_issuance_capacity = a.property_additions_capacity ∧
        a.property_additions_capacity.num.val * a.earnings_coverage_capacity.den.val ≤
          a.earnings_coverage_capacity.num.val * a.property_additions_capacity.den.val ∧
        a.property_additions_capacity.num.val * a.debt_to_stock_capacity.den.val ≤
          a.debt_to_stock_capacity.num.val * a.property_additions_capacity.den.val
    | AdditionalBondsConstraint.EarningsCoverage =>
        a.effective_issuance_capacity = a.earnings_coverage_capacity ∧
        a.earnings_coverage_capacity.num.val * a.property_additions_capacity.den.val <
          a.property_additions_capacity.num.val * a.earnings_coverage_capacity.den.val ∧
        a.earnings_coverage_capacity.num.val * a.debt_to_stock_capacity.den.val ≤
          a.debt_to_stock_capacity.num.val * a.earnings_coverage_capacity.den.val
    | AdditionalBondsConstraint.DebtToStockRatio =>
        a.effective_issuance_capacity = a.debt_to_stock_capacity ∧
        a.debt_to_stock_capacity.num.val * a.property_additions_capacity.den.val <
          a.property_additions_capacity.num.val * a.debt_to_stock_capacity.den.val ∧
        a.debt_to_stock_capacity.num.val * a.earnings_coverage_capacity.den.val <
          a.earnings_coverage_capacity.num.val * a.debt_to_stock_capacity.den.val) ∧
  a.pro_forma_funded_debt.val = input.existing_funded_debt.val + input.proposed_new_bonds.val ∧
  0 < a.pro_forma_annual_interest.den.val ∧
  Nat.Coprime a.pro_forma_annual_interest.num.val a.pro_forma_annual_interest.den.val ∧
  a.pro_forma_annual_interest.num.val * input.new_bond_coupon_den.val =
    (input.existing_annual_interest.val * input.new_bond_coupon_den.val +
      input.proposed_new_bonds.val * input.new_bond_coupon_num.val) *
      a.pro_forma_annual_interest.den.val ∧
  (match a.pro_forma_interest_coverage with
    | none => a.pro_forma_annual_interest.num.val = 0
    | some cov =>
        0 < a.pro_forma_annual_interest.num.val ∧
        0 < cov.den.val ∧
        Nat.Coprime cov.num.val.natAbs cov.den.val ∧
        cov.num.val * (a.pro_forma_annual_interest.num.val : ℤ) =
          input.consolidated_net_earnings.val * (a.pro_forma_annual_interest.den.val : ℤ) *
            (cov.den.val : ℤ)) ∧
  (a.proposed_passes_property_test = true ↔
    input.proposed_new_bonds.val * a.property_additions_capacity.den.val ≤
      a.property_additions_capacity.num.val) ∧
  (a.proposed_passes_earnings_test = true ↔
    0 ≤ input.consolidated_net_earnings.val ∧
    (a.pro_forma_annual_interest.num.val : ℤ) * (input.min_coverage_num.val : ℤ) ≤
      input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
        (a.pro_forma_annual_interest.den.val : ℤ)) ∧
  (a.proposed_passes_debt_to_stock_test = true ↔
    a.pro_forma_funded_debt.val * input.max_debt_to_stock_den.val ≤
      input.capital_stock_base.val * input.max_debt_to_stock_num.val) ∧
  (a.proposed_issuance_permitted = true ↔
    a.proposed_passes_property_test = true ∧
    a.proposed_passes_earnings_test = true ∧
    a.proposed_passes_debt_to_stock_test = true) ∧
  (a.issuance_completely_blocked = true ↔ a.effective_issuance_capacity.num.val = 0)

private theorem abc_eval_tests_wp
    (input : KernelAdditionalBondsInput)
    (prop_num prop_den pf_int_num pf_int_den pro_forma_funded_debt : Std.U128)
    (max_debt_w : U256)
    (o1 : Option Std.U128)
    (ho1 : match o1 with
      | none => input.consolidated_net_earnings.val < 0
      | some e_u128 => (e_u128.val : ℤ) = input.consolidated_net_earnings.val ∧
          0 ≤ input.consolidated_net_earnings.val)
    (hmax_debt : u256Val max_debt_w = input.capital_stock_base.val * input.max_debt_to_stock_num.val)
    (_hprop_den : 0 < prop_den.val) :
    (do
      let ro3 ← wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
      let proposed_passes_property_test ←
        core.cmp.PartialEq.ne.trait_default
          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
      let proposed_passes_earnings_test ←
        match o1 with
        | none => ok false
        | some e_u128 => do
          let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
          let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
          let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
          let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
          let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
          core.cmp.PartialEq.ne.trait_default
            RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
      let pf_debt_scaled ← wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
      let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
      let proposed_passes_debt_to_stock_test ←
        core.cmp.PartialEq.ne.trait_default
          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
      let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
        if proposed_passes_property_test then do
          let b3 ←
            if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
            else ok false
          ok (proposed_passes_earnings_test, b3)
        else ok (proposed_passes_earnings_test, false)
      ok (proposed_passes_property_test, proposed_passes_earnings_test1,
        proposed_passes_debt_to_stock_test, proposed_issuance_permitted)) ⦃ t =>
      (t.1 = true ↔ input.proposed_new_bonds.val * prop_den.val ≤ prop_num.val) ∧
      (t.2.1 = true ↔ 0 ≤ input.consolidated_net_earnings.val ∧
        (pf_int_num.val : ℤ) * (input.min_coverage_num.val : ℤ) ≤
          input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
            (pf_int_den.val : ℤ)) ∧
      (t.2.2.1 = true ↔
        pro_forma_funded_debt.val * input.max_debt_to_stock_den.val ≤
          input.capital_stock_base.val * input.max_debt_to_stock_num.val) ∧
      (t.2.2.2 = true ↔ t.1 = true ∧ t.2.1 = true ∧ t.2.2.1 = true) ⦄ := by
  have h1u : (1#u128 : Std.U128).val = 1 := by decide
  apply abc_bind_wp (cmp_u128_ratio_spec input.proposed_new_bonds 1#u128 prop_num prop_den)
  intro ro3 ⟨_, _, hro3_gt⟩
  apply abc_bind_wp (abc_ratio_ord_ne_wp ro3 RatioOrdering.Greater); intro p_prop hp_prop
  have hp_prop_iff : p_prop = true ↔ input.proposed_new_bonds.val * prop_den.val ≤ prop_num.val := by
    rw [hp_prop, ne_eq, hro3_gt, h1u, mul_one]; omega
  have hearn_wp :
      (match o1 with
        | none => ok false
        | some e_u128 => do
          let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
          let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
          let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
          let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
          let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
          core.cmp.PartialEq.ne.trait_default
            RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater) ⦃ p_earn =>
        p_earn = true ↔ 0 ≤ input.consolidated_net_earnings.val ∧
          (pf_int_num.val : ℤ) * (input.min_coverage_num.val : ℤ) ≤
            input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
              (pf_int_den.val : ℤ) ⦄ := by
    cases o1 with
    | none =>
      rw [WP.spec_ok]; dsimp only at ho1
      constructor
      · intro h; cases h
      · intro ⟨hge, _⟩; omega
    | some e_u128 =>
      dsimp only at ho1
      apply abc_bind_wp (abc_mul_u128_wide_wp pf_int_num input.min_coverage_num); intro u hu
      apply abc_bind_wp (abc_mul_u256_u128_spec u 1#u128); intro lhs hlhs
      apply abc_bind_wp (abc_mul_u128_wide_wp e_u128 input.min_coverage_den); intro u1 hu1
      apply abc_bind_wp (abc_mul_u256_u128_spec u1 pf_int_den); intro rhs hrhs
      apply abc_bind_wp (abc_cmp_u384_spec lhs rhs); intro ro4 ⟨_, _, hro4_gt⟩
      apply abc_bind_wp (abc_ratio_ord_ne_wp ro4 RatioOrdering.Greater); intro p_earn hp_earn
      rw [WP.spec_ok]
      rw [hp_earn, ne_eq, hro4_gt, hlhs, hu, h1u, mul_one, hrhs, hu1]
      have hcast :
          pf_int_num.val * input.min_coverage_num.val ≤
            e_u128.val * input.min_coverage_den.val * pf_int_den.val ↔
          (pf_int_num.val : ℤ) * (input.min_coverage_num.val : ℤ) ≤
            input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
              (pf_int_den.val : ℤ) := by
        rw [← ho1.1]; exact_mod_cast Iff.rfl
      constructor
      · intro h; exact ⟨ho1.2, hcast.mp (by omega)⟩
      · intro ⟨_, hle⟩; have := hcast.mpr hle; omega
  apply abc_bind_wp hearn_wp; intro p_earn hp_earn
  apply abc_bind_wp (abc_mul_u128_wide_wp pro_forma_funded_debt input.max_debt_to_stock_den)
  intro pf_debt_scaled hpf_debt
  apply abc_bind_wp (cmp_u256_spec pf_debt_scaled max_debt_w); intro ro4 ⟨_, _, hro4_gt⟩
  apply abc_bind_wp (abc_ratio_ord_ne_wp ro4 RatioOrdering.Greater); intro p_dts hp_dts
  have hp_dts_iff : p_dts = true ↔
      pro_forma_funded_debt.val * input.max_debt_to_stock_den.val ≤
        input.capital_stock_base.val * input.max_debt_to_stock_num.val := by
    rw [hp_dts, ne_eq, hro4_gt]
    unfold u256Val at hpf_debt hmax_debt
    omega
  cases p_prop <;> cases p_earn <;> cases p_dts
  all_goals simp only [↓reduceIte, Bool.false_eq_true, bind_tc_ok]
  all_goals refine ⟨hp_prop_iff, hp_earn, hp_dts_iff, by decide⟩

private theorem abc_tail_wp
    (input : KernelAdditionalBondsInput)
    (eligible_property_base prop_num prop_den earn_num earn_den dts_num dts_den : Std.U128)
    (max_debt_w : U256)
    (o1 : Option Std.U128)
    (hvalid :
      0 < input.new_bond_coupon_num.val ∧
      0 < input.new_bond_coupon_den.val ∧
      0 < input.property_advance_num.val ∧
      input.property_advance_num.val ≤ input.property_advance_den.val ∧
      0 < input.min_coverage_den.val ∧
      input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
      0 < input.max_debt_to_stock_num.val ∧
      0 < input.max_debt_to_stock_den.val)
    (helig : eligible_property_base.val =
      min input.property_additions_cost.val input.property_additions_fair_value.val)
    (hprop : 0 < prop_den.val ∧ Nat.Coprime prop_num.val prop_den.val ∧
      prop_num.val * input.property_advance_den.val =
        eligible_property_base.val * input.property_advance_num.val * prop_den.val)
    (hearn : 0 < earn_den.val ∧ Nat.Coprime earn_num.val earn_den.val ∧
      ((input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) <
          input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) →
        (earn_num.val : ℤ) * ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) =
          (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
            (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) * (earn_den.val : ℤ)) ∧
      (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
          (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) →
        earn_num.val = 0 ∧ earn_den.val = 1))
    (hdts : 0 < dts_den.val ∧ Nat.Coprime dts_num.val dts_den.val ∧
      (input.existing_funded_debt.val * input.max_debt_to_stock_den.val <
          input.capital_stock_base.val * input.max_debt_to_stock_num.val →
        dts_num.val * input.max_debt_to_stock_den.val =
          (input.capital_stock_base.val * input.max_debt_to_stock_num.val -
            input.existing_funded_debt.val * input.max_debt_to_stock_den.val) * dts_den.val) ∧
      (input.capital_stock_base.val * input.max_debt_to_stock_num.val ≤
          input.existing_funded_debt.val * input.max_debt_to_stock_den.val →
        dts_num.val = 0 ∧ dts_den.val = 1))
    (hmax_debt : u256Val max_debt_w = input.capital_stock_base.val * input.max_debt_to_stock_num.val)
    (ho1 : match o1 with
      | none => input.consolidated_net_earnings.val < 0
      | some e_u128 => (e_u128.val : ℤ) = input.consolidated_net_earnings.val ∧
          0 ≤ input.consolidated_net_earnings.val) :
    ((do
      let ro1 ← wide.cmp_u128_ratio earn_num earn_den prop_num prop_den
      let b1 ←
        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro1 RatioOrdering.Less
      let (i, i1, bind_pe) ←
        if b1 then ok (earn_num, earn_den, AdditionalBondsConstraint.EarningsCoverage)
        else ok (prop_num, prop_den, AdditionalBondsConstraint.PropertyAdditions)
      let ro2 ← wide.cmp_u128_ratio dts_num dts_den i i1
      let b2 ←
        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro2 RatioOrdering.Less
      let (i2, i3, binding_constraint) ←
        if b2 then ok (dts_num, dts_den, AdditionalBondsConstraint.DebtToStockRatio)
        else ok (i, i1, bind_pe)
      let o4 ← lift (U128.checked_add input.existing_funded_debt input.proposed_new_bonds)
      match o4 with
      | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
      | some pro_forma_funded_debt =>
        let exist_int_w ←
          wide.mul_u128_wide input.existing_annual_interest input.new_bond_coupon_den
        let new_int_w ←
          wide.mul_u128_wide input.proposed_new_bonds input.new_bond_coupon_num
        let o5 ← wide.add_u256 exist_int_w new_int_w
        match o5 with
        | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
        | some pf_int_w =>
          let o6 ← wide.reduce_u256_over_u128 pf_int_w input.new_bond_coupon_den
          match o6 with
          | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
          | some p2 =>
            let (pf_int_num, pf_int_den) := p2
            if pf_int_num = 0#u128 then
              let ro3 ←
                wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
              let proposed_passes_property_test ←
                core.cmp.PartialEq.ne.trait_default
                  RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
              let proposed_passes_earnings_test ←
                match o1 with
                | none => ok false
                | some e_u128 => do
                  let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                  let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                  let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                  let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                  let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
              let pf_debt_scaled ←
                wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
              let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
              let proposed_passes_debt_to_stock_test ←
                core.cmp.PartialEq.ne.trait_default
                  RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
              let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                if proposed_passes_property_test then do
                  let b3 ←
                    if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                    else ok false
                  ok (proposed_passes_earnings_test, b3)
                else ok (proposed_passes_earnings_test, false)
              ok (core.result.Result.Ok
                {
                  eligible_property_base,
                  property_additions_capacity := { num := prop_num, den := prop_den },
                  earnings_coverage_capacity := { num := earn_num, den := earn_den },
                  debt_to_stock_capacity := { num := dts_num, den := dts_den },
                  effective_issuance_capacity := { num := i2, den := i3 },
                  binding_constraint,
                  pro_forma_funded_debt,
                  pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                  pro_forma_interest_coverage := none,
                  proposed_passes_property_test,
                  proposed_passes_earnings_test := proposed_passes_earnings_test1,
                  proposed_passes_debt_to_stock_test,
                  proposed_issuance_permitted,
                  issuance_completely_blocked := (i2 = 0#u128)
                })
            else
              match o1 with
              | none =>
                let o7 ← wide.negative_i128_magnitude input.consolidated_net_earnings
                match o7 with
                | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                | some e_mag =>
                  let cov_num_w ← wide.mul_u128_wide e_mag pf_int_den
                  let o8 ←
                    wide.reduce_signed_u256_over_u128 { hi := 0#u128, lo := 0#u128 } cov_num_w
                      pf_int_num
                  match o8 with
                  | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                  | some p3 =>
                    let (c_num, c_den) := p3
                    let ro3 ←
                      wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                    let proposed_passes_property_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                    let proposed_passes_earnings_test ←
                      match o1 with
                      | none => ok false
                      | some e_u128 => do
                        let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                        let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                        let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                        let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                        let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                        core.cmp.PartialEq.ne.trait_default
                          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                          RatioOrdering.Greater
                    let pf_debt_scaled ←
                      wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                    let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                    let proposed_passes_debt_to_stock_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                    let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                      if proposed_passes_property_test then do
                        let b3 ←
                          if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                          else ok false
                        ok (proposed_passes_earnings_test, b3)
                      else ok (proposed_passes_earnings_test, false)
                    ok (core.result.Result.Ok
                      {
                        eligible_property_base,
                        property_additions_capacity := { num := prop_num, den := prop_den },
                        earnings_coverage_capacity := { num := earn_num, den := earn_den },
                        debt_to_stock_capacity := { num := dts_num, den := dts_den },
                        effective_issuance_capacity := { num := i2, den := i3 },
                        binding_constraint,
                        pro_forma_funded_debt,
                        pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                        pro_forma_interest_coverage := some { num := c_num, den := c_den },
                        proposed_passes_property_test,
                        proposed_passes_earnings_test := proposed_passes_earnings_test1,
                        proposed_passes_debt_to_stock_test,
                        proposed_issuance_permitted,
                        issuance_completely_blocked := (i2 = 0#u128)
                      })
              | some e_u128 =>
                let cov_num_w ← wide.mul_u128_wide e_u128 pf_int_den
                let o7 ←
                  wide.reduce_signed_u256_over_u128 cov_num_w { hi := 0#u128, lo := 0#u128 }
                    pf_int_num
                match o7 with
                | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                | some p3 =>
                  let (c_num, c_den) := p3
                  let ro3 ←
                    wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                  let proposed_passes_property_test ←
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                  let proposed_passes_earnings_test ←
                    match o1 with
                    | none => ok false
                    | some e_u1281 => do
                      let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                      let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                      let u1 ← wide.mul_u128_wide e_u1281 input.min_coverage_den
                      let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                      let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                  let pf_debt_scaled ←
                    wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                  let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                  let proposed_passes_debt_to_stock_test ←
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                  let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                    if proposed_passes_property_test then do
                      let b3 ←
                        if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                        else ok false
                      ok (proposed_passes_earnings_test, b3)
                    else ok (proposed_passes_earnings_test, false)
                  ok (core.result.Result.Ok
                    {
                      eligible_property_base,
                      property_additions_capacity := { num := prop_num, den := prop_den },
                      earnings_coverage_capacity := { num := earn_num, den := earn_den },
                      debt_to_stock_capacity := { num := dts_num, den := dts_den },
                      effective_issuance_capacity := { num := i2, den := i3 },
                      binding_constraint,
                      pro_forma_funded_debt,
                      pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                      pro_forma_interest_coverage := some { num := c_num, den := c_den },
                      proposed_passes_property_test,
                      proposed_passes_earnings_test := proposed_passes_earnings_test1,
                      proposed_passes_debt_to_stock_test,
                      proposed_issuance_permitted,
                      issuance_completely_blocked := (i2 = 0#u128)
                    })) : Result (core.result.Result KernelAdditionalBondsAudit
                      AdditionalBondsKernelError)) ⦃ res =>
      match res with
      | core.result.Result.Err AdditionalBondsKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok a => AdditionalBondsAuditSpec input a ⦄ := by
  apply abc_bind_wp (cmp_u128_ratio_spec earn_num earn_den prop_num prop_den)
  intro ro1 ⟨hro1_lt, _, _⟩
  apply abc_bind_wp (abc_ratio_ord_eq_wp ro1 RatioOrdering.Less); intro b1 hb1
  have hpe_wp :
      (if b1 then ok (earn_num, earn_den, AdditionalBondsConstraint.EarningsCoverage)
        else ok (prop_num, prop_den, AdditionalBondsConstraint.PropertyAdditions)) ⦃ p =>
        0 < p.2.1.val ∧ Nat.Coprime p.1.val p.2.1.val ∧
        p.1.val * prop_den.val ≤ prop_num.val * p.2.1.val ∧
        p.1.val * earn_den.val ≤ earn_num.val * p.2.1.val ∧
        (match p.2.2 with
          | AdditionalBondsConstraint.PropertyAdditions =>
              p.1 = prop_num ∧ p.2.1 = prop_den ∧
              prop_num.val * earn_den.val ≤ earn_num.val * prop_den.val
          | AdditionalBondsConstraint.EarningsCoverage =>
              p.1 = earn_num ∧ p.2.1 = earn_den ∧
              earn_num.val * prop_den.val < prop_num.val * earn_den.val
          | AdditionalBondsConstraint.DebtToStockRatio => False) ⦄ := by
    cases b1 with
    | true =>
      have hlt : earn_num.val * prop_den.val < prop_num.val * earn_den.val :=
        hro1_lt.mp (hb1.mp rfl)
      simp only [↓reduceIte, WP.spec_ok]
      exact ⟨hearn.1, hearn.2.1, Nat.le_of_lt hlt, le_rfl, trivial, trivial, hlt⟩
    | false =>
      have hle : prop_num.val * earn_den.val ≤ earn_num.val * prop_den.val := by
        by_contra h
        have hlt : earn_num.val * prop_den.val < prop_num.val * earn_den.val := by omega
        exact Bool.false_ne_true (hb1.mpr (hro1_lt.mpr hlt))
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨hprop.1, hprop.2.1, le_rfl, hle, trivial, trivial, hle⟩
  apply abc_bind_wp hpe_wp; intro pe ⟨hpe_den, hpe_cop, hpe_le_p, hpe_le_e, hpe_bind⟩
  rcases pe with ⟨i, i1, bind_pe⟩
  dsimp only at hpe_den hpe_cop hpe_le_p hpe_le_e hpe_bind
  apply abc_bind_wp (cmp_u128_ratio_spec dts_num dts_den i i1); intro ro2 ⟨hro2_lt, _, _⟩
  apply abc_bind_wp (abc_ratio_ord_eq_wp ro2 RatioOrdering.Less); intro b2 hb2
  have heff_wp :
      (if b2 then ok (dts_num, dts_den, AdditionalBondsConstraint.DebtToStockRatio)
        else ok (i, i1, bind_pe)) ⦃ p =>
        0 < p.2.1.val ∧ Nat.Coprime p.1.val p.2.1.val ∧
        p.1.val * prop_den.val ≤ prop_num.val * p.2.1.val ∧
        p.1.val * earn_den.val ≤ earn_num.val * p.2.1.val ∧
        p.1.val * dts_den.val ≤ dts_num.val * p.2.1.val ∧
        (match p.2.2 with
          | AdditionalBondsConstraint.PropertyAdditions =>
              p.1 = prop_num ∧ p.2.1 = prop_den ∧
              prop_num.val * earn_den.val ≤ earn_num.val * prop_den.val ∧
              prop_num.val * dts_den.val ≤ dts_num.val * prop_den.val
          | AdditionalBondsConstraint.EarningsCoverage =>
              p.1 = earn_num ∧ p.2.1 = earn_den ∧
              earn_num.val * prop_den.val < prop_num.val * earn_den.val ∧
              earn_num.val * dts_den.val ≤ dts_num.val * earn_den.val
          | AdditionalBondsConstraint.DebtToStockRatio =>
              p.1 = dts_num ∧ p.2.1 = dts_den ∧
              dts_num.val * prop_den.val < prop_num.val * dts_den.val ∧
              dts_num.val * earn_den.val < earn_num.val * dts_den.val) ⦄ := by
    cases b2 with
    | true =>
      have hlt : dts_num.val * i1.val < i.val * dts_den.val := hro2_lt.mp (hb2.mp rfl)
      have hlt_p : dts_num.val * prop_den.val < prop_num.val * dts_den.val := by
        have : (dts_num.val * prop_den.val) * i1.val < (prop_num.val * dts_den.val) * i1.val := by
          calc (dts_num.val * prop_den.val) * i1.val
              = (dts_num.val * i1.val) * prop_den.val := by ring
            _ < (i.val * dts_den.val) * prop_den.val :=
                Nat.mul_lt_mul_of_pos_right hlt hprop.1
            _ = (i.val * prop_den.val) * dts_den.val := by ring
            _ ≤ (prop_num.val * i1.val) * dts_den.val :=
                Nat.mul_le_mul_right _ hpe_le_p
            _ = (prop_num.val * dts_den.val) * i1.val := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      have hlt_e : dts_num.val * earn_den.val < earn_num.val * dts_den.val := by
        have : (dts_num.val * earn_den.val) * i1.val < (earn_num.val * dts_den.val) * i1.val := by
          calc (dts_num.val * earn_den.val) * i1.val
              = (dts_num.val * i1.val) * earn_den.val := by ring
            _ < (i.val * dts_den.val) * earn_den.val :=
                Nat.mul_lt_mul_of_pos_right hlt hearn.1
            _ = (i.val * earn_den.val) * dts_den.val := by ring
            _ ≤ (earn_num.val * i1.val) * dts_den.val :=
                Nat.mul_le_mul_right _ hpe_le_e
            _ = (earn_num.val * dts_den.val) * i1.val := by ring
        exact Nat.lt_of_mul_lt_mul_right this
      simp only [↓reduceIte, WP.spec_ok]
      exact ⟨hdts.1, hdts.2.1, Nat.le_of_lt hlt_p, Nat.le_of_lt hlt_e, le_rfl,
        trivial, trivial, hlt_p, hlt_e⟩
    | false =>
      have hle : i.val * dts_den.val ≤ dts_num.val * i1.val := by
        by_contra h
        have hlt : dts_num.val * i1.val < i.val * dts_den.val := by omega
        exact Bool.false_ne_true (hb2.mpr (hro2_lt.mpr hlt))
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hpe_den, hpe_cop, hpe_le_p, hpe_le_e, hle, ?_⟩
      cases bind_pe with
      | PropertyAdditions =>
        rcases hpe_bind with ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, h1, hle⟩
      | EarningsCoverage =>
        rcases hpe_bind with ⟨rfl, rfl, h1⟩; exact ⟨rfl, rfl, h1, hle⟩
      | DebtToStockRatio => exact False.elim hpe_bind
  apply abc_bind_wp heff_wp
  intro eff ⟨heff_den, heff_cop, heff_le_p, heff_le_e, heff_le_d, heff_bind⟩
  rcases eff with ⟨i2, i3, binding_constraint⟩
  dsimp only at heff_den heff_cop heff_le_p heff_le_e heff_le_d heff_bind
  apply abc_bind_wp (abc_checked_add_wp input.existing_funded_debt input.proposed_new_bonds)
  intro o4 ho4
  cases o4 with
  | none => rw [WP.spec_ok]; trivial
  | some pro_forma_funded_debt =>
    dsimp only at ho4
    apply abc_bind_wp (abc_mul_u128_wide_wp input.existing_annual_interest input.new_bond_coupon_den)
    intro exist_int_w hexist_int
    apply abc_bind_wp (abc_mul_u128_wide_wp input.proposed_new_bonds input.new_bond_coupon_num)
    intro new_int_w hnew_int
    apply abc_bind_wp (add_u256_spec exist_int_w new_int_w); intro o5 ho5
    cases o5 with
    | none => rw [WP.spec_ok]; trivial
    | some pf_int_w =>
      dsimp only at ho5
      apply abc_bind_wp (reduce_u256_over_u128_spec pf_int_w input.new_bond_coupon_den)
      intro o6 ho6
      cases o6 with
      | none => rw [WP.spec_ok]; trivial
      | some p2 =>
        rcases p2 with ⟨pf_int_num, pf_int_den⟩
        rcases ho6 with ⟨_, hpf_den, hpf_cop, hpf_cross⟩
        have hpf_id : pf_int_num.val * input.new_bond_coupon_den.val =
            (input.existing_annual_interest.val * input.new_bond_coupon_den.val +
              input.proposed_new_bonds.val * input.new_bond_coupon_num.val) * pf_int_den.val := by
          rw [hpf_cross, ho5, hexist_int, hnew_int]
        have hblocked_iff : decide (i2 = 0#u128) = true ↔ i2.val = 0 := by
          constructor
          · intro h; simp only [decide_eq_true_eq] at h; rw [h]; decide
          · intro h; simp only [decide_eq_true_eq]; scalar_tac
        have hbuild : ∀ (cov : Option RationalI128)
            (hcov : match cov with
              | none => pf_int_num.val = 0
              | some c => 0 < pf_int_num.val ∧ 0 < c.den.val ∧ Nat.Coprime c.num.val.natAbs c.den.val ∧
                  c.num.val * (pf_int_num.val : ℤ) =
                    input.consolidated_net_earnings.val * (pf_int_den.val : ℤ) * (c.den.val : ℤ)),
            ((do
              let ro3 ← wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
              let proposed_passes_property_test ←
                core.cmp.PartialEq.ne.trait_default
                  RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
              let proposed_passes_earnings_test ←
                match o1 with
                | none => ok false
                | some e_u128 => do
                  let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                  let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                  let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                  let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                  let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
              let pf_debt_scaled ←
                wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
              let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
              let proposed_passes_debt_to_stock_test ←
                core.cmp.PartialEq.ne.trait_default
                  RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
              let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                if proposed_passes_property_test then do
                  let b3 ←
                    if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                    else ok false
                  ok (proposed_passes_earnings_test, b3)
                else ok (proposed_passes_earnings_test, false)
              ok (core.result.Result.Ok
                {
                  eligible_property_base,
                  property_additions_capacity := { num := prop_num, den := prop_den },
                  earnings_coverage_capacity := { num := earn_num, den := earn_den },
                  debt_to_stock_capacity := { num := dts_num, den := dts_den },
                  effective_issuance_capacity := { num := i2, den := i3 },
                  binding_constraint,
                  pro_forma_funded_debt,
                  pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                  pro_forma_interest_coverage := cov,
                  proposed_passes_property_test,
                  proposed_passes_earnings_test := proposed_passes_earnings_test1,
                  proposed_passes_debt_to_stock_test,
                  proposed_issuance_permitted,
                  issuance_completely_blocked := (i2 = 0#u128)
                })) : Result (core.result.Result KernelAdditionalBondsAudit
                  AdditionalBondsKernelError)) ⦃ res =>
              match res with
              | core.result.Result.Err AdditionalBondsKernelError.Overflow => True
              | core.result.Result.Err _ => False
              | core.result.Result.Ok a => AdditionalBondsAuditSpec input a ⦄ := by
          intro cov hcov
          have htests := abc_eval_tests_wp input prop_num prop_den pf_int_num pf_int_den
            pro_forma_funded_debt max_debt_w o1 ho1 hmax_debt hprop.1
          obtain ⟨t, ht_eq, ht1, ht2, ht3, ht4⟩ := WP.spec_imp_exists htests
          -- Bind the 4-tuple result into the Ok audit record.
          have hrew :
              ((do
                let ro3 ← wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                let proposed_passes_property_test ←
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                let proposed_passes_earnings_test ←
                  match o1 with
                  | none => ok false
                  | some e_u128 => do
                    let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                    let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                    let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                    let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                    let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                let pf_debt_scaled ←
                  wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                let proposed_passes_debt_to_stock_test ←
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                  if proposed_passes_property_test then do
                    let b3 ←
                      if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                      else ok false
                    ok (proposed_passes_earnings_test, b3)
                  else ok (proposed_passes_earnings_test, false)
                ok (core.result.Result.Ok (
                  {
                    eligible_property_base,
                    property_additions_capacity := { num := prop_num, den := prop_den },
                    earnings_coverage_capacity := { num := earn_num, den := earn_den },
                    debt_to_stock_capacity := { num := dts_num, den := dts_den },
                    effective_issuance_capacity := { num := i2, den := i3 },
                    binding_constraint,
                    pro_forma_funded_debt,
                    pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                    pro_forma_interest_coverage := cov,
                    proposed_passes_property_test,
                    proposed_passes_earnings_test := proposed_passes_earnings_test1,
                    proposed_passes_debt_to_stock_test,
                    proposed_issuance_permitted,
                    issuance_completely_blocked := (i2 = 0#u128)
                  } : KernelAdditionalBondsAudit))) :
                Result (core.result.Result KernelAdditionalBondsAudit AdditionalBondsKernelError)) =
              (do
                let t' ← (do
                  let ro3 ← wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                  let proposed_passes_property_test ←
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                  let proposed_passes_earnings_test ←
                    match o1 with
                    | none => ok false
                    | some e_u128 => do
                      let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                      let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                      let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                      let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                      let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                  let pf_debt_scaled ←
                    wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                  let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                  let proposed_passes_debt_to_stock_test ←
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                  let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                    if proposed_passes_property_test then do
                      let b3 ←
                        if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                        else ok false
                      ok (proposed_passes_earnings_test, b3)
                    else ok (proposed_passes_earnings_test, false)
                  ok (proposed_passes_property_test, proposed_passes_earnings_test1,
                    proposed_passes_debt_to_stock_test, proposed_issuance_permitted))
                ok (core.result.Result.Ok (
                  {
                    eligible_property_base,
                    property_additions_capacity := { num := prop_num, den := prop_den },
                    earnings_coverage_capacity := { num := earn_num, den := earn_den },
                    debt_to_stock_capacity := { num := dts_num, den := dts_den },
                    effective_issuance_capacity := { num := i2, den := i3 },
                    binding_constraint,
                    pro_forma_funded_debt,
                    pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                    pro_forma_interest_coverage := cov,
                    proposed_passes_property_test := t'.1,
                    proposed_passes_earnings_test := t'.2.1,
                    proposed_passes_debt_to_stock_test := t'.2.2.1,
                    proposed_issuance_permitted := t'.2.2.2,
                    issuance_completely_blocked := (i2 = 0#u128)
                  } : KernelAdditionalBondsAudit))) := by
            simp only [bind_assoc]
            congr 1
          rw [hrew, ht_eq, bind_tc_ok, WP.spec_ok]
          refine ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
            hvalid.2.2.2.2.2.1, hvalid.2.2.2.2.2.2.1, hvalid.2.2.2.2.2.2.2,
            helig, hprop.1, hprop.2.1, hprop.2.2,
            hearn.1, hearn.2.1, hearn.2.2.1, hearn.2.2.2,
            hdts.1, hdts.2.1, hdts.2.2.1, hdts.2.2.2,
            heff_den, heff_cop, heff_le_p, heff_le_e, heff_le_d, ?_,
            ho4, hpf_den, hpf_cop, hpf_id, hcov, ht1, ht2, ht3, ht4, hblocked_iff⟩
          cases binding_constraint with
          | PropertyAdditions =>
            rcases heff_bind with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
          | EarningsCoverage =>
            rcases heff_bind with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
          | DebtToStockRatio =>
            rcases heff_bind with ⟨rfl, rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
        change (if pf_int_num = 0#u128 then _ else _) ⦃ _ ⦄
        by_cases hpf0 : pf_int_num = 0#u128
        · rw [if_pos hpf0]
          apply hbuild none
          dsimp only; rw [hpf0]; decide
        · rw [if_neg hpf0]
          have hpf_pos : 0 < pf_int_num.val := abc_u128_pos hpf0
          cases o1 with
          | none =>
            dsimp only at ho1
            apply abc_bind_wp (negative_i128_magnitude_spec input.consolidated_net_earnings)
            intro o7 ho7
            cases o7 with
            | none => rw [WP.spec_ok]; trivial
            | some e_mag =>
              rcases ho7 with ⟨_, he_mag_eq⟩
              apply abc_bind_wp (abc_mul_u128_wide_wp e_mag pf_int_den); intro cov_num_w hcov_w
              apply abc_bind_wp
                (reduce_signed_u256_over_u128_spec { hi := 0#u128, lo := 0#u128 } cov_num_w
                  pf_int_num)
              intro o8 ho8
              cases o8 with
              | none => rw [WP.spec_ok]; trivial
              | some p3 =>
                rcases p3 with ⟨c_num, c_den⟩
                rcases ho8 with ⟨_, hc_den, hc_cop, hc_cross⟩
                dsimp only
                apply hbuild (some { num := c_num, den := c_den })
                refine ⟨hpf_pos, hc_den, hc_cop, ?_⟩
                have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
                  unfold u256Val; decide
                rw [hz, hcov_w] at hc_cross
                push_cast at hc_cross ⊢
                rw [he_mag_eq] at hc_cross; linarith
          | some e_u128 =>
            dsimp only at ho1
            apply abc_bind_wp (abc_mul_u128_wide_wp e_u128 pf_int_den); intro cov_num_w hcov_w
            apply abc_bind_wp
              (reduce_signed_u256_over_u128_spec cov_num_w { hi := 0#u128, lo := 0#u128 }
                pf_int_num)
            intro o7 ho7
            cases o7 with
            | none => rw [WP.spec_ok]; trivial
            | some p3 =>
              rcases p3 with ⟨c_num, c_den⟩
              rcases ho7 with ⟨_, hc_den, hc_cop, hc_cross⟩
              dsimp only
              apply hbuild (some { num := c_num, den := c_den })
              refine ⟨hpf_pos, hc_den, hc_cop, ?_⟩
              have hz : u256Val { hi := 0#u128, lo := 0#u128 } = 0 := by
                unfold u256Val; decide
              rw [hz, hcov_w] at hc_cross
              push_cast at hc_cross ⊢
              rw [ho1.1] at hc_cross; linarith

private theorem abc_dts_and_tail_wp
    (input : KernelAdditionalBondsInput)
    (eligible_property_base prop_num prop_den earn_num earn_den : Std.U128)
    (o1 : Option Std.U128)
    (hvalid :
      0 < input.new_bond_coupon_num.val ∧
      0 < input.new_bond_coupon_den.val ∧
      0 < input.property_advance_num.val ∧
      input.property_advance_num.val ≤ input.property_advance_den.val ∧
      0 < input.min_coverage_den.val ∧
      input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
      0 < input.max_debt_to_stock_num.val ∧
      0 < input.max_debt_to_stock_den.val)
    (helig : eligible_property_base.val =
      min input.property_additions_cost.val input.property_additions_fair_value.val)
    (hprop : 0 < prop_den.val ∧ Nat.Coprime prop_num.val prop_den.val ∧
      prop_num.val * input.property_advance_den.val =
        eligible_property_base.val * input.property_advance_num.val * prop_den.val)
    (hearn : 0 < earn_den.val ∧ Nat.Coprime earn_num.val earn_den.val ∧
      ((input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) <
          input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) →
        (earn_num.val : ℤ) * ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) =
          (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
            (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) * (earn_den.val : ℤ)) ∧
      (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
          (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) →
        earn_num.val = 0 ∧ earn_den.val = 1))
    (ho1 : match o1 with
      | none => input.consolidated_net_earnings.val < 0
      | some e_u128 => (e_u128.val : ℤ) = input.consolidated_net_earnings.val ∧
          0 ≤ input.consolidated_net_earnings.val) :
    ((do
      let max_debt_w ← wide.mul_u128_wide input.capital_stock_base input.max_debt_to_stock_num
      let exist_debt_scaled ←
        wide.mul_u128_wide input.existing_funded_debt input.max_debt_to_stock_den
      let ro ← wide.cmp_u256 max_debt_w exist_debt_scaled
      let b ← RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro RatioOrdering.Greater
      if b then
        let o2 ← wide.sub_u256 max_debt_w exist_debt_scaled
        match o2 with
        | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
        | some dts_diff =>
          let o3 ← wide.reduce_u256_over_u128 dts_diff input.max_debt_to_stock_den
          match o3 with
          | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
          | some p1 =>
            let (dts_num, dts_den) := p1
            let ro1 ← wide.cmp_u128_ratio earn_num earn_den prop_num prop_den
            let b1 ←
              RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro1 RatioOrdering.Less
            let (i, i1, bind_pe) ←
              if b1 then ok (earn_num, earn_den, AdditionalBondsConstraint.EarningsCoverage)
              else ok (prop_num, prop_den, AdditionalBondsConstraint.PropertyAdditions)
            let ro2 ← wide.cmp_u128_ratio dts_num dts_den i i1
            let b2 ←
              RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro2 RatioOrdering.Less
            let (i2, i3, binding_constraint) ←
              if b2 then ok (dts_num, dts_den, AdditionalBondsConstraint.DebtToStockRatio)
              else ok (i, i1, bind_pe)
            let o4 ← lift (U128.checked_add input.existing_funded_debt input.proposed_new_bonds)
            match o4 with
            | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
            | some pro_forma_funded_debt =>
              let exist_int_w ←
                wide.mul_u128_wide input.existing_annual_interest input.new_bond_coupon_den
              let new_int_w ←
                wide.mul_u128_wide input.proposed_new_bonds input.new_bond_coupon_num
              let o5 ← wide.add_u256 exist_int_w new_int_w
              match o5 with
              | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
              | some pf_int_w =>
                let o6 ← wide.reduce_u256_over_u128 pf_int_w input.new_bond_coupon_den
                match o6 with
                | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                | some p2 =>
                  let (pf_int_num, pf_int_den) := p2
                  if pf_int_num = 0#u128 then
                    let ro3 ←
                      wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                    let proposed_passes_property_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                    let proposed_passes_earnings_test ←
                      match o1 with
                      | none => ok false
                      | some e_u128 => do
                        let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                        let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                        let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                        let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                        let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                        core.cmp.PartialEq.ne.trait_default
                          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                          RatioOrdering.Greater
                    let pf_debt_scaled ←
                      wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                    let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                    let proposed_passes_debt_to_stock_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                    let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                      if proposed_passes_property_test then do
                        let b3 ←
                          if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                          else ok false
                        ok (proposed_passes_earnings_test, b3)
                      else ok (proposed_passes_earnings_test, false)
                    ok (core.result.Result.Ok
                      {
                        eligible_property_base,
                        property_additions_capacity := { num := prop_num, den := prop_den },
                        earnings_coverage_capacity := { num := earn_num, den := earn_den },
                        debt_to_stock_capacity := { num := dts_num, den := dts_den },
                        effective_issuance_capacity := { num := i2, den := i3 },
                        binding_constraint,
                        pro_forma_funded_debt,
                        pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                        pro_forma_interest_coverage := none,
                        proposed_passes_property_test,
                        proposed_passes_earnings_test := proposed_passes_earnings_test1,
                        proposed_passes_debt_to_stock_test,
                        proposed_issuance_permitted,
                        issuance_completely_blocked := (i2 = 0#u128)
                      })
                  else
                    match o1 with
                    | none =>
                      let o7 ← wide.negative_i128_magnitude input.consolidated_net_earnings
                      match o7 with
                      | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                      | some e_mag =>
                        let cov_num_w ← wide.mul_u128_wide e_mag pf_int_den
                        let o8 ←
                          wide.reduce_signed_u256_over_u128 { hi := 0#u128, lo := 0#u128 }
                            cov_num_w pf_int_num
                        match o8 with
                        | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                        | some p3 =>
                          let (c_num, c_den) := p3
                          let ro3 ←
                            wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                          let proposed_passes_property_test ←
                            core.cmp.PartialEq.ne.trait_default
                              RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3
                              RatioOrdering.Greater
                          let proposed_passes_earnings_test ←
                            match o1 with
                            | none => ok false
                            | some e_u128 => do
                              let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                              let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                              let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                              let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                              let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                              core.cmp.PartialEq.ne.trait_default
                                RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                                RatioOrdering.Greater
                          let pf_debt_scaled ←
                            wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                          let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                          let proposed_passes_debt_to_stock_test ←
                            core.cmp.PartialEq.ne.trait_default
                              RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                              RatioOrdering.Greater
                          let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                            if proposed_passes_property_test then do
                              let b3 ←
                                if proposed_passes_earnings_test then
                                  ok proposed_passes_debt_to_stock_test
                                else ok false
                              ok (proposed_passes_earnings_test, b3)
                            else ok (proposed_passes_earnings_test, false)
                          ok (core.result.Result.Ok
                            {
                              eligible_property_base,
                              property_additions_capacity := { num := prop_num, den := prop_den },
                              earnings_coverage_capacity := { num := earn_num, den := earn_den },
                              debt_to_stock_capacity := { num := dts_num, den := dts_den },
                              effective_issuance_capacity := { num := i2, den := i3 },
                              binding_constraint,
                              pro_forma_funded_debt,
                              pro_forma_annual_interest :=
                                { num := pf_int_num, den := pf_int_den },
                              pro_forma_interest_coverage := some { num := c_num, den := c_den },
                              proposed_passes_property_test,
                              proposed_passes_earnings_test := proposed_passes_earnings_test1,
                              proposed_passes_debt_to_stock_test,
                              proposed_issuance_permitted,
                              issuance_completely_blocked := (i2 = 0#u128)
                            })
                    | some e_u128 =>
                      let cov_num_w ← wide.mul_u128_wide e_u128 pf_int_den
                      let o7 ←
                        wide.reduce_signed_u256_over_u128 cov_num_w { hi := 0#u128, lo := 0#u128 }
                          pf_int_num
                      match o7 with
                      | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                      | some p3 =>
                        let (c_num, c_den) := p3
                        let ro3 ←
                          wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                        let proposed_passes_property_test ←
                          core.cmp.PartialEq.ne.trait_default
                            RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3
                            RatioOrdering.Greater
                        let proposed_passes_earnings_test ←
                          match o1 with
                          | none => ok false
                          | some e_u1281 => do
                            let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                            let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                            let u1 ← wide.mul_u128_wide e_u1281 input.min_coverage_den
                            let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                            let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                            core.cmp.PartialEq.ne.trait_default
                              RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                              RatioOrdering.Greater
                        let pf_debt_scaled ←
                          wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                        let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                        let proposed_passes_debt_to_stock_test ←
                          core.cmp.PartialEq.ne.trait_default
                            RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                            RatioOrdering.Greater
                        let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                          if proposed_passes_property_test then do
                            let b3 ←
                              if proposed_passes_earnings_test then
                                ok proposed_passes_debt_to_stock_test
                              else ok false
                            ok (proposed_passes_earnings_test, b3)
                          else ok (proposed_passes_earnings_test, false)
                        ok (core.result.Result.Ok
                          {
                            eligible_property_base,
                            property_additions_capacity := { num := prop_num, den := prop_den },
                            earnings_coverage_capacity := { num := earn_num, den := earn_den },
                            debt_to_stock_capacity := { num := dts_num, den := dts_den },
                            effective_issuance_capacity := { num := i2, den := i3 },
                            binding_constraint,
                            pro_forma_funded_debt,
                            pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                            pro_forma_interest_coverage := some { num := c_num, den := c_den },
                            proposed_passes_property_test,
                            proposed_passes_earnings_test := proposed_passes_earnings_test1,
                            proposed_passes_debt_to_stock_test,
                            proposed_issuance_permitted,
                            issuance_completely_blocked := (i2 = 0#u128)
                          })
      else
        let ro1 ← wide.cmp_u128_ratio earn_num earn_den prop_num prop_den
        let b1 ←
          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro1 RatioOrdering.Less
        let (i, i1, bind_pe) ←
          if b1 then ok (earn_num, earn_den, AdditionalBondsConstraint.EarningsCoverage)
          else ok (prop_num, prop_den, AdditionalBondsConstraint.PropertyAdditions)
        let ro2 ← wide.cmp_u128_ratio 0#u128 1#u128 i i1
        let b2 ←
          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering.eq ro2 RatioOrdering.Less
        let (i2, i3, binding_constraint) ←
          if b2 then ok (0#u128, 1#u128, AdditionalBondsConstraint.DebtToStockRatio)
          else ok (i, i1, bind_pe)
        let o2 ← lift (U128.checked_add input.existing_funded_debt input.proposed_new_bonds)
        match o2 with
        | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
        | some pro_forma_funded_debt =>
          let exist_int_w ←
            wide.mul_u128_wide input.existing_annual_interest input.new_bond_coupon_den
          let new_int_w ←
            wide.mul_u128_wide input.proposed_new_bonds input.new_bond_coupon_num
          let o3 ← wide.add_u256 exist_int_w new_int_w
          match o3 with
          | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
          | some pf_int_w =>
            let o4 ← wide.reduce_u256_over_u128 pf_int_w input.new_bond_coupon_den
            match o4 with
            | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
            | some p1 =>
              let (pf_int_num, pf_int_den) := p1
              if pf_int_num = 0#u128 then
                let ro3 ←
                  wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                let proposed_passes_property_test ←
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                let proposed_passes_earnings_test ←
                  match o1 with
                  | none => ok false
                  | some e_u128 => do
                    let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                    let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                    let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                    let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                    let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                    core.cmp.PartialEq.ne.trait_default
                      RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                let pf_debt_scaled ←
                  wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                let proposed_passes_debt_to_stock_test ←
                  core.cmp.PartialEq.ne.trait_default
                    RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                  if proposed_passes_property_test then do
                    let b3 ←
                      if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                      else ok false
                    ok (proposed_passes_earnings_test, b3)
                  else ok (proposed_passes_earnings_test, false)
                ok (core.result.Result.Ok
                  {
                    eligible_property_base,
                    property_additions_capacity := { num := prop_num, den := prop_den },
                    earnings_coverage_capacity := { num := earn_num, den := earn_den },
                    debt_to_stock_capacity := { num := 0#u128, den := 1#u128 },
                    effective_issuance_capacity := { num := i2, den := i3 },
                    binding_constraint,
                    pro_forma_funded_debt,
                    pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                    pro_forma_interest_coverage := none,
                    proposed_passes_property_test,
                    proposed_passes_earnings_test := proposed_passes_earnings_test1,
                    proposed_passes_debt_to_stock_test,
                    proposed_issuance_permitted,
                    issuance_completely_blocked := (i2 = 0#u128)
                  })
              else
                match o1 with
                | none =>
                  let o5 ← wide.negative_i128_magnitude input.consolidated_net_earnings
                  match o5 with
                  | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                  | some e_mag =>
                    let cov_num_w ← wide.mul_u128_wide e_mag pf_int_den
                    let o6 ←
                      wide.reduce_signed_u256_over_u128 { hi := 0#u128, lo := 0#u128 } cov_num_w
                        pf_int_num
                    match o6 with
                    | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                    | some p2 =>
                      let (c_num, c_den) := p2
                      let ro3 ←
                        wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                      let proposed_passes_property_test ←
                        core.cmp.PartialEq.ne.trait_default
                          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3
                          RatioOrdering.Greater
                      let proposed_passes_earnings_test ←
                        match o1 with
                        | none => ok false
                        | some e_u128 => do
                          let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                          let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                          let u1 ← wide.mul_u128_wide e_u128 input.min_coverage_den
                          let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                          let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                          core.cmp.PartialEq.ne.trait_default
                            RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                            RatioOrdering.Greater
                      let pf_debt_scaled ←
                        wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                      let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                      let proposed_passes_debt_to_stock_test ←
                        core.cmp.PartialEq.ne.trait_default
                          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                          RatioOrdering.Greater
                      let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                        if proposed_passes_property_test then do
                          let b3 ←
                            if proposed_passes_earnings_test then
                              ok proposed_passes_debt_to_stock_test
                            else ok false
                          ok (proposed_passes_earnings_test, b3)
                        else ok (proposed_passes_earnings_test, false)
                      ok (core.result.Result.Ok
                        {
                          eligible_property_base,
                          property_additions_capacity := { num := prop_num, den := prop_den },
                          earnings_coverage_capacity := { num := earn_num, den := earn_den },
                          debt_to_stock_capacity := { num := 0#u128, den := 1#u128 },
                          effective_issuance_capacity := { num := i2, den := i3 },
                          binding_constraint,
                          pro_forma_funded_debt,
                          pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                          pro_forma_interest_coverage := some { num := c_num, den := c_den },
                          proposed_passes_property_test,
                          proposed_passes_earnings_test := proposed_passes_earnings_test1,
                          proposed_passes_debt_to_stock_test,
                          proposed_issuance_permitted,
                          issuance_completely_blocked := (i2 = 0#u128)
                        })
                | some e_u128 =>
                  let cov_num_w ← wide.mul_u128_wide e_u128 pf_int_den
                  let o5 ←
                    wide.reduce_signed_u256_over_u128 cov_num_w { hi := 0#u128, lo := 0#u128 }
                      pf_int_num
                  match o5 with
                  | none => ok (core.result.Result.Err AdditionalBondsKernelError.Overflow)
                  | some p2 =>
                    let (c_num, c_den) := p2
                    let ro3 ←
                      wide.cmp_u128_ratio input.proposed_new_bonds 1#u128 prop_num prop_den
                    let proposed_passes_property_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro3 RatioOrdering.Greater
                    let proposed_passes_earnings_test ←
                      match o1 with
                      | none => ok false
                      | some e_u1281 => do
                        let u ← wide.mul_u128_wide pf_int_num input.min_coverage_num
                        let lhs ← additional_bonds_capacity.mul_u256_u128 u 1#u128
                        let u1 ← wide.mul_u128_wide e_u1281 input.min_coverage_den
                        let rhs ← additional_bonds_capacity.mul_u256_u128 u1 pf_int_den
                        let ro4 ← additional_bonds_capacity.cmp_u384 lhs rhs
                        core.cmp.PartialEq.ne.trait_default
                          RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4
                          RatioOrdering.Greater
                    let pf_debt_scaled ←
                      wide.mul_u128_wide pro_forma_funded_debt input.max_debt_to_stock_den
                    let ro4 ← wide.cmp_u256 pf_debt_scaled max_debt_w
                    let proposed_passes_debt_to_stock_test ←
                      core.cmp.PartialEq.ne.trait_default
                        RatioOrdering.Insts.CoreCmpPartialEqRatioOrdering ro4 RatioOrdering.Greater
                    let (proposed_passes_earnings_test1, proposed_issuance_permitted) ←
                      if proposed_passes_property_test then do
                        let b3 ←
                          if proposed_passes_earnings_test then ok proposed_passes_debt_to_stock_test
                          else ok false
                        ok (proposed_passes_earnings_test, b3)
                      else ok (proposed_passes_earnings_test, false)
                    ok (core.result.Result.Ok
                      {
                        eligible_property_base,
                        property_additions_capacity := { num := prop_num, den := prop_den },
                        earnings_coverage_capacity := { num := earn_num, den := earn_den },
                        debt_to_stock_capacity := { num := 0#u128, den := 1#u128 },
                        effective_issuance_capacity := { num := i2, den := i3 },
                        binding_constraint,
                        pro_forma_funded_debt,
                        pro_forma_annual_interest := { num := pf_int_num, den := pf_int_den },
                        pro_forma_interest_coverage := some { num := c_num, den := c_den },
                        proposed_passes_property_test,
                        proposed_passes_earnings_test := proposed_passes_earnings_test1,
                        proposed_passes_debt_to_stock_test,
                        proposed_issuance_permitted,
                        issuance_completely_blocked := (i2 = 0#u128)
                      })) : Result (core.result.Result KernelAdditionalBondsAudit
                        AdditionalBondsKernelError)) ⦃ res =>
      match res with
      | core.result.Result.Err AdditionalBondsKernelError.Overflow => True
      | core.result.Result.Err _ => False
      | core.result.Result.Ok a => AdditionalBondsAuditSpec input a ⦄ := by
  apply abc_bind_wp (abc_mul_u128_wide_wp input.capital_stock_base input.max_debt_to_stock_num)
  intro max_debt_w hmax_debt
  apply abc_bind_wp (abc_mul_u128_wide_wp input.existing_funded_debt input.max_debt_to_stock_den)
  intro exist_debt_scaled hexist_debt
  apply abc_bind_wp (cmp_u256_spec max_debt_w exist_debt_scaled); intro ro ⟨_, _, hro_gt⟩
  apply abc_bind_wp (abc_ratio_ord_eq_wp ro RatioOrdering.Greater); intro b hb
  cases b with
  | true =>
    simp only [↓reduceIte]
    have hgt : u256Val exist_debt_scaled < u256Val max_debt_w := hro_gt.mp (hb.mp rfl)
    apply abc_bind_wp (sub_u256_spec max_debt_w exist_debt_scaled); intro o2 ho2
    cases o2 with
    | none => rw [WP.spec_ok]; trivial
    | some dts_diff =>
      dsimp only at ho2
      apply abc_bind_wp (reduce_u256_over_u128_spec dts_diff input.max_debt_to_stock_den)
      intro o3 ho3
      cases o3 with
      | none => rw [WP.spec_ok]; trivial
      | some p1 =>
        rcases p1 with ⟨dts_num, dts_den⟩
        rcases ho3 with ⟨_, hdts_den, hdts_cop, hdts_cross⟩
        have hdiff_val : u256Val dts_diff =
            input.capital_stock_base.val * input.max_debt_to_stock_num.val -
              input.existing_funded_debt.val * input.max_debt_to_stock_den.val := by
          omega
        exact abc_tail_wp input eligible_property_base prop_num prop_den earn_num earn_den
          dts_num dts_den max_debt_w o1 hvalid helig hprop hearn
          ⟨hdts_den, hdts_cop, fun _ => by rw [hdts_cross, hdiff_val], fun hle => by omega⟩
          hmax_debt ho1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : input.capital_stock_base.val * input.max_debt_to_stock_num.val ≤
        input.existing_funded_debt.val * input.max_debt_to_stock_den.val := by
      by_contra h
      have hgt : u256Val exist_debt_scaled < u256Val max_debt_w := by omega
      exact Bool.false_ne_true (hb.mpr (hro_gt.mpr hgt))
    exact abc_tail_wp input eligible_property_base prop_num prop_den earn_num earn_den
      0#u128 1#u128 max_debt_w o1 hvalid helig hprop hearn
      ⟨by decide, by simp, fun hlt => by omega, fun _ => ⟨by decide, by decide⟩⟩
      hmax_debt ho1

/-- Theorem 1: Validation-precedence and output-correctness specification
    (`InvalidNewBondCoupon` < `InvalidPropertyAdvanceRate` <
    `InvalidMinCoverage` < `InvalidMaxDebtToStock` < `Overflow`) of
    `evaluate_additional_bonds_capacity`. -/
theorem evaluate_additional_bonds_capacity_spec (input : KernelAdditionalBondsInput) :
    evaluate_additional_bonds_capacity input ⦃ res =>
      match res with
      | core.result.Result.Err AdditionalBondsKernelError.InvalidNewBondCoupon =>
          input.new_bond_coupon_num.val = 0 ∨ input.new_bond_coupon_den.val = 0
      | core.result.Result.Err AdditionalBondsKernelError.InvalidPropertyAdvanceRate =>
          0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
          (input.property_advance_num.val = 0 ∨ input.property_advance_den.val = 0 ∨
            input.property_advance_den.val < input.property_advance_num.val)
      | core.result.Result.Err AdditionalBondsKernelError.InvalidMinCoverage =>
          0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
          0 < input.property_advance_num.val ∧
          input.property_advance_num.val ≤ input.property_advance_den.val ∧
          (input.min_coverage_den.val = 0 ∨
            input.min_coverage_num.val < input.min_coverage_den.val)
      | core.result.Result.Err AdditionalBondsKernelError.InvalidMaxDebtToStock =>
          0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
          0 < input.property_advance_num.val ∧
          input.property_advance_num.val ≤ input.property_advance_den.val ∧
          0 < input.min_coverage_den.val ∧
          input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
          (input.max_debt_to_stock_num.val = 0 ∨ input.max_debt_to_stock_den.val = 0)
      | core.result.Result.Err AdditionalBondsKernelError.Overflow =>
          0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
          0 < input.property_advance_num.val ∧
          input.property_advance_num.val ≤ input.property_advance_den.val ∧
          0 < input.min_coverage_den.val ∧
          input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
          0 < input.max_debt_to_stock_num.val ∧ 0 < input.max_debt_to_stock_den.val
      | core.result.Result.Ok a => AdditionalBondsAuditSpec input a ⦄ := by
  unfold evaluate_additional_bonds_capacity
  by_cases hcnum : input.new_bond_coupon_num = 0#u128
  · simp only [hcnum, ↓reduceIte, WP.spec_ok]; left; decide
  · simp only [hcnum, ↓reduceIte]
    have hcnum_pos : 0 < input.new_bond_coupon_num.val := abc_u128_pos hcnum
    by_cases hcden : input.new_bond_coupon_den = 0#u128
    · simp only [hcden, ↓reduceIte, WP.spec_ok]; right; decide
    · simp only [hcden, ↓reduceIte]
      have hcden_pos : 0 < input.new_bond_coupon_den.val := abc_u128_pos hcden
      by_cases hpnum : input.property_advance_num = 0#u128
      · simp only [hpnum, ↓reduceIte, WP.spec_ok]
        exact ⟨hcnum_pos, hcden_pos, Or.inl (by decide)⟩
      · simp only [hpnum, ↓reduceIte]
        have hpnum_pos : 0 < input.property_advance_num.val := abc_u128_pos hpnum
        by_cases hpden : input.property_advance_den = 0#u128
        · simp only [hpden, ↓reduceIte, WP.spec_ok]
          exact ⟨hcnum_pos, hcden_pos, Or.inr (Or.inl (by decide))⟩
        · simp only [hpden, ↓reduceIte]
          by_cases hpgt : input.property_advance_num > input.property_advance_den
          · simp only [hpgt, ↓reduceIte, WP.spec_ok]
            exact ⟨hcnum_pos, hcden_pos, Or.inr (Or.inr (by scalar_tac))⟩
          · simp only [hpgt, ↓reduceIte]
            have hple : input.property_advance_num.val ≤ input.property_advance_den.val := by
              scalar_tac
            by_cases hmden : input.min_coverage_den = 0#u128
            · simp only [hmden, ↓reduceIte, WP.spec_ok]
              exact ⟨hcnum_pos, hcden_pos, hpnum_pos, hple, Or.inl (by decide)⟩
            · simp only [hmden, ↓reduceIte]
              have hmden_pos : 0 < input.min_coverage_den.val := abc_u128_pos hmden
              by_cases hmlt : input.min_coverage_num < input.min_coverage_den
              · simp only [hmlt, ↓reduceIte, WP.spec_ok]
                exact ⟨hcnum_pos, hcden_pos, hpnum_pos, hple, Or.inr (by scalar_tac)⟩
              · simp only [hmlt, ↓reduceIte]
                have hmle : input.min_coverage_den.val ≤ input.min_coverage_num.val := by
                  scalar_tac
                by_cases hdnum : input.max_debt_to_stock_num = 0#u128
                · simp only [hdnum, ↓reduceIte, WP.spec_ok]
                  exact ⟨hcnum_pos, hcden_pos, hpnum_pos, hple, hmden_pos, hmle,
                    Or.inl (by decide)⟩
                · simp only [hdnum, ↓reduceIte]
                  have hdnum_pos : 0 < input.max_debt_to_stock_num.val := abc_u128_pos hdnum
                  by_cases hdden : input.max_debt_to_stock_den = 0#u128
                  · simp only [hdden, ↓reduceIte, WP.spec_ok]
                    exact ⟨hcnum_pos, hcden_pos, hpnum_pos, hple, hmden_pos, hmle,
                      Or.inr (by decide)⟩
                  · simp only [hdden, ↓reduceIte]
                    have hdden_pos : 0 < input.max_debt_to_stock_den.val := abc_u128_pos hdden
                    have hvalid :
                        0 < input.new_bond_coupon_num.val ∧
                        0 < input.new_bond_coupon_den.val ∧
                        0 < input.property_advance_num.val ∧
                        input.property_advance_num.val ≤ input.property_advance_den.val ∧
                        0 < input.min_coverage_den.val ∧
                        input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
                        0 < input.max_debt_to_stock_num.val ∧
                        0 < input.max_debt_to_stock_den.val :=
                      ⟨hcnum_pos, hcden_pos, hpnum_pos, hple, hmden_pos, hmle, hdnum_pos, hdden_pos⟩
                    have hfinish : ∀ (r : core.result.Result KernelAdditionalBondsAudit
                        AdditionalBondsKernelError),
                        (match r with
                          | core.result.Result.Err AdditionalBondsKernelError.Overflow => True
                          | core.result.Result.Err _ => False
                          | core.result.Result.Ok a => AdditionalBondsAuditSpec input a) →
                        (match r with
                          | core.result.Result.Err AdditionalBondsKernelError.InvalidNewBondCoupon =>
                              input.new_bond_coupon_num.val = 0 ∨ input.new_bond_coupon_den.val = 0
                          | core.result.Result.Err
                              AdditionalBondsKernelError.InvalidPropertyAdvanceRate =>
                              0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
                              (input.property_advance_num.val = 0 ∨
                                input.property_advance_den.val = 0 ∨
                                input.property_advance_den.val < input.property_advance_num.val)
                          | core.result.Result.Err AdditionalBondsKernelError.InvalidMinCoverage =>
                              0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
                              0 < input.property_advance_num.val ∧
                              input.property_advance_num.val ≤ input.property_advance_den.val ∧
                              (input.min_coverage_den.val = 0 ∨
                                input.min_coverage_num.val < input.min_coverage_den.val)
                          | core.result.Result.Err
                              AdditionalBondsKernelError.InvalidMaxDebtToStock =>
                              0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
                              0 < input.property_advance_num.val ∧
                              input.property_advance_num.val ≤ input.property_advance_den.val ∧
                              0 < input.min_coverage_den.val ∧
                              input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
                              (input.max_debt_to_stock_num.val = 0 ∨
                                input.max_debt_to_stock_den.val = 0)
                          | core.result.Result.Err AdditionalBondsKernelError.Overflow =>
                              0 < input.new_bond_coupon_num.val ∧ 0 < input.new_bond_coupon_den.val ∧
                              0 < input.property_advance_num.val ∧
                              input.property_advance_num.val ≤ input.property_advance_den.val ∧
                              0 < input.min_coverage_den.val ∧
                              input.min_coverage_den.val ≤ input.min_coverage_num.val ∧
                              0 < input.max_debt_to_stock_num.val ∧
                              0 < input.max_debt_to_stock_den.val
                          | core.result.Result.Ok a => AdditionalBondsAuditSpec input a) := by
                      intro r hr
                      cases r with
                      | Ok a => exact hr
                      | Err e =>
                        cases e with
                        | Overflow => exact hvalid
                        | _ => exact False.elim hr
                    have helig_wp :
                        (if input.property_additions_cost ≤ input.property_additions_fair_value
                          then ok input.property_additions_cost
                          else ok input.property_additions_fair_value) ⦃ elig =>
                          elig.val = min input.property_additions_cost.val
                            input.property_additions_fair_value.val ⦄ := by
                      by_cases hcf :
                          input.property_additions_cost ≤ input.property_additions_fair_value
                      · simp only [hcf, ↓reduceIte, WP.spec_ok]
                        have : input.property_additions_cost.val ≤
                            input.property_additions_fair_value.val := by scalar_tac
                        omega
                      · simp only [hcf, ↓reduceIte, WP.spec_ok]
                        have : input.property_additions_fair_value.val <
                            input.property_additions_cost.val := by scalar_tac
                        omega
                    apply abc_bind_wp helig_wp; intro eligible_property_base helig
                    apply abc_bind_wp
                      (abc_mul_u128_wide_wp eligible_property_base input.property_advance_num)
                    intro prop_num_w hprop_w
                    apply abc_bind_wp
                      (reduce_u256_over_u128_spec prop_num_w input.property_advance_den)
                    intro o ho
                    cases o with
                    | none => rw [WP.spec_ok]; exact hvalid
                    | some p =>
                      rcases p with ⟨prop_num, prop_den⟩
                      rcases ho with ⟨_, hprop_den, hprop_cop, hprop_cross⟩
                      have hprop : 0 < prop_den.val ∧ Nat.Coprime prop_num.val prop_den.val ∧
                          prop_num.val * input.property_advance_den.val =
                            eligible_property_base.val * input.property_advance_num.val *
                              prop_den.val :=
                        ⟨hprop_den, hprop_cop, by rw [hprop_cross, hprop_w]⟩
                      apply abc_bind_wp
                        (non_negative_i128_to_u128_spec input.consolidated_net_earnings)
                      intro o1 ho1
                      cases o1 with
                      | none =>
                        dsimp only at ho1
                        have hneg_earn :
                            input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
                              (input.existing_annual_interest.val : ℤ) *
                                (input.min_coverage_num.val : ℤ) := by
                          have h1 : input.consolidated_net_earnings.val *
                              (input.min_coverage_den.val : ℤ) < 0 :=
                            mul_neg_of_neg_of_pos ho1 (by positivity)
                          have h2 : 0 ≤ (input.existing_annual_interest.val : ℤ) *
                              (input.min_coverage_num.val : ℤ) := by positivity
                          linarith
                        exact abc_mono_wp (abc_dts_and_tail_wp input eligible_property_base prop_num
                          prop_den 0#u128 1#u128 none hvalid helig hprop
                          ⟨by decide, by simp, fun hlt => by omega,
                            fun _ => ⟨by decide, by decide⟩⟩ ho1) hfinish
                      | some e_u128 =>
                        dsimp only at ho1
                        apply abc_bind_wp (abc_mul_u128_wide_wp e_u128 input.min_coverage_den)
                        intro e_scaled he_scaled
                        apply abc_bind_wp
                          (abc_mul_u128_wide_wp input.existing_annual_interest input.min_coverage_num)
                        intro exist_scaled hexist_scaled
                        apply abc_bind_wp (cmp_u256_spec e_scaled exist_scaled)
                        intro ro ⟨_, _, hro_gt⟩
                        apply abc_bind_wp (abc_ratio_ord_eq_wp ro RatioOrdering.Greater)
                        intro b hb
                        cases b with
                        | true =>
                          simp only [↓reduceIte]
                          have hgt : u256Val exist_scaled < u256Val e_scaled :=
                            hro_gt.mp (hb.mp rfl)
                          apply abc_bind_wp (sub_u256_spec e_scaled exist_scaled); intro o2 ho2
                          cases o2 with
                          | none => rw [WP.spec_ok]; exact hvalid
                          | some headroom_w =>
                            dsimp only at ho2
                            apply abc_bind_wp
                              (abc_mul_u256_u128_spec headroom_w input.new_bond_coupon_den)
                            intro cap_num_384 hcap384
                            apply abc_bind_wp
                              (abc_reduce_u384_over_2_factors_spec cap_num_384
                                input.min_coverage_num input.new_bond_coupon_num)
                            intro o3 ho3
                            cases o3 with
                            | none => rw [WP.spec_ok]; exact hvalid
                            | some cap =>
                              rcases ho3 with ⟨_, _, hcap_den, hcap_cop, hcap_cross⟩
                              have hearn_gt :
                                  (input.existing_annual_interest.val : ℤ) *
                                    (input.min_coverage_num.val : ℤ) <
                                    input.consolidated_net_earnings.val *
                                      (input.min_coverage_den.val : ℤ) := by
                                rw [← ho1.1]; exact_mod_cast (by omega :
                                  input.existing_annual_interest.val * input.min_coverage_num.val <
                                    e_u128.val * input.min_coverage_den.val)
                              have hearn_eq :
                                  (cap.num.val : ℤ) * ((input.min_coverage_num.val : ℤ) *
                                      (input.new_bond_coupon_num.val : ℤ)) =
                                    (input.consolidated_net_earnings.val *
                                      (input.min_coverage_den.val : ℤ) -
                                      (input.existing_annual_interest.val : ℤ) *
                                        (input.min_coverage_num.val : ℤ)) *
                                      (input.new_bond_coupon_den.val : ℤ) * (cap.den.val : ℤ) := by
                                have hhead_i : (u256Val headroom_w : ℤ) =
                                    input.consolidated_net_earnings.val *
                                      (input.min_coverage_den.val : ℤ) -
                                      (input.existing_annual_interest.val : ℤ) *
                                        (input.min_coverage_num.val : ℤ) := by
                                  have hnat : u256Val headroom_w +
                                      input.existing_annual_interest.val *
                                        input.min_coverage_num.val =
                                      e_u128.val * input.min_coverage_den.val := by omega
                                  have hint : (u256Val headroom_w : ℤ) +
                                      (input.existing_annual_interest.val : ℤ) *
                                        (input.min_coverage_num.val : ℤ) =
                                      (e_u128.val : ℤ) * (input.min_coverage_den.val : ℤ) := by
                                    exact_mod_cast hnat
                                  rw [ho1.1] at hint; linarith
                                have hcross_i :
                                    (cap.num.val : ℤ) * ((input.min_coverage_num.val : ℤ) *
                                      (input.new_bond_coupon_num.val : ℤ)) =
                                    ((u256Val headroom_w : ℤ) *
                                      (input.new_bond_coupon_den.val : ℤ)) * (cap.den.val : ℤ) := by
                                  rw [hcap384] at hcap_cross
                                  exact_mod_cast hcap_cross
                                rw [hhead_i] at hcross_i; exact hcross_i
                              exact abc_mono_wp (abc_dts_and_tail_wp input eligible_property_base
                                prop_num prop_den cap.num cap.den (some e_u128) hvalid helig hprop
                                ⟨hcap_den, hcap_cop, fun _ => hearn_eq, fun hle => by omega⟩ ho1)
                                hfinish
                        | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          have hle_nat : e_u128.val * input.min_coverage_den.val ≤
                              input.existing_annual_interest.val * input.min_coverage_num.val := by
                            by_contra h
                            have hgt : u256Val exist_scaled < u256Val e_scaled := by omega
                            exact Bool.false_ne_true (hb.mpr (hro_gt.mpr hgt))
                          have hle_int :
                              input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
                                (input.existing_annual_interest.val : ℤ) *
                                  (input.min_coverage_num.val : ℤ) := by
                            rw [← ho1.1]; exact_mod_cast hle_nat
                          exact abc_mono_wp (abc_dts_and_tail_wp input eligible_property_base prop_num
                            prop_den 0#u128 1#u128 (some e_u128) hvalid helig hprop
                            ⟨by decide, by simp, fun hlt => by omega,
                              fun _ => ⟨by decide, by decide⟩⟩ ho1) hfinish

/-- Theorem 2 (Three-Way Binding Minimum Law): `effective_issuance_capacity` is
    bounded above by every individual ceiling and equals the ceiling named by
    `binding_constraint`. -/
theorem additional_bonds_three_way_binding_min_law
    (input : KernelAdditionalBondsInput) (a : KernelAdditionalBondsAudit)
    (hspec : AdditionalBondsAuditSpec input a) :
    a.effective_issuance_capacity.num.val * a.property_additions_capacity.den.val ≤
      a.property_additions_capacity.num.val * a.effective_issuance_capacity.den.val ∧
    a.effective_issuance_capacity.num.val * a.earnings_coverage_capacity.den.val ≤
      a.earnings_coverage_capacity.num.val * a.effective_issuance_capacity.den.val ∧
    a.effective_issuance_capacity.num.val * a.debt_to_stock_capacity.den.val ≤
      a.debt_to_stock_capacity.num.val * a.effective_issuance_capacity.den.val ∧
    (match a.binding_constraint with
      | AdditionalBondsConstraint.PropertyAdditions =>
          a.effective_issuance_capacity = a.property_additions_capacity
      | AdditionalBondsConstraint.EarningsCoverage =>
          a.effective_issuance_capacity = a.earnings_coverage_capacity
      | AdditionalBondsConstraint.DebtToStockRatio =>
          a.effective_issuance_capacity = a.debt_to_stock_capacity) := by
  rcases hspec with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hlep, hlee, hled, hbind, _⟩
  refine ⟨hlep, hlee, hled, ?_⟩
  cases hbc : a.binding_constraint with
  | PropertyAdditions => rw [hbc] at hbind; exact hbind.1
  | EarningsCoverage => rw [hbc] at hbind; exact hbind.1
  | DebtToStockRatio => rw [hbc] at hbind; exact hbind.1

/-- Theorem 3 (Soundness and Sharpness Law): `proposed_issuance_permitted` holds
    iff all three individual covenants pass; whenever `proposed_new_bonds > 0`,
    it holds iff `proposed_new_bonds ≤ effective_issuance_capacity`. -/
theorem additional_bonds_soundness_and_sharpness_law
    (input : KernelAdditionalBondsInput) (a : KernelAdditionalBondsAudit)
    (hspec : AdditionalBondsAuditSpec input a) :
    (a.proposed_issuance_permitted = true ↔
      a.proposed_passes_property_test = true ∧
      a.proposed_passes_earnings_test = true ∧
      a.proposed_passes_debt_to_stock_test = true) ∧
    (0 < input.proposed_new_bonds.val →
      (a.proposed_issuance_permitted = true ↔
        input.proposed_new_bonds.val * a.effective_issuance_capacity.den.val ≤
          a.effective_issuance_capacity.num.val)) := by
  rcases hspec with ⟨hcnum, hcden, _, _, hmden, hmle, _, hdden, _, hprop_den, _, _,
    hearn_den, _, hearn_gt, hearn_le, hdts_den, _, hdts_lt, hdts_ge,
    heff_den, _, hlep, hlee, hled, hbind,
    hpf_debt, hpf_den, _, hpf_id, _, hp_prop, hp_earn, hp_dts, hp_perm, _⟩
  refine ⟨hp_perm, ?_⟩
  intro hpos
  have hmnum_pos : 0 < input.min_coverage_num.val := by omega
  have hearn_iff :
      a.proposed_passes_earnings_test = true ↔
        input.proposed_new_bonds.val * a.earnings_coverage_capacity.den.val ≤
          a.earnings_coverage_capacity.num.val := by
    rw [hp_earn]
    have hpf_i : (a.pro_forma_annual_interest.num.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) =
        ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
          (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
          (a.pro_forma_annual_interest.den.val : ℤ) := by exact_mod_cast hpf_id
    constructor
    · intro ⟨hge0, hcov⟩
      -- Multiplying hcov by cden > 0 and substituting hpf_i gives
      -- (exist * cden + prop * cnum) * mnum <= earn * mden * cden.
      have hmul :
          ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
            (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
            (input.min_coverage_num.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ) ≤
          input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
            (input.new_bond_coupon_den.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ) := by
        have h1 := mul_le_mul_of_nonneg_right hcov
          (by positivity : (0 : ℤ) ≤ input.new_bond_coupon_den.val)
        have hL :
            ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
              (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
              (input.min_coverage_num.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ) =
            (a.pro_forma_annual_interest.num.val : ℤ) * (input.min_coverage_num.val : ℤ) *
              (input.new_bond_coupon_den.val : ℤ) := by
          calc ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
                  (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
                (input.min_coverage_num.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ)
              = (((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
                  (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
                  (a.pro_forma_annual_interest.den.val : ℤ)) * (input.min_coverage_num.val : ℤ) := by
                    ring
            _ = ((a.pro_forma_annual_interest.num.val : ℤ) * (input.new_bond_coupon_den.val : ℤ)) *
                  (input.min_coverage_num.val : ℤ) := by rw [← hpf_i]
            _ = _ := by ring
        rw [hL]; linarith
      have hlin :
          ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
            (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
            (input.min_coverage_num.val : ℤ) ≤
          input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
            (input.new_bond_coupon_den.val : ℤ) := by
        exact le_of_mul_le_mul_right hmul (by positivity)
      have hstr :
          (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) <
            input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) := by
        have hpos_term : 0 < (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ) *
            (input.min_coverage_num.val : ℤ) := by positivity
        have hlt_mul :
            ((input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
              (input.new_bond_coupon_den.val : ℤ) <
            (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ)) *
              (input.new_bond_coupon_den.val : ℤ) := by linarith
        exact lt_of_mul_lt_mul_right hlt_mul (by positivity)
      have heq := hearn_gt hstr
      have hbound_i :
          (input.proposed_new_bonds.val : ℤ) * (a.earnings_coverage_capacity.den.val : ℤ) *
            ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) ≤
          (a.earnings_coverage_capacity.num.val : ℤ) *
            ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) := by
        rw [heq]
        have hsub :
            (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ) *
              (input.min_coverage_num.val : ℤ) ≤
            (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
              (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
              (input.new_bond_coupon_den.val : ℤ) := by linarith
        have hmul2 := mul_le_mul_of_nonneg_right hsub
          (by positivity : (0 : ℤ) ≤ (a.earnings_coverage_capacity.den.val : ℤ))
        linarith
      have hle_i :
          (input.proposed_new_bonds.val : ℤ) * (a.earnings_coverage_capacity.den.val : ℤ) ≤
            (a.earnings_coverage_capacity.num.val : ℤ) :=
        le_of_mul_le_mul_right hbound_i (by positivity)
      exact_mod_cast hle_i
    · intro hle_cap
      have hstr :
          (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) <
            input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) := by
        by_contra hnot
        have ⟨hz, _⟩ := hearn_le (by linarith)
        rw [hz] at hle_cap
        have : 0 < input.proposed_new_bonds.val * a.earnings_coverage_capacity.den.val :=
          Nat.mul_pos hpos hearn_den
        omega
      have hge0 : 0 ≤ input.consolidated_net_earnings.val := by
        have hnn : 0 ≤ (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) := by
          positivity
        have hprod_pos : 0 < input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) :=
          lt_of_le_of_lt hnn hstr
        have hden_pos : (0 : ℤ) < (input.min_coverage_den.val : ℤ) := by exact_mod_cast hmden
        exact le_of_lt (pos_of_mul_pos_left hprod_pos (le_of_lt hden_pos))
      refine ⟨hge0, ?_⟩
      have heq := hearn_gt hstr
      have hle_i :
          (input.proposed_new_bonds.val : ℤ) * (a.earnings_coverage_capacity.den.val : ℤ) ≤
            (a.earnings_coverage_capacity.num.val : ℤ) := by exact_mod_cast hle_cap
      have hstep :
          (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ) *
            (input.min_coverage_num.val : ℤ) ≤
          (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
            (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) := by
        have h1 : (input.proposed_new_bonds.val : ℤ) * (a.earnings_coverage_capacity.den.val : ℤ) *
            ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) ≤
            (a.earnings_coverage_capacity.num.val : ℤ) *
              ((input.min_coverage_num.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) :=
          mul_le_mul_of_nonneg_right hle_i (by positivity)
        rw [heq] at h1
        have h2 :
            ((input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ) *
              (input.min_coverage_num.val : ℤ)) * (a.earnings_coverage_capacity.den.val : ℤ) ≤
            ((input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) -
              (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
              (input.new_bond_coupon_den.val : ℤ)) * (a.earnings_coverage_capacity.den.val : ℤ) := by
          linarith [h1]
        exact le_of_mul_le_mul_right h2 (by positivity)
      have hfinal :
          ((a.pro_forma_annual_interest.num.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) ≤
          (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) *
            (a.pro_forma_annual_interest.den.val : ℤ)) * (input.new_bond_coupon_den.val : ℤ) := by
        have hL : ((a.pro_forma_annual_interest.num.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) =
            ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
              (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
              (input.min_coverage_num.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ) := by
          calc ((a.pro_forma_annual_interest.num.val : ℤ) * (input.min_coverage_num.val : ℤ)) *
                (input.new_bond_coupon_den.val : ℤ)
              = ((a.pro_forma_annual_interest.num.val : ℤ) * (input.new_bond_coupon_den.val : ℤ)) *
                (input.min_coverage_num.val : ℤ) := by ring
            _ = _ := by rw [hpf_i]; ring
        have hstep2 :
            ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
              (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
              (input.min_coverage_num.val : ℤ) ≤
            (input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ)) *
              (input.new_bond_coupon_den.val : ℤ) := by linarith [hstep]
        have hmul2 := mul_le_mul_of_nonneg_right hstep2
          (by positivity : (0 : ℤ) ≤ (a.pro_forma_annual_interest.den.val : ℤ))
        rw [hL]; linarith [hmul2]
      exact le_of_mul_le_mul_right hfinal (by positivity)
  have hdts_iff :
      a.proposed_passes_debt_to_stock_test = true ↔
        input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val ≤
          a.debt_to_stock_capacity.num.val := by
    rw [hp_dts, hpf_debt]
    constructor
    · intro hle
      rw [Nat.add_mul] at hle
      have hlt : input.existing_funded_debt.val * input.max_debt_to_stock_den.val <
          input.capital_stock_base.val * input.max_debt_to_stock_num.val := by
        have hpos_m : 0 < input.proposed_new_bonds.val * input.max_debt_to_stock_den.val :=
          Nat.mul_pos hpos hdden
        omega
      have heq := hdts_lt hlt
      have : input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val *
          input.max_debt_to_stock_den.val ≤
          a.debt_to_stock_capacity.num.val * input.max_debt_to_stock_den.val := by
        rw [heq]
        have hsub : input.proposed_new_bonds.val * input.max_debt_to_stock_den.val ≤
            input.capital_stock_base.val * input.max_debt_to_stock_num.val -
              input.existing_funded_debt.val * input.max_debt_to_stock_den.val := by
          omega
        calc input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val *
              input.max_debt_to_stock_den.val
            = (input.proposed_new_bonds.val * input.max_debt_to_stock_den.val) *
              a.debt_to_stock_capacity.den.val := by ring
          _ ≤ (input.capital_stock_base.val * input.max_debt_to_stock_num.val -
                input.existing_funded_debt.val * input.max_debt_to_stock_den.val) *
                a.debt_to_stock_capacity.den.val := Nat.mul_le_mul_right _ hsub
      exact Nat.le_of_mul_le_mul_right this hdden
    · intro hle_cap
      have hlt : input.existing_funded_debt.val * input.max_debt_to_stock_den.val <
          input.capital_stock_base.val * input.max_debt_to_stock_num.val := by
        by_contra hnot
        have ⟨hz, _⟩ := hdts_ge (by omega)
        rw [hz] at hle_cap
        have : 0 < input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val :=
          Nat.mul_pos hpos hdts_den
        omega
      have heq := hdts_lt hlt
      have h1 :
          (input.proposed_new_bonds.val * input.max_debt_to_stock_den.val) *
            a.debt_to_stock_capacity.den.val ≤
          (input.capital_stock_base.val * input.max_debt_to_stock_num.val -
            input.existing_funded_debt.val * input.max_debt_to_stock_den.val) *
            a.debt_to_stock_capacity.den.val := by
        rw [← heq]
        calc (input.proposed_new_bonds.val * input.max_debt_to_stock_den.val) *
              a.debt_to_stock_capacity.den.val
            = (input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val) *
              input.max_debt_to_stock_den.val := by ring
          _ ≤ a.debt_to_stock_capacity.num.val * input.max_debt_to_stock_den.val :=
              Nat.mul_le_mul_right _ hle_cap
      have h2 := Nat.le_of_mul_le_mul_right h1 hdts_den
      rw [Nat.add_mul]
      omega
  rw [hp_perm, hp_prop, hearn_iff, hdts_iff]
  constructor
  · intro ⟨h1, h2, h3⟩
    cases hbc : a.binding_constraint with
    | PropertyAdditions => rw [hbc] at hbind; rw [hbind.1]; exact h1
    | EarningsCoverage => rw [hbc] at hbind; rw [hbind.1]; exact h2
    | DebtToStockRatio => rw [hbc] at hbind; rw [hbind.1]; exact h3
  · intro heff
    refine ⟨?_, ?_, ?_⟩
    · have : (input.proposed_new_bonds.val * a.property_additions_capacity.den.val) *
          a.effective_issuance_capacity.den.val ≤
          a.property_additions_capacity.num.val * a.effective_issuance_capacity.den.val := by
        calc (input.proposed_new_bonds.val * a.property_additions_capacity.den.val) *
              a.effective_issuance_capacity.den.val
            = (input.proposed_new_bonds.val * a.effective_issuance_capacity.den.val) *
              a.property_additions_capacity.den.val := by ring
          _ ≤ a.effective_issuance_capacity.num.val * a.property_additions_capacity.den.val :=
              Nat.mul_le_mul_right _ heff
          _ ≤ a.property_additions_capacity.num.val * a.effective_issuance_capacity.den.val := hlep
      exact Nat.le_of_mul_le_mul_right this heff_den
    · have : (input.proposed_new_bonds.val * a.earnings_coverage_capacity.den.val) *
          a.effective_issuance_capacity.den.val ≤
          a.earnings_coverage_capacity.num.val * a.effective_issuance_capacity.den.val := by
        calc (input.proposed_new_bonds.val * a.earnings_coverage_capacity.den.val) *
              a.effective_issuance_capacity.den.val
            = (input.proposed_new_bonds.val * a.effective_issuance_capacity.den.val) *
              a.earnings_coverage_capacity.den.val := by ring
          _ ≤ a.effective_issuance_capacity.num.val * a.earnings_coverage_capacity.den.val :=
              Nat.mul_le_mul_right _ heff
          _ ≤ a.earnings_coverage_capacity.num.val * a.effective_issuance_capacity.den.val := hlee
      exact Nat.le_of_mul_le_mul_right this heff_den
    · have : (input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val) *
          a.effective_issuance_capacity.den.val ≤
          a.debt_to_stock_capacity.num.val * a.effective_issuance_capacity.den.val := by
        calc (input.proposed_new_bonds.val * a.debt_to_stock_capacity.den.val) *
              a.effective_issuance_capacity.den.val
            = (input.proposed_new_bonds.val * a.effective_issuance_capacity.den.val) *
              a.debt_to_stock_capacity.den.val := by ring
          _ ≤ a.effective_issuance_capacity.num.val * a.debt_to_stock_capacity.den.val :=
              Nat.mul_le_mul_right _ heff
          _ ≤ a.debt_to_stock_capacity.num.val * a.effective_issuance_capacity.den.val := hled
      exact Nat.le_of_mul_le_mul_right this heff_den

/-- Theorem 4 (Pro-Forma Coverage Compression Law): issuing positive new bonds
    at a positive coupon strictly compresses positive interest coverage relative
    to existing coverage `consolidated_net_earnings / existing_annual_interest`. -/
theorem additional_bonds_pro_forma_coverage_compression_law
    (input : KernelAdditionalBondsInput) (a : KernelAdditionalBondsAudit)
    (hspec : AdditionalBondsAuditSpec input a)
    (hearn_pos : 0 < input.consolidated_net_earnings.val)
    (hexist_pos : 0 < input.existing_annual_interest.val)
    (hprop_pos : 0 < input.proposed_new_bonds.val) :
    ∃ cov, a.pro_forma_interest_coverage = some cov ∧
      cov.num.val * (input.existing_annual_interest.val : ℤ) <
        input.consolidated_net_earnings.val * (cov.den.val : ℤ) := by
  rcases hspec with ⟨hcnum, hcden, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hpf_den, _, hpf_id, hcov, _⟩
  have hpf_pos : 0 < a.pro_forma_annual_interest.num.val := by
    by_contra h0
    have hnum0 : a.pro_forma_annual_interest.num.val = 0 := by omega
    rw [hnum0, zero_mul] at hpf_id
    have hrhs_pos : 0 < (input.existing_annual_interest.val * input.new_bond_coupon_den.val +
        input.proposed_new_bonds.val * input.new_bond_coupon_num.val) *
        a.pro_forma_annual_interest.den.val :=
      Nat.mul_pos (by nlinarith) hpf_den
    omega
  cases hcov_eq : a.pro_forma_interest_coverage with
  | none =>
    rw [hcov_eq] at hcov
    omega
  | some cov =>
    rw [hcov_eq] at hcov
    rcases hcov with ⟨_, hcov_den, _, hcov_id⟩
    refine ⟨cov, rfl, ?_⟩
    have hpf_gt :
        (input.existing_annual_interest.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ) <
          (a.pro_forma_annual_interest.num.val : ℤ) := by
      have hpf_i :
          (a.pro_forma_annual_interest.num.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) =
          ((input.existing_annual_interest.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) +
            (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ)) *
            (a.pro_forma_annual_interest.den.val : ℤ) := by exact_mod_cast hpf_id
      have hpos_add : 0 < (input.proposed_new_bonds.val : ℤ) * (input.new_bond_coupon_num.val : ℤ) *
          (a.pro_forma_annual_interest.den.val : ℤ) := by positivity
      have hmul_gt :
          ((input.existing_annual_interest.val : ℤ) * (a.pro_forma_annual_interest.den.val : ℤ)) *
            (input.new_bond_coupon_den.val : ℤ) <
          (a.pro_forma_annual_interest.num.val : ℤ) * (input.new_bond_coupon_den.val : ℤ) := by
        rw [hpf_i]; linarith
      exact lt_of_mul_lt_mul_right hmul_gt (by positivity)
    have hcov_pos : 0 < cov.num.val := by
      have hrhs : 0 < input.consolidated_net_earnings.val *
          (a.pro_forma_annual_interest.den.val : ℤ) * (cov.den.val : ℤ) := by positivity
      have hmul : 0 * (a.pro_forma_annual_interest.num.val : ℤ) <
          cov.num.val * (a.pro_forma_annual_interest.num.val : ℤ) := by
        rw [zero_mul, hcov_id]; exact hrhs
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hmul :
        (cov.num.val * (input.existing_annual_interest.val : ℤ)) *
          (a.pro_forma_annual_interest.den.val : ℤ) <
        (input.consolidated_net_earnings.val * (cov.den.val : ℤ)) *
          (a.pro_forma_annual_interest.den.val : ℤ) := by
      calc (cov.num.val * (input.existing_annual_interest.val : ℤ)) *
            (a.pro_forma_annual_interest.den.val : ℤ)
          = cov.num.val * ((input.existing_annual_interest.val : ℤ) *
            (a.pro_forma_annual_interest.den.val : ℤ)) := by ring
        _ < cov.num.val * (a.pro_forma_annual_interest.num.val : ℤ) :=
            mul_lt_mul_of_pos_left hpf_gt hcov_pos
        _ = (input.consolidated_net_earnings.val * (cov.den.val : ℤ)) *
            (a.pro_forma_annual_interest.den.val : ℤ) := by linarith
    exact lt_of_mul_lt_mul_right hmul (by positivity)

private theorem abc_coprime_rat_eq {a b : RationalU128}
    (ha_den : 0 < a.den.val) (hb_den : 0 < b.den.val)
    (ha_cop : Nat.Coprime a.num.val a.den.val) (hb_cop : Nat.Coprime b.num.val b.den.val)
    (hcross : a.num.val * b.den.val = b.num.val * a.den.val) :
    a = b := by
  have hdvd1 : a.den.val ∣ b.den.val := by
    have : a.den.val ∣ a.num.val * b.den.val := ⟨b.num.val, by linarith⟩
    exact ha_cop.symm.dvd_of_dvd_mul_left this
  have hdvd2 : b.den.val ∣ a.den.val := by
    have : b.den.val ∣ b.num.val * a.den.val := ⟨a.num.val, by linarith⟩
    exact hb_cop.symm.dvd_of_dvd_mul_left this
  have hden_eq : a.den.val = b.den.val := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : a.num.val = b.num.val := by
    rw [hden_eq] at hcross
    exact Nat.eq_of_mul_eq_mul_right hb_den hcross
  cases a; cases b
  congr <;> scalar_tac

/-- Theorem 5 (Pere Marquette Lower-of-Cost-or-Fair-Value Invariance): changing
    `property_additions_cost` or `property_additions_fair_value` while preserving
    `min(cost, fair_value)` leaves `eligible_property_base`,
    `property_additions_capacity`, `effective_issuance_capacity`,
    `binding_constraint`, and `proposed_issuance_permitted` strictly invariant. -/
theorem additional_bonds_pere_marquette_lower_of_cost_or_fv_law
    (input1 input2 : KernelAdditionalBondsInput) (a1 a2 : KernelAdditionalBondsAudit)
    (h1 : AdditionalBondsAuditSpec input1 a1) (h2 : AdditionalBondsAuditSpec input2 a2)
    (hmin : min input1.property_additions_cost.val input1.property_additions_fair_value.val =
      min input2.property_additions_cost.val input2.property_additions_fair_value.val)
    (hother :
      input1.consolidated_net_earnings = input2.consolidated_net_earnings ∧
      input1.existing_funded_debt = input2.existing_funded_debt ∧
      input1.existing_annual_interest = input2.existing_annual_interest ∧
      input1.capital_stock_base = input2.capital_stock_base ∧
      input1.new_bond_coupon_num = input2.new_bond_coupon_num ∧
      input1.new_bond_coupon_den = input2.new_bond_coupon_den ∧
      input1.property_advance_num = input2.property_advance_num ∧
      input1.property_advance_den = input2.property_advance_den ∧
      input1.min_coverage_num = input2.min_coverage_num ∧
      input1.min_coverage_den = input2.min_coverage_den ∧
      input1.max_debt_to_stock_num = input2.max_debt_to_stock_num ∧
      input1.max_debt_to_stock_den = input2.max_debt_to_stock_den ∧
      input1.proposed_new_bonds = input2.proposed_new_bonds) :
    a1.eligible_property_base = a2.eligible_property_base ∧
    a1.property_additions_capacity = a2.property_additions_capacity ∧
    a1.effective_issuance_capacity = a2.effective_issuance_capacity ∧
    a1.binding_constraint = a2.binding_constraint ∧
    a1.proposed_issuance_permitted = a2.proposed_issuance_permitted := by
  rcases hother with ⟨hearn_eq, hdebt_eq, hint_eq, hstock_eq, hcnum_eq, hcden_eq,
    hpnum_eq, hpden_eq, hmnum_eq, hmden_eq, hdnum_eq, hdden_eq, hprop_eq⟩
  rcases h1 with ⟨hcnum1, hcden1, hpnum1, hpden1, hmden1, hmle1, hdnum1, hdden1,
    helig1, hpden_pos1, hpcop1, hpcross1, heden1, hecop1, hegt1, hele1,
    hdd1, hdcop1, hdlt1, hdge1, heff_d1, heff_c1, _, _, _, hbind1,
    hpfd1, hpfi_d1, hpfi_c1, hpfi_id1, _, hpp1, hpe1, hpd1, hperm1, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _,
    helig2, hpden_pos2, hpcop2, hpcross2, heden2, hecop2, hegt2, hele2,
    hdd2, hdcop2, hdlt2, hdge2, heff_d2, heff_c2, _, _, _, hbind2,
    hpfd2, hpfi_d2, hpfi_c2, hpfi_id2, _, hpp2, hpe2, hpd2, hperm2, _⟩
  have helig_eq : a1.eligible_property_base = a2.eligible_property_base := by
    have : a1.eligible_property_base.val = a2.eligible_property_base.val := by
      rw [helig1, helig2, hmin]
    scalar_tac
  have hpden_pos_in : 0 < input1.property_advance_den.val := by omega
  have hprop_cap_eq : a1.property_additions_capacity = a2.property_additions_capacity := by
    apply abc_coprime_rat_eq hpden_pos1 hpden_pos2 hpcop1 hpcop2
    have hmul : (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
        input1.property_advance_den.val =
        (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
        input1.property_advance_den.val := by
      calc (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
            input1.property_advance_den.val
          = (a1.property_additions_capacity.num.val * input1.property_advance_den.val) *
            a2.property_additions_capacity.den.val := by ring
        _ = (a1.eligible_property_base.val * input1.property_advance_num.val *
            a1.property_additions_capacity.den.val) * a2.property_additions_capacity.den.val := by
              rw [hpcross1]
        _ = (a2.eligible_property_base.val * input2.property_advance_num.val *
            a2.property_additions_capacity.den.val) * a1.property_additions_capacity.den.val := by
              rw [helig_eq, hpnum_eq]; ring
        _ = (a2.property_additions_capacity.num.val * input2.property_advance_den.val) *
            a1.property_additions_capacity.den.val := by rw [← hpcross2]
        _ = (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
            input1.property_advance_den.val := by rw [← hpden_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hpden_pos_in hmul
  have hearn_cap_eq : a1.earnings_coverage_capacity = a2.earnings_coverage_capacity := by
    apply abc_coprime_rat_eq heden1 heden2 hecop1 hecop2
    by_cases hstr :
        (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) <
          input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ)
    · have hstr2 :
          (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ) <
            input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) := by
        rw [← hint_eq, ← hmnum_eq, ← hearn_eq, ← hmden_eq]; exact hstr
      have e1 := hegt1 hstr
      have e2 := hegt2 hstr2
      have hmnum_pos : 0 < input1.min_coverage_num.val := by omega
      have hmul :
          ((a1.earnings_coverage_capacity.num.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) =
          ((a2.earnings_coverage_capacity.num.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) := by
        calc ((a1.earnings_coverage_capacity.num.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ))
            = ((a1.earnings_coverage_capacity.num.val : ℤ) *
                ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ))) *
              (a2.earnings_coverage_capacity.den.val : ℤ) := by ring
          _ = ((input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
                (input1.new_bond_coupon_den.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
              (a2.earnings_coverage_capacity.den.val : ℤ) := by rw [e1]
          _ = ((input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) -
                (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ)) *
                (input2.new_bond_coupon_den.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
              (a1.earnings_coverage_capacity.den.val : ℤ) := by
                rw [hearn_eq, hmden_eq, hint_eq, hmnum_eq, hcden_eq]; ring
          _ = ((a2.earnings_coverage_capacity.num.val : ℤ) *
                ((input2.min_coverage_num.val : ℤ) * (input2.new_bond_coupon_num.val : ℤ))) *
              (a1.earnings_coverage_capacity.den.val : ℤ) := by rw [← e2]
          _ = ((a2.earnings_coverage_capacity.num.val : ℤ) *
                (a1.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) := by
                rw [← hmnum_eq, ← hcnum_eq]; ring
      have hne : ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) ≠ 0 := by
        positivity
      exact_mod_cast mul_right_cancel₀ hne hmul
    · have hle1 : input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) ≤
          (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) := by
        linarith
      have hle2 : input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) ≤
          (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ) := by
        rw [← hearn_eq, ← hmden_eq, ← hint_eq, ← hmnum_eq]; exact hle1
      rw [(hele1 hle1).1, (hele2 hle2).1]; simp
  have hdts_cap_eq : a1.debt_to_stock_capacity = a2.debt_to_stock_capacity := by
    apply abc_coprime_rat_eq hdd1 hdd2 hdcop1 hdcop2
    by_cases hlt :
        input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val <
          input1.capital_stock_base.val * input1.max_debt_to_stock_num.val
    · have hlt2 :
          input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val <
            input2.capital_stock_base.val * input2.max_debt_to_stock_num.val := by
        rw [← hdebt_eq, ← hdden_eq, ← hstock_eq, ← hdnum_eq]; exact hlt
      have d1 := hdlt1 hlt
      have d2 := hdlt2 hlt2
      have hmul :
          (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val =
          (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val := by
        calc (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val
            = (a1.debt_to_stock_capacity.num.val * input1.max_debt_to_stock_den.val) *
              a2.debt_to_stock_capacity.den.val := by ring
          _ = ((input1.capital_stock_base.val * input1.max_debt_to_stock_num.val -
                input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val) *
                a1.debt_to_stock_capacity.den.val) * a2.debt_to_stock_capacity.den.val := by
                  rw [d1]
          _ = ((input2.capital_stock_base.val * input2.max_debt_to_stock_num.val -
                input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val) *
                a2.debt_to_stock_capacity.den.val) * a1.debt_to_stock_capacity.den.val := by
                  rw [hstock_eq, hdnum_eq, hdebt_eq, hdden_eq]; ring
          _ = (a2.debt_to_stock_capacity.num.val * input2.max_debt_to_stock_den.val) *
              a1.debt_to_stock_capacity.den.val := by rw [← d2]
          _ = (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val := by rw [← hdden_eq]; ring
      exact Nat.eq_of_mul_eq_mul_right hdden1 hmul
    · have hge1 : input1.capital_stock_base.val * input1.max_debt_to_stock_num.val ≤
          input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val := by omega
      have hge2 : input2.capital_stock_base.val * input2.max_debt_to_stock_num.val ≤
          input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val := by
        rw [← hstock_eq, ← hdnum_eq, ← hdebt_eq, ← hdden_eq]; exact hge1
      rw [(hdge1 hge1).1, (hdge2 hge2).1]; simp
  have hbind_eq : a1.binding_constraint = a2.binding_constraint ∧
      a1.effective_issuance_capacity = a2.effective_issuance_capacity := by
    rw [hprop_cap_eq, hearn_cap_eq, hdts_cap_eq] at hbind1
    cases hb1 : a1.binding_constraint <;> cases hb2 : a2.binding_constraint
    · rw [hb1] at hbind1; rw [hb2] at hbind2; exact ⟨rfl, by rw [hbind1.1, hbind2.1]⟩
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; exact ⟨rfl, by rw [hbind1.1, hbind2.1]⟩
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; omega
    · rw [hb1] at hbind1; rw [hb2] at hbind2; exact ⟨rfl, by rw [hbind1.1, hbind2.1]⟩
  have hpfi_eq : a1.pro_forma_annual_interest = a2.pro_forma_annual_interest := by
    apply abc_coprime_rat_eq hpfi_d1 hpfi_d2 hpfi_c1 hpfi_c2
    have hmul :
        (a1.pro_forma_annual_interest.num.val * a2.pro_forma_annual_interest.den.val) *
          input1.new_bond_coupon_den.val =
        (a2.pro_forma_annual_interest.num.val * a1.pro_forma_annual_interest.den.val) *
          input1.new_bond_coupon_den.val := by
      calc (a1.pro_forma_annual_interest.num.val * a2.pro_forma_annual_interest.den.val) *
            input1.new_bond_coupon_den.val
          = (a1.pro_forma_annual_interest.num.val * input1.new_bond_coupon_den.val) *
            a2.pro_forma_annual_interest.den.val := by ring
        _ = ((input1.existing_annual_interest.val * input1.new_bond_coupon_den.val +
              input1.proposed_new_bonds.val * input1.new_bond_coupon_num.val) *
              a1.pro_forma_annual_interest.den.val) * a2.pro_forma_annual_interest.den.val := by
                rw [hpfi_id1]
        _ = ((input2.existing_annual_interest.val * input2.new_bond_coupon_den.val +
              input2.proposed_new_bonds.val * input2.new_bond_coupon_num.val) *
              a2.pro_forma_annual_interest.den.val) * a1.pro_forma_annual_interest.den.val := by
                rw [hint_eq, hcden_eq, hprop_eq, hcnum_eq]; ring
        _ = (a2.pro_forma_annual_interest.num.val * input2.new_bond_coupon_den.val) *
            a1.pro_forma_annual_interest.den.val := by rw [← hpfi_id2]
        _ = (a2.pro_forma_annual_interest.num.val * a1.pro_forma_annual_interest.den.val) *
            input1.new_bond_coupon_den.val := by rw [← hcden_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hcden1 hmul
  have hperm_eq : a1.proposed_issuance_permitted = a2.proposed_issuance_permitted := by
    apply Bool.eq_iff_iff.mpr
    rw [hperm1, hperm2, hpp1, hpp2, hpe1, hpe2, hpd1, hpd2,
      hprop_cap_eq, hpfi_eq, hearn_eq, hmnum_eq, hmden_eq,
      hpfd1, hpfd2, hdebt_eq, hdden_eq, hstock_eq, hdnum_eq, hprop_eq]
  exact ⟨helig_eq, hprop_cap_eq, hbind_eq.2, hbind_eq.1, hperm_eq⟩

/-- Theorem 6 (Zero-Capacity Block Law): whenever eligible property is zero,
    earnings fail to exceed the minimum-coverage interest floor, or existing debt
    already meets/exceeds the debt-to-stock ceiling, `effective_issuance_capacity`
    is zero, `issuance_completely_blocked = true`, and any positive
    `proposed_new_bonds` is rejected. -/
theorem additional_bonds_zero_capacity_block_law
    (input : KernelAdditionalBondsInput) (a : KernelAdditionalBondsAudit)
    (hspec : AdditionalBondsAuditSpec input a)
    (hzero :
      min input.property_additions_cost.val input.property_additions_fair_value.val = 0 ∨
      input.consolidated_net_earnings.val * (input.min_coverage_den.val : ℤ) ≤
        (input.existing_annual_interest.val : ℤ) * (input.min_coverage_num.val : ℤ) ∨
      input.capital_stock_base.val * input.max_debt_to_stock_num.val ≤
        input.existing_funded_debt.val * input.max_debt_to_stock_den.val) :
    a.effective_issuance_capacity.num.val = 0 ∧
    a.issuance_completely_blocked = true ∧
    (0 < input.proposed_new_bonds.val → a.proposed_issuance_permitted = false) := by
  have hsharp := (additional_bonds_soundness_and_sharpness_law input a hspec).2
  rcases hspec with ⟨_, _, _, hpden, _, _, _, _, helig, hpd, _, hpcross,
    hed, _, _, hele, hdd, _, _, hdge, heffd, _, hlep, hlee, hled, _, _, _, _, _, _, _, _, _, _,
    hblocked⟩
  have heff0 : a.effective_issuance_capacity.num.val = 0 := by
    rcases hzero with hmin0 | hearn0 | hdts0
    · have hprop0 : a.property_additions_capacity.num.val = 0 := by
        rw [helig, hmin0] at hpcross
        have hpden_pos : 0 < input.property_advance_den.val := by omega
        have : a.property_additions_capacity.num.val * input.property_advance_den.val = 0 := by
          simpa using hpcross
        rcases Nat.mul_eq_zero.mp this with h | h
        · exact h
        · omega
      rw [hprop0, zero_mul] at hlep
      have : a.effective_issuance_capacity.num.val * a.property_additions_capacity.den.val = 0 := by
        omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    · have he0 : a.earnings_coverage_capacity.num.val = 0 := (hele hearn0).1
      rw [he0, zero_mul] at hlee
      have : a.effective_issuance_capacity.num.val * a.earnings_coverage_capacity.den.val = 0 := by
        omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    · have hd0 : a.debt_to_stock_capacity.num.val = 0 := (hdge hdts0).1
      rw [hd0, zero_mul] at hled
      have : a.effective_issuance_capacity.num.val * a.debt_to_stock_capacity.den.val = 0 := by
        omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
  refine ⟨heff0, hblocked.mpr heff0, ?_⟩
  intro hpos
  cases hperm : a.proposed_issuance_permitted with
  | false => rfl
  | true =>
    have hle := (hsharp hpos).mp hperm
    rw [heff0] at hle
    have : 0 < input.proposed_new_bonds.val * a.effective_issuance_capacity.den.val :=
      Nat.mul_pos hpos heffd
    omega

/-- Theorem 7 (Coupon Inverse Scaling Law): raising `new_bond_coupon` strictly
    reduces `earnings_coverage_capacity` whenever earnings coverage headroom is
    positive, while leaving `property_additions_capacity` and
    `debt_to_stock_capacity` invariant. -/
theorem additional_bonds_coupon_inverse_scaling_law
    (input1 input2 : KernelAdditionalBondsInput) (a1 a2 : KernelAdditionalBondsAudit)
    (h1 : AdditionalBondsAuditSpec input1 a1) (h2 : AdditionalBondsAuditSpec input2 a2)
    (hheadroom :
      (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) <
        input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ))
    (hcoupon_lt :
      input1.new_bond_coupon_num.val * input2.new_bond_coupon_den.val <
        input2.new_bond_coupon_num.val * input1.new_bond_coupon_den.val)
    (hother :
      input1.consolidated_net_earnings = input2.consolidated_net_earnings ∧
      input1.existing_funded_debt = input2.existing_funded_debt ∧
      input1.existing_annual_interest = input2.existing_annual_interest ∧
      input1.capital_stock_base = input2.capital_stock_base ∧
      input1.property_additions_cost = input2.property_additions_cost ∧
      input1.property_additions_fair_value = input2.property_additions_fair_value ∧
      input1.property_advance_num = input2.property_advance_num ∧
      input1.property_advance_den = input2.property_advance_den ∧
      input1.min_coverage_num = input2.min_coverage_num ∧
      input1.min_coverage_den = input2.min_coverage_den ∧
      input1.max_debt_to_stock_num = input2.max_debt_to_stock_num ∧
      input1.max_debt_to_stock_den = input2.max_debt_to_stock_den) :
    a2.earnings_coverage_capacity.num.val * a1.earnings_coverage_capacity.den.val <
      a1.earnings_coverage_capacity.num.val * a2.earnings_coverage_capacity.den.val ∧
    a1.property_additions_capacity = a2.property_additions_capacity ∧
    a1.debt_to_stock_capacity = a2.debt_to_stock_capacity := by
  rcases hother with ⟨hearn_eq, hdebt_eq, hint_eq, hstock_eq, hcost_eq, hfv_eq,
    hpnum_eq, hpden_eq, hmnum_eq, hmden_eq, hdnum_eq, hdden_eq⟩
  rcases h1 with ⟨hcnum1, hcden1, hpnum1, hpden1, hmden1, hmle1, hdnum1, hdden1,
    helig1, hpden_pos1, hpcop1, hpcross1, heden1, hecop1, hegt1, _,
    hdd1, hdcop1, hdlt1, hdge1, _⟩
  rcases h2 with ⟨hcnum2, hcden2, _, _, _, _, _, _,
    helig2, hpden_pos2, hpcop2, hpcross2, heden2, hecop2, hegt2, _,
    hdd2, hdcop2, hdlt2, hdge2, _⟩
  have hhead2 :
      (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ) <
        input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) := by
    rw [← hint_eq, ← hmnum_eq, ← hearn_eq, ← hmden_eq]; exact hheadroom
  have e1 := hegt1 hheadroom
  have e2 := hegt2 hhead2
  have hmnum_pos : 0 < input1.min_coverage_num.val := by omega
  have hstrict_i :
      (a2.earnings_coverage_capacity.num.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ) <
        (a1.earnings_coverage_capacity.num.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ) := by
    have hD_pos : (0 : ℤ) <
        (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
          (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) := by
      linarith
    have hc_lt_i :
        (input1.new_bond_coupon_num.val : ℤ) * (input2.new_bond_coupon_den.val : ℤ) <
          (input2.new_bond_coupon_num.val : ℤ) * (input1.new_bond_coupon_den.val : ℤ) := by
      exact_mod_cast hcoupon_lt
    have hK_pos : (0 : ℤ) <
        (input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
          (input2.new_bond_coupon_num.val : ℤ) := by positivity
    have hmul :
        ((a2.earnings_coverage_capacity.num.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
          ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
            (input2.new_bond_coupon_num.val : ℤ)) <
        ((a1.earnings_coverage_capacity.num.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
          ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
            (input2.new_bond_coupon_num.val : ℤ)) := by
      have hL :
          ((a2.earnings_coverage_capacity.num.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
              (input2.new_bond_coupon_num.val : ℤ)) =
          (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
            (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
            ((input1.new_bond_coupon_num.val : ℤ) * (input2.new_bond_coupon_den.val : ℤ)) *
            ((a1.earnings_coverage_capacity.den.val : ℤ) *
              (a2.earnings_coverage_capacity.den.val : ℤ)) := by
        have e2' :
            (a2.earnings_coverage_capacity.num.val : ℤ) *
              ((input1.min_coverage_num.val : ℤ) * (input2.new_bond_coupon_num.val : ℤ)) =
            (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
              (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
              (input2.new_bond_coupon_den.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ) := by
          rw [hearn_eq, hmden_eq, hint_eq, hmnum_eq]; exact e2
        calc ((a2.earnings_coverage_capacity.num.val : ℤ) *
                (a1.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
                (input2.new_bond_coupon_num.val : ℤ))
            = ((a2.earnings_coverage_capacity.num.val : ℤ) *
                ((input1.min_coverage_num.val : ℤ) * (input2.new_bond_coupon_num.val : ℤ))) *
              ((input1.new_bond_coupon_num.val : ℤ) *
                (a1.earnings_coverage_capacity.den.val : ℤ)) := by ring
          _ = ((input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
                (input2.new_bond_coupon_den.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.new_bond_coupon_num.val : ℤ) *
                (a1.earnings_coverage_capacity.den.val : ℤ)) := by rw [e2']
          _ = (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
              ((input1.new_bond_coupon_num.val : ℤ) * (input2.new_bond_coupon_den.val : ℤ)) *
              ((a1.earnings_coverage_capacity.den.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) := by ring
      have hR :
          ((a1.earnings_coverage_capacity.num.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
              (input2.new_bond_coupon_num.val : ℤ)) =
          (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
            (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
            ((input2.new_bond_coupon_num.val : ℤ) * (input1.new_bond_coupon_den.val : ℤ)) *
            ((a1.earnings_coverage_capacity.den.val : ℤ) *
              (a2.earnings_coverage_capacity.den.val : ℤ)) := by
        calc ((a1.earnings_coverage_capacity.num.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ) *
                (input2.new_bond_coupon_num.val : ℤ))
            = ((a1.earnings_coverage_capacity.num.val : ℤ) *
                ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ))) *
              ((input2.new_bond_coupon_num.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) := by ring
          _ = ((input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
                (input1.new_bond_coupon_den.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
              ((input2.new_bond_coupon_num.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) := by rw [e1]
          _ = (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
              ((input2.new_bond_coupon_num.val : ℤ) * (input1.new_bond_coupon_den.val : ℤ)) *
              ((a1.earnings_coverage_capacity.den.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) := by ring
      rw [hL, hR]
      have hden_prod : (0 : ℤ) < (a1.earnings_coverage_capacity.den.val : ℤ) *
          (a2.earnings_coverage_capacity.den.val : ℤ) := by positivity
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc_lt_i hD_pos) hden_prod
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hK_pos)
  have hprop_eq : a1.property_additions_capacity = a2.property_additions_capacity := by
    apply abc_coprime_rat_eq hpden_pos1 hpden_pos2 hpcop1 hpcop2
    have helig_eq : a1.eligible_property_base.val = a2.eligible_property_base.val := by
      rw [helig1, helig2, hcost_eq, hfv_eq]
    have hpden_pos_in : 0 < input1.property_advance_den.val := by omega
    have hmul :
        (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
          input1.property_advance_den.val =
        (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
          input1.property_advance_den.val := by
      calc (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
            input1.property_advance_den.val
          = (a1.property_additions_capacity.num.val * input1.property_advance_den.val) *
            a2.property_additions_capacity.den.val := by ring
        _ = (a1.eligible_property_base.val * input1.property_advance_num.val *
            a1.property_additions_capacity.den.val) * a2.property_additions_capacity.den.val := by
              rw [hpcross1]
        _ = (a2.eligible_property_base.val * input2.property_advance_num.val *
            a2.property_additions_capacity.den.val) * a1.property_additions_capacity.den.val := by
              rw [helig_eq, hpnum_eq]; ring
        _ = (a2.property_additions_capacity.num.val * input2.property_advance_den.val) *
            a1.property_additions_capacity.den.val := by rw [← hpcross2]
        _ = (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
            input1.property_advance_den.val := by rw [← hpden_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right hpden_pos_in hmul
  have hdts_eq : a1.debt_to_stock_capacity = a2.debt_to_stock_capacity := by
    apply abc_coprime_rat_eq hdd1 hdd2 hdcop1 hdcop2
    by_cases hlt :
        input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val <
          input1.capital_stock_base.val * input1.max_debt_to_stock_num.val
    · have hlt2 :
          input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val <
            input2.capital_stock_base.val * input2.max_debt_to_stock_num.val := by
        rw [← hdebt_eq, ← hdden_eq, ← hstock_eq, ← hdnum_eq]; exact hlt
      have d1 := hdlt1 hlt
      have d2 := hdlt2 hlt2
      have hmul :
          (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val =
          (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val := by
        calc (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val
            = (a1.debt_to_stock_capacity.num.val * input1.max_debt_to_stock_den.val) *
              a2.debt_to_stock_capacity.den.val := by ring
          _ = ((input1.capital_stock_base.val * input1.max_debt_to_stock_num.val -
                input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val) *
                a1.debt_to_stock_capacity.den.val) * a2.debt_to_stock_capacity.den.val := by
                  rw [d1]
          _ = ((input2.capital_stock_base.val * input2.max_debt_to_stock_num.val -
                input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val) *
                a2.debt_to_stock_capacity.den.val) * a1.debt_to_stock_capacity.den.val := by
                  rw [hstock_eq, hdnum_eq, hdebt_eq, hdden_eq]; ring
          _ = (a2.debt_to_stock_capacity.num.val * input2.max_debt_to_stock_den.val) *
              a1.debt_to_stock_capacity.den.val := by rw [← d2]
          _ = (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val := by rw [← hdden_eq]; ring
      exact Nat.eq_of_mul_eq_mul_right hdden1 hmul
    · have hge1 : input1.capital_stock_base.val * input1.max_debt_to_stock_num.val ≤
          input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val := by omega
      have hge2 : input2.capital_stock_base.val * input2.max_debt_to_stock_num.val ≤
          input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val := by
        rw [← hstock_eq, ← hdnum_eq, ← hdebt_eq, ← hdden_eq]; exact hge1
      rw [(hdge1 hge1).1, (hdge2 hge2).1]; simp
  exact ⟨by exact_mod_cast hstrict_i, hprop_eq, hdts_eq⟩

/-- Theorem 8 (Earnings, Property, and Equity Monotonicity): weakly improving
    consolidated earnings, eligible property additions, or capital-stock base
    while weakly reducing existing debt and existing interest weakly increases
    all three individual ceilings, weakly increases `effective_issuance_capacity`,
    and preserves `proposed_issuance_permitted`. -/
theorem additional_bonds_earnings_property_and_equity_monotonicity
    (input1 input2 : KernelAdditionalBondsInput) (a1 a2 : KernelAdditionalBondsAudit)
    (h1 : AdditionalBondsAuditSpec input1 a1) (h2 : AdditionalBondsAuditSpec input2 a2)
    (hearn_le : input1.consolidated_net_earnings.val ≤ input2.consolidated_net_earnings.val)
    (helig_le :
      min input1.property_additions_cost.val input1.property_additions_fair_value.val ≤
        min input2.property_additions_cost.val input2.property_additions_fair_value.val)
    (hstock_le : input1.capital_stock_base.val ≤ input2.capital_stock_base.val)
    (hdebt_ge : input2.existing_funded_debt.val ≤ input1.existing_funded_debt.val)
    (hint_ge : input2.existing_annual_interest.val ≤ input1.existing_annual_interest.val)
    (hfixed :
      input1.new_bond_coupon_num = input2.new_bond_coupon_num ∧
      input1.new_bond_coupon_den = input2.new_bond_coupon_den ∧
      input1.property_advance_num = input2.property_advance_num ∧
      input1.property_advance_den = input2.property_advance_den ∧
      input1.min_coverage_num = input2.min_coverage_num ∧
      input1.min_coverage_den = input2.min_coverage_den ∧
      input1.max_debt_to_stock_num = input2.max_debt_to_stock_num ∧
      input1.max_debt_to_stock_den = input2.max_debt_to_stock_den ∧
      input1.proposed_new_bonds = input2.proposed_new_bonds) :
    a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val ≤
      a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val ∧
    a1.earnings_coverage_capacity.num.val * a2.earnings_coverage_capacity.den.val ≤
      a2.earnings_coverage_capacity.num.val * a1.earnings_coverage_capacity.den.val ∧
    a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val ≤
      a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val ∧
    a1.effective_issuance_capacity.num.val * a2.effective_issuance_capacity.den.val ≤
      a2.effective_issuance_capacity.num.val * a1.effective_issuance_capacity.den.val ∧
    (a1.proposed_issuance_permitted = true → a2.proposed_issuance_permitted = true) := by
  rcases hfixed with ⟨hcnum_eq, hcden_eq, hpnum_eq, hpden_eq, hmnum_eq, hmden_eq,
    hdnum_eq, hdden_eq, hprop_eq⟩
  rcases h1 with ⟨hcnum1, hcden1, hpnum1, hpden1, hmden1, hmle1, hdnum1, hdden1,
    helig1, hpden_pos1, _, hpcross1, heden1, _, hegt1, hele1,
    hdd1, _, hdlt1, hdge1, heff_d1, _, hlep1, hlee1, hled1, _,
    hpfd1, hpfi_d1, _, hpfi_id1, _, hpp1, hpe1, hpd1, hperm1, _⟩
  rcases h2 with ⟨_, _, _, _, _, _, _, _,
    helig2, hpden_pos2, _, hpcross2, heden2, _, hegt2, hele2,
    hdd2, _, hdlt2, hdge2, heff_d2, _, _, _, _, hbind2,
    hpfd2, hpfi_d2, _, hpfi_id2, _, hpp2, hpe2, hpd2, hperm2, _⟩
  have hpden_pos_in : 0 < input1.property_advance_den.val := by omega
  have hprop_mono :
      a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val ≤
        a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val := by
    have hmul :
        (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
          input1.property_advance_den.val ≤
        (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
          input1.property_advance_den.val := by
      have helig_le' : a1.eligible_property_base.val ≤ a2.eligible_property_base.val := by
        rw [helig1, helig2]; exact helig_le
      calc (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
            input1.property_advance_den.val
          = (a1.property_additions_capacity.num.val * input1.property_advance_den.val) *
            a2.property_additions_capacity.den.val := by ring
        _ = (a1.eligible_property_base.val * input1.property_advance_num.val) *
            (a1.property_additions_capacity.den.val * a2.property_additions_capacity.den.val) := by
              rw [hpcross1]; ring
        _ ≤ (a2.eligible_property_base.val * input1.property_advance_num.val) *
            (a1.property_additions_capacity.den.val * a2.property_additions_capacity.den.val) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ helig_le')
        _ = (a2.property_additions_capacity.num.val * input2.property_advance_den.val) *
            a1.property_additions_capacity.den.val := by
              rw [hpnum_eq, hpcross2]; ring
        _ = (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
            input1.property_advance_den.val := by rw [← hpden_eq]; ring
    exact Nat.le_of_mul_le_mul_right hmul hpden_pos_in
  have hearn_mono :
      a1.earnings_coverage_capacity.num.val * a2.earnings_coverage_capacity.den.val ≤
        a2.earnings_coverage_capacity.num.val * a1.earnings_coverage_capacity.den.val := by
    by_cases hstr1 :
        (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) <
          input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ)
    · have hhead_le :
          input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
            (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) ≤
          input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) -
            (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ) := by
        rw [← hmden_eq, ← hmnum_eq]
        have hint_ge_i : (input2.existing_annual_interest.val : ℤ) ≤
            (input1.existing_annual_interest.val : ℤ) := by exact_mod_cast hint_ge
        have h1m : input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) ≤
            input2.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) :=
          mul_le_mul_of_nonneg_right hearn_le (by positivity)
        have h2m : (input2.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) ≤
            (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ) :=
          mul_le_mul_of_nonneg_right hint_ge_i (by positivity)
        linarith
      have hstr2 :
          (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ) <
            input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) := by
        linarith
      have e1 := hegt1 hstr1
      have e2 := hegt2 hstr2
      have hmnum_pos : 0 < input1.min_coverage_num.val := by omega
      have hmul :
          ((a1.earnings_coverage_capacity.num.val : ℤ) * (a2.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) ≤
          ((a2.earnings_coverage_capacity.num.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ)) *
            ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) := by
        calc ((a1.earnings_coverage_capacity.num.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ))
            = ((a1.earnings_coverage_capacity.num.val : ℤ) *
                ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ))) *
              (a2.earnings_coverage_capacity.den.val : ℤ) := by ring
          _ = (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) -
                (input1.existing_annual_interest.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
              ((input1.new_bond_coupon_den.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) := by rw [e1]; ring
          _ ≤ (input2.consolidated_net_earnings.val * (input2.min_coverage_den.val : ℤ) -
                (input2.existing_annual_interest.val : ℤ) * (input2.min_coverage_num.val : ℤ)) *
              ((input1.new_bond_coupon_den.val : ℤ) * (a1.earnings_coverage_capacity.den.val : ℤ) *
                (a2.earnings_coverage_capacity.den.val : ℤ)) :=
                mul_le_mul_of_nonneg_right hhead_le (by positivity)
          _ = ((a2.earnings_coverage_capacity.num.val : ℤ) *
                ((input2.min_coverage_num.val : ℤ) * (input2.new_bond_coupon_num.val : ℤ))) *
              (a1.earnings_coverage_capacity.den.val : ℤ) := by
                rw [hcden_eq, e2]; ring
          _ = ((a2.earnings_coverage_capacity.num.val : ℤ) *
                (a1.earnings_coverage_capacity.den.val : ℤ)) *
              ((input1.min_coverage_num.val : ℤ) * (input1.new_bond_coupon_num.val : ℤ)) := by
                rw [← hmnum_eq, ← hcnum_eq]; ring
      exact_mod_cast le_of_mul_le_mul_right hmul (by positivity)
    · have hz := (hele1 (by linarith)).1
      rw [hz, zero_mul]; exact Nat.zero_le _
  have hdts_mono :
      a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val ≤
        a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val := by
    by_cases hlt1 :
        input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val <
          input1.capital_stock_base.val * input1.max_debt_to_stock_num.val
    · have hlt2 :
          input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val <
            input2.capital_stock_base.val * input2.max_debt_to_stock_num.val := by
        rw [← hdden_eq, ← hdnum_eq]
        have h1m := Nat.mul_le_mul_right input1.max_debt_to_stock_den.val hdebt_ge
        have h2m := Nat.mul_le_mul_right input1.max_debt_to_stock_num.val hstock_le
        omega
      have d1 := hdlt1 hlt1
      have d2 := hdlt2 hlt2
      have hdiff_le :
          input1.capital_stock_base.val * input1.max_debt_to_stock_num.val -
            input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val ≤
          input2.capital_stock_base.val * input2.max_debt_to_stock_num.val -
            input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val := by
        rw [← hdnum_eq, ← hdden_eq]
        have h1m := Nat.mul_le_mul_right input1.max_debt_to_stock_den.val hdebt_ge
        have h2m := Nat.mul_le_mul_right input1.max_debt_to_stock_num.val hstock_le
        omega
      have hmul :
          (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val ≤
          (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
            input1.max_debt_to_stock_den.val := by
        calc (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val
            = (a1.debt_to_stock_capacity.num.val * input1.max_debt_to_stock_den.val) *
              a2.debt_to_stock_capacity.den.val := by ring
          _ = (input1.capital_stock_base.val * input1.max_debt_to_stock_num.val -
                input1.existing_funded_debt.val * input1.max_debt_to_stock_den.val) *
              (a1.debt_to_stock_capacity.den.val * a2.debt_to_stock_capacity.den.val) := by
                rw [d1]; ring
          _ ≤ (input2.capital_stock_base.val * input2.max_debt_to_stock_num.val -
                input2.existing_funded_debt.val * input2.max_debt_to_stock_den.val) *
              (a1.debt_to_stock_capacity.den.val * a2.debt_to_stock_capacity.den.val) :=
                Nat.mul_le_mul_right _ hdiff_le
          _ = (a2.debt_to_stock_capacity.num.val * input2.max_debt_to_stock_den.val) *
              a1.debt_to_stock_capacity.den.val := by rw [d2]; ring
          _ = (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
              input1.max_debt_to_stock_den.val := by rw [← hdden_eq]; ring
      exact Nat.le_of_mul_le_mul_right hmul hdden1
    · have hz := (hdge1 (by omega)).1
      rw [hz, zero_mul]; exact Nat.zero_le _
  have heff_mono :
      a1.effective_issuance_capacity.num.val * a2.effective_issuance_capacity.den.val ≤
        a2.effective_issuance_capacity.num.val * a1.effective_issuance_capacity.den.val := by
    cases hbc2 : a2.binding_constraint with
    | PropertyAdditions =>
      rw [hbc2] at hbind2; rw [hbind2.1]
      have : (a1.effective_issuance_capacity.num.val * a2.property_additions_capacity.den.val) *
          a1.property_additions_capacity.den.val ≤
          (a2.property_additions_capacity.num.val * a1.effective_issuance_capacity.den.val) *
            a1.property_additions_capacity.den.val := by
        calc (a1.effective_issuance_capacity.num.val * a2.property_additions_capacity.den.val) *
              a1.property_additions_capacity.den.val
            = (a1.effective_issuance_capacity.num.val * a1.property_additions_capacity.den.val) *
              a2.property_additions_capacity.den.val := by ring
          _ ≤ (a1.property_additions_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a2.property_additions_capacity.den.val := Nat.mul_le_mul_right _ hlep1
          _ = (a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := by ring
          _ ≤ (a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := Nat.mul_le_mul_right _ hprop_mono
          _ = (a2.property_additions_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a1.property_additions_capacity.den.val := by ring
      exact Nat.le_of_mul_le_mul_right this hpden_pos1
    | EarningsCoverage =>
      rw [hbc2] at hbind2; rw [hbind2.1]
      have : (a1.effective_issuance_capacity.num.val * a2.earnings_coverage_capacity.den.val) *
          a1.earnings_coverage_capacity.den.val ≤
          (a2.earnings_coverage_capacity.num.val * a1.effective_issuance_capacity.den.val) *
            a1.earnings_coverage_capacity.den.val := by
        calc (a1.effective_issuance_capacity.num.val * a2.earnings_coverage_capacity.den.val) *
              a1.earnings_coverage_capacity.den.val
            = (a1.effective_issuance_capacity.num.val * a1.earnings_coverage_capacity.den.val) *
              a2.earnings_coverage_capacity.den.val := by ring
          _ ≤ (a1.earnings_coverage_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a2.earnings_coverage_capacity.den.val := Nat.mul_le_mul_right _ hlee1
          _ = (a1.earnings_coverage_capacity.num.val * a2.earnings_coverage_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := by ring
          _ ≤ (a2.earnings_coverage_capacity.num.val * a1.earnings_coverage_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := Nat.mul_le_mul_right _ hearn_mono
          _ = (a2.earnings_coverage_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a1.earnings_coverage_capacity.den.val := by ring
      exact Nat.le_of_mul_le_mul_right this heden1
    | DebtToStockRatio =>
      rw [hbc2] at hbind2; rw [hbind2.1]
      have : (a1.effective_issuance_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
          a1.debt_to_stock_capacity.den.val ≤
          (a2.debt_to_stock_capacity.num.val * a1.effective_issuance_capacity.den.val) *
            a1.debt_to_stock_capacity.den.val := by
        calc (a1.effective_issuance_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
              a1.debt_to_stock_capacity.den.val
            = (a1.effective_issuance_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
              a2.debt_to_stock_capacity.den.val := by ring
          _ ≤ (a1.debt_to_stock_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a2.debt_to_stock_capacity.den.val := Nat.mul_le_mul_right _ hled1
          _ = (a1.debt_to_stock_capacity.num.val * a2.debt_to_stock_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := by ring
          _ ≤ (a2.debt_to_stock_capacity.num.val * a1.debt_to_stock_capacity.den.val) *
              a1.effective_issuance_capacity.den.val := Nat.mul_le_mul_right _ hdts_mono
          _ = (a2.debt_to_stock_capacity.num.val * a1.effective_issuance_capacity.den.val) *
              a1.debt_to_stock_capacity.den.val := by ring
      exact Nat.le_of_mul_le_mul_right this hdd1
  refine ⟨hprop_mono, hearn_mono, hdts_mono, heff_mono, ?_⟩
  intro hperm1_true
  rcases hperm1.mp hperm1_true with ⟨hp1_t, he1_t, hd1_t⟩
  apply hperm2.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply hpp2.mpr
    have h1v := hpp1.mp hp1_t
    rw [← hprop_eq]
    have : (input1.proposed_new_bonds.val * a2.property_additions_capacity.den.val) *
        a1.property_additions_capacity.den.val ≤
        a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val := by
      calc (input1.proposed_new_bonds.val * a2.property_additions_capacity.den.val) *
            a1.property_additions_capacity.den.val
          = (input1.proposed_new_bonds.val * a1.property_additions_capacity.den.val) *
            a2.property_additions_capacity.den.val := by ring
        _ ≤ a1.property_additions_capacity.num.val * a2.property_additions_capacity.den.val :=
            Nat.mul_le_mul_right _ h1v
        _ ≤ a2.property_additions_capacity.num.val * a1.property_additions_capacity.den.val :=
            hprop_mono
    exact Nat.le_of_mul_le_mul_right this hpden_pos1
  · apply hpe2.mpr
    rcases hpe1.mp he1_t with ⟨hge0_1, hcov1⟩
    refine ⟨by linarith, ?_⟩
    have hpfi_le :
        a2.pro_forma_annual_interest.num.val * a1.pro_forma_annual_interest.den.val ≤
          a1.pro_forma_annual_interest.num.val * a2.pro_forma_annual_interest.den.val := by
      have hmul :
          (a2.pro_forma_annual_interest.num.val * a1.pro_forma_annual_interest.den.val) *
            input1.new_bond_coupon_den.val ≤
          (a1.pro_forma_annual_interest.num.val * a2.pro_forma_annual_interest.den.val) *
            input1.new_bond_coupon_den.val := by
        calc (a2.pro_forma_annual_interest.num.val * a1.pro_forma_annual_interest.den.val) *
              input1.new_bond_coupon_den.val
            = (a2.pro_forma_annual_interest.num.val * input2.new_bond_coupon_den.val) *
              a1.pro_forma_annual_interest.den.val := by rw [hcden_eq]; ring
          _ = (input2.existing_annual_interest.val * input1.new_bond_coupon_den.val +
                input1.proposed_new_bonds.val * input1.new_bond_coupon_num.val) *
              (a2.pro_forma_annual_interest.den.val * a1.pro_forma_annual_interest.den.val) := by
                rw [hpfi_id2, ← hcden_eq, ← hprop_eq, ← hcnum_eq]; ring
          _ ≤ (input1.existing_annual_interest.val * input1.new_bond_coupon_den.val +
                input1.proposed_new_bonds.val * input1.new_bond_coupon_num.val) *
              (a2.pro_forma_annual_interest.den.val * a1.pro_forma_annual_interest.den.val) := by
                apply Nat.mul_le_mul_right
                have := Nat.mul_le_mul_right input1.new_bond_coupon_den.val hint_ge
                omega
          _ = ((input1.existing_annual_interest.val * input1.new_bond_coupon_den.val +
                input1.proposed_new_bonds.val * input1.new_bond_coupon_num.val) *
              a1.pro_forma_annual_interest.den.val) * a2.pro_forma_annual_interest.den.val := by ring
          _ = (a1.pro_forma_annual_interest.num.val * input1.new_bond_coupon_den.val) *
              a2.pro_forma_annual_interest.den.val := by rw [← hpfi_id1]
          _ = (a1.pro_forma_annual_interest.num.val * a2.pro_forma_annual_interest.den.val) *
              input1.new_bond_coupon_den.val := by ring
      exact Nat.le_of_mul_le_mul_right hmul hcden1
    have hpfi_le_i :
        (a2.pro_forma_annual_interest.num.val : ℤ) * (a1.pro_forma_annual_interest.den.val : ℤ) ≤
          (a1.pro_forma_annual_interest.num.val : ℤ) * (a2.pro_forma_annual_interest.den.val : ℤ) := by
      exact_mod_cast hpfi_le
    rw [← hmnum_eq, ← hmden_eq]
    have hmul :
        ((a2.pro_forma_annual_interest.num.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
          (a1.pro_forma_annual_interest.den.val : ℤ) ≤
        (input2.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) *
          (a2.pro_forma_annual_interest.den.val : ℤ)) *
          (a1.pro_forma_annual_interest.den.val : ℤ) := by
      calc ((a2.pro_forma_annual_interest.num.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
            (a1.pro_forma_annual_interest.den.val : ℤ)
          = ((a2.pro_forma_annual_interest.num.val : ℤ) *
              (a1.pro_forma_annual_interest.den.val : ℤ)) * (input1.min_coverage_num.val : ℤ) := by
              ring
        _ ≤ ((a1.pro_forma_annual_interest.num.val : ℤ) *
              (a2.pro_forma_annual_interest.den.val : ℤ)) * (input1.min_coverage_num.val : ℤ) :=
              mul_le_mul_of_nonneg_right hpfi_le_i (by positivity)
        _ = ((a1.pro_forma_annual_interest.num.val : ℤ) * (input1.min_coverage_num.val : ℤ)) *
            (a2.pro_forma_annual_interest.den.val : ℤ) := by ring
        _ ≤ (input1.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) *
              (a1.pro_forma_annual_interest.den.val : ℤ)) *
            (a2.pro_forma_annual_interest.den.val : ℤ) :=
              mul_le_mul_of_nonneg_right hcov1 (by positivity)
        _ ≤ (input2.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) *
              (a1.pro_forma_annual_interest.den.val : ℤ)) *
            (a2.pro_forma_annual_interest.den.val : ℤ) := by
              have : input1.consolidated_net_earnings.val *
                  ((input1.min_coverage_den.val : ℤ) * (a1.pro_forma_annual_interest.den.val : ℤ) *
                    (a2.pro_forma_annual_interest.den.val : ℤ)) ≤
                  input2.consolidated_net_earnings.val *
                  ((input1.min_coverage_den.val : ℤ) * (a1.pro_forma_annual_interest.den.val : ℤ) *
                    (a2.pro_forma_annual_interest.den.val : ℤ)) :=
                mul_le_mul_of_nonneg_right hearn_le (by positivity)
              linarith
        _ = (input2.consolidated_net_earnings.val * (input1.min_coverage_den.val : ℤ) *
              (a2.pro_forma_annual_interest.den.val : ℤ)) *
            (a1.pro_forma_annual_interest.den.val : ℤ) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  · apply hpd2.mpr
    have h1v := hpd1.mp hd1_t
    rw [hpfd2, ← hprop_eq, ← hdden_eq, ← hdnum_eq]
    rw [hpfd1] at h1v
    have hdebt_add : input2.existing_funded_debt.val + input1.proposed_new_bonds.val ≤
        input1.existing_funded_debt.val + input1.proposed_new_bonds.val := by omega
    have h1m := Nat.mul_le_mul_right input1.max_debt_to_stock_den.val hdebt_add
    have h2m := Nat.mul_le_mul_right input1.max_debt_to_stock_num.val hstock_le
    omega

end SecurityAnalysis
