import Mhd.Generated.HallLayer

/-! Exact upward rounding of the squared line residual by the captured binary search. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallLayer

private theorem max_radius : core.num.U64.MAX.val = U64.max := by
  rw [U64.max_eq]
  rfl

private theorem square_radius (x : U64) :
    ∃ s : U128, core.convert.num.FromU128U64.from x * core.convert.num.FromU128U64.from x =
      ok s ∧ s.val = x.val ^ 2 := by
  have hx : (core.convert.num.FromU128U64.from x).val = x.val := U64.cast_U128_val_eq x
  obtain ⟨s, es, vs⟩ := spec_imp_exists
    (U128.mul_spec (x := core.convert.num.FromU128U64.from x)
      (y := core.convert.num.FromU128U64.from x) (by
        rw [hx, U128.max_eq]
        exact (Nat.mul_le_mul (U64.le_max x) (U64.le_max x)).trans (by decide)))
  exact ⟨s, es, by rw [vs, hx, pow_two]⟩

private theorem search_midpoint (lo hi : U64) (hlt : lo.val < hi.val) :
    ∃ d q mid : U64, hi - lo = ok d ∧ d / 2#u64 = ok q ∧ lo + q = ok mid ∧
      lo.val ≤ mid.val ∧ mid.val < hi.val := by
  obtain ⟨d, ed, vd, _⟩ := spec_imp_exists (U64.sub_spec (x := hi) (y := lo) hlt.le)
  obtain ⟨q, eq, vq⟩ := spec_imp_exists (U64.div_spec d (y := 2#u64) (by decide))
  change q.val = d.val / 2 at vq
  have hmax := U64.le_max hi
  obtain ⟨mid, em, vm⟩ := spec_imp_exists
    (U64.add_spec (x := lo) (y := q) (by rw [U64.max_eq]; omega))
  exact ⟨d, q, mid, ed, eq, em, by omega, by omega⟩

/-- The upper endpoint covers the square, and the lower endpoint is no
larger than any covering radius, including those beyond the word range. -/
private theorem ceiling_loop_spec (sum : U128) (hfit : sum.val ≤ U64.max ^ 2) :
    ceiling_loop sum 0#u64 core.num.U64.MAX ⦃ fun r =>
      sum.val ≤ r.val ^ 2 ∧ ∀ t : ℕ, sum.val ≤ t ^ 2 → r.val ≤ t ⦄ := by
  let inv : U64 × U64 → Prop := fun (lo, hi) =>
    sum.val ≤ hi.val ^ 2 ∧ ∀ t : ℕ, sum.val ≤ t ^ 2 → lo.val ≤ t
  unfold ceiling_loop
  apply loop.spec_decr_nat (fun st => st.2.val - st.1.val) inv
  · rintro ⟨lo, hi⟩ ⟨hhi, hlo⟩
    unfold ceiling_loop.body
    by_cases hlt : lo < hi
    · obtain ⟨d, q, mid, ed, eq, em, hl, hu⟩ := search_midpoint lo hi hlt
      obtain ⟨s, es, vs⟩ := square_radius mid
      simp only [if_pos hlt, ed, eq, em, lift, es, bind_tc_ok]
      by_cases hs : s < sum
      · have hsq : mid.val ^ 2 < sum.val := by rw [← vs]; exact hs
        have hmax := U64.le_max hi
        obtain ⟨next, en, vn⟩ := spec_imp_exists (U64.add_spec (x := mid) (y := 1#u64)
          (by change mid.val + 1 ≤ U64.max; rw [U64.max_eq]; omega))
        change next.val = mid.val + 1 at vn
        simp only [if_pos hs, en, bind_tc_ok, spec_ok]
        refine ⟨⟨hhi, fun t ht ↦ ?_⟩, by omega⟩
        rw [vn]
        exact Nat.lt_of_not_ge fun hle ↦ (hsq.not_ge (ht.trans (Nat.pow_le_pow_left hle 2)))
      · have hsq : sum.val ≤ mid.val ^ 2 := by rw [← vs]; exact le_of_not_gt hs
        simp only [if_neg hs, spec_ok]
        exact ⟨⟨hsq, hlo⟩, by omega⟩
    · have hle : hi.val ≤ lo.val := le_of_not_gt hlt
      simp only [if_neg hlt, spec_ok]
      exact ⟨hhi.trans (Nat.pow_le_pow_left hle 2), hlo⟩
  · exact ⟨by rw [max_radius]; exact hfit, fun t _ ↦ Nat.zero_le t⟩

/-- For every input the captured search either returns the least radius
whose square covers it or rejects because even the largest radius fails. -/
theorem ceiling_spec (sum : U128) :
    ∃ out, ceiling sum = ok out ∧ match out with
      | none => U64.max ^ 2 < sum.val
      | some r => sum.val ≤ r.val ^ 2 ∧ ∀ t : ℕ, sum.val ≤ t ^ 2 → r.val ≤ t := by
  obtain ⟨s, es, vs⟩ := square_radius core.num.U64.MAX
  rw [max_radius] at vs
  simp only [ceiling, lift, es, bind_tc_ok]
  by_cases h : sum > s
  · exact ⟨none, by rw [if_pos h], by rw [← vs]; exact h⟩
  · have hfit : sum.val ≤ U64.max ^ 2 := by rw [← vs]; exact le_of_not_gt h
    obtain ⟨r, er, hr⟩ := spec_imp_exists (ceiling_loop_spec sum hfit)
    exact ⟨some r, by rw [if_neg h, er, bind_tc_ok], hr⟩

/-- info: 'Mhd.LayerCertificate.ceiling_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ceiling_spec

end Mhd.LayerCertificate
