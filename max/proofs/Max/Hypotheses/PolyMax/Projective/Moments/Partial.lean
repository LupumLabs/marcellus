import Max.Hypotheses.PolyMax.Projective.Isolation.Basic

/-! # Recovering all moment rows from the individual pole orders -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {n : ℕ} {d w : Fin n → ℝ} {ι : Type*} {z : ι → ℂ}

def quotientMoment (d w : Fin n → ℝ) (z : ι → ℂ) (s : Finset ι) (k : ℕ) :=
  ∑ j, (w j : ℂ) * (d j : ℂ)^k / ∏ i ∈ s, form (d j) (z i)

private theorem erase_row {s : Finset ι} {i : ι} (hi : i ∈ s)
    (off : ∀ i j, form (d j) (z i) ≠ 0) (w : Fin n → ℝ) (k : ℕ) :
    quotientMoment d w z (s.erase i) k = quotientMoment d w z s k + z i * quotientMoment d w z s (k+1) := by
  unfold quotientMoment
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase s _ hi,pow_succ]
  have h := off i j
  have g : (∏ l ∈ s.erase i, form (d j) (z l)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun l _ => off l j
  field_simp
  unfold form
  ring

/-- Erasing a factor supplies a recurrence. Two distinct factors pin down
the last row. With a single repeated factor its order supplies that row. -/
theorem partial_fractions (off : ∀ i j, form (d j) (z i) ≠ 0)
    (s : Finset ι)
    (orders : ∀ u : ℂ, ∀ k < (s.filter fun i => z i = u).card, moment d w u k = 0) :
    ∀ k < s.card, quotientMoment d w z s k = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro k hk
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
    have recur {l} (hl : l ∈ s) {m : ℕ} (hm : m < s.card-1) :
        quotientMoment d w z s m + z l * quotientMoment d w z s (m+1) = 0 := by
      rw [← erase_row hl off]
      refine ih _ (erase_ssubset hl) ?_ m ((card_erase_of_mem hl).symm ▸ hm)
      intro u j hj
      exact orders u j (hj.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _))))
    have top : quotientMoment d w z s (s.card-1) = 0 := by
      by_cases same : ∀ l ∈ s, z l = z i
      · have count : (s.filter fun l => z l = z i) = s := filter_true_of_mem same
        have eq := orders (z i) (s.card-1) (by rw [count]; omega)
        refine Eq.trans ?_ eq
        unfold quotientMoment moment
        refine sum_congr rfl fun j _ => ?_
        rw [prod_congr rfl (g := fun _ => form (d j) (z i))
          (fun l hl => by rw [same l hl]),prod_const,div_pow,div_mul_div_comm]
        rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ s.card)]
      push Not at same
      obtain ⟨l,hl,ne⟩ := same
      have big := one_lt_card.mpr ⟨l,hl,i,hi,fun eq => ne (congrArg z eq)⟩
      have h : s.card-2 < s.card-1 := by omega
      have h₁ := recur hl h
      have h₂ := recur hi h
      rw [show s.card-2+1 = s.card-1 by omega] at h₁ h₂
      exact (mul_eq_zero.mp (show (z l - z i) * quotientMoment d w z s (s.card-1) = 0 by
        rw [sub_mul]; linear_combination h₁ - h₂)).resolve_left (sub_ne_zero.mpr ne)
    refine Nat.decreasingInduction' ?_ (show k ≤ s.card-1 by omega) top
    intro m hm _ h
    simpa only [h,mul_zero,add_zero] using recur hi hm

theorem translated {s : Finset ι} (x : ℝ)
    (van : ∀ k < s.card, quotientMoment d w z s k = 0) {k : ℕ} (hk : k < s.card) :
    ∑ j, (w j : ℂ) * ((d j : ℂ) + x)^k / ∏ i ∈ s, form (d j) (z i) = 0 := by
  simp_rw [add_pow,mul_sum,Finset.sum_div]
  rw [sum_comm]
  refine sum_eq_zero fun m hm => ?_
  have eq := van m (by have := mem_range.mp hm; omega)
  unfold quotientMoment at eq
  calc
    _ = (∑ j, (w j : ℂ) * (d j : ℂ)^m / ∏ i ∈ s, form (d j) (z i)) *
        ((x : ℂ)^(k-m) * ↑(k.choose m)) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
    _ = 0 := by rw [eq,zero_mul]

end
end Max.Hypotheses.PolyMax.Projective.Moments
