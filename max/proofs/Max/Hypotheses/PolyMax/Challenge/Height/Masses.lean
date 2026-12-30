import Max.Hypotheses.PolyMax.Challenge.Height.Chamber.Basic
import Max.Hypotheses.PolyMax.Sheet.Coordinates

/-! # Excluding zero total charge on every sign sheet

Take the product of the signed linear forms. All factors are nonzero
polynomials as soon as there is a label. Their evaluation depends only
on the charge slots, so the certificate holds at arbitrary positions.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Chamber

open Height

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {η : Slot n → ℝ}

open Finset MvPolynomial

private def total (s : Sheet.Signs n) : Poly (Slot n) :=
  ∑ i, if s i then X (i,none) else -X (i,none)

def masses (n : ℕ) : Poly (Slot n) := ∏ s : Sheet.Signs n, total s

private theorem total_value (s : Sheet.Signs n) (η : Slot n → ℝ) :
    value (total s) η = ∑ i, Sheet.charges (charges η) s i := by
  rw [total,value_sum]
  refine sum_congr rfl fun i _ => ?_
  cases hs : s i <;> simp [Sheet.charges,Sheet.polarity,charges,hs]

theorem masses_ne (hn : 0 < n) : masses n ≠ 0 := by
  let j : Fin n := ⟨0,hn⟩
  let z : Slot n → ℝ := fun k => if k.1 = j then 1 else 0
  refine prod_ne_zero_iff.mpr fun s _ bad => ?_
  have eq := total_value s z
  rw [bad,value_zero] at eq
  exact Sheet.polarity_ne (s j) (by simpa [Sheet.charges,charges,z] using eq.symm)

theorem masses_degree (n : ℕ) : (masses n).totalDegree ≤ 2^n := by
  have bound (s : Sheet.Signs n) : (total s).totalDegree ≤ 1 := by
    refine totalDegree_finsetSum_le fun i _ => ?_
    split <;> simp
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _s : Sheet.Signs n, 1 := sum_le_sum fun s _ => bound s
    _ = _ := by simp [Sheet.Signs]

theorem masses_weight (n : ℕ) : weight (masses n) ≤ 2^(n*2^n) := by
  have bound (s : Sheet.Signs n) : weight (total s) ≤ n := by
    refine (weight_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        refine sum_le_sum fun i _ => ?_
        split <;> simp
      _ = _ := by simp
  refine (weight_prod_le _ _).trans ?_
  calc
    _ ≤ ∏ _s : Sheet.Signs n, 2^n := prod_le_prod (fun _ _ => Nat.zero_le _) fun s _ =>
      (bound s).trans (Nat.lt_two_pow_self).le
    _ = _ := by simp [Sheet.Signs,pow_mul]

theorem charges_of_abs {q r : Fin n → ℝ} (same : ∀ j, |r j| = |q j|) :
    ∃ s : Sheet.Signs n, r = Sheet.charges q s := by
  have exists_sign (i : Fin n) : ∃ b, r i = Sheet.polarity b * q i := by
    rcases abs_eq_abs.mp (same i) with h | h
    · exact ⟨true, by simpa [Sheet.polarity] using h⟩
    · exact ⟨false, by simpa [Sheet.polarity] using h⟩
  choose s hs using exists_sign
  exact ⟨s,funext hs⟩

theorem mass_ne (ok : value (masses n) η ≠ 0) {r : Fin n → ℝ}
    (same : ∀ j, |r j| = |charges η j|) : (∑ i, r i) ≠ 0 := by
  obtain ⟨s,rfl⟩ := charges_of_abs same
  rw [masses,value_prod,prod_ne_zero_iff] at ok
  rw [← total_value]
  exact ok s (mem_univ _)

end
end Max.Hypotheses.PolyMax.Challenge.Chamber
