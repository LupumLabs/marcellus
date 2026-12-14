import Navier.Analysis.ShearHill
import Navier.Analysis.ShearUnitSectors

/-!
# A solenoidal improvement of the scalar Hill bound

Keep the unit horizontal sectors separate. Everywhere else the horizontal
heat cost is at least two, or the vertical component vanishes identically.
-/

namespace Navier.Shear.Hill

open Set

set_option autoImplicit false
noncomputable section

/-- Ratios weights. Freeze the ratio beyond row four to
keep both orientations bounded, even at arbitrarily high frequencies. -/
private def ratio (n : ℤ) : ℝ :=
  if n = 0 then 7233/10000 else if n = 1 then 2874/7233 else if n = 2 then 670/2874
  else if n = 3 then 102/670 else 4/25

def scalarPrice (n : ℤ) := if n < 0 then (ratio (-n-1))⁻¹ else ratio n

private theorem scalar_range (n : ℤ) : scalarPrice n ∈ Icc (1/20 : ℝ) 20 := by
  unfold scalarPrice ratio
  split_ifs <;> norm_num

theorem scalar_row (n : ℤ) :
    3 * (scalarPrice n + scalarPrice (-n)) ≤ (n:ℝ)^2 + 217/50 ∧
    3 / scalarPrice (n-1) + 3 / scalarPrice (-n-1) ≤ (n:ℝ)^2 + 217/50 := by
  by_cases h : -4 ≤ n ∧ n ≤ 4
  · obtain ⟨lo, hi⟩ := h
    interval_cases n <;> norm_num [scalarPrice, ratio]
  have tail : (25:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show 25 ≤ n^2 by
      rcases (show n ≤ -5 ∨ 5 ≤ n by omega) with l | l <;> nlinarith)
  have pos (i : ℤ) (hi : 4 ≤ i) : scalarPrice i = 4/25 := by
    unfold scalarPrice ratio
    split_ifs <;> first | rfl | omega
  have neg (i : ℤ) (hi : i ≤ -5) : scalarPrice i = (4/25)⁻¹ := by
    unfold scalarPrice ratio
    split_ifs <;> first | rfl | omega
  rcases (show n ≤ -5 ∨ 5 ≤ n by omega) with l | l
  · rw [neg n l, pos (-n) (by omega), neg (n-1) (by omega), pos (-n-1) (by omega)]
    constructor <;> linarith
  · rw [pos n (by omega), neg (-n) (by omega), pos (n-1) (by omega), neg (-n-1) (by omega)]
    constructor <;> linarith

def price (k : Wave) : ℝ :=
  let (a,b,n) := k
  if a^2+b^2 = 0 then 1/3 else if a^2+b^2 = 1 then unitPrice a n else scalarPrice n

theorem solenoidal_prices : Prices price (2877/1000) where
  bounded := by
    rintro ⟨a,b,n⟩
    dsimp only [price]
    split_ifs
    · norm_num
    · exact unit_price a n
    · exact scalar_range n
  row := by
    intro a b n q div mean
    dsimp only [price]
    by_cases zero : a^2+b^2 = 0
    · have ha : a = 0 := by nlinarith
      have hb : b = 0 := by nlinarith
      have hw : q.w = 0 := by
        by_cases hn : n = 0
        · exact mean (by simp [ha, hb, hn])
        simp only [Mode.dot, ha, hb, Int.cast_zero, zero_mul, zero_add] at div
        exact (mul_eq_zero.mp div).resolve_left (by exact_mod_cast hn)
      simp only [if_pos zero, hw, weight, Mode.mass]
      nlinarith [mul_nonneg (show 0 ≤ (a:ℝ)^2 + (b:ℝ)^2 + (n:ℝ)^2 by positivity)
        (show 0 ≤ q.u^2 + q.v^2 by positivity)]
    simp only [if_neg zero]
    by_cases unit : a^2+b^2 = 1
    · simp only [if_pos unit]
      exact unit_row a b n q unit div
    simp only [if_neg unit]
    have horiz : (2:ℝ) ≤ (a:ℝ)^2 + (b:ℝ)^2 := by
      exact_mod_cast (show 2 ≤ a^2+b^2 by have := sq_nonneg a; have := sq_nonneg b; omega)
    have le : (n:ℝ)^2 + 217/50 ≤ weight (a,b,n) + 2877/1000 := by
      unfold weight
      linarith only [horiz]
    have nn : 0 ≤ weight (a,b,n) + 2877/1000 := by unfold weight; positivity
    unfold Mode.mass
    linarith only [mul_le_mul_of_nonneg_right ((scalar_row n).1.trans le) (sq_nonneg q.u),
      mul_le_mul_of_nonneg_right ((scalar_row n).2.trans le) (sq_nonneg q.w),
      mul_nonneg nn (sq_nonneg q.v)]

theorem FormDomain.growth {f : Wave → Mode} (h : FormDomain f) :
    (∑' k, rate f k) ≤ 2877/1000 * ∑' k, (f k).mass :=
  solenoidal_prices.growth h

end
end Navier.Shear.Hill

/-- info: 'Navier.Shear.Hill.scalar_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.scalar_row

/-- info: 'Navier.Shear.Hill.solenoidal_prices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.solenoidal_prices

/-- info: 'Navier.Shear.Hill.FormDomain.growth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Hill.FormDomain.growth
