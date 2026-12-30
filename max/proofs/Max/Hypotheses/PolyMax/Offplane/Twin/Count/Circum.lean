import Max.Hypotheses.PolyMax.Lone.Hidden.Simplex
import Max.Hypotheses.PolyMax.Offplane.Three

/-! # Sites on one sphere, and negative charges at least as strong as the positive one

Let all the sites be at distance R from a point o. At an equilibrium x
the potential is the sum W of the weights times R² minus the squared
distance from x to o (`Count.circum`). So where W is negative, the
potential is negative exactly when x is nearer to o than R
(`Count.circum_neg`). Let moreover every charge but two be nonnegative,
W ≤ 0, and the second derivative of the potential at x be negative at
every combination of two vectors whose coefficients are not both zero.
Then W is negative and x is farther from o than R
(`Count.circum_crest`), by `Twin.plane_pos`.

Let one charge be positive and every other charge be at most its
negative, with at least two other sites. At a point that is not a site
where the weights have nonpositive sum, the potential is negative
(`Count.strong`). For three charges at sites that are not on one line,
at most one equilibrium then has W ≤ 0 (`Count.strong_three`), by
`Offplane.three_low`. With `Offplane.three_heavy` these charges have at
most two equilibria (`Count.strong_count`).

Three charges at sites that are not on one line and at distance R from
o, two negative and one positive: at most one equilibrium with W ≤ 0 is
nearer to o than R (`Count.circum_three`). Sites that are not coplanar
and at distance R from o, two negative charges at distinct sites and
every other charge positive: at most one equilibrium with W < 0 is
nearer to o than R (`Count.circum_low`). For four charges W < 0 may be
replaced by W ≤ 0 (`Count.circum_four`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Count

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y o : Space} {R : ℝ} {i k l : Fin n}

/-- With all the sites at distance R from o, the potential at an equilibrium x is the sum
of the weights times R² minus the squared distance from x to o. -/
theorem circum (on : ∀ j, dist (p j) o = R) (hx : x ∈ equilibria q p) :
    potential q p x = (∑ j, weight p q x j) * (R ^ 2 - dist x o ^ 2) := by
  have h := spread hx o
  have each (j : Fin n) (_ : j ∈ univ) :
      weight p q x j * dist o (p j) ^ 2 = weight p q x j * R ^ 2 := by
    rw [dist_comm,on]
  rw [sum_congr rfl each,← sum_mul,dist_comm] at h
  linarith

/-- With all the sites at distance R from o, at an equilibrium x whose weights have
negative sum the potential is negative exactly when x is nearer to o than R. -/
theorem circum_neg (on : ∀ j, dist (p j) o = R) (hx : x ∈ equilibria q p)
    (mass : ∑ j, weight p q x j < 0) : potential q p x < 0 ↔ dist x o < R := by
  obtain ⟨j,-,-⟩ := exists_ne_zero_of_sum_ne_zero mass.ne
  have R0 : 0 ≤ R := on j ▸ dist_nonneg
  have sq : dist x o < R ↔ 0 < R ^ 2 - dist x o ^ 2 := by
    rw [sub_pos,sq_lt_sq,abs_of_nonneg dist_nonneg,abs_of_nonneg R0]
  rw [circum on hx,sq]
  exact ⟨fun h => pos_of_mul_neg_right h mass.le,mul_neg_of_neg_of_pos mass⟩

/-- With all the sites at distance R from o and every charge but those of sites k and l
nonnegative, let x be an equilibrium whose weights have nonpositive sum, at which the
second derivative of the potential is negative at every combination of two vectors a and b
whose coefficients are not both zero. Then the weights have negative sum and x is farther
from o than R. -/
theorem circum_crest (on : ∀ j, dist (p j) o = R) (pos : ∀ j, j ≠ k → j ≠ l → 0 ≤ q j)
    (hx : x ∈ light p q) {a b : Space} (neg : ∀ c d : ℝ, c ≠ 0 ∨ d ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![c • a + d • b, c • a + d • b] < 0) :
    ∑ j, weight p q x j < 0 ∧ R < dist x o := by
  have high := plane_pos pos hx neg
  rw [circum on hx.1] at high
  have mass : ∑ j, weight p q x j < 0 := by
    refine lt_of_le_of_ne hx.2 fun zero => ?_
    rw [zero,zero_mul] at high
    exact lt_irrefl _ high
  have out : R ^ 2 < dist x o ^ 2 := by
    have := neg_of_mul_pos_right high mass.le
    linarith
  exact ⟨mass,(le_abs_self R).trans_lt (abs_lt_of_sq_lt_sq out dist_nonneg)⟩

/-- Let the charge of site i be positive and every other charge be at most its negative,
with two more distinct sites k and l. At a point that is not a site where the weights have
nonpositive sum, the potential is negative. -/
theorem strong (ki : k ≠ i) (li : l ≠ i) (kl : k ≠ l) (hi : 0 < q i)
    (big : ∀ j, j ≠ i → q j ≤ -q i) (hy : ∀ j, y ≠ p j)
    (mass : ∑ j, weight p q y j ≤ 0) : potential q p y < 0 := by
  by_contra high
  rw [not_lt] at high
  have r (j : Fin n) : 0 < dist y (p j) := dist_pos.mpr (hy j)
  have low (j : Fin n) (ji : j ≠ i) : q j < 0 := (big j ji).trans_lt (neg_neg_of_pos hi)
  have unfold : potential q p y = ∑ j, q j / dist y (p j) := rfl
  have far (j : Fin n) (ji : j ≠ i) : dist y (p i) < dist y (p j) := by
    obtain ⟨m,mi,mj⟩ : ∃ m, m ≠ i ∧ m ≠ j := by
      by_cases jk : j = k
      · exact ⟨l,li,fun e => kl (jk.symm.trans e.symm)⟩
      · exact ⟨k,ki,fun e => jk e.symm⟩
    have h : ∑ t ∈ ({i, j, m} : Finset (Fin n)), -(q t / dist y (p t)) ≤
        ∑ t, -(q t / dist y (p t)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ ht =>
        neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (low t fun e => ht (by rw [e]; exact mem_insert_self _ _)).le (r t).le)
    rw [sum_neg_distrib,sum_neg_distrib,neg_le_neg_iff,← unfold,
      sum_insert (by simp [ji.symm,mi.symm]),sum_pair mj.symm] at h
    have hj : q j / dist y (p j) ≤ -(q i / dist y (p j)) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (big j ji) (r j).le
    have hm : q m / dist y (p m) < 0 := div_neg_of_neg_of_pos (low m mi) (r m)
    by_contra near
    have := div_le_div_of_nonneg_left hi.le (r j) (not_lt.mp near)
    linarith
  have term (j : Fin n) (ji : j ≠ i) :
      0 < dist y (p i) ^ 2 * weight p q y j - q j / dist y (p j) := by
    have e : dist y (p i) ^ 2 * weight p q y j - q j / dist y (p j) =
        -q j * (dist y (p j) ^ 2 - dist y (p i) ^ 2) / dist y (p j) ^ 3 := by
      have := (r j).ne'
      rw [weight]
      field_simp
      ring
    rw [e]
    have gap : 0 < dist y (p j) ^ 2 - dist y (p i) ^ 2 := by nlinarith [far j ji,r i,r j]
    exact div_pos (mul_pos (neg_pos.mpr (low j ji)) gap) (pow_pos (r j) 3)
  have gain : 0 < ∑ j, (dist y (p i) ^ 2 * weight p q y j - q j / dist y (p j)) := by
    refine sum_pos' (fun j _ => ?_) ⟨k,mem_univ k,term k ki⟩
    by_cases ji : j = i
    · have := (r i).ne'
      rw [ji,weight]
      apply le_of_eq
      field_simp
      ring
    · exact (term j ji).le
  rw [sum_sub_distrib,← mul_sum,← unfold] at gain
  have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (r i).le 2) mass
  linarith

/-- Three charges at sites that are not on one line, one positive and each of the other
two at most its negative: at most one equilibrium has weights of nonpositive sum. -/
theorem strong_three {p : Fin 3 → Space} {q : Fin 3 → ℝ} {i k l : Fin 3}
    (line : ¬Collinear ℝ (Set.range p)) (ki : k ≠ i) (li : l ≠ i) (kl : k ≠ l)
    (hi : 0 < q i) (hk : q k ≤ -q i) (hl : q l ≤ -q i) : (light p q).Subsingleton := by
  have other : ∀ i k l j : Fin 3, k ≠ i → l ≠ i → k ≠ l → j ≠ k → j ≠ l → j = i := by
    decide
  have big (j : Fin 3) (ji : j ≠ i) : q j ≤ -q i := by
    by_cases jk : j = k
    · rw [jk]
      exact hk
    by_cases jl : j = l
    · rw [jl]
      exact hl
    exact absurd (other i k l j ki li kl jk jl) ji
  have low {z : Space} (hz : z ∈ light p q) : z ∈ {x ∈ light p q | potential q p x < 0} :=
    ⟨hz,strong ki li kl hi big (mem_iff.mp hz.1).1 hz.2⟩
  exact fun _ hx _ hx' => three_low line kl (hk.trans_lt (neg_neg_of_pos hi))
    (hl.trans_lt (neg_neg_of_pos hi)) (fun j jk jl => other i k l j ki li kl jk jl ▸ hi)
    (low hx) (low hx')

/-- Three charges at sites that are not on one line, one positive and each of the other
two at most its negative: at most two equilibria. -/
theorem strong_count {p : Fin 3 → Space} {q : Fin 3 → ℝ} {i k l : Fin 3}
    (line : ¬Collinear ℝ (Set.range p)) (ki : k ≠ i) (li : l ≠ i) (kl : k ≠ l)
    (hi : 0 < q i) (hk : q k ≤ -q i) (hl : q l ≤ -q i) : (equilibria q p).encard ≤ 2 := by
  have other : ∀ i k l j : Fin 3, k ≠ i → l ≠ i → k ≠ l → j ≠ i → j = k ∨ j = l := by
    decide
  have all : ∀ i k l : Fin 3, k ≠ i → l ≠ i → k ≠ l → (univ : Finset (Fin 3)) = {i, k, l} := by
    decide
  have neg (j : Fin 3) (ji : j ≠ i) : q j < 0 := by
    rcases other i k l j ki li kl ji with jk | jl
    · rw [jk]
      exact hk.trans_lt (neg_neg_of_pos hi)
    · rw [jl]
      exact hl.trans_lt (neg_neg_of_pos hi)
  have total : ∑ j, q j < 0 := by
    rw [all i k l ki li kl,sum_insert (by simp [ki.symm,li.symm]),sum_pair kl]
    linarith
  obtain ⟨x,hx⟩ := three_heavy line hi neg total
  have cover : equilibria q p ⊆ light p q ∪ heavy p q := fun y hy => by
    rcases le_total (∑ j, weight p q y j) 0 with h | h
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr ⟨hy,h⟩
  calc (equilibria q p).encard ≤ (light p q ∪ heavy p q).encard := Set.encard_le_encard cover
    _ ≤ (light p q).encard + (heavy p q).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add
      (Set.encard_le_one_iff_subsingleton.mpr (strong_three line ki li kl hi hk hl))
      (by rw [hx,Set.encard_singleton])
    _ = 2 := one_add_one_eq_two

/-- Three charges at sites that are not on one line and at distance R from o, two negative
and one positive: at most one equilibrium whose weights have nonpositive sum is nearer to o
than R. -/
theorem circum_three {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k l : Fin 3}
    (line : ¬Collinear ℝ (Set.range p)) (on : ∀ j, dist (p j) o = R) (kl : k ≠ l)
    (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ light p q | dist x o < R}.Subsingleton := by
  have nz (j : Fin 3) : q j ≠ 0 := by
    by_cases jk : j = k
    · rw [jk]
      exact hk.ne
    by_cases jl : j = l
    · rw [jl]
      exact hl.ne
    · exact (pos j jk jl).ne'
  have low {z : Space} (hz : z ∈ {x ∈ light p q | dist x o < R}) :
      z ∈ {x ∈ light p q | potential q p x < 0} :=
    ⟨hz.1,(circum_neg on hz.1.1
      (lt_of_le_of_ne hz.1.2 (three_mass line nz hz.1.1))).mpr hz.2⟩
  exact fun _ hx _ hx' => three_low line kl hk hl pos (low hx) (low hx')

/-- Sites that are not coplanar and at distance R from o, two negative charges at distinct
sites and every other charge positive: at most one equilibrium whose weights have negative
sum is nearer to o than R. -/
theorem circum_low (space : ¬Coplanar ℝ (Set.range p)) (on : ∀ j, dist (p j) o = R)
    (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ equilibria q p | ∑ j, weight p q x j < 0 ∧ dist x o < R}.Subsingleton := by
  have low {z : Space}
      (hz : z ∈ {x ∈ equilibria q p | ∑ j, weight p q x j < 0 ∧ dist x o < R}) :
      z ∈ {x ∈ light p q | potential q p x < 0} :=
    ⟨⟨hz.1,hz.2.1.le⟩,(circum_neg on hz.1 hz.2.1).mpr hz.2.2⟩
  exact fun _ hx _ hx' => low_space space kl hk hl pos (low hx) (low hx')

/-- Four charges at sites that are not coplanar and at distance R from o, two negative and
two positive: at most one equilibrium whose weights have nonpositive sum is nearer to o
than R. -/
theorem circum_four {p : Fin 4 → Space} {q : Fin 4 → ℝ} {k l : Fin 4}
    (space : ¬Coplanar ℝ (Set.range p)) (on : ∀ j, dist (p j) o = R) (kl : k ≠ l)
    (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ light p q | dist x o < R}.Subsingleton := by
  have free := Hidden.four_free space
  have mem {z : Space} (hz : z ∈ {x ∈ light p q | dist x o < R}) :
      z ∈ {x ∈ equilibria q p | ∑ j, weight p q x j < 0 ∧ dist x o < R} :=
    ⟨hz.1.1,lt_of_le_of_ne hz.1.2 (Hidden.free_mass free hk.ne (mem_iff.mp hz.1.1)),hz.2⟩
  exact fun _ hx _ hx' => circum_low space on (fun e => kl (free.injective e)) hk hl pos
    (mem hx) (mem hx')

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Count
