import Max.Arithmetic.FourLogMinors
import Max.Arithmetic.FourLogReduction
import Mathlib.Algebra.BigOperators.Fin

/-!
. Sharp weighted bounds from the six Plücker coordinates.

The sum of their absolute values controls the reduced cost product within
a factor of two. It also bounds the crossed coefficient with factor 25/16.
Both inequalities allow zero weights and arbitrary integral columns.
-/

namespace Max.Arithmetic.FourLogGeometry

open FourLogProjection FourLogDescent FourLogMinors FourLogReduction

set_option autoImplicit false

private def scale (h : Fin 4 → ℕ) (u : Vector4) : Vector4 := fun i => u i * h i

def weightedMinor (h : Fin 4 → ℕ) (u v : Vector4) (i j : Fin 4) : ℤ :=
  minor (scale h u) (scale h v) i j

/-- Sum of the six absolute weighted minors, grouped in complementary pairs. -/
def area (h : Fin 4 → ℕ) (u v : Vector4) : ℕ :=
  let d := weightedMinor h u v
  ((d 0 1).natAbs + (d 2 3).natAbs) + ((d 0 2).natAbs + (d 1 3).natAbs) +
    ((d 0 3).natAbs + (d 1 2).natAbs)

variable {h : Fin 4 → ℕ} {u v : Vector4}

theorem weightedMinor_eq (i j : Fin 4) :
    weightedMinor h u v i j = minor u v i j * h i * h j := by
  unfold weightedMinor minor scale
  ring

theorem area_combine (a b c d : ℤ) :
    area h (combine u v a b) (combine u v c d) = (a * d - b * c).natAbs * area h u v := by
  have he (i j : Fin 4) : weightedMinor h (combine u v a b) (combine u v c d) i j =
      (a * d - b * c) * weightedMinor h u v i j := by
    simp only [weightedMinor_eq, minor, combine]
    ring
  simp only [area, he, Int.natAbs_mul, Nat.mul_add]

theorem area_invariant {a b c d : ℤ} (hd : (a * d - b * c).natAbs = 1) :
    area h (combine u v a b) (combine u v c d) = area h u v := by
  rw [area_combine, hd, one_mul]

/-- Product lost to cancellation of like-signed cross terms in one sign class. -/
private def overlap (a b : Fin 4 → ℕ) : ℕ :=
  ∑ i, ∑ j, min (a i * b j) (b i * a j)

private lemma overlap_le (a b : Fin 4 → ℕ) :
    overlap a b ≤ (∑ i, a i) * (∑ i, b i) := by
  rw [Finset.sum_mul]
  simp only [overlap, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => min_le_left _ _

private lemma overlap_cap (a b : Fin 4 → ℕ) {A : ℕ}
    (hc : 2 * (∑ i, min (a i) (b i)) ≤ A) :
    2 * overlap a b ≤ A * max (∑ i, a i) (∑ i, b i) := by
  let D := max (∑ i, a i) (∑ i, b i)
  have bound (i) : (∑ j, min (a i * b j) (b i * a j)) ≤ min (a i) (b i) * D := by
    rw [← Nat.mul_min_mul_right]
    apply le_min
    · apply le_trans _ (Nat.mul_le_mul_left (a i) (le_max_right _ _))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => min_le_left _ _
    · apply le_trans _ (Nat.mul_le_mul_left (b i) (le_max_left _ _))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => min_le_right _ _
  refine le_trans ?_ (Nat.mul_le_mul_right D hc)
  rw [mul_assoc, Finset.sum_mul]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => bound i)

/-- Order the sign classes by their contributions to the first column. -/
private lemma two_classes_aux {p q x y s t : ℕ}
    (hp : p ≤ q) (hord : p + q ≤ x + y) (hs : s ≤ p * x) (ht : t ≤ q * y)
    (hcap : 2 * t ≤ (p + q) * max q y) : 2 * (s + t) ≤ (p + q) * (x + y) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
  rcases le_total y x with hy | hy
  · nlinarith only [hs, ht, Nat.mul_le_mul_left r hy]
  rcases le_total (p + r) y with hq | hq
  · rw [max_eq_right hq] at hcap
    nlinarith only [hs, hcap, Nat.mul_le_mul_right x hp]
  rw [max_eq_left hq] at hcap
  have hxy : p + (p + r) ≤ 2 * y := by omega
  nlinarith only [hs, hcap, Nat.mul_le_mul_left p hxy, Nat.mul_le_mul_left r hord]

private lemma two_classes {p q x y s t : ℕ}
    (hord : p + q ≤ x + y) (hs : s ≤ p * x) (ht : t ≤ q * y)
    (h₁ : 2 * s ≤ (p + q) * max p x) (h₂ : 2 * t ≤ (p + q) * max q y) :
    2 * (s + t) ≤ (p + q) * (x + y) := by
  rcases le_total p q with hp | hq
  · exact two_classes_aux hp hord hs ht h₂
  rw [add_comm p q, add_comm x y] at hord
  rw [add_comm p q] at h₁
  rw [add_comm s t, add_comm p q, add_comm x y]
  exact two_classes_aux hq hord ht hs h₁

private lemma same_sign {a b : ℤ} (h : 0 ≤ a * b) :
    (a - b).natAbs + 2 * min a.natAbs b.natAbs = a.natAbs + b.natAbs := by
  rcases mul_nonneg_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma opp_sign {a b : ℤ} (h : a * b ≤ 0) :
    (a - b).natAbs = a.natAbs + b.natAbs := by
  rcases mul_nonpos_iff.mp h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private def pos (a b : Vector4) (i : Fin 4) :=
  if 0 ≤ a i * b i then (a i).natAbs else 0

private def neg (a b : Vector4) (i : Fin 4) :=
  if 0 ≤ a i * b i then 0 else (a i).natAbs

private lemma split_mass (a b : Vector4) :
    (∑ i, pos a b i) + (∑ i, neg a b i) = ∑ i, (a i).natAbs := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold pos neg; split <;> simp

private lemma diagonals (a b : Vector4) :
    (∑ i, (a i - b i).natAbs) + 2 * (∑ i, min (pos a b i) (pos b a i)) =
      (∑ i, (a i).natAbs) + (∑ i, (b i).natAbs) ∧
    (∑ i, (a i + b i).natAbs) + 2 * (∑ i, min (neg a b i) (neg b a i)) =
      (∑ i, (a i).natAbs) + (∑ i, (b i).natAbs) := by
  constructor <;> rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _
  · unfold pos
    rw [mul_comm (b i)]
    split
    · exact same_sign (by assumption)
    · simpa using opp_sign (show a i * b i ≤ 0 by omega)
  · unfold neg
    rw [mul_comm (b i)]
    split
    · simpa using opp_sign (show a i * -b i ≤ 0 by rw [mul_neg]; omega)
    · simpa using same_sign (show 0 ≤ a i * -b i by rw [mul_neg]; omega)

private lemma entry (a b : Vector4) (i j : Fin 4) :
    (minor a b i j).natAbs + 2 *
      (min (pos a b i * pos b a j) (pos b a i * pos a b j) +
       min (neg a b i * neg b a j) (neg b a i * neg a b j)) =
      (a i).natAbs * (b j).natAbs + (b i).natAbs * (a j).natAbs := by
  have he : a i * b j * (b i * a j) = a i * b i * (a j * b j) := by ring
  unfold pos neg minor
  rw [mul_comm (b i) (a i), mul_comm (b j) (a j), mul_comm (a j) (b i)]
  by_cases hi : 0 ≤ a i * b i <;> by_cases hj : 0 ≤ a j * b j
  · simpa [hi, hj, Int.natAbs_mul] using same_sign (he.symm ▸ mul_nonneg hi hj :
      0 ≤ a i * b j * (b i * a j))
  · simpa [hi, hj, Int.natAbs_mul] using opp_sign (he.symm ▸
      mul_nonpos_of_nonneg_of_nonpos hi (le_of_not_ge hj) : a i * b j * (b i * a j) ≤ 0)
  · simpa [hi, hj, Int.natAbs_mul] using opp_sign (he.symm ▸
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hi) hj : a i * b j * (b i * a j) ≤ 0)
  · simpa [hi, hj, Int.natAbs_mul] using same_sign (he.symm ▸
      mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge hj) :
      0 ≤ a i * b j * (b i * a j))

private lemma cost_eq (h : Fin 4 → ℕ) (u : Vector4) :
    (∑ i, (scale h u i).natAbs) = cost h u := by
  simp only [Fin.sum_univ_four, scale, Int.natAbs_mul, Int.natAbs_natCast, cost]
  ac_rfl

private lemma double_area (h : Fin 4 → ℕ) (u v : Vector4) :
    (∑ i, ∑ j, (minor (scale h u) (scale h v) i j).natAbs) = 2 * area h u v := by
  have symm (i j) : (weightedMinor h u v i j).natAbs = (weightedMinor h u v j i).natAbs := by
    unfold weightedMinor minor
    omega
  change (∑ i, ∑ j, (weightedMinor h u v i j).natAbs) = _
  have diag (i) : (weightedMinor h u v i i).natAbs = 0 := by simp [weightedMinor, minor]
  simp only [Fin.sum_univ_four, area, diag, symm 1 0, symm 2 0, symm 3 0,
    symm 2 1, symm 3 1, symm 3 2]
  omega

private lemma area_identity (h : Fin 4 → ℕ) (u v : Vector4) :
    let a := scale h u
    let b := scale h v
    area h u v + (overlap (pos a b) (pos b a) + overlap (neg a b) (neg b a)) =
      cost h u * cost h v := by
  intro a b
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => entry a b i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at he
  rw [double_area, cost_eq, cost_eq, mul_comm (cost h v)] at he
  unfold overlap
  omega

theorem area_le_product : area h u v ≤ cost h u * cost h v := by
  rw [← area_identity]
  exact Nat.le_add_right _ _

/-- The two diagonals limit cancellation in the two sign classes separately. -/
theorem product_le_twice_area (r : Reduced h u v) :
    cost h u * cost h v ≤ 2 * area h u v := by
  let a := scale h u
  let b := scale h v
  have hu : (∑ i, pos a b i) + (∑ i, neg a b i) = cost h u :=
    (split_mass a b).trans (cost_eq h u)
  have hv : (∑ i, pos b a i) + (∑ i, neg b a i) = cost h v :=
    (split_mass b a).trans (cost_eq h v)
  obtain ⟨hm, hp⟩ := diagonals a b
  have sub (i) : a i - b i = scale h (u - v) i := (sub_mul _ _ _).symm
  have add (i) : a i + b i = scale h (u + v) i := (add_mul _ _ _).symm
  simp only [sub, add] at hm hp
  rw [cost_eq, cost_eq h u, cost_eq h v] at hm hp
  have hs : 2 * (∑ i, min (pos a b i) (pos b a i)) ≤ cost h u := by
    have := r.minus
    omega
  have ht : 2 * (∑ i, min (neg a b i) (neg b a i)) ≤ cost h u := by
    have := r.plus
    omega
  have hh := two_classes (hu.le.trans (r.ordered.trans hv.ge))
    (overlap_le _ _) (overlap_le _ _)
    (overlap_cap _ _ (hs.trans hu.ge)) (overlap_cap _ _ (ht.trans hu.ge))
  rw [hu, hv] at hh
  have he := area_identity h u v
  dsimp only [a, b] at hh
  dsimp only at he
  omega

/-- The three complementary pairs of minors cannot all be large. -/
theorem plucker (h : Fin 4 → ℕ) (u v : Vector4) :
    let d := weightedMinor h u v
    d 0 1 * d 2 3 + d 0 3 * d 1 2 = d 0 2 * d 1 3 := by
  simp only [weightedMinor, minor]
  ring

private lemma abs_three {a b c : ℤ} {M : ℕ} (he : a + b = c)
    (ha : a.natAbs ≤ M) (hb : b.natAbs ≤ M) (hc : c.natAbs ≤ M) :
    a.natAbs + b.natAbs + c.natAbs ≤ 2 * M := by
  omega

private lemma pair_bound {D a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) :
    D * (a + b) ≤ D * D + a * b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  nlinarith only [Nat.mul_le_mul_left m hb]

theorem area_le_five_mul {D : ℕ} (hD : ∀ i j, (weightedMinor h u v i j).natAbs ≤ D) :
    area h u v ≤ 5 * D := by
  by_cases hz : D = 0
  · subst D
    have he (i j) := Nat.eq_zero_of_le_zero (hD i j)
    simp [area, he]
  have pair (i j k l) : (weightedMinor h u v i j * weightedMinor h u v k l).natAbs ≤ D * D := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hD i j) (hD k l)
  have hp := abs_three (plucker h u v) (pair 0 1 2 3) (pair 0 3 1 2) (pair 0 2 1 3)
  simp only [Int.natAbs_mul] at hp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  unfold area
  nlinarith only [hp, pair_bound (hD 0 1) (hD 2 3), pair_bound (hD 0 2) (hD 1 3),
    pair_bound (hD 0 3) (hD 1 2)]

/-- A bound on each minor suffices when their sum is unavailable. -/
theorem product_le_ten_mul (r : Reduced h u v) {D : ℕ}
    (hD : ∀ i j, (weightedMinor h u v i j).natAbs ≤ D) :
    cost h u * cost h v ≤ 10 * D := by
  exact (product_le_twice_area r).trans ((Nat.mul_le_mul_left 2 (area_le_five_mul hD)).trans_eq
    (by ring))

/-- Saturation and fixed unit weights still allow ratios arbitrarily close to two. -/
theorem twice_area_sharp (k : ℕ) :
    let h : Fin 4 → ℕ := fun _ => 1
    ∃ u v, content u v = 1 ∧ Reduced h u v ∧
      2 * k * area h u v < k * (cost h u * cost h v) + area h u v := by
  intro h
  let n := 2 * k
  let u : Vector4 := ![n, n, 1, 0]
  let v : Vector4 := ![n, -n, 0, 1]
  have hu : cost h u = 2 * n + 1 := by simp [h, u, cost]; omega
  have hv : cost h v = 2 * n + 1 := by simp [h, v, cost]; omega
  have ha : area h u v = 2 * n * n + 4 * n + 1 := by
    have he : minor u v 0 1 = -↑(2 * n * n) := by simp [minor, u, v]; ring
    have hs : (minor u v 0 1).natAbs = 2 * n * n := by
      rw [he, Int.natAbs_neg, Int.natAbs_natCast]
    simp only [area, weightedMinor_eq, Int.natAbs_mul, hs]
    simp [minor, h, u, v]
    ring
  refine ⟨u, v, ?_, ?_, ?_⟩
  · simp [content, minor, u, v]
  · constructor
    · rw [hu, hv]
    · rw [hv]
      simp [cost, h, u, v]
      omega
    · rw [hv]
      simp [cost, h, u, v]
      omega
  · rw [ha, hu, hv]
    unfold n
    nlinarith

private lemma content_of_pair {u v : Vector4} {r s : ℤ}
    (he : minor u v 0 1 * r + minor u v 2 3 * s = 1) : content u v = 1 := by
  have hd : content u v ∣ content u v := dvd_refl _
  have hg : content u v ∣ (minor u v 0 1).natAbs ∧
      content u v ∣ (minor u v 2 3).natAbs := by
    simp only [content, Nat.dvd_gcd_iff] at hd
    exact ⟨hd.1.1.1, hd.2.2⟩
  have h01 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hg.1)
  have h23 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hg.2)
  have h := dvd_add (dvd_mul_of_dvd_left h01 r) (dvd_mul_of_dvd_left h23 s)
  rw [he] at h
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp h)

/-- A saturated family whose ratio to the largest minor tends to nine. -/
theorem nine_family (n : ℕ) (hn : 0 < n) :
    let h : Fin 4 → ℕ := fun _ => 1
    let D := 16 * n ^ 2 + 5 * n
    ∃ u v, content u v = 1 ∧ Reduced h u v ∧
      (∀ i j, (weightedMinor h u v i j).natAbs ≤ D) ∧
      (weightedMinor h u v 1 3).natAbs = D ∧ cost h u * cost h v + 1 = 144 * n ^ 2 ∧
      ∀ k : ℕ, 3 * k ≤ n → 9 * k * D < k * (cost h u * cost h v) + D := by
  intro h D
  let u : Vector4 := ![2 * (n : ℤ) - 1, 2 * n, 3 * n, 5 * n]
  let v : Vector4 := ![-4 * (n : ℤ), -4 * n - 1, 2 * n, -2 * n]
  have hu : cost h u + 1 = 12 * n := by simp [cost, h, u]; omega
  have hv : cost h v = 12 * n + 1 := by simp [cost, h, v]; omega
  have hD : (D : ℤ) = 16 * (n : ℤ) ^ 2 + 5 * n := by simp [D]
  have hprod : cost h u * cost h v + 1 = 144 * n ^ 2 := by
    rw [hv]
    nlinarith only [hu, congrArg (fun z => z * n) hu]
  refine ⟨u, v, ?_, ?_, ?_, ?_, hprod, ?_⟩
  · apply content_of_pair (r := 1 - 2 * (n : ℤ) + 4 * n ^ 2 - 8 * n ^ 3) (s := -(n : ℤ) ^ 2)
    simp [minor, u, v]
    ring
  · constructor
    · omega
    · simp [cost, h, u, v]
      omega
    · simp [cost, h, u, v]
      omega
  · intro i j
    have hn2 : 0 ≤ (n : ℤ) ^ 2 := sq_nonneg _
    fin_cases i <;> fin_cases j <;> simp [weightedMinor_eq, h, minor, u, v] <;>
      ring_nf <;> omega
  · have he : weightedMinor h u v 1 3 = D := by
      rw [hD]
      simp [weightedMinor_eq, h, minor, u, v]
      ring
    rw [he, Int.natAbs_natCast]
  · intro k hk
    unfold D
    nlinarith only [hn, hk, Nat.mul_le_mul_right n hk, Nat.zero_le (n ^ 2),
      congrArg (fun z => k * z) hprod]

/-- For t ≥ 2c the smaller term is at most c, hence ab ≤ c(t-c).
The remaining inequality reduces to the square of 2t - 5c. -/
private lemma scalar_bound {a b c t H : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t = a + b) (hmin : a ≤ c ∨ b ≤ c) (hs : 4 * H + (t - c) ^ 2 ≤ 4 * a * b) :
    16 * t * H ≤ 25 * a * b * c := by
  have ht₀ : 0 ≤ t := by omega
  have h := mul_le_mul_of_nonneg_left hs ht₀
  by_cases hsmall : 16 * t ≤ 25 * c
  · have hh := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha hb)
    linarith only [h, hh, mul_nonneg ht₀ (sq_nonneg (t - c))]
  have hp : 0 ≤ 16 * t - 25 * c := by omega
  rcases le_total t (2 * c) with ht' | ht'
  · have hab : 0 ≤ t ^ 2 - 4 * a * b := by rw [ht]; nlinarith [sq_nonneg (a - b)]
    have hy : 0 ≤ 16 * c - 7 * t := by omega
    linarith only [h, mul_nonneg hp hab, mul_nonneg (mul_nonneg hc ht₀) hy]
  have hab : 0 ≤ c * (t - c) - a * b := by
    rcases hmin with hmin | hmin
    · have hb' : 0 ≤ b - c := by omega
      rw [ht]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmin) hb']
    · have ha' : 0 ≤ a - c := by omega
      rw [ht]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hmin) ha']
  linarith only [h, mul_nonneg hp hab,
    mul_nonneg (sq_nonneg (2 * t - 5 * c)) (show 0 ≤ t - c by omega)]

private lemma overlap_floor (a b : Fin 4 → ℕ) :
    (∑ i, min (a i) (b i)) ^ 2 ≤ overlap a b := by
  rw [pow_two, Finset.sum_mul]
  simp only [overlap, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    le_min (Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _))
      (Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _))

/-- Cancellation of mass m in a sum consumes at least m² of the product. -/
theorem cancellation (h : Fin 4 → ℕ) (u v : Vector4) :
    ∃ m : ℕ, cost h (u + v) + 2 * m = cost h u + cost h v ∧
      area h u v + m ^ 2 ≤ cost h u * cost h v := by
  let a := scale h u
  let b := scale h v
  refine ⟨∑ i, min (neg a b i) (neg b a i), ?_, ?_⟩
  · have he := (diagonals a b).2
    have add (i) : a i + b i = scale h (u + v) i := (add_mul _ _ _).symm
    simp only [add] at he
    rw [cost_eq, cost_eq h u, cost_eq h v] at he
    exact he
  · rw [← area_identity]
    exact Nat.add_le_add_left ((overlap_floor _ _).trans (Nat.le_add_left _ _)) _

private def multiple (x : ℤ) (u : Vector4) : Vector4 := fun i => x * u i

private lemma cost_multiple (x : ℤ) (u : Vector4) : cost h (multiple x u) = x.natAbs * cost h u := by
  simp only [cost, multiple, Int.natAbs_mul, Nat.mul_add, Nat.mul_assoc]

private lemma weighted_minimum (r : Reduced h u v) (x y : ℤ) :
    x.natAbs * cost h u ≤ cost h (combine u v x y) ∨
    y.natAbs * cost h v ≤ cost h (combine u v x y) := by
  have hd := r.diagonal_minimum x y
  rcases le_total x.natAbs y.natAbs with hxy | hyx
  · rw [min_eq_left hxy] at hd
    exact Or.inl ((Nat.mul_le_mul_left _ r.ordered).trans hd)
  · rw [min_eq_right hyx] at hd
    exact Or.inr hd

private lemma area_multiple (x y : ℤ) :
    area h (multiple x u) (multiple y v) = x.natAbs * y.natAbs * area h u v := by
  have he := area_combine (h := h) (u := u) (v := v) x 0 0 y
  rw [show combine u v x 0 = multiple x u by funext i; simp [combine, multiple],
    show combine u v 0 y = multiple y v by funext i; simp [combine, multiple]] at he
  simpa [Int.natAbs_mul] using he

/-- With A = C(u), B = C(v), the crossed coefficient |x|/B + |y|/A
is bounded by 25 C(xu + yv) / (16 area). We clear denominators. -/
theorem crossed_bound (r : Reduced h u v) (x y : ℤ) :
    16 * (x.natAbs * cost h u + y.natAbs * cost h v) * area h u v ≤
      25 * cost h u * cost h v * cost h (combine u v x y) := by
  by_cases hz : x.natAbs * y.natAbs = 0
  · have he : x.natAbs * cost h u + y.natAbs * cost h v = cost h (combine u v x y) := by
      rcases Nat.mul_eq_zero.mp hz with hx | hy
      · have hx' := Int.natAbs_eq_zero.mp hx
        rw [hx', show combine u v 0 y = multiple y v by funext i; simp [combine, multiple],
          cost_multiple]; simp
      · have hy' := Int.natAbs_eq_zero.mp hy
        rw [hy', show combine u v x 0 = multiple x u by funext i; simp [combine, multiple],
          cost_multiple]; simp
    rw [he]
    nlinarith only [Nat.mul_le_mul_left (cost h (combine u v x y))
      (area_le_product (h := h) (u := u) (v := v)), Nat.zero_le (cost h u * cost h v *
        cost h (combine u v x y))]
  obtain ⟨m, hm, hs⟩ := cancellation h (multiple x u) (multiple y v)
  rw [show multiple x u + multiple y v = combine u v x y from rfl,
    cost_multiple, cost_multiple] at hm
  rw [area_multiple, cost_multiple, cost_multiple] at hs
  have hmin := weighted_minimum r x y
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  let a := x.natAbs * cost h u
  let b := y.natAbs * cost h v
  let c := cost h (combine u v x y)
  let H := x.natAbs * y.natAbs * area h u v
  have ht : (↑(a + b) : ℤ) - c = 2 * m := by omega
  have hsq : 4 * (H : ℤ) + ((↑(a + b) : ℤ) - c) ^ 2 ≤ 4 * a * b := by
    rw [ht]
    have hs' : (H : ℤ) + (m : ℤ) ^ 2 ≤ (a : ℤ) * b := by exact_mod_cast hs
    linarith only [hs']
  have h' := scalar_bound (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    (Int.natCast_nonneg c) (Int.natCast_add a b) (by exact_mod_cast hmin) hsq
  have hr : 16 * (a + b) * H ≤ 25 * a * b * c := by exact_mod_cast h'
  unfold a b c H at hr
  linarith only [hr]

/-- Both coefficients are nonzero and coprime. The factor 25/16 is attained. -/
theorem crossed_bound_sharp :
    let h : Fin 4 → ℕ := fun _ => 1
    let u : Vector4 := ![0, 0, 1, 1]
    let v : Vector4 := ![0, 1, -3, 0]
    let c := combine u v 3 1
    content u v = 1 ∧ Reduced h u v ∧ area h u v = 5 ∧ cost h c = 4 ∧
      16 * (3 * cost h u + cost h v) * area h u v =
        25 * cost h u * cost h v * cost h c := by
  refine ⟨by decide, by constructor <;> decide, by decide, by decide, by decide⟩

end Max.Arithmetic.FourLogGeometry
