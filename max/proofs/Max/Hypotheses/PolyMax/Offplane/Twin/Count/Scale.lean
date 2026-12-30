import Max.Hypotheses.PolyMax.Offplane.Twin.Support

/-! # The potential against an equilibrium at another scale

Mark a set of sites and let every charge outside it be nonnegative. Let
x be an equilibrium whose weights have nonpositive sum and y a point
that is not a site, whose distance to every marked site is μ times that
of x, for one positive μ. Then the potential at y is at least
(3 μ² - 1) / (2 μ³) times the potential at x (`Count.scaled`). For μ
equal to one this is `Twin.marked_min`. The factor is at most one, so if
the potential at x is not positive, it is least at x among these points
(`Count.scaled_min`). If it is negative at x and has the same value at
y, then μ is one (`Count.scaled_one`).

At an equilibrium the potential is the sum of the weights times the
inner products of the displacements of the sites from two given points,
minus the sum of the weights times the inner product of the
displacements of the equilibrium from them (`Count.power`). With two
negative charges at sites k and l and every other charge positive, let
the displacements of every other site from sites k and l have negative
inner product. Then the potential is negative at each equilibrium whose
weights have zero sum (`Count.inside_neg`). By `Count.inside_iff` the
condition places every other site nearer to the midpoint of sites k
and l than half their distance, that is, strictly inside the ball on
the two sites as a diameter.

If a level of a linear function has the sites of positive charge
strictly above it and no site of negative charge above it, and some
charge is positive, then an equilibrium whose weights have nonpositive
sum has weights of negative sum and lies strictly below that level
(`Count.apart`). So no equilibrium is off a plane through all the sites
(`Count.apart_side`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Count

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {b : ℝ}
  {S : Finset (Fin n)} {k l : Fin n}

/-- Paired with the weights at an equilibrium x, the squared distances from a point y to
the sites sum to the potential at x plus the sum of the weights times the squared distance
from y to x. -/
theorem spread (hx : x ∈ equilibria q p) (y : Space) :
    ∑ j, weight p q x j * dist y (p j) ^ 2 =
      potential q p x + (∑ j, weight p q x j) * dist y x ^ 2 := by
  have away := (mem_iff.mp hx).1
  have cross : ∑ j, weight p q x j * ⟪y - x, x - p j⟫ = 0 := by
    have h := congrArg (fun z => ⟪y - x, z⟫) (mem_iff.mp hx).2
    simpa only [field,inner_sum,real_inner_smul_right,inner_zero_right] using h
  have each (j : Fin n) : weight p q x j * dist y (p j) ^ 2 =
      q j / dist x (p j) + weight p q x j * dist y x ^ 2 +
        2 * (weight p q x j * ⟪y - x, x - p j⟫) := by
    have r := (dist_pos.mpr (away j)).ne'
    have e : dist y (p j) ^ 2 = dist y x ^ 2 + 2 * ⟪y - x, x - p j⟫ + dist x (p j) ^ 2 := by
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← norm_add_sq_real,sub_add_sub_cancel]
    rw [e,weight]
    field_simp
    ring
  rw [sum_congr rfl fun j _ => each j,sum_add_distrib,sum_add_distrib,← mul_sum,cross,
    mul_zero,add_zero,← sum_mul]
  rfl

/-- With every charge outside the marked set S nonnegative, let x be an equilibrium whose
weights have nonpositive sum and y a point that is not a site, at μ times the distance of x
from every marked site, for a positive μ. The potential at y is at least
(3 μ² - 1) / (2 μ³) times the potential at x. -/
theorem scaled (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ light p q) (hy : ∀ j, y ≠ p j) {μ : ℝ}
    (hμ : 0 < μ) (same : ∀ i ∈ S, dist y (p i) = μ * dist x (p i)) :
    potential q p x * ((3 * μ ^ 2 - 1) / (2 * μ ^ 3)) ≤ potential q p y := by
  have away := (mem_iff.mp hx.1).1
  have term (j : Fin n) (_ : j ∈ univ) : q j * (3 / (2 * μ * dist x (p j)) -
      dist y (p j) ^ 2 / (2 * μ ^ 3 * dist x (p j) ^ 3)) ≤ q j / dist y (p j) := by
    have r := dist_pos.mpr (away j)
    have s := dist_pos.mpr (hy j)
    have e : q j / dist y (p j) - q j * (3 / (2 * μ * dist x (p j)) -
        dist y (p j) ^ 2 / (2 * μ ^ 3 * dist x (p j) ^ 3)) =
          q j * gap (μ * dist x (p j)) (dist y (p j)) := by
      rw [gap]
      field_simp
      ring
    rw [← sub_nonneg,e]
    by_cases h : j ∈ S
    · rw [same j h,gap_self,mul_zero]
    · exact mul_nonneg (pos j h) (gap_nonneg (mul_pos hμ r) s)
  have sum : ∑ j, q j * (3 / (2 * μ * dist x (p j)) -
      dist y (p j) ^ 2 / (2 * μ ^ 3 * dist x (p j) ^ 3)) ≤ potential q p y :=
    sum_le_sum term
  have eq : ∑ j, q j * (3 / (2 * μ * dist x (p j)) -
      dist y (p j) ^ 2 / (2 * μ ^ 3 * dist x (p j) ^ 3)) =
        3 / (2 * μ) * potential q p x -
          1 / (2 * μ ^ 3) * ∑ j, weight p q x j * dist y (p j) ^ 2 := by
    have pot : potential q p x = ∑ j, q j / dist x (p j) := rfl
    rw [pot,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have r := (dist_pos.mpr (away j)).ne'
    rw [weight]
    field_simp
  rw [eq,spread hx.1 y] at sum
  have mass : 1 / (2 * μ ^ 3) * ((∑ j, weight p q x j) * dist y x ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hx.2 (sq_nonneg _))
  have split : potential q p x * ((3 * μ ^ 2 - 1) / (2 * μ ^ 3)) =
      3 / (2 * μ) * potential q p x - 1 / (2 * μ ^ 3) * potential q p x := by
    field_simp
  rw [split]
  linarith [mul_add (1 / (2 * μ ^ 3)) (potential q p x)
    ((∑ j, weight p q x j) * dist y x ^ 2)]

/-- The factor (3 μ² - 1) / (2 μ³) is at most one for positive μ. -/
private theorem factor_le {μ : ℝ} (hμ : 0 < μ) : (3 * μ ^ 2 - 1) / (2 * μ ^ 3) ≤ 1 := by
  rw [div_le_one (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (μ - 1)) (by positivity : (0:ℝ) ≤ 2 * μ + 1)]

/-- With every charge outside the marked set S nonnegative, let x be an equilibrium whose
weights have nonpositive sum and whose potential is not positive. Among the points that are
not sites and whose distances to the marked sites are those of x times one positive number,
the potential is least at x. -/
theorem scaled_min (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ light p q) (low : potential q p x ≤ 0)
    (hy : ∀ j, y ≠ p j) {μ : ℝ} (hμ : 0 < μ) (same : ∀ i ∈ S, dist y (p i) = μ * dist x (p i)) :
    potential q p x ≤ potential q p y := by
  refine le_trans ?_ (scaled pos hx hy hμ same)
  nlinarith [mul_nonneg_of_nonpos_of_nonpos low (sub_nonpos.mpr (factor_le hμ))]

/-- With every charge outside the marked set S nonnegative, let x be an equilibrium whose
weights have nonpositive sum and whose potential is negative. If a point that is not a
site, at μ times the distance of x from every marked site for a positive μ, has the
potential of x, then μ is one. -/
theorem scaled_one (pos : ∀ j ∉ S, 0 ≤ q j) (hx : x ∈ light p q) (low : potential q p x < 0)
    (hy : ∀ j, y ≠ p j) {μ : ℝ} (hμ : 0 < μ) (same : ∀ i ∈ S, dist y (p i) = μ * dist x (p i))
    (eq : potential q p y = potential q p x) : μ = 1 := by
  have h := scaled pos hx hy hμ same
  rw [eq] at h
  have one : 1 ≤ (3 * μ ^ 2 - 1) / (2 * μ ^ 3) := by
    by_contra lt
    nlinarith [mul_pos_of_neg_of_neg low (sub_neg.mpr (not_le.mp lt))]
  rw [le_div_iff₀ (by positivity)] at one
  have cube := mul_nonneg (sq_nonneg (μ - 1)) hμ.le
  have zero : (μ - 1) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp zero)

/-- At an equilibrium x the potential is the sum of the weights times the inner products of
the displacements of the sites from two points a and c, minus the sum of the weights times
the inner product of the displacements of x from a and c. -/
theorem power (hx : x ∈ equilibria q p) (a c : Space) :
    potential q p x = ∑ j, weight p q x j * ⟪p j - a, p j - c⟫ -
      (∑ j, weight p q x j) * ⟪x - a, x - c⟫ := by
  have away := (mem_iff.mp hx).1
  have cross : ∑ j, weight p q x j * ⟪x - p j, x - a + (x - c)⟫ = 0 := by
    have h := congrArg (fun z => ⟪z, x - a + (x - c)⟫) (mem_iff.mp hx).2
    simpa only [field,sum_inner,real_inner_smul_left,inner_zero_left] using h
  have each (j : Fin n) : weight p q x j * ⟪p j - a, p j - c⟫ =
      q j / dist x (p j) + weight p q x j * ⟪x - a, x - c⟫ -
        weight p q x j * ⟪x - p j, x - a + (x - c)⟫ := by
    have r := (dist_pos.mpr (away j)).ne'
    have e : ⟪p j - a, p j - c⟫ =
        ⟪x - a, x - c⟫ - ⟪x - p j, x - a + (x - c)⟫ + dist x (p j) ^ 2 := by
      rw [dist_eq_norm,← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,inner_add_right]
      linarith [real_inner_comm x a,real_inner_comm x c,real_inner_comm x (p j),
        real_inner_comm a c,real_inner_comm a (p j),real_inner_comm c (p j)]
    rw [e,weight]
    field_simp
    ring
  rw [sum_congr rfl fun j _ => each j,sum_sub_distrib,sum_add_distrib,cross,sub_zero,
    ← sum_mul,add_sub_cancel_right]
  rfl

/-- The displacements of a point z from two points a and c have negative inner product
exactly when z is nearer to the midpoint of a and c than half the distance from a to c. -/
theorem inside_iff (a c z : Space) :
    ⟪z - a, z - c⟫ < 0 ↔ dist z ((1 / 2 : ℝ) • (a + c)) < dist a c / 2 := by
  have key : dist z ((1 / 2 : ℝ) • (a + c)) ^ 2 - (dist a c / 2) ^ 2 = ⟪z - a, z - c⟫ := by
    rw [dist_eq_norm,dist_eq_norm,div_pow,norm_sub_sq_real,norm_sub_sq_real,norm_smul,mul_pow,
      norm_add_sq_real,real_inner_smul_right,inner_add_right,inner_sub_left,inner_sub_right,
      inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm a z,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  rw [← key,sub_neg,sq_lt_sq₀ dist_nonneg (by positivity)]

/-- With the charges of sites k and l negative and every other charge positive, let the
displacements of every other site from sites k and l have negative inner product. The
potential is then negative at each equilibrium whose weights have zero sum. -/
theorem inside_neg (hk : q k < 0) (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (ball : ∀ j, j ≠ k → j ≠ l → ⟪p j - p k, p j - p l⟫ < 0) (hx : x ∈ equilibria q p)
    (mass : ∑ j, weight p q x j = 0) : potential q p x < 0 := by
  have away := (mem_iff.mp hx).1
  have r (j : Fin n) := pow_pos (dist_pos.mpr (away j)) 3
  rw [power hx (p k) (p l),mass,zero_mul,sub_zero]
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ -(weight p q x j * ⟪p j - p k, p j - p l⟫) := by
    by_cases jk : j = k
    · rw [jk,sub_self,inner_zero_left,mul_zero,neg_zero]
    by_cases jl : j = l
    · rw [jl,sub_self,inner_zero_right,mul_zero,neg_zero]
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos (pos j jk jl) (r j)) (ball j jk jl))).le
  obtain ⟨j,jk,jl⟩ : ∃ j, j ≠ k ∧ j ≠ l := by
    by_contra! none
    have neg (j : Fin n) : weight p q x j < 0 := by
      by_cases jk : j = k
      · exact jk ▸ div_neg_of_neg_of_pos hk (r k)
      · exact none j jk ▸ div_neg_of_neg_of_pos hl (r l)
    have h := sum_pos' (f := fun j => -weight p q x j) (fun j _ => (neg_pos.mpr (neg j)).le)
      ⟨k,mem_univ k,neg_pos.mpr (neg k)⟩
    rw [sum_neg_distrib,mass,neg_zero] at h
    exact lt_irrefl _ h
  have h := sum_pos' term ⟨j,mem_univ j,
    neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos (pos j jk jl) (r j)) (ball j jk jl))⟩
  rw [sum_neg_distrib] at h
  exact neg_pos.mp h

/-- Let every site of positive charge lie strictly above the level γ of the inner product
with u, no site of negative charge lie above it, and some charge be positive. An
equilibrium whose weights have nonpositive sum then has weights of negative sum and lies
strictly below that level. -/
theorem apart {u : Space} {γ : ℝ} (pos : ∀ j, 0 < q j → γ < ⟪u, p j⟫)
    (neg : ∀ j, q j < 0 → ⟪u, p j⟫ ≤ γ) (some : ∃ j, 0 < q j) (hx : x ∈ light p q) :
    ∑ j, weight p q x j < 0 ∧ ⟪u, x⟫ < γ := by
  have away := (mem_iff.mp hx.1).1
  have r (j : Fin n) := pow_pos (dist_pos.mpr (away j)) 3
  have cross : ∑ j, weight p q x j * ⟪u, x - p j⟫ = 0 := by
    have h := congrArg (fun z => ⟪u, z⟫) (mem_iff.mp hx.1).2
    simpa only [field,inner_sum,real_inner_smul_right,inner_zero_right] using h
  have eq : ∑ j, weight p q x j * (⟪u, p j⟫ - γ) =
      (∑ j, weight p q x j) * (⟪u, x⟫ - γ) := by
    rw [sum_mul,← sub_eq_zero,← sum_sub_distrib,← neg_eq_zero,← sum_neg_distrib,← cross]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_sub_right]
    ring
  have term (j : Fin n) (_ : j ∈ univ) : 0 ≤ weight p q x j * (⟪u, p j⟫ - γ) := by
    rcases lt_trichotomy (q j) 0 with lt | zero | gt
    · exact mul_nonneg_of_nonpos_of_nonpos (div_neg_of_neg_of_pos lt (r j)).le
        (sub_nonpos.mpr (neg j lt))
    · rw [weight,zero,zero_div,zero_mul]
    · exact (mul_pos (div_pos gt (r j)) (sub_pos.mpr (pos j gt))).le
  obtain ⟨j,hj⟩ := some
  have prod := sum_pos' term ⟨j,mem_univ j,mul_pos (div_pos hj (r j)) (sub_pos.mpr (pos j hj))⟩
  rw [eq] at prod
  have light : ∑ j, weight p q x j < 0 := lt_of_le_of_ne hx.2 fun zero => by
    rw [zero,zero_mul] at prod
    exact lt_irrefl _ prod
  refine ⟨light,?_⟩
  by_contra above
  exact prod.not_ge (mul_nonpos_of_nonpos_of_nonneg light.le (sub_nonneg.mpr (not_lt.mp above)))

/-- Let every site lie in one plane, every site of positive charge lie strictly above the
level γ of the inner product with u, no site of negative charge lie above it, and some
charge be positive. Then no equilibrium is off the plane. -/
theorem apart_side (level : ∀ j, ⟪v, p j⟫ = b) {u : Space} {γ : ℝ}
    (pos : ∀ j, 0 < q j → γ < ⟪u, p j⟫) (neg : ∀ j, q j < 0 → ⟪u, p j⟫ ≤ γ)
    (some : ∃ j, 0 < q j) (s : ℝ) : side p q v b s = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (apart pos neg some (side_light level hx)).1.not_ge (side_heavy level hx).2

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Count
