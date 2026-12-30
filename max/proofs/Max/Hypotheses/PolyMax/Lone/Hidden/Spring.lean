import Max.Hypotheses.PolyMax.Lone.Hidden.Middle

/-! # Springs at the marked sites

Sites lie in a real inner product space. Mark a set S of sites and give
each marked site a constant. `Hidden.spring` is the potential of the
charges outside S plus, for each marked site, its constant times the
squared distance to it. The charges of the marked sites do not enter.
The spring function of a point z is the one whose constants are minus
half the weights at z of the marked sites.

From an equilibrium z to any point, the spring function of z changes by
the sum over the sites outside S of the charge times the height
`Lone.gap`, minus half the sum of the weights at z times the squared
distance (`Hidden.spring_excess`). So if every charge outside S is
nonnegative, an equilibrium whose weights have nonpositive sum
minimizes its spring function among the points that are not sites
outside S (`Hidden.light_spring`).

Along a line, `Hidden.line` and `Hidden.dist_line` expand a spring
function to second order, and `Hidden.quad_min` reads the two
conditions for a local minimum at a point that is not a site
(`Hidden.spring_second`). Now let all sites lie in one hyperplane
⟪ν, ·⟫ = b, with ν a unit vector. A point that is not a site and at
which its spring function has a local minimum is an equilibrium whose
weights have nonpositive sum (`Hidden.spring_light`): the first
condition in the direction of the field gives the equilibrium, and the
two conditions in the direction ν give the sign. No sign of a charge is
used. With every charge outside S nonnegative, the equilibria whose
weights have nonpositive sum are thus the points that are not sites and
minimize their spring function among the points that are not sites
outside S (`Hidden.light_iff_spring`), or equivalently among the points
that are not sites (`Hidden.light_iff_away`).

Let the charges outside S be positive. With the sites in such a
hyperplane, two points that minimize the same spring function among the
points that are not sites outside S are at equal distances from every
site outside S, whatever the constants (`Hidden.spring_dist`):
otherwise the point of `Hidden.middle` would have a smaller value. In a
nontrivial space of finite dimension, with no hyperplane assumed, a
spring function whose constants on S are nonnegative and not all zero
has a minimizer among the points that are not sites outside S
(`Hidden.spring_exists`).

A spring function is affine in its constants (`Hidden.spring_affine`).
So at every point that is not a site outside S, the function with the
constants c t + d t', for nonnegative c and d of sum one, is at least
c times the least value among those points of the function with the
constants t plus d times that of the function with the constants t',
if both are attained (`Hidden.spring_concave`).

For charges of any signs, take for S the sites of negative charge. An
equilibrium whose weights have nonpositive sum then minimizes, among
the points that are not sites of nonnegative charge, a spring function
whose constants are indexed by the sites of negative charge alone,
whatever the number of positive charges. No derivative is taken.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {S : Finset (Fin n)} {t t' : Fin n → ℝ}
variable {u y z z' ν : V} {b : ℝ}

/-- The sum over the sites outside S of the charge over the distance, plus the sum over the
sites of S of the constant t of the site times the squared distance. -/
def spring (a : Fin n → V) (q : Fin n → ℝ) (S : Finset (Fin n)) (t : Fin n → ℝ) (y : V) : ℝ :=
  ∑ j ∈ univ \ S, q j / dist y (a j) + ∑ i ∈ S, t i * dist y (a i) ^ 2

private theorem sum_mute (F : ℝ → Fin n → ℝ) (zero : ∀ j, F 0 j = 0) :
    ∑ j, F (if j ∈ S then 0 else q j) j = ∑ j ∈ univ \ S, F (q j) j := by
  rw [← sum_sdiff (subset_univ S),sum_eq_zero (s := S) fun j hj => by rw [if_pos hj,zero],
    add_zero]
  exact sum_congr rfl fun j hj => by rw [if_neg (mem_sdiff.mp hj).2]

omit [InnerProductSpace ℝ V] in
private theorem spring_eq (y : V) : spring a q S t y =
    Kelvin.potential a (fun j => if j ∈ S then 0 else q j) y +
      ∑ i ∈ S, t i * dist y (a i) ^ 2 := by
  rw [spring,Kelvin.potential,sum_mute (fun c j => c / dist y (a j)) fun j => zero_div _]

omit [InnerProductSpace ℝ V] in
/-- A spring function is continuous at a point that is not a site outside S. -/
theorem spring_continuousAt (hz : ∀ j ∉ S, z ≠ a j) : ContinuousAt (spring a q S t) z := by
  have each (j : Fin n) (hj : j ∈ univ \ S) : ContinuousAt (fun y => q j / dist y (a j)) z :=
    continuousAt_const.div (by fun_prop) (dist_ne_zero.mpr (hz j (mem_sdiff.mp hj).2))
  have springs : Continuous fun y : V => ∑ i ∈ S, t i * dist y (a i) ^ 2 := by fun_prop
  exact (tendsto_finsetSum _ each).add springs.continuousAt

omit [InnerProductSpace ℝ V] in
/-- For c and d of sum one, the spring function with the constants c t + d t' is c times the
spring function with the constants t plus d times the one with the constants t'. -/
theorem spring_affine {c d : ℝ} (one : c + d = 1) (y : V) :
    spring a q S (fun i => c * t i + d * t' i) y =
      c * spring a q S t y + d * spring a q S t' y := by
  have e : ∑ i ∈ S, (c * t i + d * t' i) * dist y (a i) ^ 2 =
      c * ∑ i ∈ S, t i * dist y (a i) ^ 2 + d * ∑ i ∈ S, t' i * dist y (a i) ^ 2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [spring,spring,spring,e]
  linear_combination (-∑ j ∈ univ \ S, q j / dist y (a j)) * one

/-- From an equilibrium z to any point y, the spring function with the constants -w/2, for w
the weights at z, changes by the sum over the sites outside S of the charge times `Lone.gap`
of the distances of z and of y to the site, minus half the sum of the weights at z times the
squared distance from z to y. -/
theorem spring_excess (hz : Equilibrium a q z) (y : V) :
    spring a q S (fun i => -weight a q z i / 2) y -
        spring a q S (fun i => -weight a q z i / 2) z =
      ∑ j ∈ univ \ S, q j * gap (dist z (a j)) (dist y (a j)) -
        (∑ j, weight a q z j) / 2 * dist y z ^ 2 := by
  have pot (x : V) : Kelvin.potential a q x =
      ∑ j ∈ univ \ S, q j / dist x (a j) + ∑ i ∈ S, q i / dist x (a i) :=
    (sum_sdiff (subset_univ S)).symm
  have split : ∑ j, q j * gap (dist z (a j)) (dist y (a j)) =
      ∑ j ∈ univ \ S, q j * gap (dist z (a j)) (dist y (a j)) +
        ∑ i ∈ S, q i * gap (dist z (a i)) (dist y (a i)) :=
    (sum_sdiff (subset_univ S)).symm
  have marked : ∑ i ∈ S, q i * gap (dist z (a i)) (dist y (a i)) =
      ∑ i ∈ S, q i / dist y (a i) - ∑ i ∈ S, q i / dist z (a i) -
        (∑ i ∈ S, -weight a q z i / 2 * dist y (a i) ^ 2 -
          ∑ i ∈ S, -weight a q z i / 2 * dist z (a i) ^ 2) := by
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [gap,weight]; ring
  have h := excess hz y
  rw [pot,pot,split,marked] at h
  rw [spring,spring]
  linarith

/-- With every charge outside the marked set S nonnegative, an equilibrium z whose weights
have nonpositive sum minimizes the spring function with the constants -w/2, for w the weights
at z, among the points that are not sites outside S. -/
theorem light_spring (pos : ∀ j ∉ S, 0 ≤ q j) (hz : Equilibrium a q z)
    (mass : ∑ j, weight a q z j ≤ 0) (hy : ∀ j ∉ S, y ≠ a j) :
    spring a q S (fun i => -weight a q z i / 2) z ≤
      spring a q S (fun i => -weight a q z i / 2) y := by
  have rest : 0 ≤ ∑ j ∈ univ \ S, q j * gap (dist z (a j)) (dist y (a j)) :=
    sum_nonneg fun j hj => mul_nonneg (pos j (mem_sdiff.mp hj).2)
      (gap_nonneg (dist_pos.mpr (hz.1 j)) (dist_pos.mpr (hy j (mem_sdiff.mp hj).2)))
  have m : (∑ j, weight a q z j) / 2 * dist y z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith [spring_excess (S := S) hz y]

/-- Let a spring function have a local minimum at a point z that is not a site, and let u be
a unit vector. Then the weights at z of the sites outside S, paired with the components
along u of the displacements from those sites, sum to twice the sum over the sites of S of
the constant times the component along u of the displacement from the site. And three halves
of the sum over the sites outside S of the charge times the squared component over the fifth
power of the distance, minus half the sum of the weights of those sites, plus the sum of the
constants, is nonnegative. -/
theorem spring_second (hz : ∀ j, z ≠ a j) (least : IsLocalMin (spring a q S t) z)
    (hu : ‖u‖ = 1) :
    ∑ j ∈ univ \ S, weight a q z j * ⟪z - a j, u⟫ = 2 * ∑ i ∈ S, t i * ⟪z - a i, u⟫ ∧
      0 ≤ 3 / 2 * ∑ j ∈ univ \ S, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
        (∑ j ∈ univ \ S, weight a q z j) / 2 + ∑ i ∈ S, t i := by
  obtain ⟨κ,cont,val,eq⟩ := line (q := fun j => if j ∈ S then 0 else q j) hz hu
  have ray : Tendsto (fun s : ℝ => z + s • u) (𝓝 0) (𝓝 z) := by
    have cont : Continuous fun s : ℝ => z + s • u := by fun_prop
    simpa using cont.tendsto 0
  have first : ∑ j, weight a (fun j => if j ∈ S then 0 else q j) z j * ⟪z - a j, u⟫ =
      ∑ j ∈ univ \ S, weight a q z j * ⟪z - a j, u⟫ :=
    sum_mute (fun c j => c / dist z (a j) ^ 3 * ⟪z - a j, u⟫) fun j => by
      rw [zero_div,zero_mul]
  have fifth : ∑ j, (if j ∈ S then 0 else q j) * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 =
      ∑ j ∈ univ \ S, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 :=
    sum_mute (fun c j => c * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5) fun j => by
      rw [zero_mul,zero_div]
  have mass : ∑ j, weight a (fun j => if j ∈ S then 0 else q j) z j =
      ∑ j ∈ univ \ S, weight a q z j :=
    sum_mute (fun c j => c / dist z (a j) ^ 3) fun j => zero_div _
  rw [first] at eq
  rw [fifth,mass] at val
  have h : ∀ᶠ s in 𝓝 (0 : ℝ),
      0 ≤ s * (2 * ∑ i ∈ S, t i * ⟪z - a i, u⟫ -
        ∑ j ∈ univ \ S, weight a q z j * ⟪z - a j, u⟫) + s ^ 2 * (κ s + ∑ i ∈ S, t i) := by
    filter_upwards [eq,ray.eventually least] with s e m
    have m' : spring a q S t z ≤ spring a q S t (z + s • u) := m
    have springs : ∑ i ∈ S, t i * dist (z + s • u) (a i) ^ 2 -
        ∑ i ∈ S, t i * dist z (a i) ^ 2 =
        2 * s * ∑ i ∈ S, t i * ⟪z - a i, u⟫ + s ^ 2 * ∑ i ∈ S, t i := by
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← mul_sub,dist_line hu]
        ring
    rw [spring_eq,spring_eq] at m'
    linarith
  obtain ⟨c0,k0⟩ := quad_min (κ := fun s => κ s + ∑ i ∈ S, t i)
    (cont.add continuousAt_const) h
  rw [val] at k0
  exact ⟨by linarith,k0⟩

/-- Let the sites lie in the hyperplane ⟪ν, ·⟫ = b, with ν a unit vector. Let z be a point
that is not a site and at which a spring function has a local minimum, the constant of each
site of S being minus half its weight at z. Then z is an equilibrium whose weights have
nonpositive sum. -/
theorem spring_light (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b) (hz : ∀ j, z ≠ a j)
    (least : IsLocalMin (spring a q S t) z) (ht : ∀ i ∈ S, t i = -weight a q z i / 2) :
    Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 := by
  have split (f : Fin n → ℝ) : ∑ j ∈ univ \ S, f j + ∑ i ∈ S, f i = ∑ j, f j :=
    sum_sdiff (subset_univ S)
  have first {u : V} (hu : ‖u‖ = 1) : ∑ j, weight a q z j * ⟪z - a j, u⟫ = 0 := by
    rw [← split,(spring_second hz least hu).1,mul_sum,← sum_add_distrib]
    exact sum_eq_zero fun i hi => by
      rw [ht i hi]
      ring
  have zero : field a q z = 0 := by
    by_contra ne
    have nx : 0 < ‖field a q z‖ := norm_pos_iff.mpr ne
    have one : ‖(‖field a q z‖⁻¹) • field a q z‖ = 1 := by
      rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ nx.ne']
    have expand (v : V) : ⟪field a q z, v⟫ = ∑ j, weight a q z j * ⟪z - a j, v⟫ := by
      rw [field,sum_inner]
      simp only [real_inner_smul_left]
    have h := first one
    rw [← expand,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    have size : ‖field a q z‖⁻¹ * ‖field a q z‖ ^ 2 = ‖field a q z‖ := by
      field_simp
    linarith
  refine ⟨⟨hz,zero⟩,?_⟩
  obtain ⟨η,hη⟩ : ∃ η : ℝ, η = ⟪z, ν⟫ - b := ⟨_,rfl⟩
  have comp (j : Fin n) : ⟪z - a j, ν⟫ = η := by
    rw [inner_sub_left,real_inner_comm ν (a j),level j,hη]
  have flat : (∑ j, weight a q z j) * η = 0 := by
    have h := first unit
    simp only [comp] at h
    rwa [← sum_mul] at h
  rcases eq_or_ne η 0 with on | off
  · have h := (spring_second hz least unit).2
    have fifth : ∑ j ∈ univ \ S, q j * ⟪z - a j, ν⟫ ^ 2 / dist z (a j) ^ 5 = 0 :=
      sum_eq_zero fun j _ => by rw [comp j,on,zero_pow two_ne_zero,mul_zero,zero_div]
    have springs : ∑ i ∈ S, t i = -(∑ i ∈ S, weight a q z i) / 2 := by
      rw [sum_congr rfl ht,← sum_div,sum_neg_distrib]
    rw [fifth,springs] at h
    linarith [split (weight a q z)]
  · exact ((mul_eq_zero.mp flat).resolve_right off).le

/-- Let the sites lie in the hyperplane ⟪ν, ·⟫ = b, with ν a unit vector, and let every
charge outside the marked set S be nonnegative. A point z is an equilibrium whose weights
have nonpositive sum if and only if it is not a site and minimizes the spring function with
the constants -w/2, for w the weights at z, among the points that are not sites outside
S. -/
theorem light_iff_spring (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j ∉ S, 0 ≤ q j) :
    Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 ↔
      (∀ j, z ≠ a j) ∧ ∀ y, (∀ j ∉ S, y ≠ a j) →
        spring a q S (fun i => -weight a q z i / 2) z ≤
          spring a q S (fun i => -weight a q z i / 2) y := by
  refine ⟨fun h => ⟨h.1.1,fun y hy => light_spring pos h.1 h.2 hy⟩,fun h => ?_⟩
  refine spring_light (S := S) unit level h.1 ?_ fun i _ => rfl
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (h.1 j)] with y hy
  exact h.2 y fun j _ => hy j

/-- Let the sites lie in the hyperplane ⟪ν, ·⟫ = b, with ν a unit vector, and let every
charge outside the marked set S be nonnegative. A point z is an equilibrium whose weights
have nonpositive sum if and only if it is not a site and minimizes the spring function with
the constants -w/2, for w the weights at z, among the points that are not sites. -/
theorem light_iff_away (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j ∉ S, 0 ≤ q j) :
    Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 ↔
      (∀ j, z ≠ a j) ∧ ∀ y, (∀ j, y ≠ a j) →
        spring a q S (fun i => -weight a q z i / 2) z ≤
          spring a q S (fun i => -weight a q z i / 2) y := by
  refine ⟨fun h => ⟨h.1.1,fun y hy => light_spring pos h.1 h.2 fun j _ => hy j⟩,fun h => ?_⟩
  refine spring_light (S := S) unit level h.1 ?_ fun i _ => rfl
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (h.1 j)] with y hy
  exact h.2 y hy

/-- Let the sites lie in the hyperplane ⟪ν, ·⟫ = b, with ν a unit vector, and let every
charge outside the marked set S be positive. Two points that are not sites outside S and
minimize the same spring function among the points that are not sites outside S are at equal
distances from every site outside S. The constants are arbitrary. -/
theorem spring_dist (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b) (pos : ∀ j ∉ S, 0 < q j)
    (hz : ∀ j ∉ S, z ≠ a j) (hz' : ∀ j ∉ S, z' ≠ a j)
    (least : ∀ y, (∀ j ∉ S, y ≠ a j) → spring a q S t z ≤ spring a q S t y)
    (least' : ∀ y, (∀ j ∉ S, y ≠ a j) → spring a q S t z' ≤ spring a q S t y)
    {j : Fin n} (hj : j ∉ S) : dist z (a j) = dist z' (a j) := by
  obtain ⟨m,hm⟩ := middle unit b z z'
  have sq (i : Fin n) : dist m (a i) ^ 2 = (dist z (a i) ^ 2 + dist z' (a i) ^ 2) / 2 :=
    hm (a i) (level i)
  have r (i : Fin n) (hi : i ∉ S) := dist_pos.mpr (hz i hi)
  have r' (i : Fin n) (hi : i ∉ S) := dist_pos.mpr (hz' i hi)
  have rm (i : Fin n) (hi : i ∉ S) : 0 < dist m (a i) := by
    refine lt_of_le_of_ne dist_nonneg fun h => ?_
    have s := sq i
    rw [← h] at s
    linarith [pow_pos (r i hi) 2,sq_nonneg (dist z' (a i))]
  by_contra ne
  have scale (i : Fin n) (x x' : ℝ) :
      (q i / x + q i / x') / 2 = q i * ((1 / x + 1 / x') / 2) := by ring
  have term (i : Fin n) (hi : i ∈ univ \ S) :
      q i / dist m (a i) ≤ (q i / dist z (a i) + q i / dist z' (a i)) / 2 := by
    have out := (mem_sdiff.mp hi).2
    rw [scale,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (inv_mean (r i out) (r' i out) (rm i out) (sq i))
      (pos i out).le
  have strict : q j / dist m (a j) < (q j / dist z (a j) + q j / dist z' (a j)) / 2 := by
    rw [scale,div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left (inv_mean_lt (r j hj) (r' j hj) (rm j hj) (sq j) ne)
      (pos j hj)
  have coulomb := sum_lt_sum term ⟨j,mem_sdiff.mpr ⟨mem_univ j,hj⟩,strict⟩
  rw [← sum_div,sum_add_distrib] at coulomb
  have springs : ∑ i ∈ S, t i * dist m (a i) ^ 2 =
      (∑ i ∈ S, t i * dist z (a i) ^ 2 + ∑ i ∈ S, t i * dist z' (a i) ^ 2) / 2 := by
    rw [← sum_add_distrib,sum_div]
    exact sum_congr rfl fun i _ => by
      rw [sq i]
      ring
  have low := least m fun i hi => dist_pos.mp (rm i hi)
  have same := least' z hz
  rw [spring,spring] at low same
  linarith

/-- In a nontrivial space of finite dimension, let every charge outside the marked set S be
positive, every constant of a site of S nonnegative and one of them positive. Then some point
that is not a site outside S minimizes the spring function among the points that are not
sites outside S. -/
theorem spring_exists [FiniteDimensional ℝ V] [Nontrivial V] (pos : ∀ j ∉ S, 0 < q j)
    (ht : ∀ i ∈ S, 0 ≤ t i) {k : Fin n} (hk : k ∈ S) (tk : 0 < t k) :
    ∃ z, (∀ j ∉ S, z ≠ a j) ∧
      ∀ y, (∀ j ∉ S, y ≠ a j) → spring a q S t z ≤ spring a q S t y := by
  have coulomb (y : V) : 0 ≤ ∑ j ∈ univ \ S, q j / dist y (a j) :=
    sum_nonneg fun j hj => div_nonneg (pos j (mem_sdiff.mp hj).2).le dist_nonneg
  have springs (y : V) : 0 ≤ ∑ i ∈ S, t i * dist y (a i) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (ht i hi) (sq_nonneg _)
  have charge (y : V) {j : Fin n} (hj : j ∉ S) : q j / dist y (a j) ≤ spring a q S t y := by
    have one := single_le_sum (f := fun j => q j / dist y (a j))
      (fun i hi => div_nonneg (pos i (mem_sdiff.mp hi).2).le dist_nonneg)
      (mem_sdiff.mpr ⟨mem_univ j,hj⟩)
    rw [spring]
    linarith [springs y]
  have pull (y : V) : t k * dist y (a k) ^ 2 ≤ spring a q S t y := by
    have one := single_le_sum (f := fun i => t i * dist y (a i) ^ 2)
      (fun i hi => mul_nonneg (ht i hi) (sq_nonneg _)) hk
    rw [spring]
    linarith [coulomb y]
  obtain ⟨y₀,hy₀⟩ : ∃ y₀ : V, ∀ j, y₀ ≠ a j := by
    have many : Infinite V := Module.Free.infinite ℝ V
    obtain ⟨y₀,hy₀⟩ := (Set.finite_range a).infinite_compl.nonempty
    exact ⟨y₀,fun j e => hy₀ ⟨j,e.symm⟩⟩
  obtain ⟨c,hc⟩ : ∃ c : ℝ, c = spring a q S t y₀ := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : Set V, K =
      {z | t k * dist z (a k) ^ 2 ≤ c ∧ ∀ j, j ∉ S → q j ≤ c * dist z (a j)} := ⟨_,rfl⟩
  have compact : IsCompact K := by
    refine (isCompact_closedBall (a k) (c / t k + 1)).of_isClosed_subset ?_ fun z hz => ?_
    · rw [hK]
      simp only [Set.setOf_and,Set.setOf_forall]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop))
    · rw [hK] at hz
      have le : dist z (a k) ^ 2 ≤ c / t k := by
        rw [le_div_iff₀' tk]
        exact hz.1
      rw [Metric.mem_closedBall]
      nlinarith [sq_nonneg (dist z (a k) - 1)]
  have inside (z : V) (hz : z ∈ K) (j : Fin n) (hj : j ∉ S) : z ≠ a j := fun e => by
    rw [hK] at hz
    have near := hz.2 j hj
    rw [e,dist_self,mul_zero] at near
    exact near.not_gt (pos j hj)
  have mem (y : V) (hy : ∀ j ∉ S, y ≠ a j) (le : spring a q S t y ≤ c) : y ∈ K := by
    rw [hK]
    exact ⟨(pull y).trans le,fun j hj =>
      (div_le_iff₀ (dist_pos.mpr (hy j hj))).mp ((charge y hj).trans le)⟩
  have mem₀ : y₀ ∈ K := mem y₀ (fun j _ => hy₀ j) hc.ge
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn (f := spring a q S t) ⟨y₀,mem₀⟩ fun z hz =>
    (spring_continuousAt (inside z hz)).continuousWithinAt
  refine ⟨m,inside m hm,fun y hy => ?_⟩
  rcases le_or_gt (spring a q S t y) c with le | gt
  · exact least (mem y hy le)
  · have low : spring a q S t m ≤ spring a q S t y₀ := least mem₀
    linarith

omit [InnerProductSpace ℝ V] in
/-- Let the spring function with the constants t be, at every point that is not a site
outside S, at least its value at z, and likewise for the constants t' and z'. For
nonnegative c and d of sum one, the spring function with the constants c t + d t' is, at
every point that is not a site outside S, at least c times the first value plus d times the
second. -/
theorem spring_concave {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (one : c + d = 1)
    (least : ∀ y, (∀ j ∉ S, y ≠ a j) → spring a q S t z ≤ spring a q S t y)
    (least' : ∀ y, (∀ j ∉ S, y ≠ a j) → spring a q S t' z' ≤ spring a q S t' y)
    (hy : ∀ j ∉ S, y ≠ a j) :
    c * spring a q S t z + d * spring a q S t' z' ≤
      spring a q S (fun i => c * t i + d * t' i) y := by
  rw [spring_affine one]
  exact add_le_add (mul_le_mul_of_nonneg_left (least y hy) hc)
    (mul_le_mul_of_nonneg_left (least' y hy) hd)

end

end Max.Hypotheses.PolyMax.Lone.Hidden
