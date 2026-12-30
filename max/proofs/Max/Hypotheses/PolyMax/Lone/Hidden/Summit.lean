import Max.Hypotheses.PolyMax.Lone.Hidden.Crest

/-! # A summit of the sphere minima

Sites lie in a real inner product space, all in one hyperplane
⟪ν, w⟫ = b with ν a unit vector. Every charge but that of site k is
positive and the charge of site k is not positive.

Call a point z that is not a site a summit if it has two properties.
Among the points that are not sites and are at its distance from
site k, the potential is least at z. And every sphere about site k of
positive radius has a point that is not a site where the potential is
at most its value at z.

At a summit z, a point y that is not a site and whose squared distance
from site k is between a quarter and seven quarters of that of z has
potential at least that at z plus the charge of site k times a multiple
of the squared difference of the two squared distances
(`Hidden.summit_low`). The proof takes the sphere about site k whose
squared radius is twice that of z minus that of y, a point w of it that
is not a site with potential at most that at z, and the point of
`Hidden.middle` for y and w, which is at the distance of z from site k.
So along every line through z the change of the potential at parameter
t is at least t² times a function continuous at zero, and `Hidden.line`
with `Hidden.quad_min` makes z an equilibrium whose weights have
nonpositive sum (`Hidden.summit_light`). The two statements are the
case of one marked site of `Hidden.crest_low` and `Hidden.crest_light`.

Let the space be finite-dimensional. On a sphere about site k through a
point that is not a site, the potential attains a least value among the
points that are not sites (`Hidden.sphere_least`). `Hidden.low` is this
value as a function of the radius (`Hidden.low_spec`), and it is upper
semicontinuous at every positive radius (`Hidden.low_upper`). Let the
charge of site k be negative, the charges have positive sum and no
other site be at the place of site k. Then some point is a summit
(`Hidden.summit`). The proof shows that `Hidden.low` is positive at
some radius, negative at all small radii and at most the sum of the
charges over the radius. So it is greatest at some positive radius, and
a point at that distance from site k where the potential is
`Hidden.low` is a summit. Hence some equilibrium has weights of
nonpositive sum (`Hidden.light_exists`).

For space embedded in a finite-dimensional space of dimension more than
three, `Hidden.exists_normal` gives the unit vector and
`Hidden.light_nonempty` the equilibrium of the embedded sites. In
dimension four, for sites that are not coplanar, `Hidden.light_count`
puts the number of these equilibria between one and two. For sites of
one plane of space, `Hidden.plane_nonempty` gives an equilibrium of
space whose weights have nonpositive sum.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Filter Topology Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {k : Fin n} {ν y z : V} {b : ℝ}

/-- Let the sites lie in a hyperplane ⟪ν, w⟫ = b with ν a unit vector, every charge but
that of site k be positive and that of site k not positive. Let z be a point that is not a
site where the potential is least among the points that are not sites and are at its
distance from site k, and let every sphere about site k of positive radius have a point
that is not a site with potential at most that at z. Let y be a point that is not a site
whose squared distance from site k is between a quarter and seven quarters of that of z.
Then the potential at y is at least that at z plus the charge of site k times eight times
the squared difference of the two squared distances over the fifth power of the distance
from z to site k. -/
theorem summit_low (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k ≤ 0) (hz : ∀ j, z ≠ a j)
    (least : ∀ y, (∀ j, y ≠ a j) → dist y (a k) = dist z (a k) →
      Kelvin.potential a q z ≤ Kelvin.potential a q y)
    (most : ∀ s, 0 < s → ∃ y, (∀ j, y ≠ a j) ∧ dist y (a k) = s ∧
      Kelvin.potential a q y ≤ Kelvin.potential a q z)
    (hy : ∀ j, y ≠ a j) (lo : dist z (a k) ^ 2 / 4 ≤ dist y (a k) ^ 2)
    (hi : dist y (a k) ^ 2 ≤ 7 / 4 * dist z (a k) ^ 2) :
    Kelvin.potential a q z +
        q k * (8 * (dist y (a k) ^ 2 - dist z (a k) ^ 2) ^ 2 / dist z (a k) ^ 5) ≤
      Kelvin.potential a q y := by
  have r0 : 0 < dist z (a k) := dist_pos.mpr (hz k)
  have under : 0 < 2 * dist z (a k) ^ 2 - dist y (a k) ^ 2 := by linarith [pow_pos r0 2]
  obtain ⟨w,hw,onw,lew⟩ := most _ (Real.sqrt_pos.mpr under)
  have key := crest_low (S := {k}) unit level (fun j hj => (pos j (notMem_singleton.mp hj)).le)
    (fun i m => by rw [mem_singleton.mp m]; exact neg) hz
    (fun y hy on => least y hy (on k (mem_singleton_self k))) hy hw
    (fun i m => by rw [mem_singleton.mp m]; exact lo)
    (fun i m => by rw [mem_singleton.mp m]; exact hi)
    (fun i m => by rw [mem_singleton.mp m,onw,Real.sq_sqrt under.le]) lew
  rwa [sum_singleton] at key

/-- Let the sites lie in a hyperplane ⟪ν, w⟫ = b with ν a unit vector, every charge but
that of site k be positive and that of site k not positive. Let z be a point that is not a
site where the potential is least among the points that are not sites and are at its
distance from site k, and let every sphere about site k of positive radius have a point
that is not a site with potential at most that at z. Then z is an equilibrium whose weights
have nonpositive sum. -/
theorem summit_light (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k ≤ 0) (hz : ∀ j, z ≠ a j)
    (least : ∀ y, (∀ j, y ≠ a j) → dist y (a k) = dist z (a k) →
      Kelvin.potential a q z ≤ Kelvin.potential a q y)
    (most : ∀ s, 0 < s → ∃ y, (∀ j, y ≠ a j) ∧ dist y (a k) = s ∧
      Kelvin.potential a q y ≤ Kelvin.potential a q z) :
    Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 := by
  have r0 : 0 < dist z (a k) := dist_pos.mpr (hz k)
  have near : ∀ᶠ y in 𝓝 z, dist y (a k) ^ 2 < 2 * dist z (a k) ^ 2 := by
    have h : ContinuousAt (fun y => dist y (a k) ^ 2) z := by fun_prop
    exact h.tendsto.eventually_lt_const
      (show dist z (a k) ^ 2 < 2 * dist z (a k) ^ 2 by linarith [pow_pos r0 2])
  refine crest_light (S := {k}) unit level (fun j hj => (pos j (notMem_singleton.mp hj)).le)
    (fun i m => by rw [mem_singleton.mp m]; exact neg) hz
    (fun y hy on => least y hy (on k (mem_singleton_self k))) ?_
  filter_upwards [near] with y close
  have under : 0 < 2 * dist z (a k) ^ 2 - dist y (a k) ^ 2 := by linarith
  obtain ⟨w,hw,onw,lew⟩ := most _ (Real.sqrt_pos.mpr under)
  exact ⟨w,hw,fun i m => by rw [mem_singleton.mp m,onw,Real.sq_sqrt under.le],lew⟩

/-- With every charge but that of site k positive, let x be a point that is not a site, in
a finite-dimensional space. Among the points that are not sites and are at the distance of
x from site k, the potential has a least value, attained at one of them. -/
theorem sphere_least [FiniteDimensional ℝ V] (pos : ∀ j, j ≠ k → 0 < q j) {x : V}
    (hx : ∀ j, x ≠ a j) :
    ∃ z, (∀ j, z ≠ a j) ∧ dist z (a k) = dist x (a k) ∧
      ∀ y, (∀ j, y ≠ a j) → dist y (a k) = dist x (a k) →
        Kelvin.potential a q z ≤ Kelvin.potential a q y := by
  have r0 : 0 < dist x (a k) := dist_pos.mpr (hx k)
  have split (y : V) : Kelvin.potential a q y =
      q k / dist y (a k) + ∑ j ∈ univ.erase k, q j / dist y (a j) :=
    (add_sum_erase univ (fun j => q j / dist y (a j)) (mem_univ k)).symm
  have rest (y : V) (hy : ∀ j, y ≠ a j) (j : Fin n) (jk : j ≠ k) :
      q j / dist y (a j) ≤ ∑ i ∈ univ.erase k, q i / dist y (a i) :=
    single_le_sum (f := fun i => q i / dist y (a i))
      (fun i hi => (div_pos (pos i (ne_of_mem_erase hi)) (dist_pos.mpr (hy i))).le)
      (mem_erase.mpr ⟨jk,mem_univ j⟩)
  obtain ⟨T,hT⟩ : ∃ T, T = ∑ j ∈ univ.erase k, q j / dist x (a j) := ⟨_,rfl⟩
  have T0 : 0 ≤ T := hT ▸ sum_nonneg fun i hi =>
    (div_pos (pos i (ne_of_mem_erase hi)) (dist_pos.mpr (hx i))).le
  obtain ⟨K,hK⟩ : ∃ K : Set V, K = Metric.sphere (a k) (dist x (a k)) ∩
      {y | ∀ j, j ≠ k → q j / (T + 1) ≤ dist y (a j)} := ⟨_,rfl⟩
  have xK : x ∈ K := by
    rw [hK]
    refine ⟨rfl,fun j jk => ?_⟩
    have h := rest x hx j jk
    rw [← hT,div_le_iff₀ (dist_pos.mpr (hx j))] at h
    rw [div_le_iff₀ (by linarith)]
    nlinarith [dist_pos.mpr (hx j)]
  have compact : IsCompact K := by
    rw [hK]
    refine (isCompact_sphere (a k) _).inter_right ?_
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  have off (y : V) (hy : y ∈ K) (j : Fin n) : y ≠ a j := by
    rw [hK] at hy
    intro e
    by_cases jk : j = k
    · have on : dist y (a k) = dist x (a k) := hy.1
      rw [e,jk,dist_self] at on
      exact r0.ne on
    · have far := hy.2 j jk
      rw [e,dist_self] at far
      exact far.not_gt (div_pos (pos j jk) (by linarith))
  have cont : ContinuousOn (Kelvin.potential a q) K := fun y hy =>
    (continuousAt (off y hy)).continuousWithinAt
  obtain ⟨z,zK,least⟩ := compact.exists_isMinOn ⟨x,xK⟩ cont
  have zon : dist z (a k) = dist x (a k) := by
    rw [hK] at zK
    exact zK.1
  refine ⟨z,off z zK,zon,fun y hy on => ?_⟩
  by_cases yK : y ∈ K
  · exact least yK
  · have near : ∃ j, j ≠ k ∧ dist y (a j) < q j / (T + 1) := by
      by_contra none
      exact yK (hK ▸ ⟨on,fun j jk => not_lt.mp fun lt => none ⟨j,jk,lt⟩⟩)
    obtain ⟨j,jk,close⟩ := near
    have big : T + 1 < q j / dist y (a j) := by
      rw [lt_div_iff₀ (by linarith)] at close
      rw [lt_div_iff₀ (dist_pos.mpr (hy j))]
      linarith
    have lower := rest y hy j jk
    have upper : Kelvin.potential a q z ≤ Kelvin.potential a q x := least xK
    rw [split y,on]
    rw [split x,← hT] at upper
    linarith

/-- The `sInf` of the values of the potential at the points that are not sites and are at
distance r from site k. -/
def low (a : Fin n → V) (q : Fin n → ℝ) (k : Fin n) (r : ℝ) : ℝ :=
  sInf (Kelvin.potential a q '' {y | (∀ j, y ≠ a j) ∧ dist y (a k) = r})

private theorem beacon (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b) {s : ℝ} (hs : 0 < s) :
    (∀ j, a k + s • ν ≠ a j) ∧ dist (a k + s • ν) (a k) = s ∧
      ∀ j, s ≤ dist (a k + s • ν) (a j) ∧ dist (a k) (a j) ≤ dist (a k + s • ν) (a j) := by
  have sq (j : Fin n) : dist (a k + s • ν) (a j) ^ 2 = s ^ 2 + dist (a k) (a j) ^ 2 := by
    have flat : ⟪a k - a j, ν⟫ = 0 := by
      rw [inner_sub_left,real_inner_comm ν (a k),real_inner_comm ν (a j),level,level,sub_self]
    rw [dist_eq_norm,dist_eq_norm,show a k + s • ν - a j = (a k - a j) + s • ν by abel,
      norm_add_sq_real,real_inner_smul_right,flat,norm_smul,unit,Real.norm_eq_abs,mul_one,
      sq_abs]
    ring
  have far (j : Fin n) : s ≤ dist (a k + s • ν) (a j) :=
    (sq_le_sq₀ hs.le dist_nonneg).mp (by rw [sq j]; nlinarith [sq_nonneg (dist (a k) (a j))])
  refine ⟨fun j e => ?_,?_,fun j => ⟨far j,?_⟩⟩
  · have h := far j
    rw [e,dist_self] at h
    exact h.not_gt hs
  · have h := sq k
    rw [dist_self] at h
    exact (sq_eq_sq₀ dist_nonneg hs.le).mp (by rw [h]; ring)
  · exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by rw [sq j]; nlinarith [sq_nonneg s])

/-- Let the sites lie in a hyperplane ⟪ν, w⟫ = b of a finite-dimensional space, with ν a
unit vector, and let every charge but that of site k be positive. On the sphere of positive
radius r about site k, some point that is not a site has potential `low a q k r`, and this
is at most the potential at every point of the sphere that is not a site. -/
theorem low_spec [FiniteDimensional ℝ V] (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r) :
    ∃ z, (∀ j, z ≠ a j) ∧ dist z (a k) = r ∧ Kelvin.potential a q z = low a q k r ∧
      ∀ y, (∀ j, y ≠ a j) → dist y (a k) = r → low a q k r ≤ Kelvin.potential a q y := by
  obtain ⟨off,on,-⟩ := beacon (k := k) unit level hr
  obtain ⟨z,hz,onz,least⟩ := sphere_least pos off
  rw [on] at onz least
  have eq : low a q k r = Kelvin.potential a q z :=
    IsLeast.csInf_eq ⟨⟨z,⟨hz,onz⟩,rfl⟩,by
      rintro _ ⟨y,⟨hy,ony⟩,rfl⟩
      exact least y hy ony⟩
  exact ⟨z,hz,onz,eq.symm,fun y hy ony => eq ▸ least y hy ony⟩

/-- Under the hypotheses of `low_spec`, if `low a q k r` is less than c at a positive
radius r, then `low a q k s` is less than c for all s near r. -/
theorem low_upper [FiniteDimensional ℝ V] (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) {r : ℝ} (hr : 0 < r) {c : ℝ} (lt : low a q k r < c) :
    ∀ᶠ s in 𝓝 r, low a q k s < c := by
  obtain ⟨z,hz,onz,val,-⟩ := low_spec (q := q) (k := k) unit level pos hr
  have path : ContinuousAt (fun s : ℝ => a k + (s / r) • (z - a k)) r := by fun_prop
  have start : a k + (r / r) • (z - a k) = z := by
    rw [div_self hr.ne',one_smul]
    abel
  have away : ∀ᶠ s in 𝓝 r, ∀ j, a k + (s / r) • (z - a k) ≠ a j :=
    eventually_all.mpr fun j => path.eventually_ne (by rw [start]; exact hz j)
  have value : ∀ᶠ s in 𝓝 r, Kelvin.potential a q (a k + (s / r) • (z - a k)) < c := by
    have at_z : ContinuousAt (Kelvin.potential a q) (a k + (r / r) • (z - a k)) := by
      rw [start]
      exact continuousAt hz
    have e : Tendsto (fun s : ℝ => Kelvin.potential a q (a k + (s / r) • (z - a k))) (𝓝 r)
        (𝓝 (Kelvin.potential a q (a k + (r / r) • (z - a k)))) :=
      at_z.tendsto.comp path.tendsto
    rw [start,val] at e
    exact e.eventually_lt_const lt
  filter_upwards [away,value,lt_mem_nhds hr] with s aw v sp
  have on : dist (a k + (s / r) • (z - a k)) (a k) = s := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,← dist_eq_norm,onz,Real.norm_eq_abs,
      abs_of_pos (div_pos sp hr),div_mul_cancel₀ _ hr.ne']
  obtain ⟨-,-,-,-,least⟩ := low_spec (q := q) (k := k) unit level pos sp
  exact (least _ aw on).trans_lt v

/-- Let the sites lie in a hyperplane ⟪ν, w⟫ = b of a finite-dimensional space, with ν a
unit vector. Let the charge of site k be negative, every other charge positive, the charges
of positive sum and no other site at the place of site k. Then some point z that is not a
site has the two properties of a summit: the potential is least at z among the points that
are not sites and are at its distance from site k, and every sphere about site k of
positive radius has a point that is not a site with potential at most that at z. -/
theorem summit [FiniteDimensional ℝ V] (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0) (total : 0 < ∑ j, q j)
    (apart : ∀ j, j ≠ k → a j ≠ a k) :
    ∃ z, (∀ j, z ≠ a j) ∧
      (∀ y, (∀ j, y ≠ a j) → dist y (a k) = dist z (a k) →
        Kelvin.potential a q z ≤ Kelvin.potential a q y) ∧
      ∀ s, 0 < s → ∃ y, (∀ j, y ≠ a j) ∧ dist y (a k) = s ∧
        Kelvin.potential a q y ≤ Kelvin.potential a q z := by
  obtain ⟨D,hD⟩ : ∃ D, D = ∑ j, dist (a k) (a j) := ⟨_,rfl⟩
  have D0 : 0 ≤ D := hD ▸ sum_nonneg fun _ _ => dist_nonneg
  have Dj (j : Fin n) : dist (a k) (a j) ≤ D :=
    hD ▸ single_le_sum (f := fun j => dist (a k) (a j)) (fun _ _ => dist_nonneg) (mem_univ j)
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = ∑ j, q j := ⟨_,rfl⟩
  have Q0 : 0 < Q := hQ ▸ total
  have others : ∑ j ∈ univ.erase k, q j = Q - q k := by
    rw [hQ,← add_sum_erase univ q (mem_univ k)]
    ring
  have split (y : V) : Kelvin.potential a q y =
      q k / dist y (a k) + ∑ j ∈ univ.erase k, q j / dist y (a j) :=
    (add_sum_erase univ (fun j => q j / dist y (a j)) (mem_univ k)).symm
  obtain ⟨C,hC⟩ : ∃ C, C = ∑ j ∈ univ.erase k, q j / dist (a k) (a j) := ⟨_,rfl⟩
  have C0 : 0 ≤ C := hC ▸ sum_nonneg fun j hj =>
    (div_pos (pos j (ne_of_mem_erase hj))
      (dist_pos.mpr (apart j (ne_of_mem_erase hj)).symm)).le
  have up₁ {s : ℝ} (hs : 0 < s) : low a q k s ≤ Q / s := by
    obtain ⟨off,on,far⟩ := beacon (k := k) unit level hs
    obtain ⟨-,-,-,-,least⟩ := low_spec (q := q) (k := k) unit level pos hs
    refine (least _ off on).trans ?_
    rw [hQ,sum_div]
    refine sum_le_sum fun j _ => ?_
    by_cases jk : j = k
    · rw [jk,on]
    · exact div_le_div_of_nonneg_left (pos j jk).le hs (far j).1
  have up₂ {s : ℝ} (hs : 0 < s) : low a q k s ≤ q k / s + C := by
    obtain ⟨off,on,far⟩ := beacon (k := k) unit level hs
    obtain ⟨-,-,-,-,least⟩ := low_spec (q := q) (k := k) unit level pos hs
    refine (least _ off on).trans ?_
    rw [split,on,hC]
    refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
    have jk := ne_of_mem_erase hj
    exact div_le_div_of_nonneg_left (pos j jk).le (dist_pos.mpr (apart j jk).symm) (far j).2
  obtain ⟨r₀,h₀⟩ : ∃ r₀, r₀ = -q k * D / Q + 1 := ⟨_,rfl⟩
  have r₀pos : 0 < r₀ := by
    have h := div_nonneg (mul_nonneg (neg_nonneg.mpr neg.le) D0) Q0.le
    rw [h₀]
    linarith
  have num : q k * D + Q * r₀ = Q := by
    rw [h₀]
    field_simp
    ring
  have high (y : V) (hy : ∀ j, y ≠ a j) (on : dist y (a k) = r₀) :
      0 < Kelvin.potential a q y := by
    have each : ∑ j ∈ univ.erase k, q j / (r₀ + D) ≤
        ∑ j ∈ univ.erase k, q j / dist y (a j) :=
      sum_le_sum fun j hj => by
        have jk := ne_of_mem_erase hj
        have tri : dist y (a j) ≤ r₀ + D := by
          have t := dist_triangle y (a k) (a j)
          rw [on] at t
          linarith [Dj j]
        exact div_le_div_of_nonneg_left (pos j jk).le (dist_pos.mpr (hy j)) tri
    rw [← sum_div,others] at each
    have sum_pos : 0 < r₀ + D := by linarith
    have value : q k / r₀ + (Q - q k) / (r₀ + D) = Q / (r₀ * (r₀ + D)) := by
      rw [div_add_div _ _ r₀pos.ne' sum_pos.ne']
      congr 1
      linarith [num,show q k * (r₀ + D) + r₀ * (Q - q k) = q k * D + Q * r₀ by ring]
    have large : 0 < Q / (r₀ * (r₀ + D)) := div_pos Q0 (mul_pos r₀pos sum_pos)
    rw [split,on]
    linarith
  obtain ⟨z₀,hz₀,on₀,val₀,-⟩ := low_spec (q := q) (k := k) unit level pos r₀pos
  have top : 0 < low a q k r₀ := val₀ ▸ high z₀ hz₀ on₀
  obtain ⟨r₁,h₁⟩ : ∃ r₁, r₁ = min r₀ (-q k / (C + 1)) := ⟨_,rfl⟩
  have r₁pos : 0 < r₁ := h₁ ▸ lt_min r₀pos (div_pos (neg_pos.mpr neg) (by linarith))
  obtain ⟨r₂,h₂⟩ : ∃ r₂, r₂ = max r₀ (Q / low a q k r₀) := ⟨_,rfl⟩
  have mem₀ : r₀ ∈ Set.Icc r₁ r₂ := ⟨h₁ ▸ min_le_left _ _,h₂ ▸ le_max_left _ _⟩
  have semi : UpperSemicontinuousOn (low a q k) (Set.Icc r₁ r₂) := fun s hs c lt =>
    (low_upper unit level pos (r₁pos.trans_le hs.1) lt).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,best⟩ := semi.exists_isMaxOn ⟨r₀,mem₀⟩ isCompact_Icc
  have rpos : 0 < r := r₁pos.trans_le hr.1
  have all {s : ℝ} (hs : 0 < s) : low a q k s ≤ low a q k r := by
    rcases lt_or_ge s r₁ with small | ge₁
    · have s' : s < -q k / (C + 1) := small.trans_le (h₁ ▸ min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at s'
      have drop : q k / s < -(C + 1) := by
        rw [div_lt_iff₀ hs]
        linarith
      exact ((up₂ hs).trans (by linarith)).trans (top.le.trans (best mem₀))
    rcases le_or_gt s r₂ with le₂ | large
    · exact best ⟨ge₁,le₂⟩
    · have s' : Q / low a q k r₀ < s := (h₂ ▸ le_max_right _ _).trans_lt large
      rw [div_lt_iff₀ top] at s'
      have small : Q / s ≤ low a q k r₀ := by
        rw [div_le_iff₀ hs]
        linarith
      exact ((up₁ hs).trans small).trans (best mem₀)
  obtain ⟨z,hz,on,val,least⟩ := low_spec (q := q) (k := k) unit level pos rpos
  refine ⟨z,hz,fun y hy ony => ?_,fun s hs => ?_⟩
  · rw [val]
    exact least y hy (ony.trans on)
  · obtain ⟨y,hy,ony,valy,-⟩ := low_spec (q := q) (k := k) unit level pos hs
    exact ⟨y,hy,ony,by rw [valy,val]; exact all hs⟩

/-- Let the sites lie in a hyperplane ⟪ν, w⟫ = b of a finite-dimensional space, with ν a
unit vector. Let the charge of site k be negative, every other charge positive, the charges
of positive sum and no other site at the place of site k. Then some equilibrium has weights
of nonpositive sum. -/
theorem light_exists [FiniteDimensional ℝ V] (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0) (total : 0 < ∑ j, q j)
    (apart : ∀ j, j ≠ k → a j ≠ a k) :
    ∃ z, Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 := by
  obtain ⟨z,hz,least,most⟩ := summit unit level pos neg total apart
  exact ⟨z,summit_light unit level pos neg.le hz least most⟩

/-- A finite-dimensional space of dimension more than three in which space is embedded has
a unit vector orthogonal to the embedded space. -/
theorem exists_normal [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (room : 3 < finrank ℝ V) :
    ∃ ν : V, ‖ν‖ = 1 ∧ ∀ x, ⟪ν, e x⟫ = 0 := by
  have three : finrank ℝ (LinearMap.range e.toLinearMap) = 3 := by
    rw [LinearMap.finrank_range_of_inj e.injective,finrank_euclideanSpace_fin]
  have more : 0 < finrank ℝ (LinearMap.range e.toLinearMap)ᗮ := by
    have h := (LinearMap.range e.toLinearMap).finrank_add_finrank_orthogonal
    omega
  obtain ⟨⟨g,mem⟩,ne⟩ := finrank_pos_iff_exists_ne_zero.mp more
  have g0 : g ≠ 0 := fun h => ne (Subtype.ext h)
  have size : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr g0
  refine ⟨‖g‖⁻¹ • g,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ size],fun x => ?_⟩
  rw [real_inner_smul_left,(Submodule.mem_orthogonal' _ _).mp mem (e x) ⟨x,rfl⟩,mul_zero]

variable {p : Fin n → Space}

/-- Embed space in a finite-dimensional space of dimension more than three. With the charge
of site k negative, every other charge positive, the charges of positive sum and no other
site at the place of site k, some equilibrium of the embedded sites has weights of
nonpositive sum. -/
theorem light_nonempty [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (room : 3 < finrank ℝ V)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0) (total : 0 < ∑ j, q j)
    (apart : ∀ j, j ≠ k → p j ≠ p k) : (light e p q).Nonempty := by
  obtain ⟨ν,unit,perp⟩ := exists_normal e room
  exact light_exists (a := e ∘ p) (b := 0) unit (fun j => perp (p j)) pos neg total
    fun j jk h => apart j jk (e.injective h)

/-- Embed space in a space of dimension four. With the charge of site k negative, every
other charge positive, the charges of positive sum, no other site at the place of site k
and the sites not coplanar, the equilibria of the embedded sites whose weights have
nonpositive sum number one or two. -/
theorem light_count [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4)
    (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0)
    (total : 0 < ∑ j, q j) (apart : ∀ j, j ≠ k → p j ≠ p k) :
    1 ≤ (light e p q).encard ∧ (light e p q).encard ≤ 2 :=
  ⟨Set.one_le_encard_iff_nonempty.mpr (light_nonempty e (by omega) pos neg total apart),
    light_encard e four space pos⟩

/-- Let the sites of space lie in a plane ⟪v, x⟫ = b with v a unit vector. With the charge
of site k negative, every other charge positive, the charges of positive sum and no other
site at the place of site k, some equilibrium has weights of nonpositive sum. -/
theorem plane_nonempty {v : Space} (unit : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0) (total : 0 < ∑ j, q j)
    (apart : ∀ j, j ≠ k → p j ≠ p k) : (Lone.light p q).Nonempty := by
  obtain ⟨z,hz,mass⟩ := light_exists unit level pos neg total apart
  exact ⟨z,mem_iff.mpr hz,mass⟩

end

end Max.Hypotheses.PolyMax.Lone.Hidden
