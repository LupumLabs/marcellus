import Max.Hypotheses.PolyMax.Lone.Hidden.Middle
import Max.Hypotheses.PolyMax.Lone.Hidden.Mirror

/-! # A crest of the potential

Sites lie in a real inner product space, all in one hyperplane
⟪ν, x⟫ = b with ν a unit vector. A finite set S of sites is marked:
every charge of a marked site is nonpositive and every other charge is
nonnegative.

Call a point z that is not a site a crest if it has two properties.
Among the points that are not sites and are at the distance of z from
every marked site, the potential is least at z. And for every point y
near z some point w that is not a site has potential at most that at z
and, from every marked site, a squared distance equal to twice that of
z minus that of y.

Let z have the first property, and let y and w be points that are not
sites, with potential at w at most that at z, the squared distance of
w from every marked site twice that of z minus that of y, and the
squared distance of y from every marked site between a quarter and
seven quarters of that of z. Then the potential at y is at least that
at z plus the sum over the marked sites of the charge times eight times
the squared difference of the two squared distances over the fifth
power of the distance from z (`Hidden.crest_low`). The point of
`Hidden.middle` for y and w is at the distance of z from every marked
site, `Hidden.inv_mean` bounds the terms of the other sites and
`Hidden.gap_le` those of the marked sites. So at a crest the change of
the potential along every line through z at parameter t is at least t²
times a function continuous at zero, and `Hidden.line` with
`Hidden.quad_min` makes a crest an equilibrium whose weights have
nonpositive sum (`Hidden.crest_light`).

`Hidden.summit_low` and `Hidden.summit_light` are the case of one
marked site.
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {S : Finset (Fin n)} {ν w y z : V} {b : ℝ}

/-- For positive r and s between half of r and twice r, `Lone.gap r s` is at most four
times the squared difference of the squares of r and s over the fifth power of r. -/
theorem gap_le {r s : ℝ} (hr : 0 < r) (lo : r / 2 ≤ s) (hi : s ≤ 2 * r) :
    gap r s ≤ 4 * (s ^ 2 - r ^ 2) ^ 2 / r ^ 5 := by
  have hs : 0 < s := by linarith
  have h₁ : r ^ 2 * (s + 2 * r) ≤ 4 * r ^ 3 := by
    have e := mul_le_mul_of_nonneg_left (show s + 2 * r ≤ 4 * r by linarith) (sq_nonneg r)
    linarith [show r ^ 2 * (4 * r) = 4 * r ^ 3 by ring]
  have h₂ : 9 * r ^ 3 ≤ 8 * s * (s + r) ^ 2 := by
    have e₁ : 3 / 2 * r ≤ s + r := by linarith
    have e₂ : (3 / 2 * r) ^ 2 ≤ (s + r) ^ 2 := pow_le_pow_left₀ (by positivity) e₁ 2
    have e₃ : 4 * r * (3 / 2 * r) ^ 2 ≤ 8 * s * (s + r) ^ 2 :=
      mul_le_mul (by linarith) e₂ (by positivity) (by positivity)
    linarith [show 4 * r * (3 / 2 * r) ^ 2 = 9 * r ^ 3 by ring]
  have mid : r ^ 2 * (s + 2 * r) ≤ 8 * s * (s + r) ^ 2 := by
    linarith [pow_pos hr 3]
  have core : (s + 2 * r) * r ^ 5 ≤ 4 * (2 * r ^ 3 * s * (s + r) ^ 2) := by
    have e := mul_le_mul_of_nonneg_left mid (pow_pos hr 3).le
    linarith [show r ^ 3 * (r ^ 2 * (s + 2 * r)) = (s + 2 * r) * r ^ 5 by ring,
      show r ^ 3 * (8 * s * (s + r) ^ 2) = 4 * (2 * r ^ 3 * s * (s + r) ^ 2) by ring]
  rw [gap_sq hr hs,div_le_div_iff₀ (by positivity) (by positivity)]
  have e := mul_le_mul_of_nonneg_left core (sq_nonneg (s ^ 2 - r ^ 2))
  linarith [show (s ^ 2 - r ^ 2) ^ 2 * ((s + 2 * r) * r ^ 5) =
      (s ^ 2 - r ^ 2) ^ 2 * (s + 2 * r) * r ^ 5 by ring,
    show (s ^ 2 - r ^ 2) ^ 2 * (4 * (2 * r ^ 3 * s * (s + r) ^ 2)) =
      4 * (s ^ 2 - r ^ 2) ^ 2 * (2 * r ^ 3 * s * (s + r) ^ 2) by ring]

/-- Let the sites lie in a hyperplane ⟪ν, x⟫ = b with ν a unit vector, every charge of a site
of a finite set S be nonpositive and every other charge nonnegative. Let z be a point that is
not a site where the potential is least among the points that are not sites and are at the
distance of z from every site of S. Let y and w be points that are not sites, the potential at
w at most that at z, and for every site of S let the squared distance of y be between a
quarter and seven quarters of that of z and the squared distance of w be twice that of z minus
that of y. Then the potential at y is at least that at z plus the sum over S of the charge
times eight times the squared difference of the squared distances of y and z over the fifth
power of the distance from z. -/
theorem crest_low (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j ∉ S, 0 ≤ q j) (neg : ∀ i ∈ S, q i ≤ 0) (hz : ∀ j, z ≠ a j)
    (least : ∀ y, (∀ j, y ≠ a j) → (∀ i ∈ S, dist y (a i) = dist z (a i)) →
      Kelvin.potential a q z ≤ Kelvin.potential a q y)
    (hy : ∀ j, y ≠ a j) (hw : ∀ j, w ≠ a j)
    (lo : ∀ i ∈ S, dist z (a i) ^ 2 / 4 ≤ dist y (a i) ^ 2)
    (hi : ∀ i ∈ S, dist y (a i) ^ 2 ≤ 7 / 4 * dist z (a i) ^ 2)
    (mirror : ∀ i ∈ S, dist w (a i) ^ 2 = 2 * dist z (a i) ^ 2 - dist y (a i) ^ 2)
    (le : Kelvin.potential a q w ≤ Kelvin.potential a q z) :
    Kelvin.potential a q z +
        ∑ i ∈ S, q i * (8 * (dist y (a i) ^ 2 - dist z (a i) ^ 2) ^ 2 / dist z (a i) ^ 5) ≤
      Kelvin.potential a q y := by
  have pair {r ρ σ : ℝ} (r0 : 0 < r) (ρ0 : 0 < ρ) (σ0 : 0 < σ) (lo : r ^ 2 / 4 ≤ ρ ^ 2)
      (hi : ρ ^ 2 ≤ 7 / 4 * r ^ 2) (σ2 : σ ^ 2 = 2 * r ^ 2 - ρ ^ 2) :
      1 / ρ + 1 / σ - 2 / r ≤ 8 * (ρ ^ 2 - r ^ 2) ^ 2 / r ^ 5 := by
    have half : r / 2 ≤ ρ := (sq_le_sq₀ (by positivity) ρ0.le).mp (by linarith)
    have twice : ρ ≤ 2 * r :=
      (sq_le_sq₀ ρ0.le (by positivity)).mp (by nlinarith [pow_pos r0 2])
    have half' : r / 2 ≤ σ :=
      (sq_le_sq₀ (by positivity) σ0.le).mp (by nlinarith [pow_pos r0 2])
    have twice' : σ ≤ 2 * r :=
      (sq_le_sq₀ σ0.le (by positivity)).mp (by nlinarith [pow_pos r0 2,pow_pos ρ0 2])
    have g₁ := gap_le r0 half twice
    have g₂ := gap_le r0 half' twice'
    rw [σ2,show 2 * r ^ 2 - ρ ^ 2 - r ^ 2 = -(ρ ^ 2 - r ^ 2) by ring,neg_sq] at g₂
    have heights : 1 / ρ + 1 / σ - 2 / r = gap r ρ + gap r σ := by
      rw [gap,gap,σ2]
      ring
    rw [heights]
    linarith [show 8 * (ρ ^ 2 - r ^ 2) ^ 2 / r ^ 5 =
      4 * (ρ ^ 2 - r ^ 2) ^ 2 / r ^ 5 + 4 * (ρ ^ 2 - r ^ 2) ^ 2 / r ^ 5 by ring]
  obtain ⟨m,hm⟩ := middle unit b y w
  have dm (j : Fin n) : dist m (a j) ^ 2 = (dist y (a j) ^ 2 + dist w (a j) ^ 2) / 2 :=
    hm _ (level j)
  have m0 (j : Fin n) : 0 < dist m (a j) := by
    by_contra none
    have zero : dist m (a j) = 0 := le_antisymm (not_lt.mp none) dist_nonneg
    have h := dm j
    rw [zero] at h
    nlinarith [pow_pos (dist_pos.mpr (hy j)) 2,sq_nonneg (dist w (a j))]
  have mS (i : Fin n) (hi : i ∈ S) : dist m (a i) = dist z (a i) := by
    have h := dm i
    rw [mirror i hi] at h
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  have low := least m (fun j => dist_pos.mp (m0 j)) mS
  have term (j : Fin n) (_ : j ∈ univ) : q j / dist m (a j) ≤
      (q j / dist y (a j) + q j / dist w (a j)) / 2 -
        (if j ∈ S then
          q j * (4 * (dist y (a j) ^ 2 - dist z (a j) ^ 2) ^ 2 / dist z (a j) ^ 5) else 0) := by
    by_cases jS : j ∈ S
    · rw [if_pos jS,mS j jS]
      have bound := pair (dist_pos.mpr (hz j)) (dist_pos.mpr (hy j)) (dist_pos.mpr (hw j))
        (lo j jS) (hi j jS) (mirror j jS)
      have scaled := mul_le_mul_of_nonpos_left bound (neg j jS)
      linarith [show q j * (1 / dist y (a j) + 1 / dist w (a j) - 2 / dist z (a j)) =
          2 * ((q j / dist y (a j) + q j / dist w (a j)) / 2 - q j / dist z (a j)) by ring,
        show q j * (8 * (dist y (a j) ^ 2 - dist z (a j) ^ 2) ^ 2 / dist z (a j) ^ 5) =
          2 * (q j * (4 * (dist y (a j) ^ 2 - dist z (a j) ^ 2) ^ 2 / dist z (a j) ^ 5)) by ring]
    · rw [if_neg jS,sub_zero]
      have h := inv_mean (dist_pos.mpr (hy j)) (dist_pos.mpr (hw j)) (m0 j) (dm j)
      have e := mul_le_mul_of_nonneg_left h (pos j jS)
      linarith [show q j * (1 / dist m (a j)) = q j / dist m (a j) by ring,
        show q j * ((1 / dist y (a j) + 1 / dist w (a j)) / 2) =
          (q j / dist y (a j) + q j / dist w (a j)) / 2 by ring]
  have total := sum_le_sum term
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_ite_mem,univ_inter] at total
  have twice : ∑ i ∈ S, q i * (8 * (dist y (a i) ^ 2 - dist z (a i) ^ 2) ^ 2 / dist z (a i) ^ 5) =
      2 * ∑ i ∈ S, q i * (4 * (dist y (a i) ^ 2 - dist z (a i) ^ 2) ^ 2 / dist z (a i) ^ 5) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [Kelvin.potential] at low le ⊢
  linarith

/-- Let the sites lie in a hyperplane ⟪ν, x⟫ = b with ν a unit vector, every charge of a site
of a finite set S be nonpositive and every other charge nonnegative. Let z be a point that is
not a site where the potential is least among the points that are not sites and are at the
distance of z from every site of S. For every point y near z let some point w that is not a
site have potential at most that at z and, from every site of S, a squared distance twice that
of z minus that of y. Then z is an equilibrium whose weights have nonpositive sum. -/
theorem crest_light (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (pos : ∀ j ∉ S, 0 ≤ q j) (neg : ∀ i ∈ S, q i ≤ 0) (hz : ∀ j, z ≠ a j)
    (least : ∀ y, (∀ j, y ≠ a j) → (∀ i ∈ S, dist y (a i) = dist z (a i)) →
      Kelvin.potential a q z ≤ Kelvin.potential a q y)
    (most : ∀ᶠ y in 𝓝 z, ∃ w, (∀ j, w ≠ a j) ∧
      (∀ i ∈ S, dist w (a i) ^ 2 = 2 * dist z (a i) ^ 2 - dist y (a i) ^ 2) ∧
      Kelvin.potential a q w ≤ Kelvin.potential a q z) :
    Equilibrium a q z ∧ ∑ j, weight a q z j ≤ 0 := by
  have order (u : V) (hu : ‖u‖ = 1) :
      ∑ j, weight a q z j * ⟪z - a j, u⟫ = 0 ∧
        0 ≤ 3 / 2 * ∑ j, q j * ⟪z - a j, u⟫ ^ 2 / dist z (a j) ^ 5 -
          (∑ j, weight a q z j) / 2 -
            ∑ i ∈ S, q i * (8 * (2 * ⟪z - a i, u⟫) ^ 2 / dist z (a i) ^ 5) := by
    obtain ⟨κ,cont,κ0,expand⟩ := line (q := q) hz hu
    have path : ContinuousAt (fun t : ℝ => z + t • u) 0 := by fun_prop
    have start : z + (0 : ℝ) • u = z := by rw [zero_smul,add_zero]
    have ray : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) := by
      have e := path.tendsto
      rwa [start] at e
    have away : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, z + t • u ≠ a j :=
      ray.eventually (eventually_all.mpr fun j => eventually_ne_nhds (hz j))
    have bounds : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S, dist z (a i) ^ 2 / 4 < dist (z + t • u) (a i) ^ 2 ∧
        dist (z + t • u) (a i) ^ 2 < 7 / 4 * dist z (a i) ^ 2 := by
      refine (eventually_all_finset S).mpr fun i _ => ?_
      have r0 : 0 < dist z (a i) := dist_pos.mpr (hz i)
      have rad : Tendsto (fun t : ℝ => dist (z + t • u) (a i) ^ 2) (𝓝 0)
          (𝓝 (dist z (a i) ^ 2)) := by
        have h : ContinuousAt (fun t : ℝ => dist (z + t • u) (a i) ^ 2) 0 := by fun_prop
        have e := h.tendsto
        rwa [start] at e
      exact (rad.eventually_const_lt
        (show dist z (a i) ^ 2 / 4 < dist z (a i) ^ 2 by nlinarith [pow_pos r0 2])).and
        (rad.eventually_lt_const
          (show dist z (a i) ^ 2 < 7 / 4 * dist z (a i) ^ 2 by nlinarith [pow_pos r0 2]))
    have cont' : ContinuousAt (fun t : ℝ => κ t -
        ∑ i ∈ S, q i * (8 * (2 * ⟪z - a i, u⟫ + t) ^ 2 / dist z (a i) ^ 5)) 0 :=
      cont.sub (by fun_prop)
    have least' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (-∑ j, weight a q z j * ⟪z - a j, u⟫) +
        t ^ 2 * (κ t - ∑ i ∈ S, q i * (8 * (2 * ⟪z - a i, u⟫ + t) ^ 2 / dist z (a i) ^ 5)) := by
      filter_upwards [expand,away,ray.eventually most,bounds] with t ex aw near bd
      obtain ⟨w,hw,mirror,le⟩ := near
      have key := crest_low unit level pos neg hz least aw hw (fun i hi => (bd i hi).1.le)
        (fun i hi => (bd i hi).2.le) mirror le
      have e : ∑ i ∈ S, q i *
          (8 * (dist (z + t • u) (a i) ^ 2 - dist z (a i) ^ 2) ^ 2 / dist z (a i) ^ 5) =
          t ^ 2 * ∑ i ∈ S, q i * (8 * (2 * ⟪z - a i, u⟫ + t) ^ 2 / dist z (a i) ^ 5) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [dist_line hu t i]
        ring
      rw [e] at key
      linarith
    obtain ⟨first,second⟩ := quad_min cont' least'
    refine ⟨neg_eq_zero.mp first,?_⟩
    rw [κ0] at second
    simpa only [add_zero] using second
  have pairing (v : V) : ∑ j, weight a q z j * ⟪z - a j, v⟫ = ⟪field a q z, v⟫ := by
    rw [field,sum_inner]
    exact sum_congr rfl fun j _ => (real_inner_smul_left _ _ _).symm
  have balance : field a q z = 0 := by
    by_contra ne
    have size : ‖field a q z‖ ≠ 0 := norm_ne_zero_iff.mpr ne
    have h := (order (‖field a q z‖⁻¹ • field a q z)
      (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ size])).1
    rw [pairing,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    exact size (by
      have e : ‖field a q z‖⁻¹ * ‖field a q z‖ ^ 2 = ‖field a q z‖ := by
        field_simp
      rw [e] at h
      exact h)
  refine ⟨⟨hz,balance⟩,?_⟩
  obtain ⟨first,second⟩ := order ν unit
  have height (j : Fin n) : ⟪z - a j, ν⟫ = ⟪ν, z⟫ - b := by
    rw [inner_sub_left,real_inner_comm ν z,real_inner_comm ν (a j),level]
  simp only [height] at first second
  rw [← sum_mul] at first
  by_cases flat : ⟪ν, z⟫ - b = 0
  · rw [flat] at second
    have none : ∑ j, q j * (0 : ℝ) ^ 2 / dist z (a j) ^ 5 = 0 :=
      sum_eq_zero fun j _ => by rw [zero_pow two_ne_zero,mul_zero,zero_div]
    rw [none] at second
    norm_num at second
    linarith
  · exact ((mul_eq_zero.mp first).resolve_right flat).le

end

end Max.Hypotheses.PolyMax.Lone.Hidden
