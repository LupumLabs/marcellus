import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Motion
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Variation

/-! # The angular mass of one cluster away from the poles

The common center is no site, so every edge of the path is retained.
The only scales are the gap to the nearest site and the diameter.
A second cluster has no center. Its points are far from every site, and
the motion between two of them is small however far apart they are.
-/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Lift Moments.PathTest

variable {n : ℕ} {p : Fin n → Space} {M δ η : ℝ}

/-- The motion of a point near an off-site center, measured at any two sites. -/
theorem cosine_motion_of_center {x c a b : Space} (ab : a ≠ b) (hδ : 0 < δ) (hη : 0 ≤ η)
    (small : 2 * η ≤ δ) (ca : δ ≤ dist c a) (cb : δ ≤ dist c b) (diam : dist a b ≤ M)
    (near : dist x c ≤ η) (y : Space) :
    |cosine x y a b - cosine c y a b| ≤ 2 * η * M / δ^2 := by
  have hm : 0 ≤ M := dist_nonneg.trans diam
  have xa : δ / 2 ≤ dist x a := by
    linarith only [dist_triangle c x a, dist_comm c x, near, ca, small]
  have xb : δ / 2 ≤ dist x b := by
    linarith only [dist_triangle c x b, dist_comm c x, near, cb, small]
  have half : 0 < δ / 2 := by positivity
  refine cosine_motion ab (dist_pos.mp (half.trans_le xa)) (dist_pos.mp (half.trans_le xb))
    (dist_pos.mp (hδ.trans_le ca)) (dist_pos.mp (hδ.trans_le cb)) (by positivity) ?_ y
  calc
    _ ≤ (η * M)^2 := by gcongr
    _ = (2 * η * M / δ^2)^2 * ((δ / 2 * δ) * (δ / 2 * δ)) := by field_simp
    _ ≤ _ := by gcongr

/-- One position per signing, all near a point at distance δ from every site.
The cost of the retained edges is uniform in the signs and the center of the test. -/
theorem cloud (hn : 2 ≤ n) (hp : Function.Injective p) (hδ : 0 < δ) (hη : 0 ≤ η)
    (small : 2 * η ≤ δ) (diam : ∀ j k, dist (p j) (p k) ≤ M)
    (c : Space) (off : ∀ j, δ ≤ dist c (p j))
    (x : Signs n → Space) (near : ∀ u, dist (x u) c ≤ η)
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    (∑ u, (kernel p e (univ.erase k) y (signed p u (x u))).re) ≤
      Real.exp (n * (2 * η * M / δ^2)) * 2 := by
  let s := univ.erase k
  have hm : 0 ≤ M := dist_nonneg.trans (diam k k)
  have cut : s ≠ univ := erase_ne_self.mpr (mem_univ _)
  have err (u : Signs n) j (_ : j ∈ s) :
      |angle p e (x u) y j - angle p e c y j| ≤ 2 * η * M / δ^2 :=
    cosine_motion_of_center (hp.ne (edge_ne hn e j)) hδ hη small (off _) (off _)
      (diam _ _) (near u) y
  have one : n - s.card = 1 := by
    have c : s.card = n - 1 := by simp [s]
    omega
  have card : (s.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin n)
  refine (variation_exp cut (Subset.refl s) (δ := fun _ => 2 * η * M / δ^2)
    (fun _ _ => by positivity) err).trans ?_
  rw [sum_const, nsmul_eq_mul, one, pow_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr)) (by norm_num)

/-- The motion between two points far from two sites, measured at those
sites. The two points may be far from each other. -/
theorem cosine_motion_of_far {x c a b : Space} {R : ℝ} (ab : a ≠ b) (hm : 0 < M)
    (hR : 2 * M ≤ R) (xa : R ≤ dist x a) (xb : R ≤ dist x b) (ca : R ≤ dist c a)
    (cb : R ≤ dist c b) (diam : dist a b ≤ M) (y : Space) :
    |cosine x y a b - cosine c y a b| ≤ 4 * M / R := by
  have pR : 0 < R := by linarith only [hm, hR]
  have h₁ : dist x c ≤ dist x a + dist c a := by
    have t := dist_triangle x a c
    rwa [dist_comm a c] at t
  have h₃ : (dist x a + dist c a) * R ≤ 2 * (dist x a * dist c a) := by
    have e₁ := mul_le_mul_of_nonneg_left ca (dist_nonneg (x := x) (y := a))
    have e₂ := mul_le_mul_of_nonneg_left xa (dist_nonneg (x := c) (y := a))
    linarith only [e₁, e₂]
  have h₄ : dist x a ≤ 2 * dist x b := by
    have t := dist_triangle x b a
    rw [dist_comm b a] at t
    linarith only [t, diam, hR, xb, pR]
  have h₅ : dist c a ≤ 2 * dist c b := by
    have t := dist_triangle c b a
    rw [dist_comm b a] at t
    linarith only [t, diam, hR, cb, pR]
  refine cosine_motion ab (dist_pos.mp (pR.trans_le xa)) (dist_pos.mp (pR.trans_le xb))
    (dist_pos.mp (pR.trans_le ca)) (dist_pos.mp (pR.trans_le cb)) (by positivity) ?_ y
  have sq : ((dist x a + dist c a) * R)^2 ≤ (2 * (dist x a * dist c a))^2 :=
    pow_le_pow_left₀ (by positivity) h₃ 2
  have prod : dist x a * dist c a ≤ 4 * (dist x b * dist c b) :=
    (mul_le_mul h₄ h₅ dist_nonneg (by positivity)).trans_eq (by ring)
  have grow := mul_le_mul_of_nonneg_left prod
    (mul_nonneg (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := c) (y := a)))
  calc
    _ ≤ ((dist x a + dist c a) * M)^2 := by gcongr
    _ = (4 * M / R)^2 * (((dist x a + dist c a) * R)^2 / 16) := by
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      linarith only [sq, grow]

/-- One position per signing, all at distance at least R from every site,
where R is at least twice the diameter bound. The positions need not be
close to each other. -/
theorem far_cloud (hn : 2 ≤ n) (hp : Function.Injective p) (hm : 0 < M) {R : ℝ}
    (hR : 2 * M ≤ R) (diam : ∀ j k, dist (p j) (p k) ≤ M)
    (x : Signs n → Space) (far : ∀ u j, R ≤ dist (x u) (p j))
    (e : Equiv.Perm (Fin n)) (k : Fin n) (y : Space) :
    (∑ u, (kernel p e (univ.erase k) y (signed p u (x u))).re) ≤
      Real.exp (n * (4 * M / R)) * 2 := by
  let s := univ.erase k
  have pR : 0 < R := by linarith only [hm, hR]
  have cut : s ≠ univ := erase_ne_self.mpr (mem_univ _)
  have err (u : Signs n) j (_ : j ∈ s) :
      |angle p e (x u) y j - angle p e (x fun _ => true) y j| ≤ 4 * M / R :=
    cosine_motion_of_far (hp.ne (edge_ne hn e j)) hm hR (far u _) (far u _) (far _ _)
      (far _ _) (diam _ _) y
  have one : n - s.card = 1 := by
    have c : s.card = n - 1 := by simp [s]
    omega
  have card : (s.card : ℝ) ≤ n := by
    exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin n)
  refine (variation_exp cut (Subset.refl s) (δ := fun _ => 4 * M / R)
    (fun _ _ => by positivity) err).trans ?_
  rw [sum_const, nsmul_eq_mul, one, pow_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr)) (by norm_num)

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
