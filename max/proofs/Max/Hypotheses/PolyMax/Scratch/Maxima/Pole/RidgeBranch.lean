import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.Ridge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv

/-! # Differential tests for a Coulomb pole ridge

Along any differentiable path of equilibria we differentiate the field equation,
keeping the strength at the base point fixed in the spatial derivative. This gives
a mixed Hessian identity. On a ridge graph over radius, the graph velocity and a
tangent to the circle have zero mixed term. Thus the planar maximum test is exactly
negativity of the charge derivative. On a graph over charge the radius decreases
and the critical value is increasing and strictly convex.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBranch

open Electrostatics Challenge Filter Topology Function Ridge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k : Fin n}
  {v x u : Space} {b t s r a : ℝ} {X : ℝ → Space} {Q R : ℝ → ℝ} {D : Set ℝ}

/-- The pole radius of a curve of points. -/
def radius (p : Fin n → Space) (k : Fin n) (X : ℝ → Space) (t : ℝ) :=
  dist (X t) (p k)

/-- The potential on a path with variable pole charge. -/
def value (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n)
    (X : ℝ → Space) (Q : ℝ → ℝ) (t : ℝ) :=
  potential (update q k (Q t)) p (X t)

/-- Differentiating the squared radius avoids a choice of angular coordinate. -/
theorem radius_pair (hX : HasDerivAt X u t) (hR : HasDerivAt R s t)
    (hr : ∀ᶠ z in 𝓝 t, dist (X z) (p k) = R z) :
    ⟪X t - p k, u⟫ = R t * s := by
  have hd := (hX.sub (hasDerivAt_const t (p k))).norm_sq
  have hs : HasDerivAt (fun z => ‖X z - p k‖ ^ 2) (2 * R t * s) t := by
    have hd' := hR.fun_pow 2
    norm_num at hd'
    refine hd'.congr_of_eventuallyEq ?_
    exact hr.mono fun z hz => by simp only [← dist_eq_norm, hz]
  have eq := hd.unique hs
  simp only [sub_zero, Pi.sub_apply] at eq
  linarith

/-- The circle radius is differentiable wherever the curve misses the pole. -/
theorem radius_diff (hX : DifferentiableAt ℝ X t) (away : X t ≠ p k) :
    DifferentiableAt ℝ (radius p k X) t :=
  hX.dist ℝ (differentiableAt_const _) away

/-- The velocity of an in-plane path is tangent to the plane. -/
theorem plane_pair (hX : HasDerivAt X u t) (hp : ∀ᶠ z in 𝓝 t, ⟪v, X z⟫ = b) :
    ⟪v, u⟫ = 0 := by
  have eq := ((hasDerivAt_const t v).inner ℝ hX).unique
    ((hasDerivAt_const t b).congr_of_eventuallyEq hp)
  simpa only [inner_zero_left, add_zero] using eq

private theorem field_path (hX : HasDerivAt X u t) (hQ : HasDerivAt Q s t)
    (he : ∀ᶠ z in 𝓝 t, X z ∈ equilibria (update q k (Q z)) p) :
    fderiv ℝ (field p (update q k (Q t))) (X t) u =
      -((s / dist (X t) (p k) ^ 3) • (X t - p k)) := by
  have away := (mem_iff.mp he.self_of_nhds).1
  have hn := pow_ne_zero 3 (dist_ne_zero.mpr (away k))
  have hR := (radius_diff hX.differentiableAt (away k)).hasDerivAt
  have hd : HasDerivAt (fun z => (Q z - Q t) / dist (X z) (p k) ^ 3)
      (s / dist (X t) (p k) ^ 3) t := by
    have h := (hQ.sub (hasDerivAt_const t (Q t))).fun_div (hR.fun_pow 3) hn
    convert! h using 1
    simp only [radius, Pi.sub_apply, sub_self, sub_zero, zero_mul]
    field_simp
  have hf := (hasStrictFDerivAt_field (q := update q k (Q t)) away).hasFDerivAt
  have d := (hf.comp_hasDerivAt t hX).add (hd.smul (hX.sub (hasDerivAt_const t (p k))))
  have hzero : (fun _ => (0 : Space)) =ᶠ[𝓝 t]
      (field p (update q k (Q t)) ∘ X +
        (fun z => (Q z - Q t) / dist (X z) (p k) ^ 3) • (X - fun _ => p k)) := by
    filter_upwards [he] with z hz
    exact (mem_iff.mp hz).2.symm.trans (field_change p q k (Q z) (Q t) (X z))
  have h := (d.congr_of_eventuallyEq hzero).unique (hasDerivAt_const t (0 : Space))
  rw [fderiv_field away, ← add_eq_zero_iff_eq_neg]
  simpa only [sub_self, zero_div, zero_smul, zero_add, Pi.sub_apply] using h

/-- A differentiated equilibrium equation. The mixed Hessian with any displacement
is the charge velocity times its radial component divided by radius squared. -/
theorem mixed (hX : HasDerivAt X u t) (hQ : HasDerivAt Q s t)
    (he : ∀ᶠ z in 𝓝 t, X z ∈ equilibria (update q k (Q z)) p) (w : Space) :
    iteratedFDeriv ℝ 2 (potential (update q k (Q t)) p) (X t) ![u, w] =
      s / dist (X t) (p k) ^ 3 * ⟪X t - p k, w⟫ := by
  rw [hessian_apply (mem_iff.mp he.self_of_nhds).1, field_path hX hQ he,
    inner_neg_left, real_inner_smul_left, neg_neg]

/-- The envelope identity on any path of equilibria, including degenerate ones. -/
theorem value_deriv (hX : HasDerivAt X u t) (hQ : HasDerivAt Q s t)
    (he : X t ∈ equilibria (update q k (Q t)) p) :
    HasDerivAt (value p q k X Q) (s / dist (X t) (p k)) t := by
  obtain ⟨away, hzero⟩ := mem_iff.mp he
  have hn := dist_ne_zero.mpr (away k)
  have hR := (radius_diff hX.differentiableAt (away k)).hasDerivAt
  have hV : DifferentiableAt ℝ (potential (update q k (Q t)) p) (X t) := by
    apply DifferentiableAt.fun_sum
    intro i _
    exact ((contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away i))
      (dist_ne_zero.mpr (away i))) : ContDiffAt ℝ 1
        (fun y => update q k (Q t) i / dist y (p i)) (X t)).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun z => (Q z - Q t) / dist (X z) (p k))
      (s / dist (X t) (p k)) t := by
    have h := (hQ.sub (hasDerivAt_const t (Q t))).fun_div hR hn
    convert! h using 1
    simp only [radius, Pi.sub_apply, sub_self, sub_zero, zero_mul]
    field_simp
  have d := (hV.hasFDerivAt.comp_hasDerivAt t hX).add hd
  rw [show fderiv ℝ (potential (update q k (Q t)) p) (X t) = 0 by
    rw [potential, fderiv_kelvin_potential away, hzero, map_zero, neg_zero]] at d
  simp only [zero_apply, zero_add] at d
  exact d.congr_of_eventuallyEq (Eventually.of_forall fun z =>
    potential_change p q k (Q z) (Q t) (X z))

private theorem split_negative (away : ∀ j, x ≠ p j)
    (ht : ∀ z : Space, ⟪v, z⟫ = 0 → ⟪x - p k, z⟫ = 0 → z ≠ 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0)
    (hu : ⟪v, u⟫ = 0) (hru : ⟪x - p k, u⟫ ≠ 0)
    (huu : iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < 0)
    (hm : ∀ w : Space, ⟪x - p k, w⟫ = 0 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, w] = 0) :
    ∀ z : Space, ⟪v, z⟫ = 0 → z ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![z, z] < 0 := by
  intro z hz hne
  let a := ⟪x - p k, z⟫ / ⟪x - p k, u⟫
  let w := z - a • u
  have hw : ⟪v, w⟫ = 0 := by
    rw [show w = _ from rfl, inner_sub_right, real_inner_smul_right, hz, hu, mul_zero, sub_zero]
  have hrw : ⟪x - p k, w⟫ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, a, div_mul_cancel₀ _ hru, sub_self]
  have decomp : z = a • u + w := (add_sub_cancel _ _).symm
  have hm' := hm w hrw
  rw [hessian_apply away, neg_eq_zero] at hm'
  have flip : ⟪fderiv ℝ (field p q) x w, u⟫ = 0 := by
    rw [symmetric_fderiv_field away, real_inner_comm, hm']
  have hs : iteratedFDeriv ℝ 2 (potential q p) x ![z, z] =
      a ^ 2 * iteratedFDeriv ℝ 2 (potential q p) x ![u, u] +
        iteratedFDeriv ℝ 2 (potential q p) x ![w, w] := by
    rw [decomp, hessian_apply away, hessian_apply away, hessian_apply away]
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hm', flip]
    ring
  rw [hs]
  by_cases h : w = 0
  · have ha : a ≠ 0 := by
      intro hzero
      exact hne (by rw [decomp, h, hzero, zero_smul, zero_add])
    rw [h, hessian_apply away q 0, inner_zero_right, neg_zero, add_zero]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) huu
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) huu.le)
    (ht w hw hrw h)

/-- On a radius graph, the second variation in the direction of travel is the charge
derivative divided by the squared radius. -/
theorem graph_hessian (hX : HasDerivAt X u r) (hQ : HasDerivAt Q s r)
    (he : ∀ᶠ z in 𝓝 r, X z ∈ equilibria (update q k (Q z)) p)
    (hr : ∀ᶠ z in 𝓝 r, dist (X z) (p k) = z) :
    iteratedFDeriv ℝ 2 (potential (update q k (Q r)) p) (X r) ![u, u] = s / r ^ 2 := by
  have hn : r ≠ 0 := hr.self_of_nhds ▸ dist_ne_zero.mpr ((mem_iff.mp he.self_of_nhds).1 k)
  rw [mixed hX hQ he, radius_pair hX (hasDerivAt_id' r) hr, hr.self_of_nhds]
  field_simp

/-- A regular arc of circle maxima, parametrized by radius on an open interval.
The source level is part of the data. The arc may continue through zero charge. -/
structure Branch (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (v : Space) (b : ℝ)
    (X : ℝ → Space) (D : Set ℝ) : Prop where
  level : ∀ j, ⟪v, p j⟫ = b
  isOpen : IsOpen D
  convex : Convex ℝ D
  smooth : ∀ r ∈ D, ContDiffAt ℝ 1 X r
  rad : ∀ r ∈ D, dist (X r) (p k) = r
  point : ∀ r ∈ D, Point p q k v b (X r)

/-- The candidate strength along a ridge branch. -/
def strength (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (X : ℝ → Space) :=
  charge p q k ∘ X

/-- A branch stays off the pole. -/
theorem radius_pos (h : Branch p q k v b X D) (hr : r ∈ D) : 0 < r := by
  have hx := dist_pos.mpr ((h.point r hr).1 k)
  rwa [h.rad r hr] at hx

/-- Smoothness of the charge along the branch. -/
theorem strength_smooth (h : Branch p q k v b X D) (hr : r ∈ D) :
    ContDiffAt ℝ 1 (strength p q k X) r := by
  have hx := h.smooth r hr
  have away := (h.point r hr).1
  exact (hx.dist ℝ contDiffAt_const (away k)).neg.mul
    ((((analyticAt_field away (update q k 0)).contDiffAt).comp r hx).inner ℝ
      (hx.sub contDiffAt_const))

/-- The branch is a path of actual equilibria for its candidate strength. -/
theorem along (h : Branch p q k v b X D) (hr : r ∈ D) :
    ∀ᶠ z in 𝓝 r, X z ∈ equilibria (update q k (strength p q k X z)) p := by
  filter_upwards [h.isOpen.mem_nhds hr] with z hz
  exact ((point_iff h.level).mp (h.point z hz)).1

/-- The envelope of the background restricted to a ridge has slope Q divided by r². -/
theorem background_deriv (h : Branch p q k v b X D) (hr : r ∈ D) :
    HasDerivAt (potential (update q k 0) p ∘ X) (strength p q k X r / r ^ 2) r := by
  have hx := ((h.smooth r hr).differentiableAt one_ne_zero).hasDerivAt
  have hs := ((strength_smooth h hr).differentiableAt one_ne_zero).hasDerivAt
  have hv := value_deriv hx hs (along h hr).self_of_nhds
  rw [h.rad r hr] at hv
  have hd := hv.sub (hs.fun_div (hasDerivAt_id' r) (radius_pos h hr).ne')
  have eq : deriv (strength p q k X) r / r -
      (deriv (strength p q k X) r * r - strength p q k X r * 1) / r ^ 2 =
        strength p q k X r / r ^ 2 := by
    have := (radius_pos h hr).ne'
    field_simp
    ring
  rw [eq] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hr] with z hz
  simp only [comp_apply, Pi.sub_apply, value]
  rw [potential_change p q k (strength p q k X z) 0, h.rad z hz, sub_zero, add_sub_cancel_right]

/-- The background value in the reciprocal radius coordinate. -/
def reciprocal (p : Fin n → Space) (q : Fin n → ℝ) (k : Fin n) (X : ℝ → Space)
    (σ : ℝ) := potential (update q k 0) p (X σ⁻¹)

/-- In reciprocal radius the slope of the background is minus the charge. -/
theorem reciprocal_deriv (h : Branch p q k v b X D) (hr : r⁻¹ ∈ D) :
    HasDerivAt (reciprocal p q k X) (-strength p q k X r⁻¹) r := by
  have hn := (inv_pos.mp (radius_pos h hr)).ne'
  convert! (background_deriv h hr).comp r (hasDerivAt_inv hn) using 1
  field_simp

/-- Its second derivative is radius squared times the charge derivative.
The added potential is linear in this coordinate, so does not affect curvature. -/
theorem reciprocal_second (h : Branch p q k v b X D) (hr : r⁻¹ ∈ D) :
    HasDerivAt (deriv (reciprocal p q k X))
      ((r⁻¹) ^ 2 * deriv (strength p q k X) r⁻¹) r := by
  have hn := (inv_pos.mp (radius_pos h hr)).ne'
  have hd := ((strength_smooth h hr).differentiableAt one_ne_zero).hasDerivAt
  have hi := hasDerivAt_inv hn
  have eq : deriv (reciprocal p q k X) =ᶠ[𝓝 r] -(strength p q k X ∘ Inv.inv) := by
    filter_upwards [hi.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hr)] with z hz
    exact (reciprocal_deriv h hz).deriv
  have h2 := (hd.comp r hi).neg.congr_of_eventuallyEq eq
  convert! h2 using 1
  rw [inv_pow]
  ring

/-- The entire maximum test on one circle ridge. The strength is prescribed and
its derivative must be strictly negative. No Morse or regularity assumption on
the ambient potential at other points is needed. -/
theorem maximum_iff (h : Branch p q k v b X D) (hr : r ∈ D) :
    Maximum p (update q k a) v b (X r) ↔
      strength p q k X r = a ∧ deriv (strength p q k X) r < 0 := by
  have hx := ((h.smooth r hr).differentiableAt one_ne_zero).hasDerivAt
  have hs := ((strength_smooth h hr).differentiableAt one_ne_zero).hasDerivAt
  have he := along h hr
  have rad : ∀ᶠ z in 𝓝 r, dist (X z) (p k) = z :=
    Filter.Eventually.mono (h.isOpen.mem_nhds hr) (fun z hz => h.rad z hz)
  have plane : ∀ᶠ z in 𝓝 r, ⟪v, X z⟫ = b :=
    Filter.Eventually.mono (h.isOpen.mem_nhds hr) (fun z hz => (h.point z hz).2.1)
  have hu := plane_pair hx plane
  have hru : ⟪X r - p k, deriv X r⟫ ≠ 0 := by
    rw [radius_pair hx (hasDerivAt_id' r) rad, mul_one]
    exact (radius_pos h hr).ne'
  have hd := graph_hessian hx hs he rad
  have pos := sq_pos_of_pos (radius_pos h hr)
  constructor
  · intro hm
    have ha : strength p q k X r = a := charge_eq hm.1
    refine ⟨ha, ?_⟩
    have hn : deriv X r ≠ 0 := fun hzero => hru (by rw [hzero, inner_zero_right])
    have neg := hm.2.2 _ hu hn
    rw [← ha, hd] at neg
    simpa using (div_lt_iff₀ pos).mp neg
  · rintro ⟨rfl, neg⟩
    refine ⟨he.self_of_nhds, plane.self_of_nhds, ?_⟩
    have ht := ((point_iff h.level).mp (h.point r hr)).2.2
    apply split_negative (q := update q k (strength p q k X r)) (h.point r hr).1 ht hu hru
    · rw [hd]
      exact div_neg_of_neg_of_pos neg pos
    · intro w hw
      rw [mixed hx hs he, hw, mul_zero]

/-- The local slope result with charge as parameter, with no invertibility assumption on
the map to radius. In particular this map is automatically regular at every maximum. -/
theorem radius_deriv_neg (hx : DifferentiableAt ℝ X t)
    (h : ∀ᶠ a in 𝓝 t, Maximum p (update q k a) v b (X a)) :
    deriv (radius p k X) t < 0 := by
  have hmm := h.self_of_nhds
  have he : ∀ᶠ z in 𝓝 t, X z ∈ equilibria (update q k (id z)) p := h.mono fun _ hm => hm.1
  have away := (mem_iff.mp hmm.1).1 k
  have hr := dist_pos.mpr away
  have hv := plane_pair hx.hasDerivAt (h.mono fun _ hm => hm.2.1)
  have hu : deriv X t ≠ 0 := by
    intro hz
    have hp := field_path hx.hasDerivAt (hasDerivAt_id t) he
    rw [hz, map_zero, eq_neg_iff_add_eq_zero, zero_add] at hp
    exact (smul_ne_zero (one_div_ne_zero (pow_ne_zero 3 hr.ne')) (sub_ne_zero.mpr away)) hp
  have hd := hmm.2.2 _ hv hu
  have hm := mixed hx.hasDerivAt (hasDerivAt_id t) he (deriv X t)
  have eq := radius_pair hx.hasDerivAt (radius_diff hx away).hasDerivAt
    (Eventually.of_forall fun _ => rfl)
  simp only [id_eq] at hm
  rw [hm, eq] at hd
  exact neg_of_mul_neg_right
    (neg_of_mul_neg_right hd (one_div_pos.mpr (pow_pos hr 3)).le) hr.le

/-- Along a branch of maxima parametrized by charge the radius decreases, the maximum
value increases with derivative equal to the reciprocal radius, and this value is strictly
convex. Closed interval endpoints can be included if the branch extends past them. -/
theorem charge_branch (ho : IsOpen D) (hc : Convex ℝ D)
    (hx : ∀ a ∈ D, DifferentiableAt ℝ X a)
    (h : ∀ a ∈ D, Maximum p (update q k a) v b (X a)) :
    StrictAntiOn (radius p k X) D ∧
      (∀ a ∈ D, HasDerivAt (value p q k X id) (1 / radius p k X a) a) ∧
      StrictMonoOn (value p q k X id) D ∧ StrictConvexOn ℝ D (value p q k X id) := by
  have hp (a : ℝ) (ha : a ∈ D) : 0 < radius p k X a :=
    dist_pos.mpr ((mem_iff.mp (h a ha).1).1 k)
  have hr (a : ℝ) (ha : a ∈ D) := radius_diff (hx a ha) ((mem_iff.mp (h a ha).1).1 k)
  have hd (a : ℝ) (ha : a ∈ D) : deriv (radius p k X) a < 0 :=
    radius_deriv_neg (hx a ha) (Filter.Eventually.mono (ho.mem_nhds ha) h)
  have hv (a : ℝ) (ha : a ∈ D) : HasDerivAt (value p q k X id) (1 / radius p k X a) a :=
    value_deriv (hx a ha).hasDerivAt (hasDerivAt_id a) (h a ha).1
  have hv' : ContinuousOn (value p q k X id) D := fun a ha =>
    (hv a ha).continuousAt.continuousWithinAt
  refine ⟨strictAntiOn_of_deriv_neg hc (fun a ha => (hr a ha).continuousAt.continuousWithinAt)
      (fun a ha => hd a (interior_subset ha)), hv, strictMonoOn_of_deriv_pos hc hv' ?_,
    strictConvexOn_of_deriv2_pos hc hv' ?_⟩
  · intro a ha
    rw [(hv a (interior_subset ha)).deriv]
    exact one_div_pos.mpr (hp a (interior_subset ha))
  · intro a hi
    have ha := interior_subset hi
    have eq : deriv (value p q k X id) =ᶠ[𝓝 a] fun z => 1 / radius p k X z :=
      Filter.Eventually.mono (ho.mem_nhds ha) fun z hz => (hv z hz).deriv
    have h2 := ((hasDerivAt_const a (1 : ℝ)).fun_div
      (hr a ha).hasDerivAt (hp a ha).ne').congr_of_eventuallyEq eq
    change 0 < deriv (deriv (value p q k X id)) a
    rw [h2.deriv, zero_mul, one_mul, zero_sub]
    exact div_pos (neg_pos.mpr (hd a ha)) (sq_pos_of_pos (hp a ha))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBranch
