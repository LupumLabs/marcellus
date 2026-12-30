import Max.Hypotheses.PolyMax.Offplane.Side.Place
import Max.Hypotheses.PolyMax.Offplane.Side.Support

/-! # Differentiation of the balancing charges

The charge map gives the two strengths that put a prescribed point in equilibrium.
The chart of inverse distances converts this map into the slope of the unmarked
potential. Differentiating that relation identifies the Hessian of the balanced
potential and proves that the derivative of the charge map is injective at a crest.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Side

open Electrostatics Finset Challenge Line Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- Project the field of the unmarked charges onto the span of A = x - p k and
B = x - p l. For independent A, B, scale the two coefficients by the cubed distances
from x to k and l respectively. The result is zero for dependent A, B. -/
def chargeAt (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (x : Space) : ℝ × ℝ :=
  (cramerA (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p k) ^ 3,
    cramerB (field p (charges q k l 0) x) (x - p k) (x - p l) * dist x (p l) ^ 3)

/-- The charge map F of the coordinates: `chargeAt` at the point of coordinates z. -/
def charge (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) (z : ℝ × ℝ) :
    ℝ × ℝ :=
  chargeAt p q k l (place p k l e z)

/-- The region K: the coordinates z of the upper half-plane whose point is no site and at
which assigning the negatives of the components of `charge z` at k and l gives negative
total weight and positive fold. -/
def region (p : Fin n → Space) (q : Fin n → ℝ) (k l : Fin n) (e : Space) : Set (ℝ × ℝ) :=
  {z | 0 < z.2 ∧ (∀ j, place p k l e z ≠ p j) ∧
    ∑ j, weight p (charges q k l (charge p q k l e z)) (place p k l e z) j < 0 ∧
      0 < fold p (charges q k l (charge p q k l e z)) (place p k l e z)}

/-! ## Equilibria and crests -/

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, and e
nonzero and orthogonal to v and to p l - p k, let z be coordinates of the upper half-plane
whose point is no site. That point is an equilibrium of the charges with -c.1 at site k and
-c.2 at site l exactly when the charge map at z is c. -/
theorem equilibrium_iff (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (c : ℝ × ℝ) :
    place p k l e z ∈ equilibria (charges q k l c) p ↔ charge p q k l e z = c := by
  set x := place p k l e z with hx
  have on : ⟪v, x⟫ = b := by
    simp only [hx, place, inner_add_right, inner_smul_right, inner_sub_right, level, hve]
    ring
  have vA : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have vB : ⟪v, x - p l⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have gram := (gram_pos kl perp e0 hz).ne'
  have dec := cramer_eq hv (field_perp (q' := charges q k l 0) level on) vA vB gram
  set s := cramerA (field p (charges q k l 0) x) (x - p k) (x - p l)
  set t := cramerB (field p (charges q k l 0) x) (x - p k) (x - p l)
  have rk : 0 < dist x (p k) := dist_pos.mpr (away k)
  have rl : 0 < dist x (p l) := dist_pos.mpr (away l)
  have fc : field p (charges q k l c) x =
      (s - c.1 / dist x (p k) ^ 3) • (x - p k) + (t - c.2 / dist x (p l) ^ 3) • (x - p l) := by
    rw [field_charges (index_ne kl), dec]
    module
  have ch : charge p q k l e z = (s * dist x (p k) ^ 3, t * dist x (p l) ^ 3) := rfl
  rw [mem_iff, Equilibrium, ch, fc]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨h1, h2⟩ := gram_indep gram h
    refine Prod.ext ?_ ?_
    · simp only
      rw [sub_eq_zero] at h1
      rw [h1]
      field_simp
    · simp only
      rw [sub_eq_zero] at h2
      rw [h2]
      field_simp
  · intro h
    refine ⟨away, ?_⟩
    have h1 : s = c.1 / dist x (p k) ^ 3 := by
      rw [← congrArg Prod.fst h]
      field_simp
    have h2 : t = c.2 / dist x (p l) ^ 3 := by
      rw [← congrArg Prod.snd h]
      field_simp
    rw [h1, h2, sub_self, sub_self, zero_smul, zero_smul, add_zero]

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites, and e
nonzero and orthogonal to v and to p l - p k, let z be coordinates of the upper half-plane
whose point is an equilibrium of the charges with -c.1 at site k and -c.2 at site l. The
second derivative of their potential is negative on every nonzero vector orthogonal to v
exactly when z is in the region. -/
theorem crest_iff_region (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) {c : ℝ × ℝ}
    (eq : place p k l e z ∈ equilibria (charges q k l c) p) :
    (∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 →
      iteratedFDeriv ℝ 2 (potential (charges q k l c) p) (place p k l e z) ![w, w] < 0) ↔
        z ∈ region p q k l e := by
  have away := (mem_iff.mp eq).1
  have hc := (equilibrium_iff hv level kl hve perp e0 hz away c).mp eq
  rw [Offplane.crest_iff hv level (place_level level hve z) away]
  constructor
  · rintro ⟨m, f⟩
    exact ⟨hz, away, by rw [hc]; exact m, by rw [hc]; exact f⟩
  · rintro ⟨-, -, m, f⟩
    rw [hc] at m f
    exact ⟨m, f⟩

/-! ## Derivatives -/

/-- The potential of fixed charges is twice continuously differentiable at a point x that is
not a site. -/
theorem potential_contDiffAt {q' : Fin n → ℝ} (away : ∀ j, x ≠ p j) :
    ContDiffAt ℝ 2 (potential q' p) x := by
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_id.dist ℝ contDiffAt_const (away j))
    (dist_ne_zero.mpr (away j))

/-- The inner product of two differentiable maps is differentiable. -/
@[fun_prop] private theorem inner_differentiableAt {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℝ (fun t => ⟪f t, g t⟫) y :=
  hf.inner ℝ hg

/-- The distance to a fixed point is differentiable away from it. -/
@[fun_prop] private theorem dist_differentiableAt {a y : Space} (h : y ≠ a) :
    DifferentiableAt ℝ (fun t => dist t a) y :=
  differentiableAt_id.dist ℝ (differentiableAt_const a) h

/-- The charge map of space is differentiable at a point x that is no site and at which the
displacements from sites k and l have nonzero Gram determinant. -/
theorem chargeAt_differentiableAt (away : ∀ j, x ≠ p j)
    (gram : ‖x - p k‖ ^ 2 * ‖x - p l‖ ^ 2 - ⟪x - p k, x - p l⟫ ^ 2 ≠ 0) :
    DifferentiableAt ℝ (chargeAt p q k l) x := by
  have hd (j : Fin n) : dist x (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  have hd3 (j : Fin n) : dist x (p j) ^ 3 ≠ 0 := pow_ne_zero 3 (hd j)
  unfold chargeAt cramerA cramerB field weight
  simp only [← real_inner_self_eq_norm_sq] at gram ⊢
  fun_prop (disch := first | assumption | exact hd _ | exact hd3 _ | exact away _)

/-- The inverse distance to a point a has, at a point y other than a, the derivative minus
the inner product with (y - a) / |y - a|³. -/
theorem inv_hasFDerivAt {a y : Space} (h : y ≠ a) :
    HasFDerivAt (fun t => 1 / dist t a) (-innerSL ℝ ((1 / dist y a ^ 3) • (y - a))) y := by
  have e : (fun t => 1 / dist t a) = Kelvin.potential ![a] ![(1 : ℝ)] := by
    funext t
    simp [Kelvin.potential]
  have away : ∀ i, y ≠ (![a] : Fin 1 → Space) i := fun i => by
    fin_cases i
    simpa using h
  have d : DifferentiableAt ℝ (Kelvin.potential ![a] ![(1 : ℝ)]) y :=
    (potential_contDiffAt (q' := ![(1 : ℝ)]) away).differentiableAt (by norm_num)
  rw [e]
  have hd := d.hasFDerivAt
  rw [fderiv_kelvin_potential away] at hd
  have hf : field ![a] ![(1 : ℝ)] y = (1 / dist y a ^ 3) • (y - a) := by
    rw [field, Fin.sum_univ_one]
    simp [weight]
  rwa [hf] at hd

/-- The positive potential has, at coordinates z whose point is no site, the derivative minus
the inner product of the field of the positive charges with `step`. -/
theorem pot_hasFDerivAt {z : ℝ × ℝ} (away : ∀ j, place p k l e z ≠ p j) :
    HasFDerivAt (pot p q k l e)
      ((-innerSL ℝ (field p (charges q k l 0) (place p k l e z))).comp (stepL p k l e)) z := by
  have d := (potential_contDiffAt (q' := charges q k l 0) away).differentiableAt (by norm_num)
  have h := d.hasFDerivAt.comp z (hasFDerivAt_place z)
  rw [fderiv_kelvin_potential away] at h
  exact h

/-- The chart has, at coordinates z whose point is neither site k nor site l, the derivative
whose components are minus the inner products of (x - p k) / r_k³ and (x - p l) / r_l³ with
`step`. -/
theorem chart_hasFDerivAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) :
    HasFDerivAt (chart p k l e)
      (((-innerSL ℝ ((1 / dist (place p k l e z) (p k) ^ 3) •
          (place p k l e z - p k))).comp (stepL p k l e)).prod
        ((-innerSL ℝ ((1 / dist (place p k l e z) (p l) ^ 3) •
          (place p k l e z - p l))).comp (stepL p k l e))) z :=
  ((inv_hasFDerivAt hk).comp z (hasFDerivAt_place z)).prodMk
    ((inv_hasFDerivAt hl).comp z (hasFDerivAt_place z))

/-- The point of the coordinates is a twice continuously differentiable function of them. -/
theorem place_contDiff : ContDiff ℝ 2 (place p k l e) := by
  rw [show place p k l e = fun z => (1 / 2 : ℝ) • (p k + p l) + stepL p k l e z from
    funext place_eq]
  exact contDiff_const.add (stepL p k l e).contDiff

/-- The chart is twice continuously differentiable at coordinates z whose point is neither
site k nor site l. -/
theorem chart_contDiffAt {z : ℝ × ℝ} (hk : place p k l e z ≠ p k)
    (hl : place p k l e z ≠ p l) : ContDiffAt ℝ 2 (chart p k l e) z :=
  (contDiffAt_const.div (place_contDiff.contDiffAt.dist ℝ contDiffAt_const hk)
    (dist_ne_zero.mpr hk)).prodMk
    (contDiffAt_const.div (place_contDiff.contDiffAt.dist ℝ contDiffAt_const hl)
      (dist_ne_zero.mpr hl))

/-- For distinct sites k, l and e nonzero and orthogonal to p l - p k, the positive
potential, the chart and the charge map are differentiable at the coordinates z of the upper
half-plane whose point is no site. -/
theorem maps_differentiableAt (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) :
    DifferentiableAt ℝ (pot p q k l e) z ∧ DifferentiableAt ℝ (chart p k l e) z ∧
      DifferentiableAt ℝ (charge p q k l e) z := by
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  exact ⟨(pot_hasFDerivAt away).differentiableAt, (chart_hasFDerivAt hk hl).differentiableAt,
    (chargeAt_differentiableAt away (gram_pos kl perp e0 hz).ne').comp z
      (hasFDerivAt_place z).differentiableAt⟩

/-- The critical relation. For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b
of all the sites, e nonzero and orthogonal to v and to p l - p k, and coordinates z of the
upper half-plane whose point is no site, the derivative of the positive potential along w is
the product of the charge map with the derivative of the chart along w. -/
theorem pot_fderiv (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (w : ℝ × ℝ) :
    fderiv ℝ (pot p q k l e) z w =
      dot (charge p q k l e z) (fderiv ℝ (chart p k l e) z w) := by
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  rw [(pot_hasFDerivAt away).fderiv, (chart_hasFDerivAt hk hl).fderiv]
  set x := place p k l e z with hx
  have on : ⟪v, x⟫ = b := place_level level hve z
  have vA : ⟪v, x - p k⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have vB : ⟪v, x - p l⟫ = 0 := by rw [inner_sub_right, on, level, sub_self]
  have gram := (gram_pos kl perp e0 hz).ne'
  have dec := cramer_eq hv (field_perp (q' := charges q k l 0) level on) vA vB gram
  set s := cramerA (field p (charges q k l 0) x) (x - p k) (x - p l)
  set t := cramerB (field p (charges q k l 0) x) (x - p k) (x - p l)
  have ch : charge p q k l e z = (s * dist x (p k) ^ 3, t * dist x (p l) ^ 3) := rfl
  have rk : dist x (p k) ≠ 0 := dist_ne_zero.mpr hk
  have rl : dist x (p l) ≠ 0 := dist_ne_zero.mpr hl
  rw [ch]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearMap.prod_apply, dot]
  conv_lhs => rw [dec]
  simp only [inner_add_left, real_inner_smul_left]
  field_simp
  ring

/-- The derivative identity J^T DF = H. For a unit vector v, distinct sites k, l in the plane
⟪v, ·⟫ = b of all the sites, e nonzero and orthogonal to v and to p l - p k, and coordinates
z of the upper half-plane whose point is no site, the second derivative along the
coordinates, at z, of the potential of the charges `charge z` on the directions w and w' is
the product of the derivative of the charge map along w with the derivative of the chart
along w'. -/
theorem hessian_eq (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0)
    {z : ℝ × ℝ} (hz : z ∈ upperHalf) (away : ∀ j, place p k l e z ≠ p j) (w w' : ℝ × ℝ) :
    iteratedFDeriv ℝ 2
        (fun y => potential (charges q k l (charge p q k l e z)) p (place p k l e y)) z
          ![w, w'] =
      dot (fderiv ℝ (charge p q k l e) z w) (fderiv ℝ (chart p k l e) z w') := by
  set c := charge p q k l e z with hc
  have near : ∀ᶠ y in 𝓝 z, y ∈ upperHalf ∧ ∀ j, place p k l e y ≠ p j :=
    (continuous_snd.continuousAt.eventually (lt_mem_nhds hz)).and
      (eventually_all.mpr fun j => (hasFDerivAt_place z).continuousAt.eventually_ne (away j))
  let Φ : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) ℝ).comp dotB
  have hΦ (m : ℝ × ℝ) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u : ℝ × ℝ) : Φ m T u = dot m (T u) := by
    simp [Φ, dotB_apply]
  have split : (fun y => potential (charges q k l c) p (place p k l e y)) =
      fun y => pot p q k l e y - dotL c (chart p k l e y) := by
    funext y
    rw [potential_charges (index_ne kl), dotL_apply]
    simp only [pot, chart, dot]
    ring
  have eq1 : fderiv ℝ (fun y => potential (charges q k l c) p (place p k l e y)) =ᶠ[𝓝 z]
      fun y => Φ (charge p q k l e y - c) (fderiv ℝ (chart p k l e) y) := by
    refine near.mono fun y ⟨hy, ay⟩ => ?_
    obtain ⟨dP, dU, -⟩ := maps_differentiableAt (q := q) kl perp e0 hy ay
    have hd : HasFDerivAt (fun y => pot p q k l e y - dotL c (chart p k l e y))
        (fderiv ℝ (pot p q k l e) y - (dotL c).comp (fderiv ℝ (chart p k l e) y)) y :=
      dP.hasFDerivAt.sub ((dotL c).hasFDerivAt.comp y dU.hasFDerivAt)
    rw [split, hd.fderiv]
    refine ContinuousLinearMap.ext fun u => ?_
    rw [hΦ]
    change fderiv ℝ (pot p q k l e) y u - dotL c (fderiv ℝ (chart p k l e) y u) = _
    rw [pot_fderiv hv level kl hve perp e0 hy ay, dotL_apply]
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  obtain ⟨hk, hl⟩ := place_ne_marked (p := p) (k := k) (l := l) perp e0 hz
  obtain ⟨-, -, dF⟩ := maps_differentiableAt (q := q) kl perp e0 hz away
  have d2 : DifferentiableAt ℝ (fderiv ℝ (chart p k l e)) z :=
    ((chart_contDiffAt hk hl).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hB := Φ.hasFDerivAt_of_bilinear (dF.hasFDerivAt.sub_const c) d2.hasFDerivAt
  rw [iteratedFDeriv_two_apply, eq1.fderiv_eq, hB.fderiv]
  simp [hΦ, hc, dot]

/-- The second derivative along the coordinates of a function f of space that is twice
continuously differentiable at the point of z is its second derivative at that point along
the vectors `step` of the directions. -/
theorem hessian_place (f : Space → ℝ) (z w w' : ℝ × ℝ)
    (hf : ContDiffAt ℝ 2 f (place p k l e z)) :
    iteratedFDeriv ℝ 2 (fun y => f (place p k l e y)) z ![w, w'] =
      iteratedFDeriv ℝ 2 f (place p k l e z) ![step p k l e w, step p k l e w'] := by
  set L := stepL p k l e
  have cont : ContinuousAt (place p k l e) z := (hasFDerivAt_place z).continuousAt
  have near : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 f (place p k l e y) :=
    cont.eventually (hf.eventually (by simp))
  have h : fderiv ℝ (fun y => f (place p k l e y)) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ f (place p k l e y)).comp L := near.mono fun y hy =>
    ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hasFDerivAt_place y)).fderiv
  have d2 : DifferentiableAt ℝ (fderiv ℝ f) (place p k l e z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let C : (Space →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) Space ℝ).flip L
  have hC : HasFDerivAt (fun y => (fderiv ℝ f (place p k l e y)).comp L)
      (C.comp ((fderiv ℝ (fderiv ℝ f) (place p k l e z)).comp L)) z :=
    C.hasFDerivAt.comp z (d2.hasFDerivAt.comp z (hasFDerivAt_place z))
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h.fderiv_eq, hC.fderiv]
  simp [C, L, stepL_apply]

/-- For a unit vector v, distinct sites k, l in the plane ⟪v, ·⟫ = b of all the sites and e
nonzero and orthogonal to v and to p l - p k, the derivative of the charge map is injective
at every z of the region. -/
theorem fderiv_charge_injective (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l)
    (hve : ⟪v, e⟫ = 0) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) {z : ℝ × ℝ}
    (hz : z ∈ region p q k l e) : Function.Injective (fderiv ℝ (charge p q k l e) z) := by
  obtain ⟨up, away, m, f⟩ := hz
  refine (injective_iff_map_eq_zero (fderiv ℝ (charge p q k l e) z)).mpr fun w hw => ?_
  by_contra w0
  have neg := (Offplane.crest_iff hv level (place_level level hve z) away).mpr ⟨m, f⟩
    (step p k l e w) (step_perp level hve w) (step_ne_zero kl perp e0 w0)
  have h := hessian_eq (q := q) hv level kl hve perp e0 up away w w
  rw [hessian_place _ z w w (potential_contDiffAt away)] at h
  have hw' : fderiv ℝ (charge p q k l e) z w = 0 := hw
  rw [hw'] at h
  simp only [dot, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h
  linarith

/-- The charge at a fixed site j is a continuous function of the pair c of marked charges. -/
theorem charges_continuous (j : Fin n) : Continuous fun c : ℝ × ℝ => charges q k l c j := by
  simp only [charges, Function.update_apply]
  split_ifs <;> fun_prop

/-- For distinct sites k, l and e nonzero and orthogonal to p l - p k, the region is
open. -/
theorem region_open (kl : p k ≠ p l) (perp : ⟪e, p l - p k⟫ = 0) (e0 : e ≠ 0) :
    IsOpen (region p q k l e) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, away, m, f⟩
  have cF : ContinuousAt (charge p q k l e) z :=
    (maps_differentiableAt (q := q) kl perp e0 hz away).2.2.continuousAt
  have cP : ContinuousAt (place p k l e) z := (hasFDerivAt_place z).continuousAt
  have cq (j : Fin n) : ContinuousAt (fun y => charges q k l (charge p q k l e y) j) z :=
    (charges_continuous j).continuousAt.comp cF
  have cd (j : Fin n) : ContinuousAt (fun y => dist (place p k l e y) (p j)) z :=
    cP.dist continuousAt_const
  have hd (j : Fin n) : dist (place p k l e z) (p j) ≠ 0 := dist_ne_zero.mpr (away j)
  have cw (j : Fin n) : ContinuousAt
      (fun y => weight p (charges q k l (charge p q k l e y)) (place p k l e y) j) z :=
    (cq j).div ((cd j).pow 3) (pow_ne_zero 3 (hd j))
  have cW : ContinuousAt
      (fun y => ∑ j, weight p (charges q k l (charge p q k l e y)) (place p k l e y) j) z :=
    tendsto_finsetSum _ fun j _ => cw j
  have cfold : ContinuousAt
      (fun y => Offplane.fold p (charges q k l (charge p q k l e y)) (place p k l e y)) z := by
    have cin (i j : Fin n) : ContinuousAt
        (fun y => ⟪place p k l e y - p i, place p k l e y - p j⟫) z :=
      (cP.sub continuousAt_const).inner (cP.sub continuousAt_const)
    have term (i j : Fin n) : ContinuousAt (fun y =>
        weight p (charges q k l (charge p q k l e y)) (place p k l e y) i *
          weight p (charges q k l (charge p q k l e y)) (place p k l e y) j *
            (1 - ⟪place p k l e y - p i, place p k l e y - p j⟫ ^ 2 /
              (dist (place p k l e y) (p i) ^ 2 * dist (place p k l e y) (p j) ^ 2))) z :=
      ((cw i).mul (cw j)).mul (continuousAt_const.sub (((cin i j).pow 2).div
        (((cd i).pow 2).mul ((cd j).pow 2))
          (mul_ne_zero (pow_ne_zero 2 (hd i)) (pow_ne_zero 2 (hd j)))))
    exact (continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun j _ => term i j)).sub (continuousAt_const.mul (cW.pow 2))
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hz),
    eventually_all.mpr fun j => cP.eventually_ne (away j), cW.eventually (gt_mem_nhds m),
    cfold.eventually (lt_mem_nhds f)] with y h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end
end Max.Hypotheses.PolyMax.Offplane.Side
