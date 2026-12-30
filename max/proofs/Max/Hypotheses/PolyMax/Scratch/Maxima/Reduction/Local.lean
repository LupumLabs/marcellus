import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Geometry
import Max.Hypotheses.PolyMax.Lift
import Max.Hypotheses.PolyMax.Offplane.Split.Peak

/-! # Nondegenerate local maxima of the restricted potential

At a point of a containing plane the field is tangent to the plane. Local maximality on
the plane thus forces the ambient equilibrium equation. The planar second derivative is
nonpositive, and nondegeneracy on tangent directions makes it strictly negative off zero.
Conversely, compactness of the unit tangent circle gives uniform strict descent. The normal
direction has strictly positive second derivative, so every point we count is also a regular
equilibrium in space. The isolated locus theorem then supplies finiteness.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local

open Electrostatics Finset Challenge Offplane Statement Geometry Filter Topology NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x u : Space} {b : ℝ}

/-- The restriction of the Hessian to the tangent space has trivial kernel. -/
def TangentRegular (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) : Prop :=
  ∀ u : Space, ⟪v, u⟫ = 0 → u ≠ 0 →
    ∃ w : Space, ⟪v, w⟫ = 0 ∧ iteratedFDeriv ℝ 2 (potential q p) x ![u, w] ≠ 0

/-- A local maximum on the plane away from the sites with a nonsingular restricted Hessian. -/
def NondegenerateMax (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) :
    Prop :=
  x ∉ Set.range p ∧ ⟪v, x⟫ = b ∧ IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x ∧
    TangentRegular p q v x

/-- Along every ray tangent to the plane the local comparison holds for small real times. -/
private theorem along_ray (onPlane : ⟪v, x⟫ = b)
    (localMax : IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x) (tangent : ⟪v, u⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, potential q p (x + t • u) ≤ potential q p x := by
  have cont : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • u) by fun_prop).tendsto 0
  have cmp : ∀ᶠ z in 𝓝 x, ⟪v, z⟫ = b → potential q p z ≤ potential q p x :=
    eventually_nhdsWithin_iff.mp localMax
  filter_upwards [cont.eventually cmp] with t h
  apply h
  rw [inner_add_right, real_inner_smul_right, tangent, onPlane, mul_zero, add_zero]

/-- Local maximality on a plane containing all sites already forces the ambient equilibrium
equation at a point of that plane away from the sites. -/
theorem equilibrium_of_local (level : ∀ j, ⟪v, p j⟫ = b) (onPlane : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (localMax : IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x) :
    x ∈ equilibria q p := by
  refine mem_iff.mpr ⟨away, ?_⟩
  have tangent : ⟪v, field p q x⟫ = 0 := by
    simp [field, inner_sum, real_inner_smul_right, inner_sub_right, onPlane, level]
  let g (t : ℝ) := x + t • field p q x
  have origin : g 0 = x := by simp [g]
  have loc : IsLocalMax (potential q p ∘ g) 0 := by
    change ∀ᶠ t in 𝓝 0, potential q p (g t) ≤ potential q p (g 0)
    rw [origin]
    exact along_ray onPlane localMax tangent
  have dg : HasDerivAt g (field p q x) 0 := by
    simpa [g] using ((hasDerivAt_id' (0 : ℝ)).smul_const (field p q x)).const_add x
  have smooth : DifferentiableAt ℝ (potential q p) (g 0) := by
    rw [origin]
    exact (Lone.smooth away).differentiableAt (by decide)
  have deriv := loc.hasDerivAt_eq_zero (smooth.hasFDerivAt.comp_hasDerivAt 0 dg)
  rw [origin, fderiv_kelvin_potential away] at deriv
  exact inner_self_eq_zero.mp (neg_eq_zero.mp deriv)

/-- At a local maximum on the plane, the second derivative on each tangent vector is
nonpositive. The sites lie in the plane and the point is away from them. -/
theorem curvature_nonpos (level : ∀ j, ⟪v, p j⟫ = b) (onPlane : ⟪v, x⟫ = b)
    (away : ∀ j, x ≠ p j) (localMax : IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x)
    (tangent : ⟪v, u⟫ = 0) : iteratedFDeriv ℝ 2 (potential q p) x ![u, u] ≤ 0 := by
  have eq := equilibrium_of_local level onPlane away localMax
  by_contra! up
  have crit : fderiv ℝ (-(potential q p)) x = 0 := by
    rw [fderiv_neg, fderiv_kelvin_potential away, (mem_iff.mp eq).2, map_zero, neg_zero,
      neg_zero]
  have neg : iteratedFDeriv ℝ 2 (-(potential q p)) x ![u, u] < 0 := by
    rw [iteratedFDeriv_neg, Pi.neg_apply, ContinuousMultilinearMap.neg_apply]
    exact neg_lt_zero.mpr up
  obtain ⟨r, hr, down⟩ :=
    Lone.descent Filter.univ_mem (Lone.smooth away).neg crit neg
  have ray := (along_ray onPlane localMax tangent).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨t, ht, le⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)).and ray).exists
  exact (neg_lt_neg_iff.mp (down t ht).2).not_ge le

/-- A nondegenerate local maximum of the restricted potential passes the strict planar
second derivative test. -/
theorem mem_of_nondegenerateMax (level : ∀ j, ⟪v, p j⟫ = b)
    (hx : NondegenerateMax p q v b x) : x ∈ maxima p q v b := by
  obtain ⟨off, onPlane, localMax, reg⟩ := hx
  have away : ∀ j, x ≠ p j := fun j h => off ⟨j, h.symm⟩
  refine ⟨equilibrium_of_local level onPlane away localMax, onPlane, ?_⟩
  intro u hu ne
  have nonpos := fun {w : Space} (hw : ⟪v, w⟫ = 0) =>
    curvature_nonpos level onPlane away localMax hw
  refine lt_of_le_of_ne (nonpos hu) fun zero => ?_
  obtain ⟨w, hw, mixed⟩ := reg u hu ne
  let A := fderiv ℝ (field p q) x
  have au : ⟪A u, u⟫ = 0 := by rwa [hessian_apply away, neg_eq_zero] at zero
  have aw : ⟪A u, w⟫ ≠ 0 := by rwa [hessian_apply away, neg_ne_zero] at mixed
  have sym : ⟪A w, u⟫ = ⟪A u, w⟫ := by
    rw [real_inner_comm, symmetric_fderiv_field away q u w]
  let t := -(⟪A w, w⟫ + 1) / (2 * ⟪A u, w⟫)
  have choice : t * (2 * ⟪A u, w⟫) = -(⟪A w, w⟫ + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero aw)
  have h := nonpos (w := t • u + w) (by
    rw [inner_add_right, real_inner_smul_right, hu, hw, mul_zero, zero_add])
  rw [hessian_apply away] at h
  change -⟪A (t • u + w), t • u + w⟫ ≤ 0 at h
  rw [map_add, map_smul, inner_add_left, real_inner_smul_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, au, sym] at h
  linarith

/-- At a counted point, all sufficiently close distinct points of the plane have strictly
smaller potential. The radius is uniform in tangent directions. -/
theorem strict_max (hx : x ∈ maxima p q v b) :
    ∀ᶠ y in 𝓝 x, ⟪v, y⟫ = b → y ≠ x → potential q p y < potential q p x :=
  Offplane.Split.Peak.strict hx.1 hx.2.1 hx.2.2

/-- A counted point is an actual nondegenerate local maximum on the plane. -/
theorem nondegenerateMax_of_mem (hx : x ∈ maxima p q v b) :
    NondegenerateMax p q v b x := by
  refine ⟨hx.1.1, hx.2.1, ?_, fun u hu ne => ⟨u, hu, (hx.2.2 u hu ne).ne⟩⟩
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [strict_max hx] with y h onPlane
  rcases eq_or_ne y x with rfl | ne
  · exact le_rfl
  exact (h onPlane ne).le

/-- Equivalence of the planar local-maximum definition and the library derivative test. -/
theorem mem_iff_nondegenerateMax (level : ∀ j, ⟪v, p j⟫ = b) :
    x ∈ maxima p q v b ↔ NondegenerateMax p q v b x :=
  ⟨nondegenerateMax_of_mem, mem_of_nondegenerateMax level⟩

/-- At a counted point the normal second derivative is minus the sum of the weights,
and is therefore positive. -/
theorem normal_pos (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ maxima p q v b) :
    0 < iteratedFDeriv ℝ 2 (potential q p) x ![v, v] := by
  have flat (j : Fin n) : ⟪x - p j, v⟫ = 0 := by
    rw [real_inner_comm, inner_sub_right, hx.2.1, level, sub_self]
  rw [hessian_self (mem_iff.mp hx.1).1]
  simpa [flat, hv] using mass_neg hv level hx

/-- Every counted point is nondegenerate for the full potential in space. -/
theorem regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (hx : x ∈ maxima p q v b) :
    x ∈ nondegenerateEquilibria q p :=
  ⟨hx.1, Twin.regular (mem_iff.mp hx.1).1 (fun u ne hu => hx.2.2 u hu ne)
    (normal_pos hv level hx)⟩

/-- On the plane of the sites ambient regularity implies regularity of the restricted
Hessian, because the normal direction decouples from the tangent directions. -/
theorem tangent_regular (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (onPlane : ⟪v, x⟫ = b) (away : ∀ j, x ≠ p j)
    (reg : HasNondegenerateHessianAt (potential q p) x) : TangentRegular p q v x := by
  intro u hu ne
  have flat (j : Fin n) : ⟪x - p j, v⟫ = 0 := by
    rw [real_inner_comm, inner_sub_right, onPlane, level, sub_self]
  have zero : ⟪fderiv ℝ (field p q) x u, v⟫ = 0 := by
    rw [fderiv_field away, jacobian_apply, sum_inner]
    refine sum_eq_zero fun j _ => ?_
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, flat,
      real_inner_comm v u, hu, mul_zero, mul_zero, sub_self]
  obtain ⟨w, hw⟩ := reg u ne
  refine ⟨w - ⟪v, w⟫ • v, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
      one_pow, mul_one, sub_self]
  · rwa [hessian_apply away, inner_sub_right, real_inner_smul_right, zero,
      mul_zero, sub_zero, ← hessian_apply away]

/-- An equivalent definition uses actual planar local maximality and the library's
ambient nondegeneracy predicate, with no hypothesis about the other equilibria. -/
theorem mem_iff_regular_localMax (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    x ∈ maxima p q v b ↔ x ∉ Set.range p ∧ ⟪v, x⟫ = b ∧
      IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x ∧
        HasNondegenerateHessianAt (potential q p) x := by
  constructor
  · intro hx
    exact ⟨hx.1.1, hx.2.1, (nondegenerateMax_of_mem hx).2.2.1, (regular hv level hx).2⟩
  rintro ⟨off, onPlane, loc, reg⟩
  exact mem_of_nondegenerateMax level ⟨off, onPlane, loc, tangent_regular hv level onPlane
    (fun j h => off ⟨j, h.symm⟩) reg⟩

/-- The count is finite even when the ambient equilibrium set contains nonisolated roots. -/
theorem finite_maxima (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    (maxima p q v b).Finite := by
  refine (isolated_equilibria_finite p q).1.subset fun x hx => ?_
  have reg := mem_nondegenerate_iff.mp (regular hv level hx)
  exact ⟨reg.1, reg.isolated.mono fun _ h hy => h hy.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Local
