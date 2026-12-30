import Max.Hypotheses.PolyMax.SphereGeneric.Geometry
import Max.Hypotheses.PolyMax.NeutralStability
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Rank of the field under independent motions on the sphere

The active parameters range over punctured three-space and only their
directions are used. Parameters of inactive sites have no effect.
Only the strengths of the active sites need be nonzero.
-/

namespace Max.Hypotheses.PolyMax.SphereGeneric

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {N : ℕ} {s : Finset (Fin N)} {p t : Fin N → Space} {q : Fin N → ℝ}
  {x h u v : Space}

/-- Move the sites indexed by s on the unit sphere, leaving the rest fixed. -/
def moved (s : Finset (Fin N)) (p t : Fin N → Space) (i : Fin N) : Space :=
  if i ∈ s then NormedSpace.normalize (t i) else p i

theorem moved_unit (p : Fin N → Space) (nz : ∀ i ∈ s, t i ≠ 0) :
    ∀ i ∈ s, ‖moved s p t i‖ = 1 := by
  intro i hi
  rw [moved, if_pos hi, NormedSpace.norm_normalize (nz i hi)]

theorem moved_smooth (p : Fin N → Space) (nz : ∀ i ∈ s, t i ≠ 0) :
    ContDiffAt ℝ 1 (moved s p) t := by
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [moved, if_pos hi, NormedSpace.normalize]
    have d := contDiffAt_apply ℝ Space (n := 1) i t
    exact ((d.norm ℝ (nz i hi)).inv (norm_ne_zero_iff.mpr (nz i hi))).smul d
  simp only [moved, if_neg hi]
  exact contDiffAt_const

theorem smooth (nz : ∀ i ∈ s, t i ≠ 0) (off : ∀ i, x ≠ moved s p t i)
    (q : Fin N → ℝ) : ContDiffAt ℝ 1
      (fun z : (Fin N → Space) × Space => field (moved s p z.1) q z.2) (t,x) := by
  have d : ContDiffAt ℝ 1 (fun z : (Fin N → Space) × Space => (moved s p z.1,z.2)) (t,x) :=
    ((moved_smooth p nz).comp (t,x) contDiffAt_fst).prodMk contDiffAt_snd
  have f := (contDiffAt_site_field q off).comp (t,x) d
  exact f

private theorem tangent (nz : u ≠ 0) (orth : ⟪NormedSpace.normalize u,v⟫ = 0) :
    HasDerivAt (fun a : ℝ => NormedSpace.normalize (u + a • (‖u‖ • v))) v 0 := by
  have nu := norm_ne_zero_iff.mpr nz
  rw [NormedSpace.normalize, real_inner_smul_left] at orth
  have eq := (mul_eq_zero.mp orth).resolve_left (inv_ne_zero nu)
  have d : HasDerivAt (fun a : ℝ => u + a • (‖u‖ • v)) (‖u‖ • v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (‖u‖ • v)).const_add u
  have dn : HasDerivAt (fun a : ℝ => ‖u + a • (‖u‖ • v)‖) 0 0 := by
    simpa [Real.sqrt_sq, norm_nonneg, real_inner_smul_right, eq] using
      d.norm_sq.sqrt (by simp [nu])
  simpa [NormedSpace.normalize, inv_smul_smul₀ nu] using
    (dn.inv (by simp [nz])).fun_smul d

private def column (c : ℝ) (x u v : Space) : Space :=
  (c / dist x u ^ 3) • (-v) - (3 * c / dist x u ^ 5 * ⟪x-u,-v⟫) • (x-u)

private theorem term {g : ℝ → Space} (d : HasDerivAt g v 0)
    (off : x ≠ g 0) (c : ℝ) :
    HasDerivAt (fun a => (c / dist x (g a)^3) • (x-g a)) (column c x (g 0) v) 0 := by
  have away : ∀ _ : Unit, x - g 0 ≠ 0 := fun _ => sub_ne_zero.mpr off
  have comp := (hasStrictFDerivAt_field (p := fun _ : Unit => (0 : Space))
    (q := fun _ => c) away).hasFDerivAt.comp_hasDerivAt 0 (d.const_sub x)
  simpa [field, weight, Function.comp_def, jacobian_apply, column, dist_eq_norm] using comp

private theorem coordinate (nz : ∀ i ∈ s, t i ≠ 0) (off : ∀ i, x ≠ moved s p t i)
    (q : Fin N → ℝ) {i : Fin N} (hi : i ∈ s) (orth : ⟪moved s p t i,v⟫ = 0) :
    fderiv ℝ (fun r => field (moved s p r) q x) t (Pi.single i (‖t i‖ • v)) =
      column (q i) x (moved s p t i) v := by
  let w : Fin N → Space := Pi.single i (‖t i‖ • v)
  let path (a : ℝ) := t + a • w
  have start : path 0 = t := by simp [path]
  have d : HasDerivAt path w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add t
  have step (j) : HasDerivAt (fun a => moved s p (path a) j) ((Pi.single i v : Fin N → Space) j) 0 := by
    by_cases e : j = i
    · subst j
      simp only [path, Pi.add_apply, Pi.smul_apply, moved, if_pos hi, w, Pi.single_eq_same] at orth ⊢
      exact tangent (nz i hi) orth
    simp only [path, Pi.add_apply, Pi.smul_apply, moved, w, Pi.single_eq_of_ne e,
      smul_zero, add_zero]
    exact hasDerivAt_const _ _
  have sum := HasDerivAt.fun_sum (u := univ) fun j _ =>
    term (step j) (x := x) (by rw [start]; exact off j) (q j)
  have diff : DifferentiableAt ℝ (fun r => field (moved s p r) q x) (path 0) := by
    rw [start]
    exact ((contDiffAt_site_field q off).comp (f := fun r => (moved s p r,x)) t
      ((moved_smooth p nz).prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have eq := (diff.hasFDerivAt.comp_hasDerivAt 0 d).unique sum
  rw [start, sum_eq_single_of_mem i (mem_univ i), Pi.single_eq_same] at eq
  · exact eq
  intro j _ ne
  simp [column, Pi.single_eq_of_ne ne]

private theorem pairing {c : ℝ} (off : x ≠ u) (nz : c ≠ 0) (orth : ⟪u,v⟫ = 0)
    (zero : ⟪h,column c x u v⟫ = 0) : ⟪h - rate x h u • x,v⟫ = 0 := by
  have nd := dist_ne_zero.mpr off
  have eq : ⟪h,column c x u v⟫ = (-c / dist x u ^ 3) * ⟪h - rate x h u • x,v⟫ := by
    simp only [column, inner_sub_right, real_inner_smul_right, inner_neg_right, inner_sub_left,
      orth, rate, real_inner_smul_left]
    field_simp
    ring
  rw [eq] at zero
  exact (mul_eq_zero.mp zero).resolve_left (div_ne_zero (neg_ne_zero.mpr nz) (pow_ne_zero _ nd))

theorem surjective_of_stationary (nz : ∀ i ∈ s, t i ≠ 0) (off : ∀ i, x ≠ moved s p t i)
    (hq : ∀ i ∈ s, q i ≠ 0) (trivial : ∀ h, Stationary s (moved s p t) x h → h = 0) :
    Function.Surjective (fderiv ℝ (fun r => field (moved s p r) q x) t) := by
  let A := fderiv ℝ (fun r => field (moved s p r) q x) t
  apply (LinearMap.range_eq_top (f := A.toLinearMap)).mp
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun h hh => trivial h fun i hi => ?_
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ moved s p t i), Submodule.mem_orthogonal']
  intro v hv
  have orth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  apply pairing (off i) (hq i hi) orth
  exact (Submodule.mem_orthogonal' _ _).mp hh _ ⟨_,coordinate nz off q hi orth⟩

/-- Four active sites in general position supply full rank at every point off the sites. -/
theorem surjective_four (nz : ∀ i ∈ s, t i ≠ 0) (off : ∀ i, x ≠ moved s p t i)
    (hq : ∀ i ∈ s, q i ≠ 0) (inj : Function.Injective (moved s p t)) (size : 4 ≤ s.card)
    (span : ¬Coplanar ℝ (moved s p t '' (s : Set (Fin N))))
    (height : DistinctHeights s (moved s p t)) :
    Function.Surjective (fderiv ℝ (fun r => field (moved s p r) q x) t) :=
  surjective_of_stationary nz off hq fun _ stat =>
    stat.eq_zero_four inj (moved_unit p nz) off size span height

/-- Six active sites with no coplanar quadruple supply full rank as well. -/
theorem surjective_six (nz : ∀ i ∈ s, t i ≠ 0) (off : ∀ i, x ≠ moved s p t i)
    (hq : ∀ i ∈ s, q i ≠ 0) (inj : Function.Injective (moved s p t)) (size : 6 ≤ s.card)
    (general : ∀ u ⊆ s, 4 ≤ u.card → ¬Coplanar ℝ (moved s p t '' (u : Set (Fin N)))) :
    Function.Surjective (fderiv ℝ (fun r => field (moved s p r) q x) t) :=
  surjective_of_stationary nz off hq fun _ stat =>
    stat.eq_zero_six inj (moved_unit p nz) off size general

end
end Max.Hypotheses.PolyMax.SphereGeneric
