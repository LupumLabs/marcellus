import Max.Hypotheses.PolyMax.Annulus.Dominant.Fixed

/-! # A site whose recovered displacement contracts on a convex region

This is the fixed point argument of the weak sites with the rate and the
region left free. The site need not be weak compared to the others.
`Damped` asks for a contraction only after averaging with the identity.
The derivative of the recovered displacement may then be close to minus
the identity, as it is between two equal charges of like sign.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

open Electrostatics Finset Metric Conditioned.WeakSite Filter Topology
open Dominant (step split_field)
open scoped NNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

theorem step_of_root (nz : q i ≠ 0) (root : Equilibrium p q x) :
    step p q i x = x - p i := by
  have e := root.2
  rw [split_field p q i, sub_eq_zero] at e
  rw [step, ← e, inverse_source nz (sub_ne_zero.mpr (root.1 i))]

theorem step_ne (nz : q i ≠ 0) (ne : target p q i x ≠ 0) : step p q i x ≠ 0 := by
  intro e
  have a : source (q i) (step p q i x) = target p q i x := source_inverse nz ne
  rw [e, source, smul_zero] at a
  exact ne a.symm

/-- Differentiate the identity that defines the recovered displacement. -/
theorem step_identity {L : Space →L[ℝ] Space} (nz : q i ≠ 0) (ne : target p q i x ≠ 0)
    (d : HasFDerivAt (target p q i) L x) :
    DifferentiableAt ℝ (step p q i) x ∧
      ∀ v, derivative (q i) (step p q i x) (fderiv ℝ (step p q i) x v) = L v := by
  have diff : DifferentiableAt ℝ (step p q i) x := by
    unfold step inverse
    have ht := d.differentiableAt
    have hw := norm_ne_zero_iff.mpr ne
    have dr : DifferentiableAt ℝ (fun y => |q i| / ‖target p q i y‖) x := by
      simp only [div_eq_mul_inv]
      exact ((ht.norm ℝ ne).inv hw).const_mul _
    have r := dr.sqrt (div_ne_zero (abs_ne_zero.mpr nz) hw)
    simp only [div_eq_mul_inv] at r ⊢
    exact (((r.pow 3).mul_const (q i)⁻¹).smul ht)
  refine ⟨diff, fun v => ?_⟩
  have eq : target p q i =ᶠ[𝓝 x] source (q i) ∘ step p q i := by
    filter_upwards [d.continuousAt.eventually_ne ne] with y hy
    exact (source_inverse nz hy).symm
  exact congrArg (fun T : Space →L[ℝ] Space => T v)
    ((((hasFDerivAt_source (q i) (step_ne nz ne)).comp x
      diff.hasFDerivAt).congr_of_eventuallyEq eq).unique d)

/-- The midpoint of a point and its image under recovery from site i. -/
def damp (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (z : Space) : Space :=
  (1/2 : ℝ) • (z + (p i + step p q i z))

/-- The midpoint map and the recovery have the same fixed points. -/
theorem damp_fixed : damp p q i x = x ↔ p i + step p q i x = x := by
  have e : damp p q i x - x = (1/2 : ℝ) • (p i + step p q i x - x) := by
    rw [damp]
    module
  rw [← sub_eq_zero, e, smul_eq_zero, sub_eq_zero]
  norm_num

/-- A closed convex region away from the other sites on which the midpoint
map of site i has a derivative of norm at most c. -/
structure Damped (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (S : Set Space)
    (c : ℝ) : Prop where
  active : q i ≠ 0
  nonneg : 0 ≤ c
  rate : c < 1
  convex : Convex ℝ S
  closed : IsClosed S
  off : ∀ x ∈ S, ∀ j, j ≠ i → x ≠ p j
  target_ne : ∀ x ∈ S, target p q i x ≠ 0
  deriv : ∀ x ∈ S, ∃ D : Space →L[ℝ] Space,
    HasFDerivAt (step p q i) D x ∧ ∀ v, ‖v + D v‖ ≤ 2 * c * ‖v‖

namespace Damped

variable {S : Set Space} {c : ℝ} (h : Damped p q i S c)

include h

theorem of_fixed (hx : x ∈ S) (fix : p i + step p q i x = x) : Equilibrium p q x := by
  have eq : x - p i = step p q i x := sub_eq_iff_eq_add'.mpr fix.symm
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      exact sub_ne_zero.mp (eq ▸ step_ne h.active (h.target_ne x hx))
    exact h.off x hx j hj
  · rw [split_field p q i, eq, step, source_inverse h.active (h.target_ne x hx), sub_self]

theorem lipschitz {y z : Space} (hy : y ∈ S) (hz : z ∈ S) :
    dist (damp p q i y) (damp p q i z) ≤ c * dist y z := by
  let T := damp p q i
  have der (w) (hw : w ∈ S) : HasFDerivWithinAt T (fderiv ℝ T w) S w ∧
      ‖fderiv ℝ T w‖ ≤ c := by
    obtain ⟨D, d, bd⟩ := h.deriv w hw
    have dt : HasFDerivAt T ((1/2 : ℝ) • (ContinuousLinearMap.id ℝ Space + D)) w :=
      ((hasFDerivAt_id (𝕜 := ℝ) w).add (d.const_add (p i))).const_smul (1/2 : ℝ)
    rw [dt.fderiv]
    refine ⟨dt.hasFDerivWithinAt, ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun v => ?_⟩
    rw [smul_apply, add_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [bd v]
  rw [dist_eq_norm, dist_eq_norm]
  exact h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (der w hw).1) (fun w hw => (der w hw).2) hz hy

theorem regular (hx : x ∈ S) (root : Equilibrium p q x) : Nondegenerate p q x := by
  obtain ⟨D, d, bd⟩ := h.deriv x hx
  have dh : HasFDerivAt (recover p q i) (ContinuousLinearMap.id ℝ Space - D) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub d
  have jr := (recover_deriv (a := p i) (p := p) h.active
    (by simpa only [Function.update_eq_self] using root)).2
  rw [Function.update_eq_self, dh.fderiv] at jr
  refine ⟨root, ?_⟩
  rw [fderiv_field root.1]
  suffices inj : Function.Injective (jacobian p q x) from
    ⟨inj, (LinearMap.injective_iff_surjective (f := (jacobian p q x).toLinearMap)).mp inj⟩
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  change jacobian p q x v = 0 at hv
  rw [jr, sub_apply, ContinuousLinearMap.id_apply] at hv
  have hu := sub_ne_zero.mpr (root.1 i)
  have z := derivative_lower (q i) hu (v - D v)
  rw [hv, norm_zero] at z
  have e : v = D v := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
    nonpos_of_mul_nonpos_right z <|
      div_pos (abs_pos.mpr h.active) (pow_pos (norm_pos_iff.mpr hu) _)
  have f := bd v
  rw [← e, ← two_smul ℝ v, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at f
  exact norm_le_zero_iff.mp (by nlinarith [h.rate, norm_nonneg v])

/-- Exactly one equilibrium in a region invariant under the midpoint map. -/
theorem unique (inside : Set.MapsTo (damp p q i) S S) (ne : S.Nonempty) :
    ∃ z ∈ S, Equilibrium p q z ∧ ∀ y ∈ S, Equilibrium p q y → y = z := by
  let T := damp p q i
  have contract : ContractingWith (⟨c, h.nonneg⟩ : ℝ≥0) (inside.restrict T S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun y z => h.lipschitz y.property z.property⟩
    change c < 1
    exact h.rate
  obtain ⟨o, ho⟩ := ne
  obtain ⟨z, hz, fix, _⟩ := ContractingWith.exists_fixedPoint'
    h.closed.isComplete inside contract ho (edist_ne_top _ _)
  have zfix : T z = z := fix
  refine ⟨z, hz, h.of_fixed hz (damp_fixed.mp zfix), fun y hy root => ?_⟩
  have yfix : T y = y :=
    damp_fixed.mpr (by rw [step_of_root h.active root, add_sub_cancel])
  have a := h.lipschitz hy hz
  change dist (T y) (T z) ≤ c * dist y z at a
  rw [yfix, zfix] at a
  exact dist_eq_zero.mp (le_antisymm (by nlinarith [h.rate, dist_nonneg (x := y) (y := z)])
    dist_nonneg)

end Damped

/-- A closed convex region away from the other sites on which the displacement
recovered from site i has a derivative of norm at most c. -/
structure Contracting (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (S : Set Space)
    (c : ℝ) : Prop where
  active : q i ≠ 0
  nonneg : 0 ≤ c
  rate : c < 1
  convex : Convex ℝ S
  closed : IsClosed S
  off : ∀ x ∈ S, ∀ j, j ≠ i → x ≠ p j
  target_ne : ∀ x ∈ S, target p q i x ≠ 0
  deriv : ∀ x ∈ S, ∃ D : Space →L[ℝ] Space,
    HasFDerivAt (step p q i) D x ∧ ∀ v, ‖D v‖ ≤ c * ‖v‖

namespace Contracting

variable {S : Set Space} {c : ℝ} (h : Contracting p q i S c)

include h

/-- A contraction stays one after averaging with the identity. -/
theorem damped : Damped p q i S ((1 + c)/2) where
  active := h.active
  nonneg := by linarith only [h.nonneg]
  rate := by linarith only [h.rate]
  convex := h.convex
  closed := h.closed
  off := h.off
  target_ne := h.target_ne
  deriv := fun x hx => by
    obtain ⟨D, d, bd⟩ := h.deriv x hx
    refine ⟨D, d, fun v => (norm_add_le _ _).trans ?_⟩
    linarith only [bd v]

theorem of_fixed (hx : x ∈ S) (fix : p i + step p q i x = x) : Equilibrium p q x :=
  h.damped.of_fixed hx fix

theorem lipschitz {y z : Space} (hy : y ∈ S) (hz : z ∈ S) :
    dist (p i + step p q i y) (p i + step p q i z) ≤ c * dist y z := by
  let T := fun z => p i + step p q i z
  have der (w) (hw : w ∈ S) : HasFDerivWithinAt T (fderiv ℝ T w) S w ∧
      ‖fderiv ℝ T w‖ ≤ c := by
    obtain ⟨D, d, bd⟩ := h.deriv w hw
    have dt : HasFDerivAt T D w := d.const_add _
    rw [dt.fderiv]
    exact ⟨dt.hasFDerivWithinAt, D.opNorm_le_bound h.nonneg bd⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (der w hw).1) (fun w hw => (der w hw).2) hz hy

theorem regular (hx : x ∈ S) (root : Equilibrium p q x) : Nondegenerate p q x :=
  h.damped.regular hx root

/-- Exactly one equilibrium in an invariant region. -/
theorem unique (inside : Set.MapsTo (fun z => p i + step p q i z) S S) (ne : S.Nonempty) :
    ∃ z ∈ S, Equilibrium p q z ∧ ∀ y ∈ S, Equilibrium p q y → y = z := by
  refine h.damped.unique (fun z hz => ?_) ne
  change (1/2 : ℝ) • (z + (p i + step p q i z)) ∈ S
  rw [smul_add]
  exact h.convex hz (inside hz) (by norm_num) (by norm_num) (by norm_num)

end Contracting

end
end Max.Hypotheses.PolyMax.Annulus.Duo
