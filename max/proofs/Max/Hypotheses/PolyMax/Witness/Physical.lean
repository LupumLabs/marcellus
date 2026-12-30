import Max.Hypotheses.PolyMax.Witness.System
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # The physical branch of the polynomial Coulomb system

Positive auxiliary coordinates are precisely the inverse distances.
On their graph the first equations recover the physical field. The
remaining equations have an invertible diagonal derivative in the
auxiliary variables, so the lift preserves regularity.
-/

namespace Max.Hypotheses.PolyMax.Witness

open Electrostatics Lift Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {q : ι → ℝ} {x : Space} {z : Coord ι → ℝ}

theorem encode_pos (away : ∀ i, x ≠ p i) (i : ι) : 0 < encode p x (.inr i) :=
  inv_pos.mpr (dist_pos.mpr (away i))

theorem encode_differentiableAt (away : ∀ i, x ≠ p i) :
    DifferentiableAt ℝ (encode p) x := by
  refine differentiableAt_pi.mpr ?_
  rintro (j | i)
  · exact (PiLp.hasFDerivAt_apply 2 x j).differentiableAt
  · exact (differentiableAt_id.dist ℝ (differentiableAt_const (p i)) (away i)).inv
      (dist_ne_zero.mpr (away i))

theorem encode_continuousAt (away : ∀ i, x ≠ p i) : ContinuousAt (encode p) x :=
  (encode_differentiableAt away).continuousAt

variable [Fintype ι]

theorem contDiff_system (a : ι → Fin 3 → ℝ) (q : ι → ℝ) :
    ContDiff ℝ 1 (system a q) := by
  refine contDiff_pi.mpr ?_
  rintro (j | i) <;> simp only [system, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem system_radial (p : ι → Space) (q : ι → ℝ) (z : Coord ι → ℝ) (i : ι) :
    system (fun i j => p i j) q z (.inr i) =
      z (.inr i) ^ 2 * dist (point z) (p i) ^ 2 - 1 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]
  rfl

theorem system_force (p : ι → Space) (q : ι → ℝ) (x : Space) (j : Fin 3) :
    system (fun i j => p i j) q (encode p x) (.inl j) = field p q x j := by
  simp only [system, encode, Sum.elim_inl, Sum.elim_inr, field, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, weight, div_eq_mul_inv, inv_pow]

theorem system_encode (away : ∀ i, x ≠ p i) (q : ι → ℝ) :
    system (fun i j => p i j) q (encode p x) =
      Sum.elim (fun j => field p q x j) (fun _ => 0) := by
  funext k
  cases k with
  | inl j => exact system_force p q x j
  | inr i =>
    rw [system_radial, point_encode, ← mul_pow,
      show encode p x (.inr i) = (dist x (p i))⁻¹ from rfl,
      inv_mul_cancel₀ (dist_ne_zero.mpr (away i)), one_pow, sub_self]
    rfl

theorem encode_root (h : Equilibrium p q x) :
    system (fun i j => p i j) q (encode p x) = 0 := by
  rw [system_encode h.1, h.2]
  funext k
  cases k <;> rfl

/-- Positive lifted zeros correspond exactly to pole-free Coulomb equilibria. -/
theorem decode_root (pos : ∀ i, 0 < z (.inr i))
    (h : system (fun i j => p i j) q z = 0) :
    Equilibrium p q (point z) ∧ z = encode p (point z) := by
  have mul (i : ι) : z (.inr i) * dist (point z) (p i) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (pos i).le dist_nonneg) zero_le_one).mp
    rw [one_pow, mul_pow, ← sub_eq_zero, ← system_radial p q, h]
    rfl
  have eq : z = encode p (point z) := by
    funext k
    cases k with
    | inl j => rfl
    | inr i => exact eq_inv_of_mul_eq_one_left (mul i)
  refine ⟨⟨fun i hi => ?_, PiLp.ext fun j => ?_⟩, eq⟩
  · have bad := mul i
    rw [hi, dist_self, mul_zero] at bad
    exact zero_ne_one bad
  · rw [← system_force, ← eq, h]
    rfl

/-- Local uniqueness for the lifted equations gives isolation in physical space. -/
theorem decode_isolated (pos : ∀ i, 0 < z (.inr i))
    (h : system (fun i j => p i j) q z = 0)
    (iso : ∀ᶠ w in 𝓝 z, system (fun i j => p i j) q w = 0 → w = z) :
    point z ∈ isolatedLocus p q := by
  obtain ⟨root, eq⟩ := decode_root pos h
  have ct : Tendsto (encode p) (𝓝 (point z)) (𝓝 z) := by
    conv_rhs => rw [eq]
    exact encode_continuousAt root.1
  refine ⟨root, ?_⟩
  filter_upwards [ct.eventually iso] with x hx hroot
  exact congrArg point (hx (encode_root hroot))

/- Split variations into tangents to the inverse-distance graph and
variations of the auxiliary coordinates at fixed physical position. -/

private def project : (Coord ι → ℝ) →L[ℝ] Space where
  toFun := point
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := point_continuous

private def horizontal : Space →L[ℝ] (Coord ι → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun j => EuclideanSpace.proj j) (fun _ => 0))

omit [Fintype ι] in
private theorem project_horizontal (v : Space) :
    project (ι := ι) (horizontal v) = v := rfl

private theorem project_tangent (away : ∀ i, x ≠ p i) (v : Space) :
    project (fderiv ℝ (encode p) x v) = v := by
  have d := project.hasFDerivAt.comp x (encode_differentiableAt away).hasFDerivAt
  exact ContinuousLinearMap.ext_iff.mp (d.unique (hasFDerivAt_id (𝕜 := ℝ) x)) v

private theorem system_tangent (away : ∀ i, x ≠ p i) (q : ι → ℝ) (v : Space) :
    fderiv ℝ (system (fun i j => p i j) q) (encode p x) (fderiv ℝ (encode p) x v) =
      horizontal (fderiv ℝ (field p q) x v) := by
  let F := system (fun i j => p i j) q
  have eq : F ∘ encode p =ᶠ[𝓝 x] (horizontal (ι := ι)) ∘ field p q := by
    have near : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
      eventually_all.mpr fun i => isOpen_ne.mem_nhds (away i)
    filter_upwards [near] with y hy
    unfold F
    rw [Function.comp_apply, system_encode hy]
    funext k
    cases k <;> rfl
  have hF : DifferentiableAt ℝ F (encode p x) :=
    (contDiff_system _ _).differentiable one_ne_zero _
  have hf : DifferentiableAt ℝ (field p q) x :=
    (hasStrictFDerivAt_field away).hasFDerivAt.differentiableAt
  have actual := hF.hasFDerivAt.comp x (encode_differentiableAt away).hasFDerivAt
  have graph := (horizontal (ι := ι)).hasFDerivAt.comp x hf.hasFDerivAt
  exact ContinuousLinearMap.ext_iff.mp (actual.unique (graph.congr_of_eventuallyEq eq)) v

private theorem radial_vertical (away : ∀ i, x ≠ p i) (q : ι → ℝ)
    (w : Coord ι → ℝ) (hw : project w = 0) (i : ι) :
    fderiv ℝ (system (fun i j => p i j) q) (encode p x) w (.inr i) =
      2 * dist x (p i) * w (.inr i) := by
  let F := system (fun i j => p i j) q
  let z := encode p x
  have hF : DifferentiableAt ℝ F z := (contDiff_system _ _).differentiable one_ne_zero _
  have actual := (hasFDerivAt_apply (𝕜 := ℝ) (.inr i) (F z)).comp z hF.hasFDerivAt
  have dsq := (hasStrictFDerivAt_norm_sq (project z - p i)).hasFDerivAt.comp z
    (project.hasFDerivAt.sub_const (p i))
  have direct := (((hasFDerivAt_apply (𝕜 := ℝ) (.inr i) z).pow 2).fun_mul dsq).sub_const 1
  have eq : (fun y : Coord ι → ℝ => F y (.inr i)) =
      fun y => y (.inr i) ^ 2 * ‖project y - p i‖ ^ 2 - 1 := by
    funext y
    exact (system_radial p q y i).trans (by rw [dist_eq_norm]; rfl)
  have e := ContinuousLinearMap.ext_iff.mp
    (actual.unique (direct.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eq))) w
  have dx := dist_ne_zero.mpr (away i)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
    smul_apply, smul_eq_mul, hw, map_zero, mul_zero, zero_add, nsmul_eq_mul, Nat.reduceSub,
    pow_one, Function.comp_apply, show project z = x from rfl, ← dist_eq_norm,
    show z (.inr i) = (dist x (p i))⁻¹ from rfl] at e
  exact e.trans (by field_simp; ring)

/-- At any pole-free point the two derivatives are invertible simultaneously.
On the kernel of the lifted derivative, the radial equations force each
variation to be tangent to the graph of `encode`. -/
theorem encode_regular_iff (away : ∀ i, x ≠ p i) (q : ι → ℝ) :
    Function.Bijective (fderiv ℝ (system (fun i j => p i j) q) (encode p x)) ↔
      Function.Bijective (fderiv ℝ (field p q) x) := by
  let A := fderiv ℝ (system (fun i j => p i j) q) (encode p x)
  let E := fderiv ℝ (encode p) x
  let D := fderiv ℝ (field p q) x
  have tangent (u : Space) : A (E u) = horizontal (D u) := system_tangent away q u
  have retract (u : Space) : project (E u) = u := project_tangent away u
  constructor
  · intro h
    have inj : Function.Injective D := by
      intro u v eq
      have e : E u = E v := h.1 (by change A (E u) = A (E v); rw [tangent, tangent, eq])
      exact (retract u).symm.trans ((congrArg project e).trans (retract v))
    exact ⟨inj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj⟩
  intro h
  have inj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun v hv => ?_
    let u := project v
    let w := v - E u
    have hw : project w = 0 := by
      rw [show w = v - E u from rfl, map_sub, retract]
      exact sub_self _
    have lift : A w = -horizontal (D u) := by
      rw [show w = v - E u from rfl, map_sub, hv, tangent, zero_sub]
    have zero : w = 0 := by
      funext k
      cases k with
      | inl j => exact congrArg (fun y : Space => y j) hw
      | inr i =>
        have radial : A w (.inr i) = 0 := by rw [lift]; exact neg_zero
        have eq := (radial_vertical away q w hw i).symm.trans radial
        exact (mul_eq_zero.mp eq).resolve_left
          (mul_ne_zero two_ne_zero (dist_ne_zero.mpr (away i)))
    have e : v = E u := sub_eq_zero.mp zero
    have d : D u = 0 := by
      rw [← project_horizontal (ι := ι) (D u), ← tangent, ← e, hv, map_zero]
    have uz : u = 0 := h.1 (d.trans (map_zero D).symm)
    rw [e, uz, map_zero]
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj⟩

theorem encode_regular (h : Nondegenerate p q x) :
    Function.Bijective (fderiv ℝ (system (fun i j => p i j) q) (encode p x)) :=
  (encode_regular_iff h.1.1 q).mpr h.2

theorem decode_regular (pos : ∀ i, 0 < z (.inr i))
    (h : system (fun i j => p i j) q z = 0)
    (reg : Function.Bijective (fderiv ℝ (system (fun i j => p i j) q) z)) :
    Nondegenerate p q (point z) := by
  obtain ⟨root, eq⟩ := decode_root pos h
  exact ⟨root, (encode_regular_iff root.1 q).mp (by rw [← eq]; exact reg)⟩

end
end Max.Hypotheses.PolyMax.Witness
