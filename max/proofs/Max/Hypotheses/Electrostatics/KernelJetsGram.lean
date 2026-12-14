import Max.Hypotheses.Electrostatics.KernelJetsFourierArea
import Max.Hypotheses.Electrostatics.KernelJetsFourierOrthogonal
import Max.Hypotheses.Electrostatics.KernelSphereEnergyMoments

/-! # A Gram test for one spherical layer

The difference of two consecutive reproducing kernels is constant on
each latitude about its pole. Its longitude mean identifies it with a
multiple of the normalized Legendre polynomial in the inner product.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian

set_option autoImplicit false
noncomputable section

open JetControl Polynomial SphereEnergy Latitude.Circle.Legendre
open scoped RealInnerProductSpace

private theorem dim : Module.finrank ℝ Ambient = 3 := by simp [Ambient]

private def point (j : ℕ) (a b : UnitNode Ambient) :=
  (kernel dim (j+1) a).val b - (kernel dim j a).val b

private theorem point_turn (j : ℕ) (T : Ambient ≃ₗᵢ[ℝ] Ambient)
    (a b c d : UnitNode Ambient) (ha : T a.val = c.val) (hb : T b.val = d.val) :
    point j a b = point j c d := by
  have eq (m : ℕ) : (kernel dim m a).val b = (kernel dim m c).val d := by
    rw [← turn_kernel dim T c a ha]
    exact congrArg (kernel dim m c).val (Subtype.ext hb)
  rw [point, point, eq, eq]

private theorem point_latitude (j : ℕ) (a b c : UnitNode Ambient)
    (same : ⟪a.val,b.val⟫ = ⟪a.val,c.val⟫) : point j a b = point j a c := by
  let T := (ℝ ∙ (b.val - c.val))ᗮ.reflection
  have ha : T a.val = a.val := by
    apply (Submodule.reflection_eq_self_iff _).mpr
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_right, same, sub_self]
  exact point_turn j T a b a c ha (Submodule.reflection_sub (b.property.trans c.property.symm))

variable {ι : Type*} [Fintype ι] {j : ℕ} {p : ℝ[X]}

private theorem step_apply (x : ι → UnitNode Ambient) (w : ι → ℝ) (j : ℕ)
    (b : UnitNode Ambient) :
    (step dim x w (j+1)).val b = ∑ i, w i * point j (x i) b := by
  rw [step]
  change (SphereEnergy.moment dim x w (j+1)).val b - (SphereEnergy.moment dim x w j).val b = _
  simp only [SphereEnergy.moment, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, point, mul_sub, Finset.sum_sub_distrib]

private theorem step_layer (x : ι → UnitNode Ambient) (w : ι → ℝ) (j : ℕ) :
    ∃ g : Ambient → ℝ, ∃ hg : Band.Layer j g, restrict hg.1 = step dim x w (j+1) := by
  obtain ⟨g, hg, he⟩ := (step dim x w (j+1)).property
  have eq : restrict hg = step dim x w (j+1) := Subtype.ext he
  refine ⟨g, ⟨hg, fun q hq => ?_⟩, eq⟩
  have orth := step_orth dim x w (Nat.lt_succ_self j) (restrict hq)
  rw [← eq, real_inner_comm] at orth
  exact orth

private def axis : UnitNode Ambient := ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem axis_inner (z : Ambient) : ⟪axis.val,z⟫ = z 0 := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem axis_point (eig : Eigen (j+1) p) (deg : p.natDegree ≤ j+1)
    (norm : p.eval 1 = 1) (z : UnitNode Ambient) :
    point j axis z = (2*(j:ℝ)+3) * p.eval (z.val 0) := by
  let x := fun _ : Unit => axis
  let w := fun _ : Unit => (1:ℝ)
  obtain ⟨g, hg, eq⟩ := step_layer x w j
  have value (u : UnitNode Ambient) : g u.val = point j axis u := by
    have e : g u.val = (step dim x w (j+1)).val u := congrArg (fun f => f.val u) eq
    simpa [step_apply, x, w] using e
  obtain ⟨q, dq, avg⟩ := Tail.mode_polynomial (m := 0) (Or.inl rfl) hg.1
  obtain ⟨c, hc⟩ := Tail.fourier_proportional (Nat.zero_le _) eig deg norm dq
    (Tail.mode_orthogonal (Or.inl rfl) hg avg)
  have eval (u : UnitNode Ambient) : point j axis u = c * p.eval (u.val 0) := by
    have ht : u.val 0 ∈ Set.Icc (-1:ℝ) 1 := by
      rw [← axis_inner]
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
        (by rw [axis.property, u.property, one_mul]))
    have same (θ : ℝ) : g (Tail.circle (u.val 0) θ) = point j axis u := by
      let b : UnitNode Ambient :=
        ⟨_, Tail.circle_unit (x := u.val 0) (by nlinarith [ht.1, ht.2]) θ⟩
      exact (value b).trans (point_latitude j axis b u (by rw [axis_inner, axis_inner]; rfl))
    have h := avg _ ht
    rw [hc] at h
    simpa [same, Latitude.Circle.average, Real.pi_ne_zero] using h
  have diag := eval axis
  rw [show axis.val 0 = 1 by simp [axis], norm, mul_one, point, diagonal, diagonal,
    Nat.cast_succ] at diag
  rw [eval, ← diag]
  ring

private theorem point_eq (eig : Eigen (j+1) p) (deg : p.natDegree ≤ j+1)
    (norm : p.eval 1 = 1) (a b : UnitNode Ambient) :
    point j a b = (2*(j:ℝ)+3) * p.eval ⟪a.val,b.val⟫ := by
  let T := (ℝ ∙ (a.val - axis.val))ᗮ.reflection
  have ha : T a.val = axis.val := Submodule.reflection_sub (a.property.trans axis.property.symm)
  let u : UnitNode Ambient := ⟨T b.val, (T.norm_map _).trans b.property⟩
  have ht : u.val 0 = ⟪a.val,b.val⟫ := by
    rw [← axis_inner, ← ha]
    exact T.inner_map_map _ _
  rw [point_turn j T a b axis u ha rfl, axis_point eig deg norm, ht]

/-- Vanishing of a single Legendre Gram form certifies annihilation
of the entire layer, with arbitrary real weights and repeated nodes. -/
theorem gram_annihilates (eig : Eigen (j+1) p) (deg : p.natDegree ≤ j+1)
    (norm : p.eval 1 = 1) {ι : Type} [Fintype ι] (x : ι → UnitNode Ambient) (w : ι → ℝ)
    (zero : (∑ i, w i * ∑ k, w k * p.eval ⟪(x i).val,(x k).val⟫) = 0)
    {h : Ambient → ℝ} (hh : Band.Layer j h) :
    ∑ i, w i * h (x i).val = 0 := by
  obtain ⟨g, hg, eq⟩ := step_layer x w j
  have value (i : ι) :
      g (x i).val = (2*(j:ℝ)+3) * ∑ k, w k * p.eval ⟪(x i).val,(x k).val⟫ := by
    have e : g (x i).val = (step dim x w (j+1)).val (x i) := congrArg (fun f => f.val (x i)) eq
    rw [e, step_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [point_eq eig deg norm, real_inner_comm, mul_left_comm]
  have vanish : step dim x w (j+1) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    conv_lhs => rhs; rw [← eq]
    rw [step_eval dim x w hg, evaluate]
    simp_rw [value, mul_left_comm (w _) (2*(j:ℝ)+3), ← Finset.mul_sum, zero, mul_zero]
  change evaluate x w h = 0
  rw [← step_eval dim x w hh, vanish, inner_zero_left]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian
