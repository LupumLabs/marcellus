import Max.Hypotheses.Electrostatics.KernelSphereEnergySpace

/-! # Area inner product and reproducing kernels on spherical restrictions -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

def basis (dim : finrank ℝ V = 3) (m : ℕ) :
    OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m) := by
  haveI := (restrictions_dimension dim m).1
  exact (stdOrthonormalBasis ℝ (restrictions V m)).reindex (finCongr (restrictions_finrank dim m))

def kernel (dim : finrank ℝ V = 3) (m : ℕ) (x : UnitNode V) : restrictions V m :=
  ∑ i, (basis dim m i).val x • basis dim m i

theorem reproduce (dim : finrank ℝ V = 3) (x : UnitNode V) (f : restrictions V m) :
    inner ℝ (kernel dim m x) f = f.val x := by
  have h := congrArg (fun g : restrictions V m => g.val x) ((basis dim m).sum_repr' f)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul] at h
  simpa only [kernel, sum_inner, real_inner_smul_left, mul_comm] using h

theorem kernel_eq (dim : finrank ℝ V = 3) (x : UnitNode V)
    {ι : Type*} [Fintype ι] (a : OrthonormalBasis ι ℝ (restrictions V m)) :
    kernel dim m x = ∑ i, (a i).val x • a i := by
  refine (a.sum_repr' (kernel dim m x)).symm.trans (sum_congr rfl fun i _ => ?_)
  rw [real_inner_comm, reproduce]

theorem kernel_symm (dim : finrank ℝ V = 3) (m : ℕ) (x y : UnitNode V) :
    (kernel dim m x).val y = (kernel dim m y).val x := by
  rw [← reproduce dim y, real_inner_comm, reproduce]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem comp_mem (T : V →ₗ[ℝ] V) {f : V → ℝ} (hf : f ∈ space V m) :
    (f ∘ T) ∈ space V m := by
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun n g _ => (g ∘ T) ∈ space V n) ?_ ?_ ?_ hf
  · intro r
    exact const_mem r
  · exact fun _ _ _ _ _ ha hb => (space V _).add_mem ha hb
  · intro a ha _ _ _ hb
    rw [Nat.succ_eq_add_one, add_comm]
    refine mul_mem (f := a ∘ T) ?_ hb
    obtain ⟨c, l, h⟩ := mem_affine.mp ha
    rw [space_one]
    exact ⟨c, l.comp T, fun x => h (T x)⟩

def turn (T : V ≃ₗᵢ[ℝ] V) (f : restrictions V m) : restrictions V m :=
  ⟨fun x => f.val ⟨T x.val, (T.norm_map _).trans x.property⟩, by
    obtain ⟨_, a, ha, rfl⟩ := f
    exact ⟨_, comp_mem T.toLinearEquiv.toLinearMap ha, rfl⟩⟩

theorem inner_turn (T : V ≃ₗᵢ[ℝ] V) (f g : restrictions V m) :
    inner ℝ f g = inner ℝ (turn T f) (turn T g) := by
  obtain ⟨_, a, ha, rfl⟩ := f
  obtain ⟨_, b, hb, rfl⟩ := g
  exact area_invariant T (a*b) (continuous_of_mem (mul_mem ha hb))

theorem turn_kernel (dim : finrank ℝ V = 3) (T : V ≃ₗᵢ[ℝ] V)
    (x y : UnitNode V) (h : T y.val = x.val) (m : ℕ) :
    turn T (kernel dim m x) = kernel dim m y := by
  apply ext_inner_right ℝ
  intro f
  rw [reproduce, inner_turn T.symm]
  have e : turn T.symm (turn T (kernel dim m x)) = kernel dim m x := by
    apply Subtype.ext
    funext z
    simp [turn]
  rw [e, reproduce]
  have hy : T.symm x.val = y.val := by rw [← h, T.symm_apply_apply]
  simp [turn, hy]

theorem diagonal (dim : finrank ℝ V = 3) (m : ℕ) (x : UnitNode V) :
    (kernel dim m x).val x = ((m : ℝ)+1)^2 := by
  haveI : Nontrivial V := ⟨x.val, 0, norm_ne_zero_iff.mp (x.property.trans_ne one_ne_zero)⟩
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  let a := basis dim m
  have constant (y : UnitNode V) : (kernel dim m y).val y = (kernel dim m x).val x := by
    let T := (ℝ ∙ (y.val - x.val))ᗮ.reflection
    have h : T y.val = x.val := Submodule.reflection_sub (y.property.trans x.property.symm)
    rw [← reproduce dim y, ← reproduce dim x, inner_turn T (kernel dim m x),
      turn_kernel dim T x y h]
  have eq : ∑ i, product (a i) (a i) =
      restrict (n := m+m) (V := V) (const_mem ((kernel dim m x).val x)) := by
    apply Subtype.ext
    funext y
    change _ = (kernel dim m x).val x
    rw [← constant y, kernel_eq dim y a]
    simp only [Submodule.coe_sum, Finset.sum_apply, product, Pi.mul_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  have h := congrArg (areaMoment V _) eq
  rw [map_sum, areaMoment_apply, average_const] at h
  simpa only [← inner_area, real_inner_self_eq_norm_sq, a.orthonormal.1, one_pow,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one] using h.symm

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
