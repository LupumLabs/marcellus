import Max.Hypotheses.Electrostatics.KernelSphereEnergySpace

/-! # Outer rank on a finite rule

The kernel of a nonnegative weighted Gram form is the vanishing
ideal of the active support, truncated at the indicated degree.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {κ : Type*} [Fintype κ] {x : κ → UnitNode V} {w : κ → ℝ} {m q : ℕ}

def outerGram (x : κ → UnitNode V) (w : κ → ℝ) (m : ℕ) :
    restrictions V m →ₗ[ℝ] Dual ℝ (restrictions V m) :=
  LinearMap.mk₂ ℝ (fun f g => ∑ i, w i * (f.val (x i) * g.val (x i)))
    (by intros; simp [add_mul, mul_add, sum_add_distrib])
    (by intros; simp [mul_assoc, mul_left_comm, mul_sum])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_left_comm, mul_sum])

private theorem zero_on_support {α : Type*} {p : κ → α} {f : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (zero : ∑ i, w i * (f (p i) * f (p i)) = 0) (z : Band.support p w) : f z.val = 0 := by
  classical
  have each := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i)
    (mul_self_nonneg (f (p i))))).mp zero
  by_contra ne
  apply (mem_filter.mp z.property).2
  apply sum_eq_zero
  intro i hi
  have eq := each i (mem_univ i)
  rw [(mem_filter.mp hi).2] at eq
  exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero ne ne)

theorem active_node {α : Type*} (p : κ → α) (hw : ∀ i, 0 ≤ w i)
    {i : κ} (hi : 0 < w i) : p i ∈ Band.support p w := by
  classical
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),
    (sum_pos' (s := univ.filter fun j => p j = p i) (fun j _ => hw j)
      ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩, hi⟩).ne'⟩

theorem outerGram_ker (x : κ → UnitNode V) (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    (outerGram x w m).ker = (sample (fun i : Band.support x w => i.val) m).ker := by
  classical
  ext f
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have zero : ∑ i, w i * (f.val (x i) * f.val (x i)) = 0 := LinearMap.congr_fun h f
    funext z
    exact zero_on_support (f := f.val) hw zero z
  · intro h
    apply LinearMap.ext
    intro g
    change ∑ i, w i * (f.val (x i) * g.val (x i)) = 0
    refine sum_eq_zero fun i _ => ?_
    rcases (hw i).eq_or_lt with h₀ | hi
    · rw [← h₀, zero_mul]
    have hz : f.val (x i) = 0 := congrFun h ⟨_,active_node x hw hi⟩
    rw [hz, zero_mul, mul_zero]

theorem sampleRank_mono (x : κ → UnitNode V) (h : q ≤ m) :
    sampleRank x q ≤ sampleRank x m := by
  apply Submodule.finrank_mono
  rintro _ ⟨f, rfl⟩
  exact ⟨SphereEnergy.up h f, rfl⟩

variable [FiniteDimensional ℝ V]

theorem outerGram_rank (dim : finrank ℝ V = 3) (x : κ → UnitNode V)
    (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    finrank ℝ (outerGram x w m).range = sampleRank (fun i : Band.support x w => i.val) m := by
  haveI := (restrictions_dimension dim m).1
  have eq := (outerGram x w m).finrank_range_add_finrank_ker
  rw [outerGram_ker x hw] at eq
  exact Nat.add_right_cancel (eq.trans (LinearMap.finrank_range_add_finrank_ker _).symm)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
