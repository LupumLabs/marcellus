import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspImplicit

/-! # Uniform bounds for differentiated inverse-square kernels

The normalized kernel of each derivative order is bounded on the unit
sphere. Differentiation increases the inverse power by one. Summing the
individual estimates preserves a universal bound relative to the unsigned
slope and the gap to the nearest site, with no restrictions on signs or
the number of labels.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspKernel

open Electrostatics Conditioned SplitScale NormedSpace Filter Topology Metric

set_option autoImplicit false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n k d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {K F : Space → E}

/-- Smooth away from zero, with radial factor of inverse degree d. -/
structure Radial (K : Space → E) (d : ℕ) : Prop where
  smooth : ∀ z ≠ 0, AnalyticAt ℝ K z
  law : ∀ a : ℝ, 0 < a → ∀ z ≠ 0, a^d • K (a • z) = K z

/-- Representation off the sites as a finite superposition of a single kernel. -/
def Sources (p : Fin n → Space) (q : Fin n → ℝ) (K F : Space → E) : Prop :=
  ∀ y, (∀ i, y ≠ p i) → F y = ∑ i, q i • K (y-p i)

theorem radial_deriv [CompleteSpace E] (rad : Radial K d) :
    Radial (fderiv ℝ K) (d+1) := by
  refine ⟨fun z hz => (rad.smooth z hz).fderiv,?_⟩
  intro a ha z hz
  have dz := (rad.smooth z hz).differentiableAt.hasFDerivAt
  have da := (rad.smooth (a • z) (smul_ne_zero ha.ne' hz)).differentiableAt.hasFDerivAt
  have comp := (da.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a)).const_smul (a^d)
  have eq := (comp.congr_of_eventuallyEq
    (f₁ := K) ((eventually_ne_nhds hz).mono fun _ h => (rad.law a ha _ h).symm)).unique dz
  apply ContinuousLinearMap.ext
  intro v
  have atv := DFunLike.congr_fun eq v
  change a^d • (fderiv ℝ K (a • z) (a • v)) = _ at atv
  rw [map_smul,smul_smul,← pow_succ] at atv
  exact atv

theorem sources_deriv (rad : Radial K d) (src : Sources p q K F) :
    Sources p q (fderiv ℝ K) (fderiv ℝ F) := by
  intro y off
  have near : ∀ᶠ z in 𝓝 y, ∀ i, z ≠ p i := eventually_all.mpr fun i =>
    eventually_ne_nhds (off i)
  have diff (i : Fin n) (_ : i ∈ Finset.univ) :
      HasFDerivAt (fun z => q i • K (z-p i)) (q i • fderiv ℝ K (y-p i)) y := by
    have dj := (rad.smooth (y-p i) (sub_ne_zero.mpr (off i))).differentiableAt.hasFDerivAt
    exact (dj.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (p i))).const_smul (q i)
  exact ((HasFDerivAt.fun_sum diff).congr_of_eventuallyEq (near.mono src)).fderiv

theorem radial_bound (rad : Radial K d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ≠ 0, ‖z‖^d * ‖K z‖ ≤ C := by
  have cont : ContinuousOn K (sphere (0 : Space) 1) := by
    intro z hz
    exact (rad.smooth z (by rintro rfl; simp at hz)).continuousAt.continuousWithinAt
  obtain ⟨C,bd⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn cont
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro z hz
  have n := norm_normalize hz
  have eq := rad.law ‖z‖ (norm_pos_iff.mpr hz) (normalize z) (by
    intro eq
    rw [eq,norm_zero] at n
    norm_num at n)
  rw [norm_smul_normalize] at eq
  have h := bd (normalize z) (by rwa [mem_sphere,dist_zero_right])
  rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact h.trans (le_max_right ..)

theorem sum_bound (rad : Radial K (k+3)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {F : Space → E} {x : Space}, Sources p q K F → (∀ i, x ≠ p i) →
      gap p x ^ k * ‖F x‖ ≤ C * slope p q x := by
  obtain ⟨C,one,b⟩ := radial_bound rad
  refine ⟨C,one,?_⟩
  intro n _ p q F x src off
  have gp := gap_pos off
  rw [src x off]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ gap p x ^ k)).trans
  rw [Finset.mul_sum,Conditioned.slope,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := b _ (sub_ne_zero.mpr (off i))
  rw [← dist_eq_norm,pow_add] at hi
  have pos := dist_pos.mpr (off i)
  rw [norm_smul,Real.norm_eq_abs,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ dist x (p i)^k * (|q i| * ‖K (x-p i)‖) * dist x (p i)^3 := by
      gcongr
      exact nearest p x i
    _ = dist x (p i)^k * dist x (p i)^3 * ‖K (x-p i)‖ * |q i| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (abs_nonneg _)

/-- The unit Coulomb source. -/
def kernel (z : Space) := (‖z‖^3)⁻¹ • z

theorem radial : Radial kernel 2 := by
  constructor
  · intro z hz
    have eq : kernel = field (fun _ : Fin 1 => 0) (fun _ => 1) := by
      ext1 v
      simp [kernel,field,weight]
    rw [eq]
    exact analyticAt_field (fun _ => hz) _
  intro a ha z hz
  rw [kernel,kernel,norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul,smul_smul]
  congr 1
  have pos := norm_pos_iff.mpr hz
  field_simp

theorem sources (p : Fin n → Space) (q : Fin n → ℝ) : Sources p q kernel (field p q) := by
  intro y _
  simp only [field,weight,kernel,smul_smul,dist_eq_norm,div_eq_mul_inv]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspKernel
