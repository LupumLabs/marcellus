import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetJacobian

/-! # Every physical vector jet is curl-free and divergence-free

Each linear relation on the Jacobian persists in its derivatives.
We use this with the three antisymmetric entries and the trace,
on an actual off-site neighbourhood. No assertion about the order
of vanishing at the centre is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSymmetry

open MvPolynomial Finset BranchJetTensor Electrostatics Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {c : Space}

abbrev End := Space →L[ℝ] Space

def entry (i j : Fin 3) : End →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (standard j))

theorem transfer (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (L : End →L[ℝ] ℝ)
    (local_zero : ∀ x, (∀ i, x ≠ p i) → L (fderiv ℝ (field p q) x) = 0)
    (k : ℕ) (u : Space) :
    L (iteratedFDeriv ℝ k (fderiv ℝ (field p q)) c (fun _ => u)) = 0 := by
  have near : ∀ᶠ x in 𝓝 c, ∀ i, x ≠ p i :=
    eventually_all.mpr fun i => isOpen_ne.mem_nhds (off i)
  have eq : L ∘ fderiv ℝ (field p q) =ᶠ[𝓝 c] 0 := near.mono local_zero
  have h := (eq.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds
  have sm : ContDiffAt ℝ ω (field p q) c := (analyticAt_field off q).contDiffAt
  have d : ContDiffAt ℝ k (fderiv ℝ (field p q)) c := sm.fderiv_right le_top
  rw [L.iteratedFDeriv_comp_left d le_rfl,iteratedFDeriv_zero] at h
  exact DFunLike.congr_fun h (fun _ => u)

theorem symmetric (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ) (k : ℕ) (i j : Fin 3) :
    pderiv j (jet p q c r (k+1) i) = pderiv i (jet p q c r (k+1) j) := by
  apply MvPolynomial.funext
  intro x
  let u : Space := WithLp.toLp 2 x
  have test (y) (away : ∀ i, y ≠ p i) : (entry i j - entry j i) (fderiv ℝ (field p q) y) = 0 := by
    apply sub_eq_zero.mpr
    have h := symmetric_fderiv_field away q (standard j) (standard i)
    simpa [entry,standard,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
      using h
  change eval u _ = eval u _
  rw [BranchJetJacobian.jacobian off,BranchJetJacobian.jacobian off]
  exact congrArg (_ * ·) (sub_eq_zero.mp (transfer off q _ test k u))

theorem divergence (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ) (k : ℕ) :
    ∑ i, pderiv i (jet p q c r (k+1) i) = 0 := by
  apply MvPolynomial.funext
  intro x
  let u : Space := WithLp.toLp 2 x
  have test (y) (away : ∀ i, y ≠ p i) :
      (∑ i, entry i i) (fderiv ℝ (field p q) y) = 0 := by
    have tr := trace_fderiv_field away q
    rw [LinearMap.trace_eq_matrix_trace ℝ
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.trace] at tr
    simp only [entry,_root_.sum_apply,ContinuousLinearMap.comp_apply,standard,
      ContinuousLinearMap.apply_apply,Matrix.diag_apply,LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,ContinuousLinearMap.coe_coe,
      EuclideanSpace.basisFun_apply] at tr ⊢
    exact tr
  have z := transfer off q _ test k u
  rw [_root_.sum_apply] at z
  change eval u _ = eval u _
  simp only [map_sum,map_zero,BranchJetJacobian.jacobian off,← mul_sum]
  exact mul_eq_zero_of_right _ z

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSymmetry
