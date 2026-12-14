import Max.Contact.UnilateralFrictionGram
import Max.Contact.UnilateralFrictionSynthesis
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

/-! # Closedness of the attained force and moment operators

The normal force entry bounds the trace of every positive semidefinite
source Gram matrix. This gives compactness of each force-bounded slice
and closedness of the full force and moment image.
-/

namespace Max.UnilateralFrictionGramImage

open Matrix Set TransferRigidMotion UnilateralFrictionGram UnilateralFrictionScatter
  UnilateralFrictionSynthesis

set_option autoImplicit false

variable {I K n : Type*}

/-- Assemble the resultant force and moment operators in that order. -/
def assembleWrench [Field K] [Fintype I] (μ : K) (ν : I → K) (p : I → Vec3 K)
    (Q : I → Gram K) : Block K × Block K :=
  (∑ i, reconstruct μ (ν i) (Q i), ∑ i, momentMatrix (p i) * reconstruct μ (ν i) (Q i))

/-- The force and moment pairs attained by positive semidefinite Gram families. -/
def attainedWrenches [Fintype I] (μ : ℝ) (ν : I → ℝ) (p : I → Vec3 ℝ) :
    Set (Block ℝ × Block ℝ) :=
  assembleWrench μ ν p '' {Q | ∀ i, (Q i).PosSemidef}

/-- Each entry in a positive semidefinite matrix is bounded in absolute
value by its trace. -/
theorem abs_entry_le_trace [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (a b : n) :
    |Q a b| ≤ trace Q := by
  classical
  have diagonal_le (i : n) : Q i i ≤ trace Q :=
    Finset.single_le_sum (fun j _ => hQ.diag_nonneg (i := j)) (Finset.mem_univ i)
  have basis (i j : n) : Pi.single i 1 ⬝ᵥ (Q *ᵥ Pi.single j 1) = Q i j := by
    rw [mulVec_single_one, single_one_dotProduct]
    rfl
  have symmetric : Q b a = Q a b := (isHermitian_iff_isSymm.mp hQ.isHermitian).apply a b
  have plus := hQ.dotProduct_mulVec_nonneg (Pi.single a 1 + Pi.single b 1)
  have minus := hQ.dotProduct_mulVec_nonneg (Pi.single a 1 - Pi.single b 1)
  simp only [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, basis, symmetric] at plus
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub, basis, symmetric] at minus
  exact abs_le.mpr ⟨by linarith only [plus, diagonal_le a, diagonal_le b],
    by linarith only [minus, diagonal_le a, diagonal_le b]⟩

/-- A bound on four times the normal force entry bounds each Gram entry in
absolute value after dividing by its source coefficient. -/
theorem abs_entry_le_force [Fintype I] (μ : ℝ) (ν : I → ℝ) (hν : ∀ i, 0 < ν i)
    (p : I → Vec3 ℝ) (Q : I → Gram ℝ) (hQ : ∀ i, (Q i).PosSemidef) (B : ℝ)
    (hB : 4 * (assembleWrench μ ν p Q).1 0 0 ≤ B) (i : I) (a b : Fin 4) :
    |Q i a b| ≤ B * ν i := by
  classical
  have trace_eq (j : I) : trace (Q j) = 4 * ν j * reconstruct μ (ν j) (Q j) 0 0 :=
    trace_reconstruct μ (ν j) (hν j).ne' (Q j)
  have normal_nonneg (j : I) : 0 ≤ reconstruct μ (ν j) (Q j) 0 0 := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : 0 < (4 : ℝ)) (hν j))
    rw [← trace_eq j]
    exact (hQ j).trace_nonneg
  have normal_le : reconstruct μ (ν i) (Q i) 0 0 ≤ (assembleWrench μ ν p Q).1 0 0 := by
    simp only [assembleWrench, Matrix.sum_apply]
    exact Finset.single_le_sum (fun j _ => normal_nonneg j) (Finset.mem_univ i)
  calc
    |Q i a b| ≤ trace (Q i) := abs_entry_le_trace (hQ i) a b
    _ = 4 * ν i * reconstruct μ (ν i) (Q i) 0 0 := trace_eq i
    _ ≤ 4 * ν i * (assembleWrench μ ν p Q).1 0 0 :=
      mul_le_mul_of_nonneg_left normal_le (mul_nonneg (by norm_num) (hν i).le)
    _ = (4 * (assembleWrench μ ν p Q).1 0 0) * ν i := by ring
    _ ≤ B * ν i := mul_le_mul_of_nonneg_right hB (hν i).le

private theorem continuous_reconstruct (μ ν : ℝ) : Continuous (reconstruct μ ν) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [reconstruct, Matrix.cons_val_two] <;> fun_prop

theorem continuous_assembleWrench [Fintype I] (μ : ℝ) (ν : I → ℝ) (p : I → Vec3 ℝ) :
    Continuous (assembleWrench μ ν p) := by
  have h (i : I) : Continuous (fun Q : I → Gram ℝ => reconstruct μ (ν i) (Q i)) :=
    (continuous_reconstruct μ (ν i)).comp (continuous_apply i)
  exact (continuous_finsetSum _ (fun i _ => h i)).prodMk
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (h i)))

private theorem continuous_scaled_normal :
    Continuous (fun W : Block ℝ × Block ℝ => 4 * W.1 0 0) :=
  continuous_const.mul (continuous_fst.matrix_elem 0 0)

private theorem isClosed_psd [Fintype n] : IsClosed {Q : Matrix n n ℝ | Q.PosSemidef} := by
  have shape : {Q : Matrix n n ℝ | Q.PosSemidef} =
      {Q | Qᵀ = Q} ∩ ⋂ w : n → ℝ, {Q | 0 ≤ w ⬝ᵥ (Q *ᵥ w)} := by
    ext Q
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, posSemidef_iff_dotProduct_mulVec,
      isHermitian_iff_isSymm, Matrix.IsSymm, star_trivial]
  rw [shape]
  refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
    (isClosed_iInter fun w => ?_)
  exact isClosed_le continuous_const
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

private theorem isClosed_psd_families :
    IsClosed {Q : I → Gram ℝ | ∀ i, (Q i).PosSemidef} := by
  have shape : {Q : I → Gram ℝ | ∀ i, (Q i).PosSemidef} =
      Set.pi univ (fun _ : I => {Q : Gram ℝ | Q.PosSemidef}) := by
    ext Q
    simp
  rw [shape]
  exact isClosed_set_pi fun _ _ => isClosed_psd (n := Fin 4)

/-- A normal force sublevel of the source Gram cone is compact. -/
theorem isCompact_psd_sublevel [Fintype I] (μ : ℝ) (ν : I → ℝ) (hν : ∀ i, 0 < ν i)
    (p : I → Vec3 ℝ) (B : ℝ) :
    IsCompact {Q | (∀ i, (Q i).PosSemidef) ∧ 4 * (assembleWrench μ ν p Q).1 0 0 ≤ B} := by
  let box : Set (I → Gram ℝ) := Set.pi univ fun i =>
    Set.pi univ fun _ : Fin 4 => Set.pi univ fun _ : Fin 4 => Icc (-(B * ν i)) (B * ν i)
  have compact_box : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have closed_bound := isClosed_le
    (continuous_scaled_normal.comp (continuous_assembleWrench μ ν p))
    (continuous_const (y := B))
  refine compact_box.of_isClosed_subset (isClosed_psd_families.inter closed_bound) ?_
  intro Q hQ i _ a _ b _
  exact abs_le.mp (abs_entry_le_force μ ν hν p Q hQ.1 B hQ.2 i a b)

/-- The attained force and moment image is closed for every finite source
family with positive source coefficients. -/
theorem isClosed_attainedWrenches [Fintype I] (μ : ℝ) (ν : I → ℝ) (hν : ∀ i, 0 < ν i)
    (p : I → Vec3 ℝ) : IsClosed (attainedWrenches μ ν p) := by
  letI : FirstCountableTopology (Block ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  obtain ⟨B, hB⟩ := ((continuous_scaled_normal.tendsto x).comp hx).bddAbove_range
  have closed := ((isCompact_psd_sublevel μ ν hν p B).image (continuous_assembleWrench μ ν p)).isClosed
  suffices limit : x ∈ assembleWrench μ ν p ''
      {Q | (∀ i, (Q i).PosSemidef) ∧ 4 * (assembleWrench μ ν p Q).1 0 0 ≤ B} by
    obtain ⟨Q, hQ, hEq⟩ := limit
    exact ⟨Q, hQ.1, hEq⟩
  refine closed.isSeqClosed (fun m => ?_) hx
  obtain ⟨Q, hQ, hEq⟩ := hu m
  refine ⟨Q, ⟨hQ, ?_⟩, hEq⟩
  exact hB ⟨m, congrArg (fun W : Block ℝ × Block ℝ => 4 * W.1 0 0) hEq.symm⟩

end Max.UnilateralFrictionGramImage

/-- info: 'Max.UnilateralFrictionGramImage.abs_entry_le_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionGramImage.abs_entry_le_force

/-- info: 'Max.UnilateralFrictionGramImage.isClosed_attainedWrenches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.UnilateralFrictionGramImage.isClosed_attainedWrenches
