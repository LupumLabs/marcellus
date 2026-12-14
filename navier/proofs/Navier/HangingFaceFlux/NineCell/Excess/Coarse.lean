import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount.Inertia

/-! Exact dimension of a single orthogonal coarse correction for an excess detector. -/

namespace Navier.HangingFaceFlux.NineCell.Excess

open Finset Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form measured by an excess detector on the physical inner product space. -/
def detectorForm (T : E →ₗ[ℝ] E) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ E).comp T)

@[simp]
theorem detectorForm_apply (T : E →ₗ[ℝ] E) (x : E) :
    detectorForm T x = inner ℝ (T x) x := rfl

@[simp]
theorem detectorForm_id_apply (x : E) :
    detectorForm LinearMap.id x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

/-- Nonnegative patch weights make the sum of orthogonal projections a symmetric,
nonnegative detector. Its form is the weighted sum of local excesses. -/
theorem detector_sum_projections {ι : Type*} (s : Finset ι) (V : ι → Submodule ℝ E)
    [∀ i, (V i).HasOrthogonalProjection] (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    let T : E →ₗ[ℝ] E := ∑ i ∈ s, w i • (V i).starProjection.toLinearMap
    T.IsSymmetric ∧ (∀ x, 0 ≤ detectorForm T x) ∧
      ∀ x, detectorForm T x = ∑ i ∈ s, w i * ‖(V i).starProjection x‖ ^ 2 := by
  dsimp only
  have hform (x : E) :
      detectorForm (∑ i ∈ s, w i • (V i).starProjection.toLinearMap) x =
        ∑ i ∈ s, w i * ‖(V i).starProjection x‖ ^ 2 := by
    simp only [detectorForm_apply, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      real_inner_smul_left]
    refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    change inner ℝ ((V i).starProjection x) x = _
    exact (V i).re_inner_starProjection_eq_normSq x
  refine ⟨fun x y => ?_, fun x => ?_, hform⟩
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    exact sum_congr rfl fun i _ =>
      congrArg (w i * ·) ((V i).inner_starProjection_left_eq_right x y)
  · rw [hform]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

variable [FiniteDimensional ℝ E]

/-- Any linear coarse detector must have room for all strict modes, since its kernel leaves
the original detector unchanged. The bound counts the actual rank of the detector. -/
theorem modeCount_le_coarse_rank {F : Type*} [AddCommGroup F] [Module ℝ F]
    {T : E →ₗ[ℝ] E} {θ : ℝ} (A : E →ₗ[ℝ] F)
    (h : ∀ x, A x = 0 → θ * ‖x‖ ^ 2 ≤ detectorForm T x) :
    RepairContract.FiniteComparison.ModeCount.modeCount (detectorForm T)
      (detectorForm LinearMap.id) θ ≤ finrank ℝ (LinearMap.range A) := by
  have hcount := RepairContract.FiniteComparison.ModeCount.modeCount_add_finrank_le
    (QB := detectorForm T) (QR := detectorForm LinearMap.id) (J := LinearMap.ker A)
    (c := θ) (fun x hx => by simpa using h x (LinearMap.mem_ker.mp hx))
  have hrank := A.finrank_range_add_finrank_ker
  omega

/-- For a nonnegative symmetric detector, the modes strictly below `θ` give the smallest
dimension of one unweighted orthogonal coarse correction. An eigenvalue at `θ` uses no
coarse dimension. The ceiling `θ ≤ 1` permits one projector to repair a zero mode. -/
theorem exists_coarse_projection_iff {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hpos : ∀ x, 0 ≤ detectorForm T x) {θ : ℝ} (hθ : θ ≤ 1) (r : ℕ) :
    (∃ W : Submodule ℝ E, finrank ℝ W ≤ r ∧
      ∀ x, θ * ‖x‖ ^ 2 ≤ detectorForm T x + ‖W.starProjection x‖ ^ 2) ↔
    RepairContract.FiniteComparison.ModeCount.modeCount (detectorForm T)
      (detectorForm LinearMap.id) θ ≤ r := by
  classical
  constructor
  · rintro ⟨W, hr, hW⟩
    refine (modeCount_le_coarse_rank (A := W.orthogonalProjectionOnto.toLinearMap)
      (fun x hx => ?_)).trans ((LinearMap.range _).finrank_le.trans hr)
    change W.orthogonalProjectionOnto x = 0 at hx
    have hp : W.starProjection x = 0 := by rw [Submodule.starProjection_apply, hx]; rfl
    simpa [hp] using hW x
  · intro hr
    let b := hT.eigenvectorBasis (n := finrank ℝ E) rfl
    let eig := hT.eigenvalues (n := finrank ℝ E) rfl
    let low := {i : Fin (finrank ℝ E) // eig i < θ}
    let basisLow : low → E := fun i => b i.1
    let W := Submodule.span ℝ (Set.range basisLow)
    have hnorm (x : E) : ‖x‖ ^ 2 = ∑ i, b.repr x i ^ 2 := by
      calc
        ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
        _ = inner ℝ (b.repr x) (b.repr x) := (b.repr.inner_map_map x x).symm
        _ = _ := by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]
    have hform (x : E) : detectorForm T x = ∑ i, eig i * b.repr x i ^ 2 := by
      rw [detectorForm_apply, ← b.repr.inner_map_map]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine sum_congr rfl fun i _ => ?_
      rw [show b.repr (T x) i = eig i * b.repr x i from
        hT.eigenvectorBasis_apply_self_apply rfl x i]
      ring
    have hcount := RepairContract.FiniteComparison.ModeCount.modeCount_eq_ncard
      (QB := detectorForm T) (QR := detectorForm LinearMap.id) b.toBasis.equivFun eig
      (fun x => by simpa [Basis.equivFun_apply] using hform x)
      (fun x => by simpa [Basis.equivFun_apply] using hnorm x) θ
    have hdim : finrank ℝ W ≤ r := by
      have hind : LinearIndependent ℝ basisLow :=
        (b.orthonormal.comp (fun i : low => i.1) Subtype.val_injective).linearIndependent
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at hcount
      rw [finrank_span_eq_card hind, Fintype.card_subtype, ← hcount]
      exact hr
    have heig (i : Fin (finrank ℝ E)) : 0 ≤ eig i := by
      simpa [b, eig, real_inner_smul_left] using hpos (b i)
    refine ⟨W, hdim, fun x => ?_⟩
    let a : EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
      WithLp.toLp 2 fun i => if eig i < θ then b.repr x i else 0
    let p := b.repr.symm a
    have hp_repr (i : Fin (finrank ℝ E)) : b.repr p i =
        if eig i < θ then b.repr x i else 0 := by simp [p, a]
    have hp_mem : p ∈ W := by
      rw [show p = ∑ i, a i • b i from (b.sum_repr_symm a).symm]
      refine Submodule.sum_mem W fun i _ => ?_
      by_cases hi : eig i < θ
      · exact W.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · simp [a, hi]
    have hp_perp : x - p ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      have hW : W ≤ LinearMap.ker ((innerₗ E).flip (x - p)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        change inner ℝ (b i.1) (x - p) = 0
        rw [inner_sub_right, ← b.repr_apply_apply, ← b.repr_apply_apply, hp_repr, if_pos i.2, sub_self]
      exact fun u hu => hW hu
    rw [Submodule.eq_starProjection_of_mem_orthogonal hp_mem hp_perp, hnorm x, hform, hnorm p,
      mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [hp_repr]
    by_cases hi : eig i < θ
    · simp only [if_pos hi]
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ) (sq_nonneg (b.repr x i)),
        mul_nonneg (heig i) (sq_nonneg (b.repr x i))]
    · simpa [hi] using mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg (b.repr x i))

end

end Navier.HangingFaceFlux.NineCell.Excess
