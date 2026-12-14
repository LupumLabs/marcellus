import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The signed exterior compression of an orthogonal projection. All blocks act in the
original Hilbert metric. The band is indexed by eigenvalues, with whole eigenspaces as
summands. At fixed finite trial dimension these spans are already closed. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior

open Module.End

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]

private def block (W Y Z : Submodule ℝ H) [W.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] : Y →L[ℝ] Z :=
  Z.orthogonalProjectionOnto ∘L W.starProjection ∘L Y.subtypeL

/-- The trial compression of the gradient projection. -/
def T : V →L[ℝ] V := block W V V

/-- The exterior part of the gradient projection on trial vectors. -/
def F : V →L[ℝ] Vᗮ := block W V Vᗮ

/-- The trial part of the gradient projection on exterior vectors. -/
def Fstar : Vᗮ →L[ℝ] V := block W Vᗮ V

/-- The gradient projection compressed to the exterior. -/
def C : Vᗮ →L[ℝ] Vᗮ := block W Vᗮ Vᗮ

/-- The exterior compression with the same eigenvalue orientation as the trial block. -/
def D : Vᗮ →L[ℝ] Vᗮ := ContinuousLinearMap.id ℝ Vᗮ - C V W

theorem D_apply (x : Vᗮ) : D V W x = x - C V W x := rfl

/-- The signed block is itself a compression of the orthogonal gradient complement. -/
theorem D_apply_projection (x : Vᗮ) :
    D V W x = Vᗮ.orthogonalProjectionOnto (Wᗮ.starProjection x) := by
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rfl

theorem norm_D_apply_le (x : Vᗮ) : ‖D V W x‖ ≤ ‖x‖ := by
  rw [D_apply_projection]
  exact (Vᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (Wᗮ.norm_starProjection_apply_le x)

private theorem block_eq_zero_iff (Y : Submodule ℝ H) [Y.HasOrthogonalProjection] (x : Y) :
    block W Y Y x = 0 ↔ (x : H) ∈ Wᗮ := by
  constructor
  · intro hx
    have hi : inner ℝ (block W Y Y x) x = ‖W.starProjection x‖ ^ 2 := by
      change inner ℝ (Y.orthogonalProjectionOnto (W.starProjection x)) x = _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      exact W.re_inner_starProjection_eq_normSq x
    rw [hx, inner_zero_left] at hi
    exact W.starProjection_apply_eq_zero_iff.mp (norm_eq_zero.mp (by
      nlinarith only [hi, norm_nonneg (W.starProjection x)]))
  · intro hx
    change Y.orthogonalProjectionOnto (W.starProjection x) = 0
    rw [W.starProjection_apply_eq_zero_iff.mpr hx, map_zero]

/-- The exceptional exterior directions are precisely gradient and gradient-orthogonal,
respectively. An exterior vector already carries its membership in the trial complement. -/
theorem D_eq_zero_iff (x : Vᗮ) : D V W x = 0 ↔ (x : H) ∈ W := by
  rw [D_apply_projection]
  exact (block_eq_zero_iff Wᗮ Vᗮ x).trans (by rw [Submodule.orthogonal_orthogonal])

theorem D_eq_self_iff (x : Vᗮ) : D V W x = x ↔ (x : H) ∈ Wᗮ := by
  rw [D_apply, sub_eq_self]
  exact block_eq_zero_iff W Vᗮ x

private theorem inner_block (Y Z : Submodule ℝ H) [Y.HasOrthogonalProjection]
    [Z.HasOrthogonalProjection] (y : Y) (z : Z) :
    inner ℝ (block W Y Z y) z = inner ℝ y (block W Z Y z) := by
  change inner ℝ (Z.orthogonalProjectionOnto (W.starProjection y)) z =
    inner ℝ y (Y.orthogonalProjectionOnto (W.starProjection z))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, W.inner_starProjection_left_eq_right]

theorem T_isSymmetric : (T V W).toLinearMap.IsSymmetric := inner_block W V V

theorem inner_F_Fstar (u : V) (x : Vᗮ) :
    inner ℝ (F V W u) x = inner ℝ u (Fstar V W x) := inner_block W V Vᗮ u x

theorem adjoint_F [CompleteSpace V] [CompleteSpace ↥Vᗮ] :
    (F V W).adjoint = Fstar V W := by
  rw [(ContinuousLinearMap.eq_adjoint_iff (F V W) (Fstar V W)).mpr (inner_F_Fstar V W),
    ContinuousLinearMap.adjoint_adjoint]

theorem C_isSymmetric : (C V W).toLinearMap.IsSymmetric := inner_block W Vᗮ Vᗮ

theorem D_isSymmetric : (D V W).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (x - C V W x) y = inner ℝ x (y - C V W y)
  rw [inner_sub_left, inner_sub_right]
  exact congrArg (inner ℝ x y - ·) (C_isSymmetric V W x y)

/-- Split the intermediate projected vector into its trial and exterior components, then
use idempotence of the gradient projection. Each row of the block product uses this identity. -/
private theorem projected_split (Y : Submodule ℝ H) [Y.HasOrthogonalProjection] (z : H) :
    Y.orthogonalProjectionOnto (W.starProjection (V.starProjection (W.starProjection z))) +
        Y.orthogonalProjectionOnto (W.starProjection (Vᗮ.starProjection (W.starProjection z))) =
      Y.orthogonalProjectionOnto (W.starProjection z) := by
  rw [← map_add, ← map_add, V.starProjection_add_starProjection_orthogonal,
    W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem z)]

theorem Fstar_F (u : V) :
    Fstar V W (F V W u) = T V W u - T V W (T V W u) :=
  eq_sub_of_add_eq' (projected_split V W V u)

theorem D_F (u : V) : D V W (F V W u) = F V W (T V W u) :=
  sub_eq_of_eq_add (projected_split V W Vᗮ u).symm

theorem C_F (u : V) : C V W (F V W u) = F V W (u - T V W u) := by
  rw [map_sub]
  exact eq_sub_of_add_eq' (projected_split V W Vᗮ u)

theorem Fstar_D (x : Vᗮ) : Fstar V W (D V W x) = T V W (Fstar V W x) := by
  rw [D_apply, map_sub]
  exact sub_eq_of_eq_add (projected_split V W V x).symm

theorem F_Fstar (x : Vᗮ) :
    F V W (Fstar V W x) = D V W x - D V W (D V W x) := by
  calc
    _ = C V W x - C V W (C V W x) := eq_sub_of_add_eq (projected_split V W Vᗮ x)
    _ = _ := by simp only [D_apply, map_sub]; abel

/-- The off-diagonal block of an orthogonal projection has norm at most one half. -/
theorem norm_Fstar_le_half (x : Vᗮ) : ‖Fstar V W x‖ ≤ ‖x‖ / 2 := by
  have h : ‖Fstar V W x‖ ^ 2 = inner ℝ (D V W x) x - ‖D V W x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_F_Fstar, F_Fstar, inner_sub_left]
    exact congrArg (inner ℝ (D V W x) x - ·)
      ((D_isSymmetric V W (D V W x) x).trans (real_inner_self_eq_norm_sq _))
  have hs : ‖Fstar V W x‖ ^ 2 ≤ (‖x‖ / 2) ^ 2 := by
    nlinarith only [h, real_inner_le_norm (D V W x) x, sq_nonneg (‖D V W x‖ - ‖x‖ / 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

theorem F_mem_eigenspace {μ : ℝ} {u : V}
    (hu : u ∈ eigenspace (T V W).toLinearMap μ) :
    F V W u ∈ eigenspace (D V W).toLinearMap μ := by
  have he : T V W u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  exact Module.End.mem_eigenspace_iff.mpr <| (D_F V W u).trans (by rw [he, map_smul])

theorem Fstar_mem_eigenspace {μ : ℝ} {x : Vᗮ}
    (hx : x ∈ eigenspace (D V W).toLinearMap μ) :
    Fstar V W x ∈ eigenspace (T V W).toLinearMap μ := by
  have he : D V W x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  exact Module.End.mem_eigenspace_iff.mpr <| (Fstar_D V W x).symm.trans (by rw [he, map_smul])

theorem Fstar_F_eigen {μ : ℝ} {u : V} (hu : u ∈ eigenspace (T V W).toLinearMap μ) :
    Fstar V W (F V W u) = (μ * (1 - μ)) • u := by
  have he : T V W u = μ • u := Module.End.mem_eigenspace_iff.mp hu
  rw [Fstar_F, he, map_smul, he, smul_smul, ← sub_smul]
  congr 1
  ring

theorem F_Fstar_eigen {μ : ℝ} {x : Vᗮ} (hx : x ∈ eigenspace (D V W).toLinearMap μ) :
    F V W (Fstar V W x) = (μ * (1 - μ)) • x := by
  have he : D V W x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  rw [F_Fstar, he, map_smul, he, smul_smul, ← sub_smul]
  congr 1
  ring

theorem norm_F_sq_eigen {μ : ℝ} {u : V} (hu : u ∈ eigenspace (T V W).toLinearMap μ) :
    ‖F V W u‖ ^ 2 = μ * (1 - μ) * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_F_Fstar, Fstar_F_eigen V W hu, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- On an entire interior eigenspace the two off-diagonal blocks are mutual inverses
after scaling the reverse block by the reciprocal of the common quadratic weight. -/
def eigenspaceEquiv {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    eigenspace (T V W).toLinearMap μ ≃ₗ[ℝ] eigenspace (D V W).toLinearMap μ := by
  have hweight : μ * (1 - μ) ≠ 0 := (mul_pos hμ.1 (sub_pos.mpr hμ.2)).ne'
  exact
    { toFun := fun u => ⟨F V W u.val, F_mem_eigenspace V W u.property⟩
      invFun := fun x => ⟨(μ * (1 - μ))⁻¹ • Fstar V W x.val,
        Submodule.smul_mem _ _ (Fstar_mem_eigenspace V W x.property)⟩
      left_inv := fun u => Subtype.ext (by
        change (μ * (1 - μ))⁻¹ • Fstar V W (F V W u.val) = u.val
        rw [Fstar_F_eigen V W u.property, smul_smul, inv_mul_cancel₀ hweight, one_smul])
      right_inv := fun x => Subtype.ext (by
        change F V W ((μ * (1 - μ))⁻¹ • Fstar V W x.val) = x.val
        rw [map_smul, F_Fstar_eigen V W x.property, smul_smul, inv_mul_cancel₀ hweight, one_smul])
      map_add' := fun u v => Subtype.ext ((F V W).map_add u.val v.val)
      map_smul' := fun r u => Subtype.ext ((F V W).map_smul r u.val) }

theorem map_eigenspace {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    (eigenspace (T V W).toLinearMap μ).map (F V W).toLinearMap =
      eigenspace (D V W).toLinearMap μ := by
  refine le_antisymm (fun _ ⟨u, hu, h⟩ => h ▸ F_mem_eigenspace V W hu) ?_
  intro x hx
  obtain ⟨u, hu⟩ := (eigenspaceEquiv V W hμ).surjective ⟨x, hx⟩
  exact ⟨u.val, u.property, congrArg Subtype.val hu⟩

/-- The span of all eigenspaces with eigenvalue in the indicated set. -/
def eigenBand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) (B : Set ℝ) : Submodule ℝ X := ⨆ μ : B, eigenspace L.toLinearMap μ

/-- Any selection of interior eigenspaces transports exactly, including closed interval
endpoints, repeated eigenvalues, and the empty selection. -/
theorem map_eigenBand {B : Set ℝ} (hB : B ⊆ Set.Ioo 0 1) :
    (eigenBand (T V W) B).map (F V W).toLinearMap = eigenBand (D V W) B := by
  unfold eigenBand
  rw [Submodule.map_iSup]
  exact iSup_congr fun μ => map_eigenspace V W (hB μ.property)

/-- The closed span of the selected eigenspaces. -/
def closedEigenBand {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) (B : Set ℝ) : Submodule ℝ X := (eigenBand L B).topologicalClosure

/-- With a finite-dimensional trial space the exterior band is already closed in the
possibly infinite-dimensional exterior. The exact image requires no additional closure. -/
theorem map_closedEigenBand [FiniteDimensional ℝ V] {B : Set ℝ} (hB : B ⊆ Set.Ioo 0 1) :
    (closedEigenBand (T V W) B).map (F V W).toLinearMap = closedEigenBand (D V W) B := by
  unfold closedEigenBand
  rw [← map_eigenBand V W hB, (eigenBand (T V W) B).closed_of_finiteDimensional.submodule_topologicalClosure_eq]
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq.symm

theorem D_mem_range_F {x : Vᗮ} (hx : x ∈ (F V W).range) : D V W x ∈ (F V W).range := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨T V W u, (D_F V W u).symm⟩

theorem mem_range_F_orthogonal_iff (x : Vᗮ) :
    x ∈ (F V W).rangeᗮ ↔ Fstar V W x = 0 := by
  constructor
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← inner_F_Fstar V W]
    exact hx _ ⟨Fstar V W x, rfl⟩
  · rintro hx _ ⟨u, rfl⟩
    exact (inner_F_Fstar V W u x).trans (by rw [hx, inner_zero_right])

theorem Fstar_eq_zero_iff_D_sq (x : Vᗮ) :
    Fstar V W x = 0 ↔ D V W (D V W x) = D V W x := by
  constructor
  · intro hx
    exact (sub_eq_zero.mp ((F_Fstar V W x).symm.trans (by rw [hx, map_zero]))).symm
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← inner_F_Fstar V W, F_Fstar, hx, sub_self, inner_zero_left]

/-- On the orthogonal complement of the off-diagonal range, the signed exterior block
is idempotent. Each vector splits there as `x - D x` and `D x` at the two endpoints. -/
theorem range_F_orthogonal_eq :
    (F V W).rangeᗮ = eigenspace (D V W).toLinearMap 0 ⊔ eigenspace (D V W).toLinearMap 1 := by
  ext x
  rw [mem_range_F_orthogonal_iff, Fstar_eq_zero_iff_D_sq]
  constructor
  · intro hx
    refine Submodule.mem_sup.mpr ⟨x - D V W x, mem_eigenspace_iff.mpr ?_, D V W x,
      mem_eigenspace_iff.mpr ?_, sub_add_cancel _ _⟩
    · change D V W (x - D V W x) = _
      rw [map_sub, hx, sub_self, zero_smul]
    · rw [one_smul]
      exact hx
  · intro hx
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    have hzero : D V W z = 0 := (mem_eigenspace_iff.mp hz).trans (zero_smul ℝ z)
    have hone : D V W y = y := (mem_eigenspace_iff.mp hy).trans (one_smul ℝ y)
    rw [map_add, hzero, hone, zero_add, hone]

/-- No trial eigenvector on either exceptional branch contributes to the off-diagonal range. -/
theorem F_eq_zero_of_eigen_outside {μ : ℝ} {u : V}
    (hu : u ∈ eigenspace (T V W).toLinearMap μ) (hμ : μ ∉ Set.Ioo (0 : ℝ) 1) :
    F V W u = 0 := by
  have hw : μ * (1 - μ) ≤ 0 := by
    by_cases h : 0 < μ
    · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (not_lt.mp fun h' => hμ ⟨h, h'⟩))
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (by linarith)
  have hsq := (norm_F_sq_eigen V W hu).trans_le (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _))
  exact norm_eq_zero.mp (by nlinarith only [hsq, norm_nonneg (F V W u)])

/-- At each finite trial dimension the entire off-diagonal range is exactly the span of
the interior exterior eigenspaces. This uses the spectral theorem only on the trial space. -/
theorem range_F_eq_eigenBand [FiniteDimensional ℝ V] :
    (F V W).range = eigenBand (D V W) (Set.Ioo 0 1) := by
  have hT : (⨆ μ : ℝ, eigenspace (T V W).toLinearMap μ) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (T_isSymmetric V W).orthogonalComplement_iSup_eigenspaces_eq_bot
  refine le_antisymm ?_ ?_
  · rw [← Submodule.map_top, ← hT, Submodule.map_iSup]
    refine iSup_le fun μ x ⟨u, hu, hux⟩ => ?_
    subst x
    by_cases hμ : μ ∈ Set.Ioo (0 : ℝ) 1
    · exact (le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => eigenspace (D V W).toLinearMap t)
        ⟨μ, hμ⟩) (F_mem_eigenspace V W hu)
    · change F V W u ∈ _
      rw [F_eq_zero_of_eigen_outside V W hu hμ]
      exact Submodule.zero_mem _
  · rw [← map_eigenBand V W Set.Subset.rfl]
    exact LinearMap.map_le_range

/-- The finite interior eigenspace span and the two exceptional eigenspaces exhaust the
actual exterior space, even when the exterior itself is infinite-dimensional. -/
theorem interior_sup_endpoints_eq_top [FiniteDimensional ℝ V] :
    eigenBand (D V W) (Set.Ioo 0 1) ⊔
      (eigenspace (D V W).toLinearMap 0 ⊔ eigenspace (D V W).toLinearMap 1) = ⊤ := by
  rw [← range_F_eq_eigenBand, ← range_F_orthogonal_eq]
  exact (F V W).range.isCompl_orthogonal.sup_eq_top

/-- For finite trial dimension every real spectral point of the exterior operator is an
eigenvalue. Surjectivity of a non-eigenvalue shift uses the algebraic exhaustion above. -/
theorem mem_spectrum_D_iff [FiniteDimensional ℝ V] [CompleteSpace H] (μ : ℝ) :
    μ ∈ spectrum ℝ (D V W) ↔ HasEigenvalue (D V W).toLinearMap μ := by
  rw [ContinuousLinearMap.spectrum_eq]
  refine ⟨?_, HasEigenvalue.mem_spectrum⟩
  intro hs hbot
  let L := (D V W).toLinearMap
  let M : Module.End ℝ Vᗮ := algebraMap ℝ (Module.End ℝ Vᗮ) μ - L
  change eigenspace L μ = ⊥ at hbot
  have hk : M.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    have he : x ∈ eigenspace L μ := mem_eigenspace_iff.mpr (sub_eq_zero.mp hx).symm
    rwa [hbot, Submodule.mem_bot] at he
  have hr (ν : ℝ) : eigenspace L ν ≤ M.range := by
    by_cases hν : μ = ν
    · subst ν
      rw [hbot]
      exact bot_le
    · intro x hx
      refine ⟨(μ - ν)⁻¹ • x, ?_⟩
      rw [map_smul]
      change (μ - ν)⁻¹ • (μ • x - L x) = x
      rw [mem_eigenspace_iff.mp hx, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hν)]
  have htop : M.range = ⊤ := by
    apply top_unique
    rw [← interior_sup_endpoints_eq_top V W]
    exact sup_le (iSup_le fun t => hr t.val) (sup_le (hr 0) (hr 1))
  exact (spectrum.mem_iff.mp hs) ((Module.End.isUnit_iff M).mpr
    ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp htop⟩)

/-- The true spectra of the bounded trial and exterior compressions agree throughout
the open unit interval at each finite trial dimension. -/
theorem mem_spectrum_D_iff_mem_spectrum_T [FiniteDimensional ℝ V] [CompleteSpace H]
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    μ ∈ spectrum ℝ (D V W) ↔ μ ∈ spectrum ℝ (T V W) := by
  rw [mem_spectrum_D_iff, ContinuousLinearMap.spectrum_eq, ← hasEigenvalue_iff_mem_spectrum]
  simp only [hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot]
  exact (eigenspaceEquiv V W hμ).toEquiv.nontrivial_congr.symm

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SignedExterior
