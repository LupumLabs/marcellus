import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A finite lower certificate on the native quotient with a declared resolved core removed.
Normal rows use physical pairings. A covered residual and conforming gradient tests are
required before a checked diagonal factor yields a floor. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling

open Matrix
open scoped Matrix

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n z c m p f : Type*} [Fintype n] [Fintype m] [Fintype p] [Fintype f]

/-- The two normal-row blocks respectively remove the native and resolved directions. -/
def residualCoordinates (A : Matrix z n ℝ) (C : Matrix c n ℝ) : Submodule ℝ (n → ℝ) :=
  LinearMap.ker A.mulVecLin ⊓ LinearMap.ker C.mulVecLin

private theorem orthogonal_span_iff_rows {i : Type*} (v : i → E) (w : n → E)
    (A : Matrix i n ℝ) (hA : ∀ j l, A j l = inner ℝ (v j) (w l)) (x : n → ℝ) :
    synthesis w x ∈ (Submodule.span ℝ (Set.range v))ᗮ ↔ A *ᵥ x = 0 := by
  have pair (j : i) : inner ℝ (v j) (synthesis w x) = (A *ᵥ x) j := by
    simp only [synthesis, Matrix.mulVec, dotProduct, inner_sum, real_inner_smul_right, hA, mul_comm]
  constructor
  · intro h
    funext j
    rw [← pair]
    exact (Submodule.mem_orthogonal _ _).mp h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h
    apply (Submodule.orthogonal_gc ℝ E _ _).mp _ (Submodule.mem_span_singleton_self _)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    change v j ∈ (ℝ ∙ synthesis w x)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, pair, h, Pi.zero_apply]

/-- Membership checks and a dimension lower bound on the submitted range certify coverage.
Repeated or dependent submitted columns are permitted. -/
theorem residualCoordinates_eq_range_of_rank (A : Matrix z n ℝ) (C : Matrix c n ℝ)
    (R : Matrix n p ℝ) (hnative : A * R = 0) (hcore : C * R = 0)
    (hsize : Module.finrank ℝ (residualCoordinates A C) ≤ R.rank) :
    residualCoordinates A C = LinearMap.range R.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_le ?_ hsize
  rintro _ ⟨x, rfl⟩
  change A.mulVecLin (R.mulVecLin x) = 0 ∧ C.mulVecLin (R.mulVecLin x) = 0
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hnative, hcore, Matrix.zero_mulVec,
    and_self]

/-- Exact row pairings identify the residual in the physical quotient. -/
theorem residual_synthesis_iff {V Z : Submodule ℝ E} (w : n → E) (native : z → E) (core : c → E)
    (hV : Submodule.span ℝ (Set.range w) = V) (hZ : Submodule.span ℝ (Set.range native) = Z)
    (A : Matrix z n ℝ) (C : Matrix c n ℝ)
    (hnative : ∀ j l, A j l = inner ℝ (native j) (w l))
    (hcore : ∀ j l, C j l = inner ℝ (core j) (w l)) (x : n → ℝ) :
    synthesis w x ∈ (V ⊓ (Submodule.span ℝ (Set.range core))ᗮ) ⊓ Zᗮ ↔
      x ∈ residualCoordinates A C := by
  have hm : synthesis w x ∈ V := hV ▸ synthesis_mem_span w x
  rw [Submodule.mem_inf, Submodule.mem_inf, and_iff_right hm, ← hZ,
    orthogonal_span_iff_rows core w C hcore, orthogonal_span_iff_rows native w A hnative]
  simp only [residualCoordinates, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact and_comm

/-- The submitted Gram solve and diagonal factor give a physical lower floor on every
native-orthogonal field orthogonal to the declared core. The two coverage equalities bind
the native rows and the residual generator range to the full spaces. -/
theorem residual_floor_of_checked_factor {V W : Submodule ℝ E} [W.HasOrthogonalProjection]
    [DecidableEq f] (w : n → E) (native : z → E) (core : c → E) (grad : m → E)
    [(Submodule.span ℝ (Set.range grad)).HasOrthogonalProjection]
    (hV : Submodule.span ℝ (Set.range w) = V)
    (hZ : Submodule.span ℝ (Set.range native) = V ⊓ Wᗮ)
    (hgrad : ∀ j, grad j ∈ W) (A : Matrix z n ℝ) (C : Matrix c n ℝ)
    (hnative : ∀ j l, A j l = inner ℝ (native j) (w l))
    (hcore : ∀ j l, C j l = inner ℝ (core j) (w l))
    (M : Matrix n n ℝ) (K : Matrix m m ℝ) (L : Matrix m n ℝ) (R : Matrix n p ℝ)
    (Y : Matrix m p ℝ) (θ : ℝ) (F : Matrix f p ℝ) (d : f → ℝ)
    (hmass : ∀ i j, M i j = inner ℝ (w i) (w j))
    (hstiffness : ∀ i j, K i j = inner ℝ (grad i) (grad j))
    (hpair : ∀ i j, L i j = inner ℝ (grad i) (w j))
    (hcovers : residualCoordinates A C = LinearMap.range R.mulVecLin)
    (hsolve : K * Y = L * R) (hdiagonal : ∀ i, 0 ≤ d i)
    (hfactor : (L * R)ᵀ * Y - θ • (Rᵀ * M * R) = Fᵀ * Matrix.diagonal d * F)
    {u : E} (hu : u ∈ (V ⊓ (Submodule.span ℝ (Set.range core))ᗮ) ⊓ (V ⊓ Wᗮ)ᗮ) :
    θ * ‖u‖ ^ 2 ≤ ‖W.starProjection u‖ ^ 2 := by
  let cert : GramCertificate (V ⊓ (Submodule.span ℝ (Set.range core))ᗮ) (V ⊓ Wᗮ) w grad θ p := {
    G := M
    S := K
    B := L
    R := R
    Y := Y
    mass := hmass
    stiffness := hstiffness
    coupling := hpair
    covers := by
      intro r hr
      have hv : r ∈ Submodule.span ℝ (Set.range w) := hV.symm ▸ hr.1.1
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
      have hcoords := (residual_synthesis_iff w native core hV hZ A C hnative hcore x).1 hr
      rw [hcovers] at hcoords
      obtain ⟨y, rfl⟩ := hcoords
      exact ⟨y, rfl⟩
    solves := hsolve
    comparison := hfactor ▸ posSemidef_of_diagonal_factor F d hdiagonal }
  let T := Submodule.span ℝ (Set.range grad)
  have hTW : T ≤ W := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgrad j)
  have hproj : T.starProjection (W.starProjection u) = T.starProjection u :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hTW) u
  exact (cert.detects hu).trans (hproj ▸ norm_sq_projection_le T (W.starProjection u))

/-- A strict negative direction of the test lower form can coexist with an exact physical floor. -/
theorem failed_test_floor_is_inconclusive :
    ‖(⊥ : Submodule ℝ ℝ).starProjection (1 : ℝ)‖ ^ 2 < (23/100 : ℝ) * ‖(1 : ℝ)‖ ^ 2 ∧
      (23/100 : ℝ) * ‖(1 : ℝ)‖ ^ 2 ≤ ‖(⊤ : Submodule ℝ ℝ).starProjection (1 : ℝ)‖ ^ 2 := by
  norm_num [Submodule.starProjection_top]

namespace ResidualControls

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private def normal : Space := EuclideanSpace.single 2 1
private def first : Space := !₂[1, 0, 1]
private def second : Space := !₂[0, 1, 1]
private abbrev weak : Submodule ℝ Space := (ℝ ∙ normal)ᗮ

private theorem inner_normal (u : Space) : inner ℝ normal u = u 2 := by
  simp [normal, EuclideanSpace.inner_single_left]

private theorem weak_energy (u : Space) : ‖weak.starProjection u‖ ^ 2 = ‖u‖ ^ 2 - (u 2) ^ 2 := by
  have h := (ℝ ∙ normal).norm_sq_eq_add_norm_sq_starProjection u
  rw [Submodule.starProjection_singleton, inner_normal, RCLike.ofReal_real_eq_id, id,
    norm_smul, show ‖normal‖ = 1 by simp [normal], mul_one, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- With physical mass `[[2,1],[1,2]]` and projected Gram `I`, both diagonal tests meet
the half floor and the projected coupling vanishes. The sum has quotient one third. -/
theorem off_diagonal_mass_needed :
    inner ℝ first second = 1 ∧
      inner ℝ (weak.starProjection first) (weak.starProjection second) = 0 ∧
      ‖weak.starProjection first‖ ^ 2 = (1/2 : ℝ) * ‖first‖ ^ 2 ∧
      ‖weak.starProjection second‖ ^ 2 = (1/2 : ℝ) * ‖second‖ ^ 2 ∧
      ‖weak.starProjection (first + second)‖ ^ 2 = (1/3 : ℝ) * ‖first + second‖ ^ 2 ∧
      ‖weak.starProjection (first + second)‖ ^ 2 < (1/2 : ℝ) * ‖first + second‖ ^ 2 := by
  have hpair : inner ℝ first second = 1 := by
    norm_num [first, second, PiLp.inner_apply, Fin.sum_univ_succ]
  have hfirst : ‖first‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [first, Fin.sum_univ_succ]
  have hsecond : ‖second‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [second, Fin.sum_univ_succ]
  have hsum : ‖first + second‖ ^ 2 = 6 := by
    rw [norm_add_sq_real, hfirst, hsecond, hpair]
    norm_num
  have hfirst2 : first 2 = 1 := rfl
  have hsecond2 : second 2 = 1 := rfl
  have hsum2 : (first + second) 2 = 2 := by
    change (1 : ℝ) + 1 = 2
    norm_num
  have hcross : inner ℝ (weak.starProjection first) (weak.starProjection second) = 0 := by
    rw [inner_projection_projection, Submodule.starProjection_orthogonal_val, inner_sub_left,
      Submodule.starProjection_singleton, inner_normal, RCLike.ofReal_real_eq_id, id,
      inner_smul_left, hpair, inner_normal, show ‖normal‖ = 1 by simp [normal]]
    norm_num [hfirst2, hsecond2]
  refine ⟨hpair, hcross, ?_⟩
  simp only [weak_energy, hfirst, hsecond, hsum, hfirst2, hsecond2, hsum2]
  norm_num

end ResidualControls

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
