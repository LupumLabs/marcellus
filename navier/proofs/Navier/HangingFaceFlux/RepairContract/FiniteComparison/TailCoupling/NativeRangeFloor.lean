import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.CompactKernel
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! Finite lower forms on the complete five-cell native quotient. The weighted transpose gives
coverage with all original rows, including dependencies among their columns. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix RectangularSweep.RT0Weak

/-- Rational generator of quotient coefficients in the physical diagonal mass. -/
def compactRangeMatrix (k : ℕ) : Matrix (Slot k) (Row k) ℚ :=
  fun s r => compactNativeMatrix k r s / slotMass s

private theorem compactRangeMatrix_mulVec (k : ℕ) (l : Row k → ℝ) :
    (compactRangeMatrix k).map (Rat.castHom ℝ) *ᵥ l =
      rangeField (fun s => (slotMass s : ℝ)) ((compactNativeMatrix k).map (Rat.castHom ℝ)) l := by
  funext s
  simp [compactRangeMatrix, rangeField, mulVec, dotProduct, Finset.sum_div, div_mul_eq_mul_div]

private theorem evaluate_mem_nativeQuotient_iff (k : ℕ) (x : Slot k → ℝ) :
    evaluate k x ∈ nativeQuotient k ↔
      InQuotient (fun s => (slotMass s : ℝ)) ((compactNativeMatrix k).map (Rat.castHom ℝ)) x := by
  refine ⟨fun hx y hy => ?_, fun hx => ⟨LinearMap.mem_range_self _ _, ?_⟩⟩
  · rw [← evaluate_inner]
    exact ((nativeSpace k).mem_orthogonal' _).mp hx.2 _
      ⟨LinearMap.mem_range_self _ _, (compactNativeMatrix_exact k y).mp hy⟩
  · apply ((nativeSpace k).mem_orthogonal' _).mpr
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    rw [evaluate_inner]
    exact hx y ((compactNativeMatrix_exact k y).mpr hy)

/-- The real span of the weighted native rows is the entire physical quotient. -/
theorem nativeQuotient_iff_compactRange (k : ℕ) (v : PatchField) :
    v ∈ nativeQuotient k ↔ ∃ l : Row k → ℝ,
      v = evaluate k ((compactRangeMatrix k).map (Rat.castHom ℝ) *ᵥ l) := by
  have hm (s : Slot k) : (slotMass s : ℝ) ≠ 0 := by exact_mod_cast (slotMass_pos s).ne'
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨l, hl⟩ := (inQuotient_iff_exists_multiplier _ hm _ x).mp
      ((evaluate_mem_nativeQuotient_iff k x).mp ⟨LinearMap.mem_range_self _ _, hx⟩)
    exact ⟨l, by rw [compactRangeMatrix_mulVec, hl]⟩
  · rintro ⟨l, rfl⟩
    rw [evaluate_mem_nativeQuotient_iff, compactRangeMatrix_mulVec]
    exact rangeField_mem _ hm _ l

noncomputable section

/-- A checked normal solve and shifted factor on all weighted rows bound the true weak energy.
The Gram entries and test inclusion refer to physical fields. The factors may have zero pivots
because the generating columns need only cover the quotient. -/
theorem native_floor_of_compact_range_factor (k : ℕ) {m f : Type*} [Fintype m] [Fintype f]
    [DecidableEq f] (grad : m → PatchField)
    [(Submodule.span ℝ (Set.range grad)).HasOrthogonalProjection]
    (hgrad : ∀ i, grad i ∈ weakKernelᗮ) (K : Matrix m m ℝ) (B : Matrix m (Slot k) ℝ)
    (Y : Matrix m (Row k) ℝ) (F : Matrix f (Row k) ℝ) (d : f → ℝ) (θ : ℝ)
    (hstiffness : ∀ i j, K i j = inner ℝ (grad i) (grad j))
    (hpair : ∀ i j, B i j = inner ℝ (grad i) (basisField j))
    (hsolve : K * Y = B * (compactRangeMatrix k).map (Rat.castHom ℝ))
    (hdiagonal : ∀ i, 0 ≤ d i)
    (hfactor : let R := (compactRangeMatrix k).map (Rat.castHom ℝ)
      (B * R)ᵀ * Y - θ • (Rᵀ * Matrix.diagonal (fun s => (slotMass s : ℝ)) * R) =
        Fᵀ * Matrix.diagonal d * F)
    {v : PatchField} (hv : v ∈ nativeQuotient k) :
    θ * ‖v‖ ^ 2 ≤ ‖weakKernelᗮ.starProjection v‖ ^ 2 := by
  let cert : GramCertificate (evaluate k).range (nativeSpace k) basisField grad θ (Row k) := {
    G := Matrix.diagonal (fun s => (slotMass s : ℝ))
    S := K
    B := B
    R := (compactRangeMatrix k).map (Rat.castHom ℝ)
    Y := Y
    mass := fun i j => by rw [basisField_gram, Matrix.diagonal_apply]
    stiffness := hstiffness
    coupling := hpair
    covers := fun v hv => (nativeQuotient_iff_compactRange k v).mp hv
    solves := hsolve
    comparison := hfactor ▸ posSemidef_of_diagonal_factor F d hdiagonal }
  let T := Submodule.span ℝ (Set.range grad)
  have hTW : T ≤ weakKernelᗮ := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgrad j)
  have hproj : T.starProjection (weakKernelᗮ.starProjection v) = T.starProjection v :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hTW) v
  exact (cert.detects hv).trans (hproj ▸ norm_sq_projection_le T (weakKernelᗮ.starProjection v))

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
