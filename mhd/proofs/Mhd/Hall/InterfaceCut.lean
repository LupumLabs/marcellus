import Mhd.Hall.InterfaceLocality
import Mhd.Hall.InterfaceReduction
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Native periodic Hall interface solve

The face coordinates carry the unweighted Euclidean norm. The common cell
volume cancels from the native work identity.
-/

namespace Mhd.InterfaceReduction.Native

open HallAdjoint (Triple dot)
open HallAdjoint.Periodic (pair)
open HallMidpoint NativeHallGuide
open scoped RealInnerProductSpace
noncomputable section

variable {Site ι : Type*} [Fintype Site]

abbrev Faces (Site : Type*) := PiLp 2 fun _ : Site => WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))

/-- Forget the Euclidean norm on the three components and sites. -/
def density : Faces Site ≃ₗ[ℝ] Density Site where
  toFun x q := ((x q).ofLp.1, (x q).ofLp.2.ofLp)
  invFun x := WithLp.toLp 2 fun q => WithLp.toLp 2 ((x q).1, WithLp.toLp 2 (x q).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem faces_inner (x y : Faces Site) : ⟪x, y⟫ = pair (density x) (density y) := by
  rw [PiLp.inner_apply, pair]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [WithLp.prod_inner_apply, Real.inner_apply, ← add_assoc]
  rfl

def lift (L : Module.End ℝ (Density Site)) : Module.End ℝ (Faces Site) :=
  density.symm.toLinearMap.comp (L.comp density.toLinearMap)

omit [Fintype Site] in
theorem density_lift (L : Module.End ℝ (Density Site)) (x : Faces Site) :
    density (lift L x) = L (density x) := density.apply_symm_apply _

variable (grid : Grid Site) (guide : Triple) (h : ℝ)

/-- The physical system and each homogeneous system use the same stencil. -/
def system (k : Site → ℝ) : Module.End ℝ (Faces Site) :=
  lift (guidePreconditioner grid k guide h)

theorem system_work (k : Site → ℝ) : UnitWork (system grid guide h k) := by
  intro x
  rw [← real_inner_self_eq_norm_sq, faces_inner, faces_inner, system, density_lift]
  apply mul_left_cancel₀ grid.volume_pos.ne'
  change metricPair grid (density x) (density x - (h / 2) • guideLinearRate grid k guide (density x)) =
    metricPair grid (density x) (density x)
  rw [metricPair_sub_right, metricPair_smul_right, guideLinearRate_work, mul_zero, sub_zero]

variable (label : Site → ι)

/-- Trace fields vanish on every row with a single label throughout its two-step cube. -/
def halo : Submodule ℝ (Faces Site) where
  carrier := {x | ∀ q, (∀ r, GuideNeighbor grid q r →
    ∀ p, GuideNeighbor grid r p → label p = label q) → density x q = 0}
  zero_mem' q _ := by rw [map_zero]; rfl
  add_mem' {x y} hx hy q hq := by rw [map_add, Pi.add_apply, hx q hq, hy q hq, add_zero]
  smul_mem' a x hx q hq := by rw [map_smul, Pi.smul_apply, hx q hq, smul_zero]

/-- Restricting to the interface drops precisely the coordinates forced to zero. -/
def haloEquiv : ↥(halo grid label) ≃ₗ[ℝ] Density ↥(interfaceSites grid label) where
  toFun x q := density x.val q.val
  invFun y := by
    classical
    refine ⟨density.symm (fun q => if hq : q ∈ interfaceSites grid label then y ⟨q, hq⟩ else 0), ?_⟩
    intro q hq
    rw [LinearEquiv.apply_symm_apply, dif_neg (notMem_interfaceSites.mpr hq)]
  left_inv x := by
    apply Subtype.ext
    apply density.injective
    rw [LinearEquiv.apply_symm_apply]
    funext q
    split
    · rfl
    · exact (x.property q (notMem_interfaceSites.mp ‹_›)).symm
  right_inv y := by
    funext q
    simp only [LinearEquiv.apply_symm_apply, dif_pos q.property]
  map_add' x y := by funext q; rw [Submodule.coe_add, map_add]; rfl
  map_smul' a x := by funext q; rw [Submodule.coe_smul_of_tower, map_smul]; rfl

theorem halo_finrank :
    Module.finrank ℝ ↥(halo grid label) = 3 * (interfaceSites grid label).card := by
  rw [(haloEquiv grid label).finrank_eq]
  unfold Density HallAdjoint.Periodic.Field
  rw [Module.finrank_pi_fintype]
  norm_num [Triple, Module.finrank_prod, Nat.mul_comm]

theorem halo_finrank_le :
    Module.finrank ℝ ↥(halo grid label) ≤ 375 * (interfaceAnchors grid label).card := by
  rw [halo_finrank]
  have h := interfaceSites_card_le grid label
  omega

variable [DecidableEq ι]

private theorem mask_symmetric (i : ι) (x y : Faces Site) :
    ⟪x, lift (materialMask label i) y⟫ = ⟪lift (materialMask label i) x, y⟫ := by
  rw [faces_inner, faces_inner, density_lift, density_lift, pair, pair]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : label q = i <;> simp [materialMask, hq, dot]

omit [Fintype Site] in
private theorem mask_idem (i : ι) (x : Faces Site) :
    lift (materialMask label i) (lift (materialMask label i) x) = lift (materialMask label i) x := by
  apply density.injective
  rw [density_lift, density_lift]
  funext q
  by_cases hq : label q = i <;> simp [materialMask, hq]

variable [Fintype ι] (value : ι → ℝ)

omit [Fintype Site] in
private theorem mask_total (x : Faces Site) : ∑ i, lift (materialMask label i) x = x := by
  apply density.injective
  rw [map_sum]
  funext q
  simp only [density_lift, Finset.sum_apply]
  change (∑ i, if label q = i then density x q else 0) = density x q
  simp

def materials : Materials ι (Faces Site) where
  P i := lift (materialMask label i)
  symmetric := mask_symmetric label
  idem := mask_idem label
  total := mask_total label
  B i := system grid guide h (fun _ => value i)
  work i := system_work grid guide h (fun _ => value i)

theorem homogeneousRows :
    HomogeneousRows (U := ↥(halo grid label)) (materials grid guide h label value)
      (system grid guide h (value ∘ label)) (halo grid label).subtypeₗᵢ := by
  intro i x
  rw [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype]
  intro q hq
  simp only [map_sub, Pi.sub_apply, materials, system, density_lift]
  exact sub_eq_zero.mpr (guidePreconditioner_materialMask grid guide h label value i (density x) q hq)

/-- The trace equation has a unique solution for every load and arbitrary signed coefficients. -/
theorem solve (f : Faces Site) :
    let A := system grid guide h (value ∘ label)
    let R := (materials grid guide h label value).cut
    let E : ↥(halo grid label) →ₗᵢ[ℝ] Faces Site := (halo grid label).subtypeₗᵢ
    ∃! y : halo grid label, trace A R E y = defect A R E f ∧
      guidePreconditioner grid (value ∘ label) guide h (density (R (f - E y))) = density f := by
  intro A R E
  have rows := homogeneousRows grid guide h label value
  have ht := rows.trace_bijective (system_work grid guide h (value ∘ label))
  obtain ⟨y, hy⟩ := ht.2 (defect A R E f)
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => ht.1 (hz.1.trans hy.symm)⟩
  rw [← density_lift]
  exact congrArg density ((rows.support.exact_iff f y).mpr hy)

/-- The true residual is the negative injected trace residual. -/
theorem residual (f : Faces Site) (y : halo grid label) :
    let A := system grid guide h (value ∘ label)
    let R := (materials grid guide h label value).cut
    let E : ↥(halo grid label) →ₗᵢ[ℝ] Faces Site := (halo grid label).subtypeₗᵢ
    f - A (R (f - E y)) = -E (defect A R E f - trace A R E y) :=
  (homogeneousRows grid guide h label value).support.residual f y

theorem residual_norm (f : Faces Site) (y : halo grid label) :
    let A := system grid guide h (value ∘ label)
    let R := (materials grid guide h label value).cut
    let E : ↥(halo grid label) →ₗᵢ[ℝ] Faces Site := (halo grid label).subtypeₗᵢ
    ‖f - A (R (f - E y))‖ = ‖defect A R E f - trace A R E y‖ :=
  (homogeneousRows grid guide h label value).support.residual_norm f y

/-- No trace condition number enters reconstruction error. -/
theorem physical_error (f : Faces Site) (y : halo grid label) :
    let A := system grid guide h (value ∘ label)
    let R := (materials grid guide h label value).cut
    let E : ↥(halo grid label) →ₗᵢ[ℝ] Faces Site := (halo grid label).subtypeₗᵢ
    ‖R (f - E y) - resolvent (system_work grid guide h (value ∘ label)) f‖ ≤
      ‖defect A R E f - trace A R E y‖ :=
  (homogeneousRows grid guide h label value).support.physical_error
    (system_work grid guide h (value ∘ label)) f y

end

end Mhd.InterfaceReduction.Native
