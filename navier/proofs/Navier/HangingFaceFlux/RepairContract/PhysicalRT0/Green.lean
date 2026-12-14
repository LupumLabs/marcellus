import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Constraints
import Navier.HangingFaceFlux.RepairContract.TargetGap

/-! Physical weak equations, including cell loads and all outward boundary signs. -/

open Set MeasureTheory InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field box lo hi gradientField)
open FrozenTrace (Square gradient dot)
open FiniteComparison.SplitRT0 (horizontalComponent verticalComponent cellDivergence)

noncomputable section

def verticalTest (φ : ℂ → ℝ) (x : ℝ) (j : Fin 2) : ℝ :=
  ∫ y in lo j..hi j, φ ⟨x,y⟩
def horizontalTest (φ : ℂ → ℝ) (y : ℝ) (i : Fin 2) : ℝ :=
  ∫ x in lo i..hi i, φ ⟨x,y⟩

/-- The boundary work minus the volume source pairing for a specified frozen datum. -/
def weakWork (d : Data) (φ : ℂ → ℝ) : ℝ :=
  (∑ j, (verticalTest φ 1 j * d.east j - verticalTest φ 0 j * d.west j)) +
  (∑ i, (horizontalTest φ 1 i * d.north i - horizontalTest φ 0 i * d.south i)) -
  ∑ c, ∫ z in (box c).cell, φ z * d.source c

def ContinuousFeasible (d : Data) (v : Field) : Prop :=
  ∀ (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ), ⟪gradientField φ hφ, v⟫_ℝ = weakWork d φ

private theorem cell_green (u : Coeff) (i j : Fin 2) (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z in (box (i,j)).cell, dot (gradient φ z) (fluxPiece u (i,j) z)) =
      (verticalTest φ (hi i) j * horizontalComponent u i j 1 -
       verticalTest φ (lo i) j * horizontalComponent u i j (-1)) +
      (horizontalTest φ (hi j) i * verticalComponent u i j 1 -
       horizontalTest φ (lo j) i * verticalComponent u i j (-1)) -
      ∫ z in (box (i,j)).cell, φ z * cellDivergence u i j := by
  let t := fluxPiece u (i,j)
  let F := fun z => φ z • t z
  have ht : ContDiff ℝ 1 t := fluxPiece_smooth _ _
  have hs : ContDiff ℝ 1 F := hφ.smul ht
  have hGrad : Continuous (gradient φ) := by
    have h := hφ.continuous_fderiv (by norm_num)
    change Continuous (fun z => Complex.equivRealProdCLM.symm (fderiv ℝ φ z 1, fderiv ℝ φ z Complex.I))
    fun_prop
  have dotCont : Continuous (fun z => dot (gradient φ z) (fluxPiece u (i,j) z)) := by
    have h := (fluxPiece_smooth u (i,j)).continuous
    exact ((Complex.continuous_re.comp hGrad).mul (Complex.continuous_re.comp h)).add
      ((Complex.continuous_im.comp hGrad).mul (Complex.continuous_im.comp h))
  have ident (z : ℂ) : dot (gradient φ z) (t z) + φ z * cellDivergence u i j = planarDivergence F z := by
    rw [← physical_divergence u (i,j) z]
    change _ + φ z * planarDivergence t z = _
    simp only [F, planarDivergence, fderiv_fun_smul (hφ.differentiable one_ne_zero z)
      (ht.differentiable one_ne_zero z), dot, gradient, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have ord (k : Fin 2) : lo k ≤ hi k := by unfold hi; linarith
  have face := integral_planarDivergence_box (F := F) (ord i) (ord j) isOpen_univ (subset_univ _) hs.contDiffOn
  have vmul (x : ℝ) (v : ℝ) : (∫ y in lo j..hi j, φ ⟨x,y⟩*v) = verticalTest φ x j * v :=
    intervalIntegral.integral_mul_const _ _
  have hmul (y : ℝ) (v : ℝ) : (∫ x in lo i..hi i, φ ⟨x,y⟩*v) = horizontalTest φ y i * v :=
    intervalIntegral.integral_mul_const _ _
  apply eq_sub_of_add_eq
  rw [← integral_add (f := fun z => dot (gradient φ z) (t z)) (g := fun z => φ z * cellDivergence u i j)
    ((box (i,j)).integrable_cell dotCont.continuousOn)
    ((box (i,j)).integrable_cell (hφ.continuous.mul continuous_const).continuousOn)]
  simp_rw [ident]
  rw [setIntegral_congr_set (box (i,j)).cell_ae_closed]
  change (∫ z in Icc (lo i) (hi i) ×ℂ Icc (lo j) (hi j), planarDivergence F z) = _
  simpa only [F, t, Complex.smul_re, Complex.smul_im, smul_eq_mul, fluxPiece,
    centeredCoordinate_hi, centeredCoordinate_lo, vmul, hmul] using face

/-- Green's formula maps the actual coefficient constraints to their weak boundary
and source work. The four internal face terms cancel under the shared normal identities. -/
theorem admitted_green {d : Data} {u : Coeff} (h : Admits d u) : ContinuousFeasible d (fluxField u) := by
  intro φ hφ
  rw [gradientField, fluxField, TargetGap.inner_field, Fintype.sum_prod_type]
  simp only [weakWork, Fintype.sum_prod_type, Fin.sum_univ_two, cell_green u _ _ φ hφ,
    h.source, h.internalX, h.internalY, h.west, h.east, h.south, h.north]
  norm_num [lo, hi]
  ring

theorem continuous_relative {d : Data} {a : Coeff} (ha : Admits d a) (v : Field) :
    ContinuousFeasible d v ↔ v - fluxField a ∈ continuousSpace := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hv
    rintro _ ⟨φ,hφ,rfl⟩
    rw [inner_sub_right, hv, admitted_green ha, sub_self]
  · intro h φ hφ
    have hh := h _ (TargetGap.gradient_mem φ hφ)
    rw [inner_sub_right, admitted_green ha, sub_eq_zero] at hh
    exact hh

end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
