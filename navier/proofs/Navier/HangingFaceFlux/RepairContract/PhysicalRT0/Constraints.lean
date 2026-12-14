import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.Basis
import Navier.HangingFaceFlux.RepairContract.TargetGap

/-! Physical source and coordinate-normal data of a piecewise RT₀ repair. -/

open Set MeasureTheory InnerProductSpace
open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRT0

open TargetGap (Child Field box lo hi)
open FiniteComparison (synthesis)
open FiniteComparison.SplitRT0 (horizontalComponent verticalComponent cellDivergence coefficientIndex Homogeneous homogeneousSpace)

noncomputable section

abbrev Coeff := Fin 16 → ℝ

/-- The source is constant on each cell and each prescribed coordinate normal is
constant on its exterior half-edge. The outward normal uses a minus sign on west and south. -/
structure Data where
  source : Child → ℝ
  west : Fin 2 → ℝ
  east : Fin 2 → ℝ
  south : Fin 2 → ℝ
  north : Fin 2 → ℝ

/-- Exact source and exterior data with matching normal components at both internal cuts. -/
structure Admits (d : Data) (u : Coeff) : Prop where
  source : ∀ i j, cellDivergence u i j = d.source (i,j)
  internalX : ∀ j, horizontalComponent u 0 j 1 = horizontalComponent u 1 j (-1)
  internalY : ∀ i, verticalComponent u i 0 1 = verticalComponent u i 1 (-1)
  west : ∀ j, horizontalComponent u 0 j (-1) = d.west j
  east : ∀ j, horizontalComponent u 1 j 1 = d.east j
  south : ∀ i, verticalComponent u i 0 (-1) = d.south i
  north : ∀ i, verticalComponent u i 1 1 = d.north i

/-- Classical physical divergence, with the derivative `4` from the centered coordinate. -/
theorem physical_divergence (u : Coeff) (c : Child) (z : ℂ) :
    planarDivergence (fluxPiece u c) z = cellDivergence u c.1 c.2 := by
  have dx := (((Complex.reCLM.hasFDerivAt (x := z)).sub_const (lo c.1)).const_mul 2).const_mul 2
  have dy := (((Complex.imCLM.hasFDerivAt (x := z)).sub_const (lo c.2)).const_mul 2).const_mul 2
  have hx := (((dx.sub_const 1).mul_const (u (coefficientIndex c.1 c.2 1))).const_add
    (u (coefficientIndex c.1 c.2 0)))
  have hy := (((dy.sub_const 1).mul_const (u (coefficientIndex c.1 c.2 3))).const_add
    (u (coefficientIndex c.1 c.2 2)))
  have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z (hx.prodMk hy)
  change HasFDerivAt (fluxPiece u c) _ z at hd
  simp [planarDivergence, hd.fderiv, cellDivergence, ContinuousLinearMap.comp_apply, smul_apply,
    smul_eq_mul]
  ring

/-- All vertical faces are tested pointwise with no sampling in the tangential direction. -/
theorem x_faces (u : Coeff) (c : Child) (y : ℝ) :
    (fluxPiece u c ⟨lo c.1,y⟩).re = horizontalComponent u c.1 c.2 (-1) ∧
    (fluxPiece u c ⟨hi c.1,y⟩).re = horizontalComponent u c.1 c.2 1 := by simp [fluxPiece]

/-- All horizontal faces are tested pointwise with no sampling in the tangential direction. -/
theorem y_faces (u : Coeff) (c : Child) (x : ℝ) :
    (fluxPiece u c ⟨x,lo c.2⟩).im = verticalComponent u c.1 c.2 (-1) ∧
    (fluxPiece u c ⟨x,hi c.2⟩).im = verticalComponent u c.1 c.2 1 := by simp [fluxPiece]

private theorem bounds_half (i : Fin 2) : lo i ≤ hi i := by unfold hi; linarith
private theorem lower0 : lo 0 = 0 := by norm_num [lo]
private theorem upper0 : hi 0 = 1/2 := by norm_num [lo, hi]
private theorem lower1 : lo 1 = 1/2 := by norm_num [lo]
private theorem upper1 : hi 1 = 1 := by norm_num [lo, hi]

/-- The Gram kernel constraints are equivalent to classical divergence zero,
common normals at every point of each shared segment, and every frozen normal zero. -/
theorem homogeneous_iff_frozen (u : Coeff) :
    Homogeneous u ↔ TargetGap.Frozen (fluxPiece u) (fun _ => 0) := by
  have x0 (j : Fin 2) (y : ℝ) := x_faces u (0,j) y
  have x1 (j : Fin 2) (y : ℝ) := x_faces u (1,j) y
  have y0 (i : Fin 2) (x : ℝ) := y_faces u (i,0) x
  have y1 (i : Fin 2) (x : ℝ) := y_faces u (i,1) x
  simp only [lower0, upper0, lower1, upper1] at x0 x1 y0 y1
  constructor
  · intro h
    exact {
      smooth := fluxPiece_smooth u
      div_zero := fun c z _ => (physical_divergence u c z).trans (h.divergence _ _)
      vertical := fun j y _ => (x0 j y).2.trans ((h.internalX j).trans (x1 j y).1.symm)
      horizontal := fun i x _ => (y0 i x).2.trans ((h.internalY i).trans (y1 i x).1.symm)
      west := fun j y _ => (x0 j y).1.trans (h.west j)
      east := fun j y _ => (x1 j y).2.trans (h.east j)
      south := fun i x _ => (y0 i x).1.trans (h.south i)
      north := fun i x _ => (y1 i x).2.trans (h.north i) }
  · intro h
    have atLo (i : Fin 2) : lo i ∈ Icc (lo i) (hi i) := ⟨le_rfl, bounds_half i⟩
    constructor
    · intro i j
      let z : ℂ := ⟨lo i+1/4,lo j+1/4⟩
      have hm : z ∈ (box (i,j)).interior := by
        change (lo i < lo i+1/4 ∧ lo i+1/4 < lo i+1/2) ∧ lo j < lo j+1/4 ∧ lo j+1/4 < lo j+1/2
        constructor <;> constructor <;> linarith
      exact (physical_divergence u (i,j) z).symm.trans (h.div_zero _ hm)
    · exact fun j => (x0 j _).2.symm.trans ((h.vertical j _ (atLo j)).trans (x1 j _).1)
    · exact fun i => (y0 i _).2.symm.trans ((h.horizontal i _ (atLo i)).trans (y1 i _).1)
    · exact fun j => (x0 j _).1.symm.trans (h.west j _ (atLo j))
    · exact fun j => (x1 j _).2.symm.trans (h.east j _ (atLo j))
    · exact fun i => (y0 i _).1.symm.trans (h.south i _ (atLo i))
    · exact fun i => (y1 i _).2.symm.trans (h.north i _ (atLo i))

theorem physical_kernel (u : Coeff) : FiniteComparison.SplitRT0.realMatrix FiniteComparison.SplitRT0.B *ᵥ u = 0 ↔
    TargetGap.Frozen (fluxPiece u) (fun _ => 0) :=
  (FiniteComparison.SplitRT0.coupling_zero_iff_homogeneous u).trans (homogeneous_iff_frozen u)

theorem x_sub (u a : Coeff) (i j : Fin 2) (t : ℝ) :
    horizontalComponent (u-a) i j t = horizontalComponent u i j t - horizontalComponent a i j t := by
  simp only [horizontalComponent, Pi.sub_apply]; ring
theorem y_sub (u a : Coeff) (i j : Fin 2) (t : ℝ) :
    verticalComponent (u-a) i j t = verticalComponent u i j t - verticalComponent a i j t := by
  simp only [verticalComponent, Pi.sub_apply]; ring
theorem div_sub (u a : Coeff) (i j : Fin 2) :
    cellDivergence (u-a) i j = cellDivergence u i j - cellDivergence a i j := by
  simp only [cellDivergence, Pi.sub_apply]; ring

theorem admits_iff_relative {d : Data} {a : Coeff} (ha : Admits d a) (u : Coeff) :
    Admits d u ↔ Homogeneous (u-a) := by
  constructor
  · intro h
    constructor
    · intro i j; rw [div_sub, h.source, ha.source, sub_self]
    · intro j; rw [x_sub, x_sub, h.internalX, ha.internalX]
    · intro i; rw [y_sub, y_sub, h.internalY, ha.internalY]
    · intro j; rw [x_sub, h.west, ha.west, sub_self]
    · intro j; rw [x_sub, h.east, ha.east, sub_self]
    · intro i; rw [y_sub, h.south, ha.south, sub_self]
    · intro i; rw [y_sub, h.north, ha.north, sub_self]
  · intro h
    constructor
    · intro i j; have hh := h.divergence i j; rwa [div_sub, ha.source, sub_eq_zero] at hh
    · intro j; have hh := h.internalX j; rwa [x_sub, x_sub, ha.internalX, sub_left_inj] at hh
    · intro i; have hh := h.internalY i; rwa [y_sub, y_sub, ha.internalY, sub_left_inj] at hh
    · intro j; have hh := h.west j; rwa [x_sub, ha.west, sub_eq_zero] at hh
    · intro j; have hh := h.east j; rwa [x_sub, ha.east, sub_eq_zero] at hh
    · intro i; have hh := h.south i; rwa [y_sub, ha.south, sub_eq_zero] at hh
    · intro i; have hh := h.north i; rwa [y_sub, ha.north, sub_eq_zero] at hh

/-- The continuous homogeneous class tests every globally C¹ potential. -/
abbrev continuousSpace : Submodule ℝ Field := TargetGap.conformingGradientsᗮ
abbrev discreteSpace : Submodule ℝ Field := homogeneousSpace fluxBasis
abbrev brokenSpace : Submodule ℝ Field := FiniteComparison.SplitRT0.brokenSpace fluxBasis

theorem nested : discreteSpace ≤ continuousSpace := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := (FiniteComparison.SplitRT0.mem_homogeneousSpace_iff _ _).1 hv
  rw [synthesis_fluxBasis, Submodule.mem_orthogonal]
  rintro _ ⟨φ, hφ, rfl⟩
  simpa [TargetGap.boundaryWork, fluxField] using TargetGap.frozen_green ((homogeneous_iff_frozen u).1 hu) φ hφ

def DiscreteFeasible (d : Data) (v : Field) : Prop := ∃ u, Admits d u ∧ v = fluxField u

theorem flux_sub (u a : Coeff) : fluxField (u-a) = fluxField u - fluxField a := by
  simp only [← synthesis_fluxBasis]
  exact (Fintype.linearCombination ℝ fluxBasis).map_sub u a

theorem discrete_relative {d : Data} {a : Coeff} (ha : Admits d a) (v : Field) :
    DiscreteFeasible d v ↔ v - fluxField a ∈ discreteSpace := by
  rw [FiniteComparison.SplitRT0.mem_homogeneousSpace_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u-a, (admits_iff_relative ha u).1 hu, by rw [synthesis_fluxBasis, flux_sub]⟩
  · rintro ⟨u,hu,hv⟩
    refine ⟨u+a, (admits_iff_relative ha _).2 (by simpa using hu), ?_⟩
    rw [synthesis_fluxBasis] at hv
    have := flux_sub (u+a) a
    rw [add_sub_cancel_right] at this
    exact sub_left_inj.mp (hv.trans this)

end
end Navier.HangingFaceFlux.RepairContract.PhysicalRT0
