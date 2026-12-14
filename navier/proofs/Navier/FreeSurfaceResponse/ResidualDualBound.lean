import Navier.FreeSurfaceResponse.ResidualPath

/-! An explicit rational upper bound on the full physical W* norm. The
poloidal estimate is deliberately conservative and holds for every positive
wave number and depth. Square roots occur only in the Hilbert-space proof;
the evaluated squared charge uses the rational factors below. -/

namespace Navier.FreeSurfaceResponse.ResidualDualBound

open Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction ResidualPath
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def poloidalFactor (p : Parameters) (k : Frequency) : ℝ :=
  2*p.waveSquare k*p.physical.1.depth^3/p.physical.1.viscosity +
    p.waveSquare k^2*p.physical.1.depth^5/(2*p.physical.1.viscosity)

def transverseFactor (p : Parameters) (k : Frequency) : ℝ :=
  p.physical.1.depth/(p.physical.1.viscosity*p.waveSquare k)

theorem waveSquare_pos (p : Parameters) (k : Frequency) : 0 < p.waveSquare k := by
  rw [← p.waveNumber_sq k]
  exact sq_pos_of_pos (p.waveNumber_pos k)

theorem poloidalFactor_pos (p : Parameters) (k : Frequency) : 0 < poloidalFactor p k := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  dsimp [poloidalFactor]
  positivity

theorem transverseFactor_pos (p : Parameters) (k : Frequency) : 0 < transverseFactor p k := by
  exact div_pos p.physical.2.depth (mul_pos p.physical.2.viscosity (waveSquare_pos p k))

def poloidalEnergy (p : Parameters) (k : Frequency) (f : L2) : ℝ :=
  (4*p.physical.1.viscosity/p.physical.1.depth)*‖K f‖^2 +
    (p.physical.1.viscosity/(p.waveSquare k*p.physical.1.depth^3))*
      ‖f+(p.waveSquare k*p.physical.1.depth^2) • K (K f)‖^2

def transverseEnergy (p : Parameters) (k : Frequency) (g : L2) : ℝ :=
  (p.physical.1.viscosity*p.waveSquare k/p.physical.1.depth)*‖g‖^2 +
    (p.physical.1.viscosity*p.physical.1.depth*p.waveSquare k^2)*‖K g‖^2

theorem poloidalEnergy_nonnegative (p : Parameters) (k : Frequency) (f : L2) :
    0 ≤ poloidalEnergy p k f := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  dsimp [poloidalEnergy]
  positivity

theorem transverseEnergy_nonnegative (p : Parameters) (k : Frequency) (g : L2) :
    0 ≤ transverseEnergy p k g := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  dsimp [transverseEnergy]
  positivity

private theorem norm_add_square {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have bound := norm_add_le x y
  nlinarith [norm_nonneg (x+y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖-‖y‖)]

theorem primitive_coercive (a : ℝ) (f : L2) :
    ‖f‖^2 ≤ 2*‖f+a • K (K f)‖^2+2*a^2*‖K f‖^2 := by
  have cancel : f+a • K (K f)+ -(a • K (K f)) = f := by abel
  have bound := norm_add_square (f+a • K (K f)) (-(a • K (K f)))
  rw [cancel, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at bound
  have contraction := K_norm_sq (K f)
  nlinarith [sq_nonneg a, sq_nonneg ‖K f‖,
    mul_nonneg (sq_nonneg a) (show 0 ≤ ‖K f‖^2-‖K (K f)‖^2 by nlinarith)]

theorem poloidal_coercive (p : Parameters) (k : Frequency) (f : L2) :
    ‖f‖^2 ≤ poloidalFactor p k*poloidalEnergy p k f := by
  have bound := primitive_coercive (p.waveSquare k*p.physical.1.depth^2) f
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  have excess : poloidalFactor p k*poloidalEnergy p k f =
      2*‖f+(p.waveSquare k*p.physical.1.depth^2) • K (K f)‖^2 +
        2*(p.waveSquare k*p.physical.1.depth^2)^2*‖K f‖^2 +
        (8*p.waveSquare k*p.physical.1.depth^2)*‖K f‖^2 +
        (p.waveSquare k*p.physical.1.depth^2/2)*
          ‖f+(p.waveSquare k*p.physical.1.depth^2) • K (K f)‖^2 := by
    dsimp [poloidalFactor, poloidalEnergy]
    field_simp [h.ne', m.ne', l.ne']
    ring
  rw [excess]
  have extra1 : 0 ≤ (8*p.waveSquare k*p.physical.1.depth^2)*‖K f‖^2 := by positivity
  have extra2 : 0 ≤ (p.waveSquare k*p.physical.1.depth^2/2)*
      ‖f+(p.waveSquare k*p.physical.1.depth^2) • K (K f)‖^2 := by positivity
  linarith

theorem transverse_coercive (p : Parameters) (k : Frequency) (g : L2) :
    ‖g‖^2 ≤ transverseFactor p k*transverseEnergy p k g := by
  have h := p.physical.2.depth
  have m := p.physical.2.viscosity
  have l := waveSquare_pos p k
  have formula : transverseFactor p k*transverseEnergy p k g =
      ‖g‖^2+(p.physical.1.depth^2*p.waveSquare k)*‖K g‖^2 := by
    dsimp [transverseFactor, transverseEnergy]
    field_simp [h.ne', m.ne', l.ne']
  rw [formula]
  have extra : 0 ≤ (p.physical.1.depth^2*p.waveSquare k)*‖K g‖^2 := by positivity
  linarith

theorem primitiveTest_energy (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) :
    ‖primitiveTest p k f g‖^2 =
      ∑ phase, (poloidalEnergy p k (f phase)+transverseEnergy p k (g phase)) := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (modalVelocity p k _ _) (primitiveTest p k f g) = _
  rw [primitiveTest_strain]
  simp only [poloidalStrain, transverseStrain, poloidalEnergy, transverseEnergy,
    ofSecond_slope, ofSecond_second, ofSecond_value, real_inner_self_eq_norm_sq]

abbrev Component : Option Bool → Type
  | none => PhaseVector
  | some _ => PhaseL2

instance componentNormedAddCommGroup (i : Option Bool) : NormedAddCommGroup (Component i) := by
  cases i with
  | none => infer_instance
  | some b => cases b <;> infer_instance

instance componentInnerProductSpace (i : Option Bool) : InnerProductSpace ℝ (Component i) := by
  cases i with
  | none => infer_instance
  | some b => cases b <;> infer_instance

abbrev Bundle := PiLp 2 Component

def testBundle (p : Parameters) (k : Frequency) (f g : Fin 2 → L2) (xi : PhaseVector) : Bundle :=
  WithLp.toLp 2 (fun
    | none => Real.sqrt (p.restoring k) • xi
    | some false => (Real.sqrt (poloidalFactor p k))⁻¹ • WithLp.toLp 2 f
    | some true => (Real.sqrt (transverseFactor p k))⁻¹ • WithLp.toLp 2 g)

def representingBundle (p : Parameters) (k : Frequency) (fp ft : PhaseL2)
    (kap : PhaseVector) : Bundle :=
  WithLp.toLp 2 (fun
    | none => Real.sqrt (p.restoring k) • kap
    | some false => Real.sqrt (poloidalFactor p k) • fp
    | some true => Real.sqrt (transverseFactor p k) • ft)

def majorant (p : Parameters) (k : Frequency) (fp ft : PhaseL2) (kap : PhaseVector) : ℝ :=
  poloidalFactor p k*‖fp‖^2+transverseFactor p k*‖ft‖^2+p.restoring k*‖kap‖^2

theorem representingBundle_square (p : Parameters) (k : Frequency) (fp ft : PhaseL2)
    (kap : PhaseVector) : ‖representingBundle p k fp ft kap‖^2 = majorant p k fp ft kap := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_bool]
  dsimp only [representingBundle, Component, WithLp.toLp]
  simp only [
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (p.restoring_pos k).le,
    Real.sq_sqrt (poloidalFactor_pos p k).le, Real.sq_sqrt (transverseFactor_pos p k).le,
    majorant]
  ring

theorem bundle_pairing (p : Parameters) (k : Frequency) (fp ft : PhaseL2)
    (kap xi : PhaseVector) (f g : Fin 2 → L2) :
    inner ℝ (representingBundle p k fp ft kap) (testBundle p k f g xi) =
      inner ℝ fp (WithLp.toLp 2 f)+inner ℝ ft (WithLp.toLp 2 g)+
        p.restoring k*inner ℝ kap xi := by
  rw [PiLp.inner_apply, Fintype.sum_option, Fintype.sum_bool]
  dsimp only [representingBundle, testBundle, Component, WithLp.toLp]
  simp only [real_inner_smul_left, inner_smul_right]
  have hp := inv_mul_cancel₀ (Real.sqrt_pos.2 (poloidalFactor_pos p k)).ne'
  have ht := inv_mul_cancel₀ (Real.sqrt_pos.2 (transverseFactor_pos p k)).ne'
  have hk : Real.sqrt (p.restoring k)*Real.sqrt (p.restoring k) = p.restoring k := by
    rw [← pow_two, Real.sq_sqrt (p.restoring_pos k).le]
  simp only [← mul_assoc, hp, ht, hk, one_mul]
  ring

theorem testBundle_square (p : Parameters) (k : Frequency) (f g : Fin 2 → L2)
    (xi : PhaseVector) : ‖testBundle p k f g xi‖^2 =
      ‖(WithLp.toLp 2 f : PhaseL2)‖^2/poloidalFactor p k +
        ‖(WithLp.toLp 2 g : PhaseL2)‖^2/transverseFactor p k+p.restoring k*‖xi‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_bool]
  dsimp only [testBundle, Component, WithLp.toLp]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt (p.restoring_pos k).le, Real.sq_sqrt (poloidalFactor_pos p k).le,
    Real.sq_sqrt (transverseFactor_pos p k).le]
  ring

theorem phase_poloidal_coercive (p : Parameters) (k : Frequency) (f : Fin 2 → L2) :
    ‖(WithLp.toLp 2 f : PhaseL2)‖^2 ≤ poloidalFactor p k*∑ phase, poloidalEnergy p k (f phase) := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum (fun phase _ => poloidal_coercive p k (f phase))

theorem phase_transverse_coercive (p : Parameters) (k : Frequency) (g : Fin 2 → L2) :
    ‖(WithLp.toLp 2 g : PhaseL2)‖^2 ≤ transverseFactor p k*∑ phase, transverseEnergy p k (g phase) := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum (fun phase _ => transverse_coercive p k (g phase))

theorem testBundle_norm_le (p : Parameters) (k : Frequency) (f g : Fin 2 → L2)
    (xi : PhaseVector) :
    ‖testBundle p k f g xi‖ ≤ ‖encodeForm p.semanticPoint k (primitiveTest p k f g) xi‖ := by
  have hf : ‖(WithLp.toLp 2 f : PhaseL2)‖^2/poloidalFactor p k ≤
      ∑ phase, poloidalEnergy p k (f phase) := by
    apply (div_le_iff₀ (poloidalFactor_pos p k)).2
    simpa only [mul_comm] using phase_poloidal_coercive p k f
  have hg : ‖(WithLp.toLp 2 g : PhaseL2)‖^2/transverseFactor p k ≤
      ∑ phase, transverseEnergy p k (g phase) := by
    apply (div_le_iff₀ (transverseFactor_pos p k)).2
    simpa only [mul_comm] using phase_transverse_coercive p k g
  have norm_formula := encodeForm_norm_sq p.semanticPoint k (primitiveTest p k f g) xi
  rw [primitiveTest_energy, p.coefficient_adapter k |>.2.2.2.2.2,
    Finset.sum_add_distrib] at norm_formula
  have square := testBundle_square p k f g xi
  nlinarith [norm_nonneg (testBundle p k f g xi),
    norm_nonneg (encodeForm p.semanticPoint k (primitiveTest p k f g) xi)]

/-- This covers the entire original W. Actual physical equations discharge
`representation` via the adjoint/trace theorem, including polynomial sums. -/
theorem norm_le_of_representation (p : Parameters) (k : Frequency)
    (residual : StrongDual ℝ (W p.semanticPoint k)) (fp ft : PhaseL2) (kap : PhaseVector)
    (representation : ∀ (f g : Fin 2 → L2) (xi : PhaseVector),
      residual (encodeForm p.semanticPoint k (primitiveTest p k f g) xi) =
        inner ℝ fp (WithLp.toLp 2 f)+inner ℝ ft (WithLp.toLp 2 g)+
          p.restoring k*inner ℝ kap xi) :
    ‖residual‖ ≤ ‖representingBundle p k fp ft kap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro test
  obtain ⟨f, g, hv⟩ := primitiveTest_surjective p k (formVelocity p.semanticPoint k test)
  let xi := formPhysicalHeight p.semanticPoint k test
  have all : encodeForm p.semanticPoint k (primitiveTest p k f g) xi = test := by
    rw [hv]
    exact encodeForm_decode p.semanticPoint k test
  rw [← all, representation, ← bundle_pairing]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (testBundle_norm_le p k f g xi) (norm_nonneg _))

theorem norm_square_le_of_representation (p : Parameters) (k : Frequency)
    (residual : StrongDual ℝ (W p.semanticPoint k)) (fp ft : PhaseL2) (kap : PhaseVector)
    (representation : ∀ (f g : Fin 2 → L2) (xi : PhaseVector),
      residual (encodeForm p.semanticPoint k (primitiveTest p k f g) xi) =
        inner ℝ fp (WithLp.toLp 2 f)+inner ℝ ft (WithLp.toLp 2 g)+
          p.restoring k*inner ℝ kap xi) :
    ‖residual‖^2 ≤ majorant p k fp ft kap := by
  rw [← representingBundle_square]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_of_representation p k residual fp ft kap representation) 2

/-- Operator norm on the full original space, with no finite Gram inverse. -/
theorem full_norm_le_bundle (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (heightRate eta : PhaseVector)
    (load : OriginalLoad.Load) :
    ‖fullResidual p.semanticPoint k
      (encodeState p.semanticPoint k (inclusion p.semanticPoint k
        (modalVelocity p k rate potentialRate)) heightRate)
      (encodeForm p.semanticPoint k (modalVelocity p k w potential) eta)
      (OriginalLoad.physical p k load)‖ ≤
      ‖representingBundle p k (poloidalFields p k w rate eta load)
        (transverseFields p k potential potentialRate load) (kinematic w heightRate)‖ := by
  exact norm_le_of_representation p k _ _ _ _
    (fun f g xi => full_representation p k w potential rate potentialRate heightRate eta xi load f g)

/-- The squared rational majorant contains exactly one K‖κ‖² term. -/
theorem full_norm_square_le (p : Parameters) (k : Frequency)
    (w potential rate potentialRate : Fin 2 → Profile) (heightRate eta : PhaseVector)
    (load : OriginalLoad.Load) :
    ‖fullResidual p.semanticPoint k
      (encodeState p.semanticPoint k (inclusion p.semanticPoint k
        (modalVelocity p k rate potentialRate)) heightRate)
      (encodeForm p.semanticPoint k (modalVelocity p k w potential) eta)
      (OriginalLoad.physical p k load)‖^2 ≤
      majorant p k (poloidalFields p k w rate eta load)
        (transverseFields p k potential potentialRate load) (kinematic w heightRate) := by
  rw [← representingBundle_square]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (full_norm_le_bundle p k w potential rate potentialRate heightRate eta load) 2

end
end Navier.FreeSurfaceResponse.ResidualDualBound
