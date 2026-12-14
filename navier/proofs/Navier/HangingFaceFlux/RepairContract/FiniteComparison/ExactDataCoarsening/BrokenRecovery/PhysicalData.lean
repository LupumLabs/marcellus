import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Evaluation

/-! Polynomial flux pieces in the physical L² product of the four half-squares.
The retained data consist of the divergence on each child and the signed outward
normal on each boundary half-edge. Internal normal matching defines the admitted space. -/

open Polynomial MeasureTheory Set
open scoped Polynomial.Bivariate

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.PhysicalData

open TargetGap (Child box lo hi)
open PolynomialCauchy (Flux derivativeX scalarEval scalarEval_partials eq_zero_of_scalarEval)

noncomputable section

abbrev Pieces := Child → (ℝ[X][Y] × ℝ[X][Y])

def toFlux (p : Pieces) (c : Child) : Flux := ⟨(p c).1, (p c).2⟩

private theorem piece_ae (p : Pieces) (c : Child) :
    ((PolynomialCauchy.fluxField (toFlux p) c) : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell]
      (toFlux p c).eval := TargetGap.field_ae _ _ c

/-- Evaluate both polynomial components in physical coordinates on their own half-square. -/
def physicalField : Pieces →ₗ[ℝ] TargetGap.Field where
  toFun p := PolynomialCauchy.fluxField (toFlux p)
  map_add' p q := by
    apply PiLp.ext
    intro c
    apply Lp.ext
    filter_upwards [piece_ae (p+q) c, piece_ae p c, piece_ae q c,
      Lp.coeFn_add (PolynomialCauchy.fluxField (toFlux p) c)
        (PolynomialCauchy.fluxField (toFlux q) c)] with z hs hp hq ha
    rw [hs, PiLp.add_apply, ha, Pi.add_apply, hp, hq]
    apply Complex.ext <;> simp [toFlux, Flux.eval, scalarEval]
  map_smul' r p := by
    apply PiLp.ext
    intro c
    apply Lp.ext
    filter_upwards [piece_ae (r • p) c, piece_ae p c,
      Lp.coeFn_smul r (PolynomialCauchy.fluxField (toFlux p) c)] with z hs hp hr
    rw [hs, PiLp.smul_apply, RingHom.id_apply, hr, Pi.smul_apply, hp]
    apply Complex.ext <;> simp [toFlux, Flux.eval, scalarEval]

/-- A polynomial field vanishing almost everywhere on its physical child vanishes
on the open child by continuity, and the open rectangle determines its coefficients. -/
theorem physicalField_injective : Function.Injective physicalField := by
  apply (injective_iff_map_eq_zero _).2
  intro p h
  funext c
  have hc : PolynomialCauchy.fluxField (toFlux p) c = 0 :=
    congrArg (fun v : TargetGap.Field => v c) h
  have he := (piece_ae p c).symm
  rw [hc] at he
  have ha := he.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume.restrict (box c).cell))
  rw [Measure.restrict_congr_set (box c).cell_ae_interior] at ha
  have hp := Measure.eqOn_open_of_ae_eq ha (isOpen_Ioo.reProdIm isOpen_Ioo)
    ((toFlux p c).eval_smooth 1).continuous.continuousOn continuous_zero.continuousOn
  apply Prod.ext
  · exact eq_zero_of_scalarEval (box c) fun z hz => congrArg Complex.re (hp hz)
  · exact eq_zero_of_scalarEval (box c) fun z hz => congrArg Complex.im (hp hz)

/-- The arc parameter is restricted to the entire closed half-edge. -/
abbrev HalfTrace := (j : Fin 2) → Icc (lo j) (hi j) → ℝ

/-- Equal signed-coordinate normal components on the two halves of each interior seam. -/
def conforming : Submodule ℝ Pieces where
  carrier := {p |
    (∀ j (y : Icc (lo j) (hi j)),
      scalarEval (p (0,j)).1 ⟨1/2,y⟩ = scalarEval (p (1,j)).1 ⟨1/2,y⟩) ∧
    (∀ i (x : Icc (lo i) (hi i)),
      scalarEval (p (i,0)).2 ⟨x,1/2⟩ = scalarEval (p (i,1)).2 ⟨x,1/2⟩)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' {p q} hp hq := by
    constructor
    · intro j y
      exact (evalEval_add ..).trans (((congrArg₂ (·+·) (hp.1 j y) (hq.1 j y))).trans
        (evalEval_add ..).symm)
    · intro i x
      exact (evalEval_add ..).trans (((congrArg₂ (·+·) (hp.2 i x) (hq.2 i x))).trans
        (evalEval_add ..).symm)
  smul_mem' r p hp := by
    constructor
    · intro j y
      exact (evalEval_smul ..).trans ((congrArg (r • ·) (hp.1 j y)).trans (evalEval_smul ..).symm)
    · intro i x
      exact (evalEval_smul ..).trans ((congrArg (r • ·) (hp.2 i x)).trans (evalEval_smul ..).symm)

inductive Side | west | east | south | north

/-- Four divergence polynomials and four pairs of complete outward normal traces. -/
abbrev Data := (Child → ℝ[X][Y]) × (Side → HalfTrace)

def signedTrace (p : Pieces) : Side → HalfTrace
  | .west, j, y => -scalarEval (p (0,j)).1 ⟨0,y⟩
  | .east, j, y => scalarEval (p (1,j)).1 ⟨1,y⟩
  | .south, i, x => -scalarEval (p (i,0)).2 ⟨x,0⟩
  | .north, i, x => scalarEval (p (i,1)).2 ⟨x,1⟩

def retainedData : Pieces →ₗ[ℝ] Data where
  toFun p := ⟨fun c => (toFlux p c).divergence, signedTrace p⟩
  map_add' p q := by
    apply Prod.ext
    · funext c
      simp [toFlux, Flux.divergence, derivativeX, add_add_add_comm]
    · funext side i t
      cases side <;> simp [signedTrace, scalarEval, add_comm]
  map_smul' r p := by
    apply Prod.ext
    · funext c
      change derivativeX (r • (p c).1) + derivative (r • (p c).2) =
        r • (derivativeX (p c).1 + derivative (p c).2)
      rw [derivative_smul, smul_add]
      congr 1
      apply Polynomial.ext
      intro j
      rw [PolynomialCauchy.coeff_derivativeX, coeff_smul, coeff_smul,
        PolynomialCauchy.coeff_derivativeX, derivative_smul]
    · funext side i t
      cases side <;> simp [signedTrace, scalarEval]

/-- The stored bivariate divergence is the classical divergence of the physical polynomial. -/
theorem eval_divergence (p : Flux) (z : ℂ) :
    planarDivergence p.eval z = scalarEval p.divergence z := by
  have hd := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z
    ((((PolynomialCauchy.scalarEval_smooth p.x 1).differentiable one_ne_zero z).hasFDerivAt).prodMk
      (((PolynomialCauchy.scalarEval_smooth p.y 1).differentiable one_ne_zero z).hasFDerivAt))
  change HasFDerivAt p.eval _ z at hd
  simp [planarDivergence, hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    (scalarEval_partials p.x z).1, (scalarEval_partials p.y z).2, Flux.divergence, scalarEval]

/-- Vanishing retained polynomials and boundary traces, together with matching
internal normals, give the physical homogeneous data needed by Green's formula. -/
theorem frozen_of_data_zero {p : Pieces} (hmatches : p ∈ conforming) (hzero : retainedData p = 0) :
    TargetGap.Frozen (fun c => (toFlux p c).eval) (fun _ => 0) := by
  have hd (c : Child) : (toFlux p c).divergence = 0 :=
    congrArg (fun d : Data => d.1 c) hzero
  have ht (s : Side) (i : Fin 2) (u : Icc (lo i) (hi i)) : signedTrace p s i u = 0 :=
    congrArg (fun d : Data => d.2 s i u) hzero
  refine ⟨fun c => (toFlux p c).eval_smooth 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c z _
    simp [eval_divergence, hd, scalarEval]
  · intro j y hy
    exact hmatches.1 j ⟨y,hy⟩
  · intro i x hx
    exact hmatches.2 i ⟨x,hx⟩
  · intro j y hy
    exact neg_eq_zero.mp (ht .west j ⟨y,hy⟩)
  · intro j y hy
    exact ht .east j ⟨y,hy⟩
  · intro i x hx
    exact neg_eq_zero.mp (ht .south i ⟨x,hx⟩)
  · intro i x hx
    exact ht .north i ⟨x,hx⟩

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.PhysicalData
