import Navier.FreeSurface.PiecewiseMixedCharge.Charges
import Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

/-! The literal mixed integer chart, after actual emitted arithmetic has been
given its rational denotation. Checked signed division by three remains a
source-call obligation. The unchanged temporal and factor table theorems retain
their natural-number divisions before casts. No runtime charge is an input. -/

namespace Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

open Finset
open Navier.FreeSurface.PiecewiseCharge
open Navier.FreeSurface.PiecewiseCharge.ChartAlgebra

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

/-- Actual split order: exact third, minus four times that third, curvature. -/
def splitL (z : ℚ) : Fin 3 → ℚ := row3 (z/3) (-4*(z/3)) z

theorem splitL_scaled (C beta : ℚ) (i : Fin 3) :
    splitL (C*beta) i=C*beta*piPowers i := by
  fin_cases i <;>
    norm_num [splitL,row3,piPowers,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;>
    ring

theorem splitL_block (b : BlockData) (C z : ℚ) (height : z=C*betaEta b) (i : Fin 3) :
    splitL z i=C*betaEta b*piPowers i := by
  rw [height,splitL_scaled]

theorem lambda_from_split (b : BlockData) (C z : ℚ) (hC : C≠0)
    (height : z=C*betaEta b) :
    lambdaPowers b=fun i => -b.physical.R*(splitL z i/C) := by
  funext i
  rw [splitL_block b C z height i]
  unfold lambdaPowers
  field_simp [hC]

theorem factor_one_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) :
    factor c m 1/A c=(c.physical m).R := by
  have result := factor_ratio c hc m (1 : Fin 14)
  change factor c m 1/A c=(c.physical m).R at result
  exact result

theorem factor_one_mul (c : Chart) (hc : c.Valid) (m : Fin 3) :
    factor c m 1=A c*(c.physical m).R := by
  have result := (div_eq_iff (ne_of_gt (A_pos c hc))).mp (factor_one_ratio c hc m)
  simpa only [mul_comm] using result

/-- This fixes the sign of the actual additional add_flux call. -/
theorem alpha_mix_scaled (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (C z : ℚ)
    (height : z=C*betaEta b) (i : Fin 3) :
    (C*A c) • alphaMix b i=(C*A c) • b.alpha i+
      factor c m 1 • constants (splitL z i) := by
  have correction : factor c m 1 • constants (splitL z i)=
      (-(C*A c)) • constants (lambdaPowers b i) := by
    rw [constants_smul,constants_smul]
    congr 1
    rw [splitL_block b C z height i,factor_one_mul c hc m,lambdaPowers,physical]
    ring
  rw [correction,alphaMix,smul_sub]
  module

theorem alpha_mix_normalized (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (C z : ℚ) (hC : C≠0)
    (height : z=C*betaEta b) (i : Fin 3) :
    (C*A c)⁻¹ • ((C*A c) • b.alpha i+
      factor c m 1 • constants (splitL z i))=alphaMix b i := by
  rw [← alpha_mix_scaled c hc m b physical C z height i,smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hC (ne_of_gt (A_pos c hc))),one_smul]

def normalWeight (c : Chart) (m : Fin 3) : ℚ :=
  (n m : ℚ)*(c.a 5)^2*c.a 0*(Rnum c m)^2

theorem normal_weight_ratio (c : Chart) (hc : c.Valid) (m : Fin 3) :
    normalWeight c m/(c.a 1*c.P^8)=
      ((c.physical m).q2*(c.physical m).h/(c.physical m).rho)*(c.physical m).R^2 := by
  rw [← restoring_ratio c hc m,physical_explicit]
  dsimp only
  unfold normalWeight
  field_simp [ne_of_gt hc.1,ne_of_gt (hc.2 1)]

theorem normal_weight_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) :
    normalWeight c m/(c.a 1*c.P^8)=Cbar2 b*b.physical.R^2 := by
  rw [normal_weight_ratio c hc m,← physical]
  rfl

def jDenominator (c : Chart) (C : ℚ) : ℚ := C^2*c.a 6*c.a 1*c.P^9*540

theorem j_denominator_kinematic (c : Chart) (C : ℚ) :
    jDenominator c C=kDenominator c C*c.a 1*c.P^5 := by
  unfold jDenominator kDenominator
  ring

theorem jDenominator_pos (c : Chart) (hc : c.Valid) (C : ℚ) (hC : 0<C) :
    0<jDenominator c C := by
  rw [j_denominator_kinematic]
  exact mul_pos (mul_pos (kDenominator_pos c hc C hC) (hc.2 1)) (pow_pos hc.1 5)

def jNumerator (c : Chart) (kinematic normal : ℚ) : ℚ :=
  c.a 1*c.P^5*kinematic+(c.a 6)^2*normal

def jRatio (c : Chart) (C kinematic normal : ℚ) : ℚ :=
  jNumerator c kinematic normal/jDenominator c C

/-- Literal final multiply/shift graph; the two accumulators keep their own
meanings until their actual emitted loops are proved. -/
theorem j_normalizer (c : Chart) (hc : c.Valid) (C : ℚ) (hC : 0<C)
    (kinematic normal : ℚ) :
    jRatio c C kinematic normal=kinematic/kDenominator c C+
      c.duration*normal/(540*C^2*c.a 1*c.P^8) := by
  unfold jRatio jNumerator jDenominator kDenominator Chart.duration
  field_simp [ne_of_gt hC,ne_of_gt hc.1,ne_of_gt (hc.2 1),ne_of_gt (hc.2 6)]

theorem scalar_time_scale (r : ℚ) (a : Fin 3 → ℚ) :
    scalarTimeMoment (fun i => r*a i)=r^2*scalarTimeMoment a := by
  simp only [scalarTimeMoment,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem scalar_time_divide (C : ℚ) (a : Fin 3 → ℚ) :
    scalarTimeMoment (fun i => a i/C)=scalarTimeMoment a/C^2 := by
  simpa only [div_eq_mul_inv,inv_pow,mul_comm] using scalar_time_scale C⁻¹ a

/-- Uses the proved literal temporal table, including its Nat divisions. -/
theorem time_square_divide (C : ℚ) (a : Fin 3 → ℚ) :
    ChartMoments.timeSquare a/(540*C^2)=scalarTimeMoment (fun i => a i/C) := by
  calc
    _=(ChartMoments.timeSquare a/540)/C^2 := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _=scalarTimeMoment a/C^2 := by rw [ChartMoments.time_square_normalized]
    _=_ := (scalar_time_divide C a).symm

theorem lambda_moment_from_split (b : BlockData) (C z : ℚ) (hC : C≠0)
    (height : z=C*betaEta b) :
    scalarTimeMoment (lambdaPowers b)=b.physical.R^2*
      (ChartMoments.timeSquare (splitL z)/(540*C^2)) := by
  rw [lambda_from_split b C z hC height,scalar_time_scale,neg_sq,time_square_divide]

theorem normal_block (c : Chart) (hc : c.Valid) (m : Fin 3) (b : BlockData)
    (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (C z : ℚ) (hC : C≠0) (height : z=C*betaEta b) :
    c.duration*(normalWeight c m*ChartMoments.timeSquare (splitL z))/
        (540*C^2*c.a 1*c.P^8)=
      b.duration*Cbar2 b*scalarTimeMoment (lambdaPowers b) := by
  rw [lambda_moment_from_split b C z hC height]
  calc
    _=c.duration*(normalWeight c m/(c.a 1*c.P^8))*
        (ChartMoments.timeSquare (splitL z)/(540*C^2)) := by
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _=_ := by rw [normal_weight_block c hc m b physical,← duration]; ring

/-- Local moment equalities below are discharged by the actual time_square
calls in the source proof, rather than supplied by a runtime caller. -/
theorem j_block (c : Chart) (hc : c.Valid) (C : ℚ) (hC : 0<C) (m : Fin 3)
    (b : BlockData) (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (kinematic z : ℚ)
    (moment : kinematic/(C^2*(c.a 6)^2*540)=scalarTimeMoment b.kappa)
    (height : z=C*betaEta b) :
    jRatio c C (Rnum c m*kinematic)
      (normalWeight c m*ChartMoments.timeSquare (splitL z))=blockJ b := by
  have oldK := kinematic_block c hc C (ne_of_gt hC) m b physical duration kinematic moment
  change Rnum c m*kinematic/kDenominator c C=b.K at oldK
  rw [j_normalizer c hc C hC,oldK,normal_block c hc m b physical duration C z (ne_of_gt hC) height]
  unfold blockJ BlockData.K
  ring

theorem j_cell_sum (c : Chart) (C : ℚ) (kinematic normal : Fin 3 → Fin 2 → ℚ) :
    jRatio c C (∑ m,∑ p,kinematic m p) (∑ m,∑ p,normal m p)=
      ∑ m,∑ p,jRatio c C (kinematic m p) (normal m p) := by
  simp only [jRatio,jNumerator,add_div,mul_sum,sum_add_distrib,sum_div]

theorem j_cell (chart : Chart) (hc : chart.Valid) (C : ℚ) (hC : 0<C) (c : CellData)
    (parameters : c.parameters=chart.parameters) (duration : c.duration=chart.duration)
    (kinematic z : Fin 3 → Fin 2 → ℚ)
    (moments : ∀ m p,kinematic m p/(C^2*(chart.a 6)^2*540)=
      scalarTimeMoment (c.block m p).kappa)
    (heights : ∀ m p,z m p=C*betaEta (c.block m p)) :
    jRatio chart C (∑ m,∑ p,Rnum chart m*kinematic m p)
      (∑ m,∑ p,normalWeight chart m*ChartMoments.timeSquare (splitL (z m p)))=cellJ c := by
  rw [j_cell_sum]
  unfold cellJ modeJ
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  apply j_block chart hc C hC m (c.block m p) _ duration _ _ (moments m p) (heights m p)
  change parameterScales c.parameters m=chart.physical m
  rw [parameters]
  rfl

def mixedBlockMoments (b : BlockData) : Fin 4 → ℚ :=
  row4 (timeProductMoment (alphaMix b) (alphaMix b)) (timeProductMoment b.beta b.beta)
    (timeProductMoment b.fluxA b.fluxA) (timeProductMoment b.fluxB b.fluxB)

/-- I_mix keeps every old weight and denominator; only alpha is replaced. -/
theorem momentum_block (c : Chart) (hc : c.Valid) (C N : ℚ) (m : Fin 3)
    (b : BlockData) (physical : b.physical=c.physical m) (duration : b.duration=c.duration)
    (raw : Fin 4 → ℚ)
    (moments : ∀ i,raw i/(C^2*(A c)^2*N)=mixedBlockMoments b i) :
    momentumRatio c C N m raw=blockIMix b := by
  rw [momentum_normalizer c hc C N m raw]
  simp only [moments,weightMeaning]
  rw [← physical,← duration]
  simp only [Fin.sum_univ_succ]
  change b.duration*(b.physical.h/(4*b.physical.mu)*timeProductMoment (alphaMix b) (alphaMix b)+
    ((b.physical.h/b.physical.mu)*b.physical.Q*timeProductMoment b.beta b.beta+
      (b.physical.h/(b.physical.mu*b.physical.q2)*timeProductMoment b.fluxA b.fluxA+
        (b.physical.h/(b.physical.mu*b.physical.q2*b.physical.Q)*timeProductMoment b.fluxB b.fluxB+0))))=_
  unfold blockIMix
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem momentum_cell (chart : Chart) (hc : chart.Valid) (C N : ℚ) (c : CellData)
    (parameters : c.parameters=chart.parameters) (duration : c.duration=chart.duration)
    (raw : Fin 3 → Fin 2 → Fin 4 → ℚ)
    (moments : ∀ m p i,raw m p i/(C^2*(A chart)^2*N)=mixedBlockMoments (c.block m p) i) :
    momentumCellRatio chart C N raw=cellIMix c := by
  rw [momentum_cell_sum]
  unfold cellIMix modeIMix
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  apply momentum_block chart hc C N m (c.block m p) _ duration _ (moments m p)
  change parameterScales c.parameters m=chart.physical m
  rw [parameters]
  rfl

end
end Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra

/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.splitL_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.splitL_block
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.alpha_mix_scaled
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_normalizer
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.lambda_moment_from_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.lambda_moment_from_split
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_block
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.j_cell
/-- info: 'Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseMixedCharge.ChartAlgebra.momentum_cell
