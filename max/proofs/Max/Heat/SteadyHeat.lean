import Max.Heat.CurrentCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Steady current and heat of an exact finite circuit

The weighted Laplacian maps the range of the free incidence into itself. On that
range the graph Green identity makes it injective, so finite dimension gives a
steady potential. Floating components may still have undetermined constants.
-/

namespace Max.CurrentCertificate.Circuit

set_option autoImplicit false
open scoped BigOperators

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

private noncomputable def outflowMap : (Fin faces → Rat) →ₗ[Rat] (Fin cells → Rat) :=
  (Matrix.of c.incidence).mulVecLin

private theorem outflowMap_apply (i : Fin faces → Rat) : c.outflowMap i = c.outflow i := by
  funext v
  simp [outflowMap, outflow, finiteSum_eq_sum, Matrix.mulVec, dotProduct]

private noncomputable def gradientCurrentMap : (Fin cells → Rat) →ₗ[Rat] (Fin faces → Rat) :=
  (Matrix.of fun e v => c.conductance e * c.incidence v e).mulVecLin

private theorem gradientCurrentMap_apply (p : Fin cells → Rat) :
    c.gradientCurrentMap p = fun e => c.conductance e * c.gradient p e := by
  funext e
  simp only [gradientCurrentMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, c.gradient_eq_incidence_sum, finiteSum_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_assoc, mul_comm (c.incidence v e) (p v)]

private theorem gradient_zero_of_zero_outflow (p : Fin cells → Rat)
    (h : c.outflow (c.gradientCurrentMap p) = 0) : c.gradient p = 0 := by
  have hWork := c.green p (c.gradientCurrentMap p)
  rw [h, c.gradientCurrentMap_apply] at hWork
  simp only [finiteSum_eq_sum, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hWork
  have hTerms := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => show
      0 ≤ c.gradient p e * (c.conductance e * c.gradient p e) from by
        rw [← mul_assoc, mul_comm (c.gradient p e) (c.conductance e), mul_assoc]
        exact mul_nonneg (le_of_lt (c.conductance_pos e)) (mul_self_nonneg _))).mp hWork
  funext e
  change c.gradient p e = 0
  rcases mul_eq_zero.mp (hTerms e (Finset.mem_univ e)) with he | he
  · exact he
  · exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (c.conductance_pos e))

/-- Restrict the Laplacian to possible outflows, retaining all physical cell rows. -/
private noncomputable def laplacianOnRange : c.outflowMap.range →ₗ[Rat] c.outflowMap.range :=
  ((c.outflowMap.comp c.gradientCurrentMap).domRestrict _).codRestrict _
    (fun p => ⟨c.gradientCurrentMap p.val, rfl⟩)

private theorem laplacianOnRange_injective : Function.Injective c.laplacianOnRange := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have hOut := congrArg Subtype.val hp
  change c.outflowMap (c.gradientCurrentMap p.val) = 0 at hOut
  rw [c.outflowMap_apply] at hOut
  have hGradient := c.gradient_zero_of_zero_outflow p.val hOut
  obtain ⟨i, hi⟩ := LinearMap.mem_range.mp p.property
  rw [c.outflowMap_apply] at hi
  have hWork := c.green p.val i
  rw [hGradient, hi] at hWork
  have hNorm : p.val ⬝ᵥ p.val = 0 := by
    simpa [dotProduct, finiteSum_eq_sum] using hWork.symm
  exact Submodule.coe_eq_zero.mp (dotProduct_self_eq_zero.mp hNorm)

/-- A feasible exact flow guarantees solvability of the affine constitutive law. -/
theorem steady_exists_of_feasible {f : Fin faces → Rat} (hFlow : c.Feasible f) :
    ∃ p : Fin cells → Rat, c.Steady p := by
  let rhs := f - c.replay 0
  let target : c.outflowMap.range := ⟨c.outflowMap rhs, ⟨rhs, rfl⟩⟩
  obtain ⟨p, hp⟩ :=
    (LinearMap.injective_iff_surjective.mp c.laplacianOnRange_injective) target
  have hOut := congrArg Subtype.val hp
  change c.outflowMap (c.gradientCurrentMap p.val) = c.outflowMap (f - c.replay 0) at hOut
  have hFree : c.gradientCurrentMap p.val = c.replay p.val - c.replay 0 := by
    rw [c.gradientCurrentMap_apply]
    funext e
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using (c.replay_sub p.val 0 e).symm
  rw [hFree, map_sub, map_sub] at hOut
  have hReplay : c.outflowMap (c.replay p.val) = c.outflowMap f := sub_left_inj.mp hOut
  rw [c.outflowMap_apply, c.outflowMap_apply] at hReplay
  exact ⟨p.val, fun v => (congrFun hReplay v).trans (hFlow v)⟩

/-- Zero ideal ports admit a steady potential for every positive-conductance circuit. -/
theorem zeroPort_steady_exists (hPorts : ∀ v, c.portInflow v = 0) :
    ∃ p : Fin cells → Rat, c.Steady p := by
  apply c.steady_exists_of_feasible (f := 0)
  intro v
  have hZero := c.outflowMap.map_zero
  rw [c.outflowMap_apply] at hZero
  exact (congrFun hZero v).trans (hPorts v).symm

/-- Steady potentials produce the same current on every face, including fixed-voltage faces. -/
theorem steadyReplay_eq {p q : Fin cells → Rat} (hp : c.Steady p) (hq : c.Steady q) :
    c.replay p = c.replay q := by
  have hGap : c.gap p (c.replay p) = 0 := by
    simp [gap, heat, faceHeat, finiteSum_eq_sum]
  funext e
  have he := c.faceCurrentErrorSq_le_gap (p := p) hq hp e
  rw [hGap, mul_zero] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)))

/-- The full zero-port steady current exists and is unique without a potential gauge. -/
theorem zeroPort_steadyCurrent_existsUnique (hPorts : ∀ v, c.portInflow v = 0) :
    ∃! i : Fin faces → Rat, ∃ p : Fin cells → Rat, c.Steady p ∧ c.replay p = i := by
  obtain ⟨p, hp⟩ := c.zeroPort_steady_exists hPorts
  refine ⟨c.replay p, ⟨p, hp, rfl⟩, ?_⟩
  rintro i ⟨q, hq, rfl⟩
  exact c.steadyReplay_eq hq hp

/-- All steady potentials have the same total heat. -/
theorem steadyHeat_eq {p q : Fin cells → Rat} (hp : c.Steady p) (hq : c.Steady q) :
    c.heat (c.replay p) = c.heat (c.replay q) := congrArg c.heat (c.steadyReplay_eq hp hq)

/-- The physically defined total steady heat of this exact circuit. -/
def IsSteadyHeat (H : Rat) : Prop := ∃ p : Fin cells → Rat, c.Steady p ∧ c.heat (c.replay p) = H

theorem isSteadyHeat_unique {H J : Rat} (hH : c.IsSteadyHeat H) (hJ : c.IsSteadyHeat J) : H = J := by
  obtain ⟨p, hp, hpHeat⟩ := hH
  obtain ⟨q, hq, hqHeat⟩ := hJ
  exact hpHeat.symm.trans ((c.steadyHeat_eq hp hq).trans hqHeat)

/-- The physical heat exists and is unique even when gauges make potentials nonunique. -/
theorem zeroPort_steadyHeat_existsUnique (hPorts : ∀ v, c.portInflow v = 0) :
    ∃! H : Rat, c.IsSteadyHeat H := by
  obtain ⟨p, hp⟩ := c.zeroPort_steady_exists hPorts
  have hHeat : c.IsSteadyHeat (c.heat (c.replay p)) := ⟨p, hp, rfl⟩
  exact ⟨_, hHeat, fun _ h => c.isSteadyHeat_unique h hHeat⟩

/-- Given a checked witness and outward replay and gap bounds, the zero-port
physical heat lies in the nonempty interval `[max 0 (lower - U), upper]`. -/
theorem zeroPortHeat_enclosure {p : Fin cells → Rat} {f : Fin faces → Rat}
    {lower upper U : Rat} (hPorts : ∀ v, c.portInflow v = 0) (hFlow : c.Feasible f)
    (hGap : c.gap p f ≤ U) (hLower : lower ≤ c.heat (c.replay p))
    (hUpper : c.heat (c.replay p) ≤ upper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧ max 0 (lower - U) ≤ H ∧ H ≤ upper := by
  obtain ⟨pStar, hStar⟩ := c.zeroPort_steady_exists hPorts
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  have ⟨hLo, hHi⟩ := c.zeroPortHeatBounds (p := p) hStar hFlow hPorts
  have hl : lower - U ≤ c.heat (c.replay pStar) := by
    exact (sub_le_sub hLower hGap).trans hLo
  exact ⟨_, ⟨hHeat, max_le (c.heat_nonneg _) hl, hHi.trans hUpper⟩,
    fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

/-- A successful exact gap check supplies the feasible-witness premise of the enclosure. -/
theorem zeroPortHeat_enclosure_of_certifyGap {p : Fin cells → Rat} {f : Fin faces → Rat}
    {lower upper gap U : Rat} (hPorts : ∀ v, c.portInflow v = 0)
    (hCheck : c.certifyGap p f = some gap) (hGap : gap ≤ U)
    (hLower : lower ≤ c.heat (c.replay p)) (hUpper : c.heat (c.replay p) ≤ upper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧ max 0 (lower - U) ≤ H ∧ H ≤ upper := by
  unfold certifyGap at hCheck
  split at hCheck
  next hFeasible =>
    injection hCheck with he
    exact c.zeroPortHeat_enclosure hPorts ((c.checkFeasible_iff f).mp hFeasible)
      (he.le.trans hGap) hLower hUpper
  next => contradiction

/-- Subtract the steady heat enclosure from a reported heat word. -/
theorem zeroPortReportedError_enclosure {p : Fin cells → Rat} {f : Fin faces → Rat}
    {reported lower upper U : Rat} (hPorts : ∀ v, c.portInflow v = 0) (hFlow : c.Feasible f)
    (hGap : c.gap p f ≤ U) (hLower : lower ≤ c.heat (c.replay p))
    (hUpper : c.heat (c.replay p) ≤ upper) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      reported - upper ≤ reported - H ∧ reported - H ≤ reported - max 0 (lower - U) := by
  obtain ⟨H, ⟨hH, hl, hu⟩, _⟩ := c.zeroPortHeat_enclosure hPorts hFlow hGap hLower hUpper
  exact ⟨H, ⟨hH, sub_le_sub_left hu _, sub_le_sub_left hl _⟩,
    fun _ h => c.isSteadyHeat_unique h.1 hH⟩

end Max.CurrentCertificate.Circuit

namespace Max.CurrentCertificate.Examples

private def disconnectedCircuit : Circuit 3 0 2 where
  tail := fun e => .cell (if e = 0 then 0 else 1)
  head := fun e => .cell (if e = 0 then 1 else 0)
  conductance := fun _ => 1
  conductance_pos := by intro; decide
  electrodePotential := Fin.elim0
  motionalVoltage := fun _ => 1
  portInflow := fun _ => 0

private def isolatedGauge (v : Fin 3) : Rat := if v = 2 then 1 else 0

/-- An isolated cell can change potential while the circulating current and its 2 W heat persist. -/
theorem isolatedGauge_nonuniquePotential :
    disconnectedCircuit.Steady 0 ∧ disconnectedCircuit.Steady isolatedGauge ∧
    isolatedGauge ≠ 0 ∧ disconnectedCircuit.replay isolatedGauge = disconnectedCircuit.replay 0 ∧
    disconnectedCircuit.heat (disconnectedCircuit.replay isolatedGauge) = 2 := by
  have h0 : disconnectedCircuit.Steady 0 :=
    (disconnectedCircuit.checkFeasible_iff _).mp (by decide +kernel)
  have hg : disconnectedCircuit.Steady isolatedGauge :=
    (disconnectedCircuit.checkFeasible_iff _).mp (by decide +kernel)
  have hn : isolatedGauge ≠ 0 := by
    intro h
    exact (show (1 : Rat) ≠ 0 by decide) (congrFun h 2)
  exact ⟨h0, hg, hn, disconnectedCircuit.steadyReplay_eq hg h0, by decide +kernel⟩

end Max.CurrentCertificate.Examples
