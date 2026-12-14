import Max.Heat.PortResponse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coupled residual-flow bounds for ideal ports

The two-by-two Gram of the projected currents and the Gram of their divergence-free
remainders add to the full witness Gram. This matrix comparison keeps the cross
term tied to both full witnesses. The scalar proof uses determinants and therefore
also applies when either Gram is singular.
-/

namespace Max.CurrentCertificate

set_option autoImplicit false

/-- The two diagonal entries and cross term of a real symmetric two-by-two matrix. -/
@[ext] structure Gram2 where
  first : ℝ
  cross : ℝ
  second : ℝ

namespace Gram2

def det (g : Gram2) : ℝ := g.first * g.second - g.cross ^ 2

/-- The positive-semidefinite conditions on the principal minors. -/
def Psd (g : Gram2) : Prop := 0 ≤ g.first ∧ 0 ≤ g.second ∧ 0 ≤ g.det

def add (g h : Gram2) : Gram2 := ⟨g.first + h.first, g.cross + h.cross, g.second + h.second⟩

def sub (g h : Gram2) : Gram2 := ⟨g.first - h.first, g.cross - h.cross, g.second - h.second⟩

/-- Loewner order, with the majorant as the first argument. -/
def Dominates (g h : Gram2) : Prop := (g.sub h).Psd

def quad (g : Gram2) (x y : ℝ) : ℝ := g.first * x ^ 2 + 2 * g.cross * x * y + g.second * y ^ 2

/-- The trace paired with the matrix having diagonal `(-1,0)` and unit off-diagonal. -/
def correction (g : Gram2) : ℝ := -g.first + 2 * g.cross

noncomputable def correctionLower (g : Gram2) : ℝ :=
  (g.correction - Real.sqrt (g.correction ^ 2 + 4 * g.det)) / 2

noncomputable def correctionUpper (g : Gram2) : ℝ :=
  (g.correction + Real.sqrt (g.correction ^ 2 + 4 * g.det)) / 2

theorem Psd.quad_nonneg {g : Gram2} (h : g.Psd) (x y : ℝ) : 0 ≤ g.quad x y := by
  rcases h with ⟨hFirst, hSecond, hDet⟩
  by_cases hz : g.first = 0
  · have hs : g.cross ^ 2 ≤ 0 := by simpa only [det, hz, zero_mul, zero_sub, neg_nonneg] using hDet
    have hc := sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))
    simpa [quad, hz, hc] using mul_nonneg hSecond (sq_nonneg y)
  · have hp : 0 < g.first := hFirst.lt_of_ne (Ne.symm hz)
    apply nonneg_of_mul_nonneg_right _ hp
    calc
      0 ≤ (g.first * x + g.cross * y) ^ 2 + g.det * y ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hDet (sq_nonneg _))
      _ = g.first * g.quad x y := by unfold det quad; ring

private def traceMul (g h : Gram2) : ℝ :=
  g.first * h.first + 2 * g.cross * h.cross + g.second * h.second

private theorem Psd.traceMul_nonneg {g h : Gram2} (hg : g.Psd) (hh : h.Psd) :
    0 ≤ traceMul g h := by
  rcases hh with ⟨hFirst, hSecond, hDet⟩
  by_cases hz : h.second = 0
  · have hs : h.cross ^ 2 ≤ 0 := by simpa only [det, hz, mul_zero, zero_sub, neg_nonneg] using hDet
    have hc := sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))
    simpa [traceMul, hz, hc] using mul_nonneg hg.1 hFirst
  · have hp : 0 < h.second := hSecond.lt_of_ne (Ne.symm hz)
    apply nonneg_of_mul_nonneg_right _ hp
    calc
      0 ≤ g.quad h.cross h.second + g.first * h.det :=
        add_nonneg (hg.quad_nonneg _ _) (mul_nonneg hg.1 hDet)
      _ = h.second * traceMul g h := by unfold traceMul quad det; ring

private def cofactor (g : Gram2) : Gram2 := ⟨g.second, -g.cross, g.first⟩

private theorem Psd.cofactor {g : Gram2} (h : g.Psd) : (cofactor g).Psd := by
  refine ⟨h.2.1, h.1, ?_⟩
  simpa [det, Gram2.cofactor, mul_comm] using h.2.2

theorem Psd.add {g h : Gram2} (hg : g.Psd) (hh : h.Psd) : (g.add h).Psd := by
  refine ⟨add_nonneg hg.1 hh.1, add_nonneg hg.2.1 hh.2.1, ?_⟩
  have hDet : (g.add h).det = g.det + h.det + traceMul g (Gram2.cofactor h) := by
    unfold Gram2.add det traceMul Gram2.cofactor
    dsimp only
    ring
  rw [hDet]
  exact add_nonneg (add_nonneg hg.2.2 hh.2.2) (hg.traceMul_nonneg hh.cofactor)

theorem Dominates.refl (g : Gram2) : g.Dominates g := by
  simp [Dominates, Psd, sub, det]

theorem Dominates.trans {g h k : Gram2} (hgh : g.Dominates h) (hhk : h.Dominates k) :
    g.Dominates k := by
  have hAdd : (g.sub h).add (h.sub k) = g.sub k := by
    ext <;> simp only [Gram2.add, sub] <;> ring
  unfold Dominates at *
  rw [← hAdd]
  exact hgh.add hhk

private def conjugateJ (g : Gram2) : Gram2 :=
  ⟨g.first - 2 * g.cross + g.second, g.cross - g.first, g.first⟩

private theorem Psd.conjugateJ {g : Gram2} (h : g.Psd) : (conjugateJ g).Psd := by
  refine ⟨?_, h.1, ?_⟩
  · have hFirst : (Gram2.conjugateJ g).first = g.quad (-1) 1 := by
      unfold Gram2.conjugateJ quad
      dsimp only
      ring
    rw [hFirst]
    exact h.quad_nonneg (-1) 1
  · have hDet : (Gram2.conjugateJ g).det = g.det := by
      unfold Gram2.conjugateJ det
      dsimp only
      ring
    exact hDet.symm ▸ h.2.2

/-- Polynomial form of the coupled interval for any projected Gram `X` and
any verified majorant `W`. It involves no square root or matrix inverse. -/
theorem correction_sq_le {W X : Gram2} (hX : X.Psd) (hWX : W.Dominates X) :
    (2 * X.correction - W.correction) ^ 2 ≤ W.correction ^ 2 + 4 * W.det := by
  let D := W.sub X
  have hD : D.Psd := hWX
  have hTrace := hX.traceMul_nonneg hD.conjugateJ
  have hMixed : 0 ≤ X.det + D.det + traceMul X (conjugateJ D) :=
    add_nonneg (add_nonneg hX.2.2 hD.2.2) hTrace
  have hJoint : W.det + X.correction * (W.correction - X.correction) =
      X.det + D.det + traceMul X (conjugateJ D) := by
    unfold D det correction sub traceMul conjugateJ
    dsimp only
    ring
  rw [← hJoint] at hMixed
  nlinarith only [hMixed]

/-- The closed eigenvalue interval for `T = -E + 2F`. Both singular and positive
definite witness Grams satisfy the same conclusion. -/
theorem correction_enclosure {W X : Gram2} (hX : X.Psd) (hWX : W.Dominates X) :
    W.correctionLower ≤ X.correction ∧ X.correction ≤ W.correctionUpper := by
  have hSq := correction_sq_le hX hWX
  have ⟨hLower, hUpper⟩ := (Real.sq_le ((sq_nonneg _).trans hSq)).mp hSq
  exact ⟨by unfold correctionLower; linarith only [hLower],
    by unfold correctionUpper; linarith only [hUpper]⟩

private def negateCross (g : Gram2) : Gram2 := ⟨g.first, -g.cross, g.second⟩

private theorem Psd.negateCross {g : Gram2} (h : g.Psd) : (negateCross g).Psd := by
  exact ⟨h.1, h.2.1, by simpa [Gram2.negateCross, det] using h.2.2⟩

/-- Reflect the complementary current to retain the center and halve the radius
of the unconstrained work bound for a full witness Gram. -/
theorem cross_enclosure {W X : Gram2} (hX : X.Psd) (hWX : W.Dominates X) :
    (W.cross - Real.sqrt (W.first * W.second)) / 2 ≤ X.cross ∧
      X.cross ≤ (W.cross + Real.sqrt (W.first * W.second)) / 2 := by
  have hD : (W.sub X).Psd := hWX
  have hReflect := (hX.add hD.negateCross).2.2
  have hEq : X.add (negateCross (W.sub X)) =
      ⟨W.first, 2 * X.cross - W.cross, W.second⟩ := by
    ext <;> simp only [Gram2.add, negateCross, sub] <;> ring
  rw [hEq] at hReflect
  have hSq : (2 * X.cross - W.cross) ^ 2 ≤ W.first * W.second := sub_nonneg.mp hReflect
  have ⟨hLower, hUpper⟩ := (Real.sq_le ((sq_nonneg _).trans hSq)).mp hSq
  exact ⟨by linarith only [hLower], by linarith only [hUpper]⟩

/-- The half-product interval for the heat correction when `ell` also bounds the
projected primal energy from below. -/
theorem halfProduct_correction_bounds {W X : Gram2} {ell : ℝ}
    (hX : X.Psd) (hWX : W.Dominates X) (hEll : ell ≤ X.first) :
    W.cross - W.first - Real.sqrt (W.first * W.second) ≤ X.correction ∧
      X.correction ≤ W.cross - ell + Real.sqrt (W.first * W.second) := by
  have hEnergy : X.first ≤ W.first := sub_nonneg.mp hWX.1
  obtain ⟨hLower, hUpper⟩ := cross_enclosure hX hWX
  unfold correction
  exact ⟨by linarith only [hEnergy, hLower], by linarith only [hEll, hUpper]⟩

end Gram2

open scoped BigOperators

private theorem finiteSum_eq_finset_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

namespace Circuit

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

/-- Full resistance Gram of two exact face-current vectors. -/
noncomputable def flowGram (w v : Fin faces → Rat) : Gram2 :=
  ⟨(c.heat w : ℝ), (c.weightedInner w v : ℝ), (c.heat v : ℝ)⟩

theorem flowGram_psd (w v : Fin faces → Rat) : (c.flowGram w v).Psd := by
  refine ⟨?_, ?_, sub_nonneg.mpr ?_⟩
  · change 0 ≤ (c.heat w : ℝ)
    exact_mod_cast c.heat_nonneg w
  · change 0 ≤ (c.heat v : ℝ)
    exact_mod_cast c.heat_nonneg v
  · change (c.weightedInner w v : ℝ) ^ 2 ≤ (c.heat w : ℝ) * (c.heat v : ℝ)
    exact_mod_cast c.weightedInner_sq_le_heat_mul w v

private theorem weightedInner_add_left (i j k : Fin faces → Rat) :
    c.weightedInner (i + j) k = c.weightedInner i k + c.weightedInner j k := by
  rw [c.weightedInner_comm (i + j) k, c.weightedInner_add_right,
    c.weightedInner_comm k i, c.weightedInner_comm k j]

private theorem gradientCurrent_pair_zero {p : Fin cells → Rat} {f : Fin faces → Rat}
    (hFlow : c.outflow f = 0) : c.weightedInner (c.gradientCurrent p) f = 0 := by
  simp only [c.gradientCurrent_pair, hFlow, Pi.zero_apply, mul_zero, finiteSum_eq_finset_sum,
    Finset.sum_const_zero]

private theorem heat_split_gradient {w : Fin faces → Rat} {x : Fin cells → Rat}
    (hOut : c.outflow (w - c.gradientCurrent x) = 0) :
    c.heat w = c.heat (c.gradientCurrent x) + c.heat (w - c.gradientCurrent x) := by
  simpa only [add_sub_cancel, c.gradientCurrent_pair_zero hOut, mul_zero, add_zero] using
    c.heat_add_current (c.gradientCurrent x) (w - c.gradientCurrent x)

/-- With matching outflows at every original cell, the full Gram decomposes into
gradient and divergence-free Grams, including their cross terms. -/
theorem flowGram_projection {w v : Fin faces → Rat} {x y : Fin cells → Rat}
    (hw : c.outflow w = c.outflow (c.gradientCurrent x))
    (hv : c.outflow v = c.outflow (c.gradientCurrent y)) :
    (c.flowGram w v).sub (c.flowGram (c.gradientCurrent x) (c.gradientCurrent y)) =
      c.flowGram (w - c.gradientCurrent x) (v - c.gradientCurrent y) := by
  let j := c.gradientCurrent x
  let k := c.gradientCurrent y
  have hwZero : c.outflow (w - j) = 0 := by rw [c.outflow_sub_current, hw, sub_self]
  have hvZero : c.outflow (v - k) = 0 := by rw [c.outflow_sub_current, hv, sub_self]
  have hCross : c.weightedInner w v = c.weightedInner j k + c.weightedInner (w - j) (v - k) := by
    calc
      _ = c.weightedInner (j + (w - j)) (k + (v - k)) := by rw [add_sub_cancel, add_sub_cancel]
      _ = _ := by
        rw [c.weightedInner_add_left, c.weightedInner_add_right j, c.weightedInner_add_right (w - j),
          c.gradientCurrent_pair_zero hvZero, c.weightedInner_comm (w - j) k,
          c.gradientCurrent_pair_zero hwZero, add_zero, zero_add]
  ext
  · change (c.heat w : ℝ) - (c.heat j : ℝ) = (c.heat (w - j) : ℝ)
    exact_mod_cast (show c.heat w - c.heat j = c.heat (w - j) by
      linarith only [c.heat_split_gradient hwZero])
  · change (c.weightedInner w v : ℝ) - (c.weightedInner j k : ℝ) =
      (c.weightedInner (w - j) (v - k) : ℝ)
    exact_mod_cast (show c.weightedInner w v - c.weightedInner j k =
      c.weightedInner (w - j) (v - k) by linarith only [hCross])
  · change (c.heat v : ℝ) - (c.heat k : ℝ) = (c.heat (v - k) : ℝ)
    exact_mod_cast (show c.heat v - c.heat k = c.heat (v - k) by
      linarith only [c.heat_split_gradient hvZero])

theorem projectedGram_dominated {w v : Fin faces → Rat} {x y : Fin cells → Rat}
    (hw : c.outflow w = c.outflow (c.gradientCurrent x))
    (hv : c.outflow v = c.outflow (c.gradientCurrent y)) :
    (c.flowGram w v).Dominates (c.flowGram (c.gradientCurrent x) (c.gradientCurrent y)) := by
  unfold Gram2.Dominates
  rw [c.flowGram_projection hw hv]
  exact c.flowGram_psd _ _

private theorem exists_gradientCurrent_same_outflow (v : Fin faces → Rat) :
    ∃ z, c.outflow (c.gradientCurrent z) = c.outflow v := by
  have hFlow : (c.portOnly (c.outflow v)).Feasible v := fun _ => rfl
  obtain ⟨z, hz⟩ := (c.portOnly (c.outflow v)).steady_exists_of_feasible hFlow
  refine ⟨z, ?_⟩
  rw [← c.portOnly_replay (c.outflow v) z]
  exact funext hz

/-- Replay heat shifted by twice the trial adjoint potential paired with the primal residual. -/
def trialHeatCenter (p y : Fin cells → Rat) : Rat :=
  c.heat (c.replay p) + 2 * finiteSum (fun x => y x * (c.portInflow x - c.outflow (c.replay p) x))

/-- A PSD majorant must cover the full primal and dual residual-flow Gram. The same
closed interval then encloses the signed correction to the trial adjoint center. -/
theorem coupledPortHeat_enclosure_of_majorant {p y : Fin cells → Rat} {f v : Fin faces → Rat}
    {W : Gram2} (hf : c.Feasible f) (hv : c.outflow v = c.portInflow - c.portLaplacian y)
    (hMajorant : W.Dominates (c.flowGram (f - c.replay p) v)) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      (c.trialHeatCenter p y : ℝ) + W.correctionLower ≤ (H : ℝ) ∧
      (H : ℝ) ≤ (c.trialHeatCenter p y : ℝ) + W.correctionUpper := by
  obtain ⟨pStar, hStar⟩ := c.steady_exists_of_feasible hf
  obtain ⟨z, hz⟩ := c.exists_gradientCurrent_same_outflow v
  let x := pStar - p
  let j := c.gradientCurrent x
  let k := c.gradientCurrent z
  let X := c.flowGram j k
  have hReplay : c.replay pStar - c.replay p = j := funext (c.replay_sub pStar p)
  have hStarOut : c.outflow (c.replay pStar) = c.portInflow := funext hStar
  have hJ : c.outflow j = c.portInflow - c.outflow (c.replay p) := by
    rw [← hReplay, c.outflow_sub_current, hStarOut]
  have hW : c.outflow (f - c.replay p) = c.outflow j := by
    rw [c.outflow_sub_current, funext hf, hJ]
  have hK : c.outflow k = c.portInflow - c.portLaplacian y := hz.trans hv
  have hPsd : X.Psd := c.flowGram_psd j k
  have hDom : W.Dominates X := hMajorant.trans (c.projectedGram_dominated hW hz.symm)
  have hPortSplit : c.portWork x = c.weightedInner j (c.gradientCurrent y) + c.weightedInner j k := by
    simp only [j, c.gradientCurrent_pair, portWork, hK, finiteSum_eq_finset_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro cell _
    change x cell * c.portInflow cell = x cell * c.portLaplacian y cell +
      x cell * (c.portInflow cell - c.portLaplacian y cell)
    ring
  rw [c.weightedInner_comm j (c.gradientCurrent y), c.gradientCurrent_pair, hJ] at hPortSplit
  have hSign : c.portWork (fun v => p v - pStar v) = -c.portWork x := by
    simp only [portWork, finiteSum_eq_finset_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro cell _
    change (p cell - pStar cell) * c.portInflow cell = -((pStar cell - p cell) * c.portInflow cell)
    ring
  have hError : c.currentErrorSq p pStar = c.heat j := by
    have hReverse : (fun e => c.replay p e - c.replay pStar e) = fun e => -j e := by
      funext e
      rw [← congrFun hReplay e]
      exact (neg_sub _ _).symm
    simp only [currentErrorSq, hReverse, c.heat_neg_current]
  have hBias := c.heatBias (p := p) hStar
  simp only [hSign, hError, hPortSplit, Pi.sub_apply] at hBias
  have hHeatEq : c.heat (c.replay pStar) = c.trialHeatCenter p y + (-c.heat j + 2 * c.weightedInner j k) := by
    unfold trialHeatCenter
    linarith only [hBias]
  have hHeatReal : (c.heat (c.replay pStar) : ℝ) = (c.trialHeatCenter p y : ℝ) + X.correction := by
    simp only [X, flowGram, Gram2.correction]
    exact_mod_cast hHeatEq
  have hHeat : c.IsSteadyHeat (c.heat (c.replay pStar)) := ⟨pStar, hStar, rfl⟩
  obtain ⟨hLower, hUpper⟩ := Gram2.correction_enclosure hPsd hDom
  refine ⟨_, ⟨hHeat, ?_, ?_⟩, fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩
  · rw [hHeatReal]
    exact add_le_add le_rfl hLower
  · rw [hHeatReal]
    exact add_le_add le_rfl hUpper

/-- Use the exact full witness Gram to enclose the uniquely defined steady heat. -/
theorem coupledPortHeat_enclosure {p y : Fin cells → Rat} {f v : Fin faces → Rat}
    (hf : c.Feasible f) (hv : c.outflow v = c.portInflow - c.portLaplacian y) :
    let W := c.flowGram (f - c.replay p) v
    ∃! H : Rat, c.IsSteadyHeat H ∧
      (c.trialHeatCenter p y : ℝ) + W.correctionLower ≤ (H : ℝ) ∧
      (H : ℝ) ≤ (c.trialHeatCenter p y : ℝ) + W.correctionUpper :=
  c.coupledPortHeat_enclosure_of_majorant hf hv (Gram2.Dominates.refl _)

end Circuit

namespace Examples

/-- A zero dual flow leaves the interval from minus the full primal energy to zero. -/
theorem zeroDual_coupledEndpoints (U : ℝ) (hU : 0 ≤ U) :
    (⟨U, 0, 0⟩ : Gram2).correctionLower = -U ∧ (⟨U, 0, 0⟩ : Gram2).correctionUpper = 0 := by
  have hTrace : (⟨U, 0, 0⟩ : Gram2).correction = -U := by simp [Gram2.correction]
  have hDet : (⟨U, 0, 0⟩ : Gram2).det = 0 := by simp [Gram2.det]
  unfold Gram2.correctionLower Gram2.correctionUpper
  rw [hTrace, hDet, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_neg, abs_of_nonneg hU]
  constructor <;> ring

/-- Opposite collinear unit witnesses give the rank-one interval `[-3,0]`.
Full projection attains its lower endpoint and zero projection attains its upper endpoint. -/
theorem oppositeCollinear_coupledEndpoints :
    let W : Gram2 := ⟨1, -1, 1⟩
    let Z : Gram2 := ⟨0, 0, 0⟩
    W.Psd ∧ Z.Psd ∧ W.Dominates W ∧ W.Dominates Z ∧
      W.correctionLower = -3 ∧ W.correctionUpper = 0 ∧
      W.correction = W.correctionLower ∧ Z.correction = W.correctionUpper := by
  have hRoot : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [Gram2.Psd, Gram2.Dominates, Gram2.sub, Gram2.det, Gram2.correctionLower,
    Gram2.correctionUpper, Gram2.correction, hRoot]

private def anchoredCircuit : Circuit 1 1 2 where
  tail := fun _ => .cell 0
  head := fun _ => .electrode 0
  conductance := fun _ => 1 / 2
  conductance_pos := by intro; norm_num
  electrodePotential := 0
  motionalVoltage := 0
  portInflow := fun _ => 1

private def primalFlow : Fin 2 → Rat := fun e => if e = 0 then 1 else 0
private def dualFlow : Fin 2 → Rat := fun e => if e = 0 then 1 / 2 else -(1 / 2)
private def unitPotential : Fin 1 → Rat := fun _ => 1

/-- On two parallel half-siemens faces, the witnesses `(1,0)` and `(1/2,-1/2)` project
to `(1/2,1/2)` and zero. Replacing the full primal energy by its projected energy
gives a PSD matrix with interval `[0,1]`, which excludes `T = -1`. -/
theorem scalarErrorSubstitutionCounterexample :
    let W := anchoredCircuit.flowGram (primalFlow - anchoredCircuit.replay 0) dualFlow
    let X := anchoredCircuit.flowGram (anchoredCircuit.gradientCurrent unitPotential) 0
    let reduced : Gram2 := ⟨X.first, W.cross, W.second⟩
    anchoredCircuit.Steady unitPotential ∧ anchoredCircuit.Feasible primalFlow ∧
      anchoredCircuit.outflow dualFlow = anchoredCircuit.portInflow - anchoredCircuit.portLaplacian unitPotential ∧
      W = ⟨2, 1, 1⟩ ∧ X = ⟨1, 0, 0⟩ ∧ W.Dominates X ∧
      reduced.Psd ∧ ¬reduced.Dominates X ∧
      X.correction = -1 ∧ reduced.correctionLower = 0 ∧ reduced.correctionUpper = 1 ∧
      X.correction < reduced.correctionLower := by
  have hSteady : anchoredCircuit.Steady unitPotential :=
    (anchoredCircuit.checkFeasible_iff _).mp (by decide +kernel)
  have hPrimal : anchoredCircuit.Feasible primalFlow :=
    (anchoredCircuit.checkFeasible_iff _).mp (by decide +kernel)
  have hDual : anchoredCircuit.outflow dualFlow = anchoredCircuit.portInflow -
      anchoredCircuit.portLaplacian unitPotential := by
    funext cell
    have hCell : cell = 0 := Subsingleton.elim _ _
    subst cell
    decide +kernel
  have hReplay : anchoredCircuit.replay 0 = 0 := by
    funext face
    rcases (show face = 0 ∨ face = 1 by omega) with rfl | rfl <;> decide +kernel
  have hW : anchoredCircuit.flowGram (primalFlow - anchoredCircuit.replay 0) dualFlow = ⟨2, 1, 1⟩ := by
    rw [hReplay, sub_zero]
    have hFirst : anchoredCircuit.heat primalFlow = 2 := by decide +kernel
    have hCross : anchoredCircuit.weightedInner primalFlow dualFlow = 1 := by decide +kernel
    have hSecond : anchoredCircuit.heat dualFlow = 1 := by decide +kernel
    norm_num [Circuit.flowGram, hFirst, hCross, hSecond]
  have hX : anchoredCircuit.flowGram (anchoredCircuit.gradientCurrent unitPotential) 0 = ⟨1, 0, 0⟩ := by
    have hFirst : anchoredCircuit.heat (anchoredCircuit.gradientCurrent unitPotential) = 1 := by decide +kernel
    have hCross : anchoredCircuit.weightedInner (anchoredCircuit.gradientCurrent unitPotential) 0 = 0 := by
      decide +kernel
    have hSecond : anchoredCircuit.heat 0 = 0 := by decide +kernel
    norm_num [Circuit.flowGram, hFirst, hCross, hSecond]
  dsimp only
  rw [hW, hX]
  refine ⟨hSteady, hPrimal, hDual, rfl, rfl, ?_⟩
  norm_num [Gram2.Psd, Gram2.Dominates, Gram2.sub, Gram2.det, Gram2.correctionLower,
    Gram2.correctionUpper, Gram2.correction, Real.sqrt_one]

end Examples

end Max.CurrentCertificate

/-- info: 'Max.CurrentCertificate.Gram2.halfProduct_correction_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.CurrentCertificate.Gram2.halfProduct_correction_bounds

/--
info: 'Max.CurrentCertificate.Circuit.coupledPortHeat_enclosure_of_majorant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.CurrentCertificate.Circuit.coupledPortHeat_enclosure_of_majorant

/--
info: 'Max.CurrentCertificate.Examples.scalarErrorSubstitutionCounterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.CurrentCertificate.Examples.scalarErrorSubstitutionCounterexample
