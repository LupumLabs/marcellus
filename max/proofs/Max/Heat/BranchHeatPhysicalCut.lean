import Max.Heat.SteadyConductanceProbe
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Marked voltage drop and total heat under a two-level electrode drive

The resistance-weighted projection of a unit marked current onto free gradients
bounds every grounded test potential. A clipped steady voltage supplies the test
for the two-level power inequality.
-/

namespace Max.BranchHeatPhysicalCut

open Max.CurrentCertificate (Circuit Node finiteSum)
open Max.SteadyDriveResponse (Balanced)
open Max.SteadyResistanceUpdate (UnitFaceResponse unitVoltage weightedInner_self_eq_heat
  weightedInner_smul_left weightedInner_sub_left heat_eq_zero_iff)
open Max.SteadyConductanceProbe (faceHeat_eq_conductance_mul_drop_sq)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : ℕ} {c : Circuit cells electrodes faces} {e : Fin faces}
  {u : Fin faces → ℚ}

private theorem finiteSum_eq_sum {n : ℕ} (f : Fin n → ℚ) :
    finiteSum f = ∑ j, f j := List.sum_ofFn

/-- The resistance coefficient in the single-face conductance response. -/
def compliance (c : Circuit cells electrodes faces) (e : Fin faces) (u : Fin faces → ℚ) : ℚ :=
  (c.conductance e - u e) / c.conductance e ^ 2

theorem compliance_nonneg (response : UnitFaceResponse c e u) : 0 ≤ compliance c e u :=
  div_nonneg (sub_nonneg.mpr response.le_conductance) (sq_nonneg _)

private theorem inner_unit (c : Circuit cells electrodes faces) (e : Fin faces)
    (i : Fin faces → ℚ) : c.weightedInner (unitVoltage e) i = i e / c.conductance e := by
  simp [Circuit.weightedInner, finiteSum_eq_sum, unitVoltage, ite_mul, ite_div]

private theorem inner_gradient_balanced (q : Fin cells → ℚ) {i : Fin faces → ℚ}
    (balanced : Balanced c i) : c.weightedInner (c.gradientCurrent q) i = 0 := by
  rw [c.gradientCurrent_pair]
  have row (v : Fin cells) : c.outflow i v = 0 := balanced v
  simp only [row, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero]

/-- The marked drop of every potential perturbation vanishing on electrodes is
bounded by its Dirichlet energy times the marked compliance. -/
theorem gradient_sq_le_compliance_mul_heat (response : UnitFaceResponse c e u)
    (q : Fin cells → ℚ) :
    (c.gradient q e) ^ 2 ≤ compliance c e u * c.heat (c.gradientCurrent q) := by
  let g := c.conductance e
  have hg : g ≠ 0 := (c.conductance_pos e).ne'
  let k := unitVoltage e - g⁻¹ • u
  have orthogonal : c.weightedInner k u = 0 := by
    rw [show k = unitVoltage e - g⁻¹ • u from rfl, weightedInner_sub_left,
      weightedInner_smul_left, inner_unit, response.pair u response.balanced]
    change u e / g - g⁻¹ * u e = 0
    ring
  have energy : c.heat k = compliance c e u := by
    rw [← weightedInner_self_eq_heat]
    change c.weightedInner (unitVoltage e - g⁻¹ • u) k = _
    rw [weightedInner_sub_left, weightedInner_smul_left, inner_unit, c.weightedInner_comm u k,
      orthogonal, mul_zero, sub_zero]
    change (unitVoltage e e - g⁻¹ * u e) / g = (g - u e) / g ^ 2
    simp only [unitVoltage, if_true]
    field_simp [hg]
  have evaluation : c.weightedInner k (c.gradientCurrent q) = c.gradient q e := by
    change c.weightedInner (unitVoltage e - g⁻¹ • u) (c.gradientCurrent q) = _
    rw [weightedInner_sub_left, weightedInner_smul_left, inner_unit,
      c.weightedInner_comm u, inner_gradient_balanced q response.balanced, mul_zero, sub_zero,
      Circuit.gradientCurrent, mul_div_cancel_left₀ _ hg]
  simpa only [evaluation, energy] using c.weightedInner_sq_le_heat_mul k (c.gradientCurrent q)

/-- A nonzero free incidence entry gives strictly positive compliance, including
when the marked branch is in a floating component. -/
theorem compliance_pos_of_incidence (response : UnitFaceResponse c e u) {v : Fin cells}
    (incident : c.incidence v e ≠ 0) : 0 < compliance c e u := by
  let q : Fin cells → ℚ := fun w => if w = v then 1 else 0
  have drop : c.gradient q e = c.incidence v e := by
    simp [Circuit.gradient_eq_incidence_sum, finiteSum_eq_sum, q, ite_mul]
  have inequality := gradient_sq_le_compliance_mul_heat response q
  rw [drop] at inequality
  by_contra! nonpos
  exact (sq_pos_of_ne_zero incident).not_ge
    (inequality.trans (mul_nonpos_of_nonpos_of_nonneg nonpos (c.heat_nonneg _)))

/-- A face between distinct endpoints with at least one free cell has strictly
positive compliance. This covers electrode-to-cell and cell-to-cell marks. -/
theorem compliance_pos_of_free_endpoint (response : UnitFaceResponse c e u)
    (distinct : c.tail e ≠ c.head e)
    (interior : ∃ v, c.tail e = .cell v ∨ c.head e = .cell v) : 0 < compliance c e u := by
  obtain ⟨v, incident⟩ := interior
  apply compliance_pos_of_incidence response (v := v)
  change (if c.tail e = .cell v then (1 : ℚ) else 0) -
    (if c.head e = .cell v then 1 else 0) ≠ 0
  rcases incident with ht | hh
  · have hh : c.head e ≠ .cell v := fun h => distinct (ht.trans h.symm)
    simp [ht, hh]
  · have ht : c.tail e ≠ .cell v := fun h => distinct (h.trans hh.symm)
    simp [ht, hh]

/-- Potential on an original endpoint, with the prescribed electrode levels. -/
private def nodeVoltage (p : Fin cells → ℚ) (boundary : Fin electrodes → ℚ) :
    Node cells electrodes → ℚ
  | .cell v => p v
  | .electrode v => boundary v

private theorem gradient_eq_endpoints (c : Circuit cells electrodes faces) (q : Fin cells → ℚ)
    (f : Fin faces) : c.gradient q f =
      nodeVoltage q 0 (c.tail f) - nodeVoltage q 0 (c.head f) := by
  unfold Circuit.gradient
  cases c.tail f <;> cases c.head f <;> rfl

private theorem drop_eq_endpoints (p : Fin cells → ℚ) (noMotion : ∀ f, c.motionalVoltage f = 0)
    (f : Fin faces) : c.gradient p f + c.offset f =
      nodeVoltage p c.electrodePotential (c.tail f) - nodeVoltage p c.electrodePotential (c.head f) := by
  unfold Circuit.gradient Circuit.offset
  rw [noMotion, zero_add]
  cases c.tail f <;> cases c.head f
  case cell.cell v w =>
    change (p v - p w) + (0 - 0) = p v - p w
    ring
  case cell.electrode v w =>
    change (p v - 0) + (0 - c.electrodePotential w) = p v - c.electrodePotential w
    ring
  case electrode.cell v w =>
    change (0 - p w) + (c.electrodePotential v - 0) = c.electrodePotential v - p w
    ring
  case electrode.electrode v w =>
    change (0 - 0) + (c.electrodePotential v - c.electrodePotential w) =
      c.electrodePotential v - c.electrodePotential w
    ring

private def clip (a b x : ℚ) : ℚ := max a (min b x)

private theorem clip_mem {a b : ℚ} (ab : a ≤ b) (x : ℚ) :
    a ≤ clip a b x ∧ clip a b x ≤ b := ⟨le_max_left _ _, max_le ab (min_le_left _ _)⟩

private theorem clip_fixed {a b x : ℚ} (lo : a ≤ x) (hi : x ≤ b) : clip a b x = x := by
  simp only [clip, min_eq_right hi, max_eq_right lo]

private theorem clip_contract (a b x y : ℚ) :
    |clip a b x - clip a b y| ≤ |x - y| := by
  have outer := abs_max_sub_max_le_max a (min b x) a (min b y)
  have inner := abs_min_sub_min_le_max b x b y
  simp only [sub_self, abs_zero] at outer inner
  rw [max_eq_right (abs_nonneg (min b x - min b y))] at outer
  rw [max_eq_right (abs_nonneg (x - y))] at inner
  exact outer.trans inner

private theorem clip_sq_le_cross (a b x y : ℚ) :
    (clip a b x - clip a b y) ^ 2 ≤ (clip a b x - clip a b y) * (x - y) := by
  have ordered (s t : ℚ) (hst : s ≤ t) : (clip a b t - clip a b s) ^ 2 ≤
      (clip a b t - clip a b s) * (t - s) := by
    have hm : clip a b s ≤ clip a b t := max_le_max_left _ (min_le_min_left _ hst)
    have hc := clip_contract a b t s
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hst)] at hc
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hm)
  rcases le_total y x with h | h
  · exact ordered y x h
  · linarith only [ordered x y h, show (clip a b x - clip a b y) ^ 2 =
        (clip a b y - clip a b x) ^ 2 by ring,
      show (clip a b x - clip a b y) * (x - y) = (clip a b y - clip a b x) * (y - x) by ring]

/-- Clipping a steady zero-port, zero-motion potential to an interval containing
the electrode levels preserves every current, including on floating components. -/
private theorem clip_replay {p : Fin cells → ℚ} {a b : ℚ} (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (boundary : ∀ v, a ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ b) :
    c.replay (fun v => clip a b (p v)) = c.replay p := by
  let q := fun v => clip a b (p v)
  have node (n : Node cells electrodes) : nodeVoltage q c.electrodePotential n =
      clip a b (nodeVoltage p c.electrodePotential n) := by
    cases n with
    | cell v => rfl
    | electrode v => exact (clip_fixed (boundary v).1 (boundary v).2).symm
  have pointwise (f : Fin faces) : c.faceHeat (c.replay q) f ≤ c.faceHeat (c.replay p) f := by
    rw [faceHeat_eq_conductance_mul_drop_sq, faceHeat_eq_conductance_mul_drop_sq,
      drop_eq_endpoints q noMotion, drop_eq_endpoints p noMotion, node, node]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (clip_contract _ _ _ _)) (c.conductance_pos f).le
  have energy : c.heat (c.replay q) ≤ c.heat (c.replay p) := by
    simp only [Circuit.heat, finiteSum_eq_sum]
    exact Finset.sum_le_sum (fun f _ => pointwise f)
  have bias := c.zeroPortHeatBias (p := q) steady noPorts
  change c.heat (c.replay q) - c.heat (c.replay p) = c.heat (c.replay q - c.replay p) at bias
  have zero : c.heat (c.replay q - c.replay p) = 0 :=
    le_antisymm (bias ▸ sub_nonpos.mpr energy) (c.heat_nonneg _)
  exact sub_eq_zero.mp ((heat_eq_zero_iff c _).mp zero)

private theorem bounded_replay {p : Fin cells → ℚ} {V : ℚ} (hV : 0 ≤ V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (boundary : ∀ v, 0 ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ V) :
    ∃ q, c.replay q = c.replay p ∧ ∀ n : Node cells electrodes,
      0 ≤ nodeVoltage q c.electrodePotential n ∧ nodeVoltage q c.electrodePotential n ≤ V := by
  refine ⟨fun v => clip 0 V (p v), clip_replay steady noMotion noPorts boundary, ?_⟩
  intro n
  cases n with
  | cell v => exact clip_mem hV (p v)
  | electrode v => exact boundary v

private theorem drop_eq_of_replay_eq {q p : Fin cells → ℚ} (same : c.replay q = c.replay p)
    (f : Fin faces) : c.gradient q f + c.offset f = c.gradient p f + c.offset f :=
  mul_left_cancel₀ (c.conductance_pos f).ne' (congrFun same f)

/-- At steady state with zero motional voltage and zero ideal-port inflow,
electrode levels in `[0, V]` bound every absolute face drop by `V`. Free potential
gauges may lie outside that span on floating components. -/
theorem steady_abs_drop_le (c : Circuit cells electrodes faces) (e : Fin faces)
    {p : Fin cells → ℚ} {V : ℚ} (hV : 0 ≤ V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (boundary : ∀ v, 0 ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ V) :
    |c.gradient p e + c.offset e| ≤ V := by
  obtain ⟨q, same, bounded⟩ := bounded_replay hV steady noMotion noPorts boundary
  rw [← drop_eq_of_replay_eq same e, drop_eq_endpoints q noMotion, abs_le]
  obtain ⟨tl, tu⟩ := bounded (c.tail e)
  obtain ⟨hl, hu⟩ := bounded (c.head e)
  constructor <;> linarith

private theorem gradientCurrent_faceHeat (c : Circuit cells electrodes faces)
    (q : Fin cells → ℚ) (f : Fin faces) :
    c.faceHeat (c.gradientCurrent q) f = c.conductance f * c.gradient q f ^ 2 := by
  rw [Circuit.faceHeat, Circuit.gradientCurrent, div_eq_iff (c.conductance_pos f).ne']
  ring

/-- Facewise contraction and Green's identity control the energy of a clipped
voltage after its electrode-affine part has been subtracted. -/
private theorem test_energy_le {p : Fin cells → ℚ} (steady : c.Steady p)
    (noPorts : ∀ v, c.portInflow v = 0) (q : Fin cells → ℚ) (k : ℚ) (C : Fin faces → ℚ)
    (testDrop : ∀ f, c.gradient q f = C f - k * (c.gradient p f + c.offset f))
    (contract : ∀ f, C f ^ 2 ≤ C f * (c.gradient p f + c.offset f)) :
    c.heat (c.gradientCurrent q) ≤ k * (1 - k) * c.heat (c.replay p) := by
  have pointwise (f : Fin faces) : c.faceHeat (c.gradientCurrent q) f ≤
      k * (1 - k) * c.faceHeat (c.replay p) f + (1 - 2*k) * (c.gradient q f * c.replay p f) := by
    rw [gradientCurrent_faceHeat, faceHeat_eq_conductance_mul_drop_sq, Circuit.replay, testDrop]
    nlinarith only [mul_le_mul_of_nonneg_left (contract f) (c.conductance_pos f).le]
  have orthogonal : ∑ f, c.gradient q f * c.replay p f = 0 := by
    rw [← finiteSum_eq_sum, c.green]
    have row v : c.outflow (c.replay p) v = 0 := (steady v).trans (noPorts v)
    simp only [row, mul_zero, finiteSum_eq_sum, Finset.sum_const_zero]
  calc
    c.heat (c.gradientCurrent q) ≤ ∑ f, (k * (1 - k) * c.faceHeat (c.replay p) f +
        (1 - 2*k) * (c.gradient q f * c.replay p f)) := by
      simpa only [Circuit.heat, finiteSum_eq_sum] using Finset.sum_le_sum (fun f _ => pointwise f)
    _ = k * (1 - k) * c.heat (c.replay p) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, orthogonal,
        mul_zero, add_zero, Circuit.heat, finiteSum_eq_sum]

private theorem cut_arithmetic {d V ρ B : ℚ} (hV : 0 < V) (d0 : 0 ≤ d) (dV : d ≤ V)
    (ρ0 : 0 ≤ ρ) (B0 : 0 ≤ B)
    (bound : (1 - d / V) ^ 2 * d ^ 2 ≤ ρ * (d / V * (1 - d / V) * B)) :
    d * (V - d) ≤ ρ * B := by
  rcases d0.eq_or_lt with hd | hd
  · simpa only [← hd, zero_mul] using mul_nonneg ρ0 B0
  rcases dV.eq_or_lt with edge | interior
  · simpa only [edge, sub_self, mul_zero] using mul_nonneg ρ0 B0
  have positive : 0 < d / V * (1 - d / V) :=
    mul_pos (div_pos hd hV) (sub_pos.mpr ((div_lt_one hV).mpr interior))
  apply le_of_mul_le_mul_left (a := d / V * (1 - d / V)) _ positive
  calc
    _ = (1 - d / V) ^ 2 * d ^ 2 := by field_simp [hV.ne']
    _ ≤ _ := bound
    _ = _ := by ring

private theorem twoLevel_cut_of_bounded {p : Fin cells → ℚ} {V : ℚ}
    (response : UnitFaceResponse c e u) (hV : 0 < V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (levels : ∀ v, c.electrodePotential v = 0 ∨ c.electrodePotential v = V)
    (bounded : ∀ n, 0 ≤ nodeVoltage p c.electrodePotential n ∧
      nodeVoltage p c.electrodePotential n ≤ V) :
    let d := |c.gradient p e + c.offset e|
    d * (V - d) ≤ compliance c e u * c.heat (c.replay p) := by
  let X := nodeVoltage p c.electrodePotential
  let a := min (X (c.tail e)) (X (c.head e))
  let b := max (X (c.tail e)) (X (c.head e))
  let D (f : Fin faces) := c.gradient p f + c.offset f
  let d := |D e|
  let k := d / V
  have a0 : 0 ≤ a := le_min (bounded _).1 (bounded _).1
  have ab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have bV : b ≤ V := max_le (bounded _).2 (bounded _).2
  have span : b - a = d := by
    dsimp only [a, b, d, D]
    rw [max_sub_min_eq_abs, abs_sub_comm, drop_eq_endpoints p noMotion]
  have kV : k * V = d := div_mul_cancel₀ d hV.ne'
  let q := fun v => clip a b (p v) - a - k * p v
  have node (n : Node cells electrodes) :
      nodeVoltage q 0 n = clip a b (X n) - a - k * X n := by
    cases n with
    | cell v => rfl
    | electrode v =>
      change 0 = clip a b (c.electrodePotential v) - a - k * c.electrodePotential v
      rcases levels v with h | h
      · simp only [h, clip, min_eq_right (a0.trans ab), max_eq_left a0, sub_self,
          mul_zero]
      · rw [h, clip, min_eq_left bV, max_eq_right ab, kV, span, sub_self]
  let C := fun f => clip a b (X (c.tail f)) - clip a b (X (c.head f))
  have testDrop (f : Fin faces) : c.gradient q f = C f - k * D f := by
    rw [gradient_eq_endpoints, node, node]
    dsimp only [C, D, X]
    rw [drop_eq_endpoints p noMotion]
    ring
  have contract (f : Fin faces) : C f ^ 2 ≤ C f * D f := by
    dsimp only [D]
    rw [drop_eq_endpoints p noMotion]
    exact clip_sq_le_cross a b _ _
  have marked : C e = D e := by
    have tail := clip_fixed (min_le_left (X (c.tail e)) (X (c.head e)))
      (le_max_left (X (c.tail e)) (X (c.head e)))
    have head := clip_fixed (min_le_right (X (c.tail e)) (X (c.head e)))
      (le_max_right (X (c.tail e)) (X (c.head e)))
    change clip a b (X (c.tail e)) - clip a b (X (c.head e)) = D e
    rw [tail, head]
    exact (drop_eq_endpoints p noMotion e).symm
  have gradient : c.gradient q e = (1 - k) * D e := by rw [testDrop, marked]; ring
  have inequality := (gradient_sq_le_compliance_mul_heat response q).trans
    (mul_le_mul_of_nonneg_left (test_energy_le steady noPorts q k C testDrop contract)
      (compliance_nonneg response))
  rw [gradient, mul_pow, ← sq_abs (D e)] at inequality
  exact cut_arithmetic hV (abs_nonneg _) (by linarith only [a0, bV, span] : d ≤ V)
    (compliance_nonneg response) (c.heat_nonneg _) inequality

/-- At steady state with zero motion and zero ideal-port inflow and electrode
levels in `{0, V}` with `V > 0`, the product of marked compliance and total heat
bounds the absolute marked drop times its remaining span. -/
theorem twoLevel_cut {p : Fin cells → ℚ} {V : ℚ}
    (response : UnitFaceResponse c e u) (hV : 0 < V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (levels : ∀ v, c.electrodePotential v = 0 ∨ c.electrodePotential v = V) :
    let d := |c.gradient p e + c.offset e|
    d * (V - d) ≤ compliance c e u * c.heat (c.replay p) := by
  have boundary (v : Fin electrodes) : 0 ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ V := by
    rcases levels v with h | h <;> simp only [h, le_refl, hV.le, and_self]
  obtain ⟨q, same, bounded⟩ := bounded_replay hV.le steady noMotion noPorts boundary
  have steadyQ : c.Steady q := by change c.Feasible (c.replay q); rwa [same]
  have cut := twoLevel_cut_of_bounded response hV steadyQ noMotion noPorts levels bounded
  dsimp only at cut ⊢
  rwa [drop_eq_of_replay_eq same, same] at cut

/-- The steady two-level cut with zero motion and zero ideal-port inflow is
`g V² z (1 − z) ≤ α B` in the normalized variables `α = gρ` and `z = |d|/V`. -/
theorem twoLevel_normalized_cut {p : Fin cells → ℚ} {V : ℚ}
    (response : UnitFaceResponse c e u) (hV : 0 < V) (steady : c.Steady p)
    (noMotion : ∀ f, c.motionalVoltage f = 0) (noPorts : ∀ v, c.portInflow v = 0)
    (levels : ∀ v, c.electrodePotential v = 0 ∨ c.electrodePotential v = V) :
    let z := |c.gradient p e + c.offset e| / V
    let α := c.conductance e * compliance c e u
    c.conductance e * V ^ 2 * z * (1 - z) ≤ α * c.heat (c.replay p) := by
  let d := |c.gradient p e + c.offset e|
  calc
    _ = c.conductance e * (d * (V - d)) := by
      change c.conductance e * V ^ 2 * (d / V) * (1 - d / V) = _
      field_simp [hV.ne']
    _ ≤ c.conductance e * (compliance c e u * c.heat (c.replay p)) :=
      mul_le_mul_of_nonneg_left (twoLevel_cut response hV steady noMotion noPorts levels)
        (c.conductance_pos e).le
    _ = _ := (mul_assoc _ _ _).symm

namespace Examples

private def floatingLoop : Circuit 1 2 1 where
  tail := fun _ => .cell 0
  head := fun _ => .cell 0
  conductance := fun _ => 1
  conductance_pos := fun _ => zero_lt_one
  electrodePotential := fun v => if v = 0 then 0 else 1
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

/-- The general circuit type admits a self-loop on a floating cell. Both
electrode levels occur, the cell's potential is 7, and the loop has zero
steady drop and zero compliance. -/
theorem floatingSelfLoop_zeroCompliance :
    let p : Fin 1 → ℚ := fun _ => 7
    floatingLoop.electrodePotential 0 = 0 ∧ floatingLoop.electrodePotential 1 = 1 ∧
    floatingLoop.tail 0 = .cell 0 ∧ floatingLoop.head 0 = .cell 0 ∧ floatingLoop.Steady p ∧
    floatingLoop.gradient p 0 + floatingLoop.offset 0 = 0 ∧
    UnitFaceResponse floatingLoop 0 (unitVoltage 0) ∧ compliance floatingLoop 0 (unitVoltage 0) = 0 := by
  intro p
  refine ⟨by decide, by decide, rfl, rfl, (floatingLoop.checkFeasible_iff _).mp (by decide +kernel),
    by decide +kernel, ⟨?_, ?_⟩, by decide +kernel⟩
  · intro v
    obtain rfl : v = 0 := Subsingleton.elim _ _
    decide +kernel
  · intro j _
    rw [inner_unit]
    exact div_one _

private def threeLevelDivider : Circuit 1 3 2 where
  tail := fun f => if f = 0 then .electrode 0 else .electrode 1
  head := fun _ => .cell 0
  conductance := fun _ => 1
  conductance_pos := fun _ => zero_lt_one
  electrodePotential := fun v => if v = 0 then 0 else if v = 1 then 1 / 2 else 1
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

/-- Two equal resistors divide the voltage between 0 and 1/2. A third electrode
at 1 sets the full span. The marked branch violates the two-level inequality
even though all electrodes lie in [0,1]. -/
theorem threeLevelDivider_violates_cut :
    ∃ (c : Circuit 1 3 2) (p : Fin 1 → ℚ) (u : Fin 2 → ℚ),
      let d := |c.gradient p 0 + c.offset 0|
      let B := c.heat (c.replay p)
      let ρ := compliance c 0 u
      c.Steady p ∧ UnitFaceResponse c 0 u ∧
      (∀ f, c.motionalVoltage f = 0) ∧ (∀ v, c.portInflow v = 0) ∧
      (∀ v, 0 ≤ c.electrodePotential v ∧ c.electrodePotential v ≤ 1) ∧
      c.electrodePotential 0 = 0 ∧ c.electrodePotential 1 = 1 / 2 ∧ c.electrodePotential 2 = 1 ∧
      c.tail 0 = .electrode 0 ∧ c.head 0 = .cell 0 ∧
      d = 1 / 4 ∧ B = 1 / 8 ∧ ρ = 1 / 2 ∧ ρ * B < d * (1 - d) := by
  let p : Fin 1 → ℚ := fun _ => 1 / 4
  let q : Fin 1 → ℚ := fun _ => 3 / 4
  refine ⟨threeLevelDivider, p, Max.SteadyResistanceUpdate.unitResponse threeLevelDivider 0 p q,
    (threeLevelDivider.checkFeasible_iff _).mp (by decide +kernel),
    Max.SteadyResistanceUpdate.unitFaceResponse_of_check threeLevelDivider 0
      (by decide +kernel) (by decide +kernel), ?_⟩
  decide +kernel

end Examples

end Max.BranchHeatPhysicalCut

/-- info: 'Max.BranchHeatPhysicalCut.gradient_sq_le_compliance_mul_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.gradient_sq_le_compliance_mul_heat

/-- info: 'Max.BranchHeatPhysicalCut.compliance_pos_of_free_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.compliance_pos_of_free_endpoint

/-- info: 'Max.BranchHeatPhysicalCut.steady_abs_drop_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.steady_abs_drop_le

/-- info: 'Max.BranchHeatPhysicalCut.twoLevel_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.twoLevel_cut

/-- info: 'Max.BranchHeatPhysicalCut.twoLevel_normalized_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.twoLevel_normalized_cut

/-- info: 'Max.BranchHeatPhysicalCut.Examples.floatingSelfLoop_zeroCompliance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.Examples.floatingSelfLoop_zeroCompliance

/-- info: 'Max.BranchHeatPhysicalCut.Examples.threeLevelDivider_violates_cut' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatPhysicalCut.Examples.threeLevelDivider_violates_cut
