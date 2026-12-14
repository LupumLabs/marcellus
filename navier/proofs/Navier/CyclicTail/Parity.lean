import Navier.CyclicTail.Lattice
import Navier.AccretiveSchurReturn
import Mathlib.Tactic.Module

/-!
# Checkerboard symmetry of the cyclic tail

Each unit shift switches the parity of the coordinate sum. This is distinct
from mode negation. The two colors interact only through the off-diagonal part.
-/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

def color (k : Wave) : ℝ := if (∑ i, k i) % 2 = 0 then 1 else -1

private theorem flip (k : Wave) (j : Fin 3) (s : Bool) :
    color (neighbor k j s) = -color k := by
  have h : (∑ i, neighbor k j s i) = (∑ i, k i) - sign s := by
    fin_cases j <;> simp [Fin.sum_univ_three, neighbor] <;> ring
  unfold color
  rw [h]
  cases s <;> simp only [sign] <;> split_ifs <;> first | omega | norm_num

private theorem unit (k : Wave) (v : Vec) : ‖color k • v‖ = ‖v‖ := by
  unfold color
  split <;> simp

def checker : Lattice →ₗᵢ[ℝ] Lattice where
  toFun x := ⟨fun k => color k • x k, (lp.memℓp x).mono' fun k => (unit k _).le⟩
  map_add' x y := lp.ext (funext fun k => smul_add (color k) (x k) (y k))
  map_smul' c x := lp.ext (funext fun k => smul_comm (color k) c (x k))
  norm_map' x := le_antisymm (lp.norm_mono (by norm_num) fun k => (unit k (x k)).le)
    (lp.norm_mono (by norm_num) fun k => (unit k (x k)).ge)

theorem checker_apply (x : Lattice) (k : Wave) : checker x k = color k • x k := rfl

@[simp] theorem checker_checker (x : Lattice) : checker (checker x) = x := by
  refine lp.ext (funext fun k => ?_)
  rw [checker_apply, checker_apply]
  unfold color
  split <;> simp

def drift : Lattice →L[ℝ] Lattice := operator - ContinuousLinearMap.id ℝ Lattice

private theorem drift_apply (x : Lattice) (k : Wave) :
    drift x k = ∑ j, ∑ s, block k j s (x (neighbor k j s)) := by
  change operator x k - x k = _
  exact sub_eq_iff_eq_add.mpr ((realization.action x k).trans (add_comm _ _))

theorem anticommute (x : Lattice) : drift (checker x) = -checker (drift x) := by
  refine lp.ext (funext fun k => ?_)
  calc
    _ = drift ((-color k) • x) k := by
      simp only [drift_apply, checker_apply, flip, lp.coeFn_smul, Pi.smul_apply]
    _ = _ := by rw [map_smul, neg_smul]; rfl

/-- Every signed energy deviation occurs with both signs, at the same norm. -/
theorem energy_flip (x : Lattice) :
    ⟪drift (checker x), checker x⟫_ℝ = -⟪drift x, x⟫_ℝ := by
  rw [anticommute, inner_neg_left, checker.inner_map_map]

theorem floor_iff_radius (q : ℝ) :
    (∀ x, (1 - q) * ‖x‖ ^ 2 ≤ ⟪operator x, x⟫_ℝ) ↔
    (∀ x, |⟪drift x, x⟫_ℝ| ≤ q * ‖x‖ ^ 2) := by
  have h (x : Lattice) : ⟪drift x, x⟫_ℝ = ⟪operator x, x⟫_ℝ - ‖x‖ ^ 2 := by
    change ⟪operator x - x, x⟫_ℝ = _
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  constructor
  · intro hf x
    have lo (y : Lattice) : -(q * ‖y‖ ^ 2) ≤ ⟪drift y, y⟫_ℝ := by
      rw [h]
      linarith only [hf y]
    have hi := lo (checker x)
    rw [energy_flip, checker.norm_map, neg_le_neg_iff] at hi
    exact abs_le.mpr ⟨lo x, hi⟩
  · intro hr x
    linarith only [h x, (abs_le.mp (hr x)).1]

theorem drift_energy (x : Lattice) :
    |⟪drift x, x⟫_ℝ| ≤ 5098 / 10000 * ‖x‖ ^ 2 :=
  (floor_iff_radius _).mp (by intro y; linarith only [floor y]) x

/-- The parameter is the signed amplitude of the cyclic field. -/
def atAmplitude (a : ℝ) : Lattice →L[ℝ] Lattice :=
  ContinuousLinearMap.id ℝ Lattice + (a / 6) • drift

@[simp] theorem amplitude_six : atAmplitude 6 = operator := by
  simp [atAmplitude, drift]

theorem checker_amplitude (a : ℝ) (x : Lattice) :
    checker (atAmplitude a x) = atAmplitude (-a) (checker x) := by
  simp [atAmplitude, anticommute, neg_div]

theorem amplitude_energy (a : ℝ) (x : Lattice) :
    |⟪atAmplitude a x, x⟫_ℝ - ‖x‖ ^ 2| ≤ |a| * (5098 / 60000) * ‖x‖ ^ 2 := by
  change |⟪x + (a / 6) • drift x, x⟫_ℝ - _| ≤ _
  rw [inner_add_left, real_inner_self_eq_norm_sq, add_sub_cancel_left,
    real_inner_smul_left, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact (mul_le_mul_of_nonneg_left (drift_energy x) (by positivity)).trans_eq (by ring)

theorem ceiling (x : Lattice) : ⟪operator x, x⟫_ℝ ≤ 15098 / 10000 * ‖x‖ ^ 2 := by
  have h := (abs_le.mp (amplitude_energy 6 x)).2
  rw [amplitude_six, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h
  linarith only [h]

theorem amplitude_inverse (a : ℝ) (ha : |a| < 60000 / 5098) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (1 - |a| * (5098 / 60000))⁻¹ := by
  refine AccretiveSchurReturn.inverse_of_floor _ (by linarith only [ha]) fun x => ?_
  linarith only [(abs_le.mp (amplitude_energy a x)).1]

/-- Polarize at qx ± Kx. The two copies of ‖Kx‖² cancel. -/
theorem drift_square_energy (x : Lattice) :
    ⟪drift (drift x), x⟫_ℝ ≤ (5098 / 10000) ^ 2 * ‖x‖ ^ 2 := by
  let q : ℝ := 5098 / 10000
  have h := (abs_le.mp (drift_energy (q • x + drift x))).2
  have g := (abs_le.mp (drift_energy (q • x - drift x))).1
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by unfold q; norm_num : 0 < q)] at h g
  unfold q at h g
  linarith only [h, g]

private theorem paired_apply (a : ℝ) (x : Lattice) :
    atAmplitude (-a) (atAmplitude a x) = x - (a / 6) ^ 2 • drift (drift x) := by
  simp only [atAmplitude, add_apply, ContinuousLinearMap.id_apply, smul_apply,
    map_add, map_smul]
  module

theorem paired_floor (a : ℝ) (x : Lattice) :
    (1 - (a * (5098 / 60000)) ^ 2) * ‖x‖ ^ 2 ≤
      ⟪atAmplitude (-a) (atAmplitude a x), x⟫_ℝ := by
  rw [paired_apply, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (drift_square_energy x) (sq_nonneg a)]

/-- For forcing on one color ε = ±1, the response on that color has a
better bound. The factor on the left is positive when |a| < 60000/5098. -/
theorem same_color_energy (a ε : ℝ) (x f : Lattice)
    (hx : atAmplitude a x = f) (hf : ε • checker f = f) :
    let u := (1 / 2 : ℝ) • (x + ε • checker x)
    (1 - (a * (5098 / 60000)) ^ 2) * ‖u‖ ^ 2 ≤ ⟪f, u⟫_ℝ := by
  let y := ε • checker x
  let u := (1 / 2 : ℝ) • (x + y)
  have hy : atAmplitude (-a) y = f := by
    unfold y
    rw [map_smul, ← checker_amplitude, hx, hf]
  have commute : atAmplitude (-a) (atAmplitude a y) = atAmplitude a (atAmplitude (-a) y) := by
    simpa only [neg_neg, neg_div, neg_sq, paired_apply] using
      (paired_apply (-a) y).symm
  have hu : atAmplitude (-a) (atAmplitude a u) = f := by
    unfold u
    rw [map_smul, map_add, map_smul, map_add, commute, hx, hy]
    simp only [atAmplitude, add_apply, ContinuousLinearMap.id_apply, smul_apply]
    module
  exact hu ▸ paired_floor a u

theorem same_color (a ε : ℝ) (x f : Lattice)
    (hx : atAmplitude a x = f) (hf : ε • checker f = f) :
    (1 - (a * (5098 / 60000)) ^ 2) * ‖(1 / 2 : ℝ) • (x + ε • checker x)‖ ≤ ‖f‖ := by
  let u := (1 / 2 : ℝ) • (x + ε • checker x)
  change _ * ‖u‖ ≤ _
  by_cases hz : u = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [mul_assoc, ← sq]
  exact (same_color_energy a ε x f hx hf).trans (real_inner_le_norm _ _)

/-- Centered return for two ports on one color. Orthogonal ports erase the
overlap term even if the stencil connects them in two steps. -/
theorem same_color_return (a ε : ℝ) (x f g : Lattice)
    (hx : atAmplitude a x = f) (hf : ε • checker f = f) (hg : ε • checker g = g)
    (ha : |a| < 60000 / 5098) :
    |2 * (1 - (a * (5098 / 60000)) ^ 2) * ⟪x, g⟫_ℝ - ⟪f, g⟫_ℝ| ≤ ‖f‖ * ‖g‖ := by
  let u := (1 / 2 : ℝ) • (x + ε • checker x)
  let γ := 1 - (a * (5098 / 60000)) ^ 2
  have pos : 0 < γ := by
    unfold γ
    rw [sub_pos, ← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5098 / 60000)]
    exact (pow_lt_one₀ (by positivity) (by linarith only [ha]) (by decide))
  have energy : γ * ‖u‖ ^ 2 ≤ ⟪f, u⟫_ℝ := same_color_energy a ε x f hx hf
  have disk : ‖(2 * γ) • u - f‖ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left energy pos.le]
  have obs : ⟪u, g⟫_ℝ = ⟪x, g⟫_ℝ := by
    have hc : ⟪checker x, g⟫_ℝ = ⟪x, checker g⟫_ℝ := by
      rw [← checker.inner_map_map x (checker g), checker_checker]
    unfold u
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hc,
      ← real_inner_smul_right, hg]
    ring
  have h := (abs_real_inner_le_norm ((2 * γ) • u - f) g).trans
    (mul_le_mul_of_nonneg_right disk (norm_nonneg g))
  rwa [inner_sub_left, real_inner_smul_left, obs] at h

private def axis : Wave := ![0, 3, 0]
private def e : Vec := EuclideanSpace.single 2 1
private def impulse : Lattice := lp.single 2 axis e

private theorem outward (j : Fin 3) (s : Bool) :
    drift impulse (neighbor axis j s) = block (neighbor axis j s) j (!s) e := by
  have back : ∀ (i j : Fin 3) (t s : Bool),
      neighbor (neighbor axis j s) i t = axis → i = j ∧ t = !s := by decide
  have off (i : Fin 3) (t : Bool) (h : ¬(i = j ∧ t = !s)) :
      block (neighbor axis j s) i t (impulse (neighbor (neighbor axis j s) i t)) = 0 := by
    rw [impulse, lp.single_apply_ne _ _ _ (mt (back i j t s) h)]
    simp [block, project]
  rw [drift_apply, Finset.sum_eq_single j, Finset.sum_eq_single (!s)]
  · rw [neighbor_reverse, impulse, lp.single_apply_self]
  · exact fun t _ ht => off _ _ fun h => ht h.2
  · simp
  · exact fun i _ hi => Finset.sum_eq_zero fun t _ => off _ _ fun h => hi h.1
  · simp

private theorem back_edge (j : Fin 3) (s : Bool) :
    ⟪block axis j s (block (neighbor axis j s) j (!s) e), e⟫_ℝ =
      if j = 0 then -9 / 10 else 0 := by
  have he : project axis e = e := project_of_transverse (by simp [transverse, axis, e])
  have hk : tail axis := by decide
  have hz : e 0 = 0 := by simp [e]
  have ho : e 1 = 0 := by simp [e]
  rw [block_inner, he, project_of_transverse (block_transverse _ _ _ _)]
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j with rfl | rfl | rfl
  · have hl : tail (neighbor axis 0 s) := by cases s <;> decide
    have hp (c : ℝ) : project (neighbor axis 0 s) (c • e) = c • e :=
      project_of_transverse (by simp [transverse, neighbor, axis, e])
    have hw : weight (neighbor axis 0 s) = 10 := by cases s <;> decide
    have hee : ⟪e, e⟫_ℝ = 1 := by simp [e]
    simp only [edge, block, neighbor_reverse, he, if_pos (And.intro hk hl),
      if_pos (And.intro hl hk), zero_add, hz, ho, zero_smul, add_zero, hp, hw,
      show neighbor axis 0 s 1 = 3 from rfl, show axis 1 = 3 from rfl,
      show weight axis = 9 by decide, real_inner_smul_right, hee]
    cases s <;> norm_num [sign]
  · have hp (k : Wave) : project k 0 = 0 := by simp [project]
    simp [edge, block, he, ho, show neighbor axis 1 s 2 = 0 from rfl, hp]
  · simp [edge, show (2 : Fin 3) + 1 = 0 from rfl, show axis 0 = 0 from rfl, hz]

/-- The upper bound on K² cannot be reflected. A single transverse impulse
at (0,3,0) returns with signed coefficient −9/5 after two shifts. -/
theorem negative_return :
    ∃ x : Lattice, ‖x‖ = 1 ∧ ⟪drift (drift x), x⟫_ℝ = -9 / 5 := by
  refine ⟨impulse, ?_, ?_⟩
  · rw [impulse, lp.norm_single (by norm_num), e, PiLp.norm_single, norm_one]
  · change ⟪drift (drift impulse), lp.single 2 axis e⟫_ℝ = _
    rw [lp.inner_single_right, drift_apply]
    simp only [sum_inner, outward, back_edge]
    norm_num [Fin.sum_univ_three]

theorem drift_norm_lower : 9 / 5 ≤ ‖drift‖ ^ 2 := by
  obtain ⟨x, hx, h⟩ := negative_return
  have b := abs_real_inner_le_norm (drift (drift x)) x
  rw [hx, h, mul_one, abs_of_neg (by norm_num : (-9 / 5 : ℝ) < 0), neg_div, neg_neg] at b
  refine b.trans ((drift.le_opNorm _).trans ?_)
  simpa only [hx, mul_one, sq] using
    mul_le_mul_of_nonneg_left (drift.le_opNorm x) (norm_nonneg drift)

end
end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.floor_iff_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.floor_iff_radius

/-- info: 'Navier.CyclicTail.Lattice.ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.ceiling

/-- info: 'Navier.CyclicTail.Lattice.amplitude_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.amplitude_inverse

/-- info: 'Navier.CyclicTail.Lattice.same_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.same_color

/-- info: 'Navier.CyclicTail.Lattice.drift_norm_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.drift_norm_lower

/-- info: 'Navier.CyclicTail.Lattice.same_color_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.same_color_return
