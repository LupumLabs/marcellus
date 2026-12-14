import Navier.CyclicTail.HarmonicPort
import Navier.CyclicTail.HybridFloor

/-! A distant solenoidal harmonic defeats localization from coercivity alone.
The low source and readout are fixed as the solve radius changes. -/

namespace Navier.CyclicTail.Lattice.LongJump

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

/-- Equal real coefficients at opposite frequencies. -/
def probe : Lattice := port false + port true
def source : Lattice := operator probe
def readout : Lattice := adjoint operator probe

theorem low_source : exterior 3 source = 0 := by
  simp only [source, probe, map_add, source_support, add_zero]

theorem low_readout : exterior 3 readout = 0 := by
  simp only [readout, probe, map_add, readout_support, add_zero]

private theorem supported {N : ℕ} (hN : 3 ≤ N) : exterior N probe = 0 := by
  have h : exterior 3 probe = 0 := by simp only [probe, map_add, port_support, add_zero]
  have eq : exterior N (exterior 3 probe) = exterior N probe := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply, exterior_apply, exterior_apply]
    split
    · rename_i hk
      obtain ⟨i, hi⟩ := hk
      exact if_pos ⟨i, hN.trans_lt hi⟩
    · rfl
  rw [h, map_zero] at eq
  exact eq.symm

private theorem distant {m N : ℕ} (hm : N < m) (s t : Bool) :
    exterior N (satellite m s t) = satellite m s t := by
  refine lp.ext (funext fun k => ?_)
  rw [exterior_apply]
  by_cases hk : k = jumpInput m t (portSite s)
  · subst k
    apply if_pos
    refine ⟨0, ?_⟩
    cases t <;> simpa [jumpInput, portSite, sign]
  · simp [satellite, Pi.single_eq_of_ne hk]

private theorem outside {m N : ℕ} (hm : N < m) (c : ℝ) :
    exterior N (harmonic m c probe) = harmonic m c probe := by
  simp only [probe, map_add, harmonic_port, map_smul, map_sub, distant hm]

/-- The true finite solve gives the reference answer even when other
retained entries change. Beyond twice the radius no retained entry changes. -/
theorem finite_solve {m N : ℕ} (hN : 3 ≤ N) (hm : N < m) (c : ℝ) :
    exterior N probe = 0 ∧
    exterior N ((operator + harmonic m c) probe - source) =
      (operator + harmonic m c) probe - source := by
  rw [add_apply, source, add_sub_cancel_left]
  exact ⟨supported hN, outside hm c⟩

private theorem satellite_pair {m : ℕ} (hm : 0 < m) (s t r u : Bool) :
    ⟪satellite m s t, satellite m r u⟫_ℝ = if s = r ∧ t = u then 1 else 0 := by
  rw [satellite, satellite, lp.inner_single_right]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [lp.single_apply_self]
    simp [portVec]
  · rename_i h
    have ne : jumpInput m u (portSite r) ≠ jumpInput m t (portSite s) := by
      intro e
      have hx := congrFun e 0
      have hy := congrFun e 1
      cases t <;> cases u <;> cases s <;> cases r <;>
        simp_all [jumpInput, portSite, sign]
    rw [lp.single_apply_ne _ _ _ ne, inner_zero_left]

/-- All four outputs are distinct and transverse. -/
theorem outgoing_mass {m : ℕ} (hm : 0 < m) (c : ℝ) :
    ‖harmonic m c probe‖ ^ 2 = 4 * c ^ 2 / 9 := by
  rw [← real_inner_self_eq_norm_sq, probe, map_add, harmonic_port, harmonic_port]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, satellite_pair hm]
  norm_num [sign]
  ring

private theorem unit_shift_low {N : ℕ} (hN : 3 ≤ N) (c : ℝ) :
    exterior N (harmonic 1 c probe) = 0 := by
  have low (s t : Bool) : exterior N (satellite 1 s t) = 0 := by
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply]
    split
    · rename_i hk
      have ne : k ≠ jumpInput 1 t (portSite s) := by
        rintro rfl
        obtain ⟨i, hi⟩ := hk
        have small : (jumpInput 1 t (portSite s) i).natAbs ≤ 3 := by
          cases s <;> cases t <;> fin_cases i <;> decide
        exact (not_lt_of_ge (small.trans hN)) hi
      exact lp.single_apply_ne _ _ _ ne
    · rfl
  simp only [probe, map_add, harmonic_port, map_smul, map_sub, low, sub_zero, smul_zero, add_zero]

/-- A missing unit shift gives a first-order error at every radius.
Both the surrogate solve defect and the true exterior residual vanish. -/
theorem retained_obstruction {N : ℕ} (hN : 3 ≤ N) {c η : ℝ}
    (cap : 2 * |c| * (1 / 3 + 1 / 9) ≤ η) (hη : η < 16 / 25) :
    let H := operator + harmonic 1 c
    Galerkin N source probe ∧ exterior N (H probe - source) = 0 ∧
    ‖inside N (H probe - source)‖ = 2 * |c| / 3 ∧
    ∃ x, H x = source ∧
      (16 / 25 - η) * (2 * |c| / 3) ≤ (‖operator‖ + η) ^ 2 * ‖inside 3 (probe - x)‖ := by
  intro H
  let r := harmonic 1 c probe
  have hr : H probe - source = r := by unfold H source; rw [add_apply, add_sub_cancel_left]
  have hn : ‖r‖ = 2 * |c| / 3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [outgoing_mass (by decide), div_pow, mul_pow, sq_abs]
    ring
  have he : ‖harmonic 1 c‖ ≤ η := (harmonic_norm 1 c).trans (by simpa using cap)
  obtain ⟨A, hA, _⟩ := hybrid_inverse _ he hη
  let x := A.symm source
  have hx : H x = source := by unfold H; rw [← hA]; exact A.apply_symm_apply source
  rw [hr, ← hn]
  refine ⟨⟨supported hN, by simp [source]⟩, unit_shift_low hN c, ?_, x, hx, ?_⟩
  · rw [inside, sub_apply, id_apply, unit_shift_low hN, sub_zero]
  let z := probe - x
  have hz : H z = r := by unfold z; rw [map_sub, hx, hr]
  have energy : (16 / 25 - η) * ‖z‖ ^ 2 ≤ ‖r‖ * ‖inside 3 z‖ := by
    have eq : ⟪H z, z⟫_ℝ = ⟪r, inside 3 z⟫_ℝ := by
      rw [hz]
      conv_rhs =>
        rw [inside, sub_apply, id_apply, inner_sub_right, ← exterior_inner,
          unit_shift_low (le_refl 3), inner_zero_left, sub_zero]
    exact ((hybrid_floor _ he z).trans_eq eq).trans (real_inner_le_norm _ _)
  have bound : ‖r‖ ≤ (‖operator‖ + η) * ‖z‖ := by
    rw [← hz]
    exact (H.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add le_rfl he)) (norm_nonneg _))
  by_cases zero : r = 0
  · rw [zero, norm_zero, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  rw [mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2)
    (sub_pos.mpr hη).le).trans ?_
  rw [mul_pow, mul_left_comm, mul_assoc _ ‖inside 3 _‖, mul_comm ‖inside 3 _‖]
  exact mul_le_mul_of_nonneg_left energy (sq_nonneg _)

private theorem pairing {m : ℕ} (hm : 3 < m) (c : ℝ) {x : Lattice}
    (hx : (operator + harmonic m c) x = source) :
    ((m : ℝ) ^ 2 + 9) * ⟪inside 3 (probe - x), readout⟫_ℝ =
      9 * ⟪(operator + harmonic m c) (probe - x), probe - x⟫_ℝ := by
  let z := probe - x
  have hz : (operator + harmonic m c) z = harmonic m c probe := by
    rw [show z = probe - x from rfl, map_sub, hx, source, add_apply, add_sub_cancel_left]
  have h0 := supported_inner (outside hm c) (supported (le_refl 3))
  have back : ⟪harmonic m c z, probe⟫_ℝ =
      -(9 / ((m : ℝ) ^ 2 + 9)) * ⟪z, harmonic m c probe⟫_ℝ := by
    rw [probe, inner_add_right, harmonic_reciprocal, harmonic_reciprocal, map_add,
      inner_add_right, mul_add]
  have h : ⟪inside 3 z, readout⟫_ℝ = ⟪operator z, probe⟫_ℝ := by
    rw [inside, sub_apply, id_apply, inner_sub_left, exterior_inner, low_readout,
      inner_zero_right, sub_zero, readout, adjoint_inner_right]
  change _ * ⟪inside 3 z, readout⟫_ℝ = 9 * ⟪(operator + harmonic m c) z, z⟫_ℝ
  rw [h, hz, real_inner_comm z (harmonic m c probe)]
  have he : ⟪operator z, probe⟫_ℝ = (9 / ((m : ℝ) ^ 2 + 9)) * ⟪z, harmonic m c probe⟫_ℝ := by
    rw [← hz, add_apply, inner_add_left, back] at h0
    linarith only [h0]
  rw [he, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (m : ℝ) ^ 2 + 9 ≠ 0)]

/-- A quantitative obstruction on the same low block as the upper estimate.
No smallness or sign of the base drift in operator norm is required. -/
theorem lower {m : ℕ} (hm : 3 < m) (c : ℝ) {η : ℝ}
    (he : ‖harmonic m c‖ ≤ η) (hη : η < 16 / 25) {x : Lattice}
    (hx : (operator + harmonic m c) x = source) :
    4 * (16 / 25 - η) * c ^ 2 ≤ ((m : ℝ) ^ 2 + 9) * (‖operator‖ + η) ^ 2 *
      ‖inside 3 (probe - x)‖ * ‖readout‖ := by
  let z := probe - x
  let H := operator + harmonic m c
  have hz : H z = harmonic m c probe := by
    rw [show z = probe - x from rfl, map_sub, hx, source, add_apply, add_sub_cancel_left]
  have bound : ‖harmonic m c probe‖ ≤ (‖operator‖ + η) * ‖z‖ := by
    rw [← hz]
    exact (H.le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add le_rfl he)) (norm_nonneg _))
  have mass := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [outgoing_mass (by omega), mul_pow] at mass
  have hγ := sub_pos.mpr hη
  have step : 9 * ⟪H z, z⟫_ℝ ≤
      ((m : ℝ) ^ 2 + 9) * (‖inside 3 z‖ * ‖readout‖) := by
    rw [← pairing hm c hx]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
  calc
    _ ≤ (‖operator‖ + η) ^ 2 * (9 * ((16 / 25 - η) * ‖z‖ ^ 2)) := by
      linarith only [mul_le_mul_of_nonneg_left mass hγ.le]
    _ ≤ (‖operator‖ + η) ^ 2 * (9 * ⟪H z, z⟫_ℝ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hybrid_floor _ he z) (by norm_num)) (sq_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left step (sq_nonneg _)).trans_eq (by unfold z; ring)

private theorem solve_unique {N : ℕ} {H : Lattice →L[ℝ] Lattice} {γ : ℝ}
    (hg : 0 < γ) (hH : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ) {f u v : Lattice}
    (hu : exterior N u = 0 ∧ exterior N (H u - f) = H u - f)
    (hv : exterior N v = 0 ∧ exterior N (H v - f) = H v - f) : u = v := by
  have hs : exterior N (u - v) = 0 := by rw [map_sub, hu.1, hv.1, sub_zero]
  have h := finite_norm_of_floor H hg hH hs (f := 0) (by
    rw [sub_zero, map_sub H, ← sub_sub_sub_cancel_right (H u) (H v) f,
      map_sub, hu.2, hv.2])
  simpa only [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] using h

/-- Choose the coefficient anew at each radius. The weight W may be
exp(ρm) or (1+m)^a. The finite inverse sees the true compression. -/
theorem weighted_obstruction {m N : ℕ} (hN : 3 ≤ N) (hm : N < m)
    {η W : ℝ} (hη₀ : 0 < η) (hη : η < 16 / 25) (hW : 1 ≤ W) :
    ∃ (c : ℝ) (H : Lattice ≃L[ℝ] Lattice) (F : Lattice →L[ℝ] Lattice),
      2 * |c| * (1 / 3 + (m : ℝ) / 9) * W = η ∧
      H.toContinuousLinearMap = operator + harmonic m c ∧
      (∀ f, exterior N (F f) = 0 ∧ exterior N (H (F f) - f) = H (F f) - f) ∧
      81 * (16 / 25 - η) * η ^ 2 ≤
        (((m : ℝ) + 3) * W) ^ 2 * ((m : ℝ) ^ 2 + 9) * (‖operator‖ + η) ^ 2 *
        ‖source‖ * ‖readout‖ * ‖(inside 3).comp ((H.symm.toContinuousLinearMap - F).comp (inside 3))‖ := by
  let c := η / (2 * (1 / 3 + (m : ℝ) / 9) * W)
  have hw : 0 < W := zero_lt_one.trans_le hW
  have hc : 0 < c := by unfold c; positivity
  have budget : 2 * |c| * (1 / 3 + (m : ℝ) / 9) * W = η := by
    rw [abs_of_pos hc]
    unfold c
    field_simp
  have he : ‖harmonic m c‖ ≤ η := (harmonic_norm m c).trans
    ((le_mul_of_one_le_right (by positivity) hW).trans_eq budget)
  obtain ⟨H, hH, _⟩ := hybrid_inverse _ he hη
  obtain ⟨F, hF⟩ := galerkin_map_of_floor _ (sub_pos.mpr hη) (by linarith only [hη₀])
    (hybrid_floor _ he) N
  refine ⟨c, H, F, budget, hH, ?_, ?_⟩
  · intro f
    simpa only [← hH, ContinuousLinearEquiv.coe_coe] using hF f
  have exactF : F source = probe := solve_unique (sub_pos.mpr hη) (hybrid_floor _ he)
    (hF source) (finite_solve hN hm c)
  let B := (inside 3).comp ((H.symm.toContinuousLinearMap - F).comp (inside 3))
  have measured : ‖inside 3 (probe - H.symm source)‖ ≤ ‖B‖ * ‖source‖ := by
    have hf : inside 3 source = source := by rw [inside, sub_apply, id_apply, low_source, sub_zero]
    have h := B.le_opNorm source
    change ‖inside 3 (H.symm (inside 3 source) - F (inside 3 source))‖ ≤ _ at h
    rw [hf, exactF, map_sub, norm_sub_rev, ← map_sub] at h
    exact h
  have hx : (operator + harmonic m c) (H.symm source) = source := by
    rw [← hH]
    exact H.apply_symm_apply source
  have cost := (lower (hN.trans_lt hm) c he hη hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left measured (by positivity)) (norm_nonneg _))
  have scale : 2 * c * (((m : ℝ) + 3) * W) = 9 * η := by
    rw [abs_of_pos hc] at budget
    linarith only [budget]
  calc
    _ = (((m : ℝ) + 3) * W) ^ 2 * (4 * (16 / 25 - η) * c ^ 2) := by
      linear_combination -(16 / 25 - η) * congrArg (fun a : ℝ => a ^ 2) scale
    _ ≤ _ := (mul_le_mul_of_nonneg_left cost (sq_nonneg _)).trans_eq (by unfold B; ring)

end
end Navier.CyclicTail.Lattice.LongJump

/-- info: 'Navier.CyclicTail.Lattice.LongJump.retained_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.retained_obstruction

/-- info: 'Navier.CyclicTail.Lattice.LongJump.weighted_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.LongJump.weighted_obstruction
