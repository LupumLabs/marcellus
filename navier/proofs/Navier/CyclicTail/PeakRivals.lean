import Navier.CyclicTail.PeakExclusion
import Navier.CyclicTail.PeakSymmetry

/-!
# A common test for all rival sectors

Only the signed trial changes at each node. The full-space reconstruction
charge and the 1/200 interpolation grid can be reused.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open Set ContinuousLinearMap Symmetry

set_option autoImplicit false
noncomputable section

section Observation

variable {P N U : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Project both synthesis maps. In particular the damping term must see Qx. -/
theorem rival_energy {G : Lattice →L[ℝ] Lattice} {Zp : P →L[ℝ] Lattice}
    {Zm : N →L[ℝ] Lattice} {b : ℝ} (hb : 0 ≤ b)
    (energy : ∀ x, ‖G x‖ ^ 2 ≤ b * ‖x‖ ^ 2 + ‖adjoint Zp x‖ ^ 2 - ‖adjoint Zm x‖ ^ 2)
    (x : Lattice) :
    ‖G.comp rivals x‖ ^ 2 ≤ b * ‖x‖ ^ 2 + ‖adjoint (rivals.comp Zp) x‖ ^ 2 -
      ‖adjoint (rivals.comp Zm) x‖ ^ 2 := by
  rw [comp_apply, adjoint_comp, adjoint_comp, rivals_adjoint, comp_apply, comp_apply]
  exact (energy _).trans (sub_le_sub (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (rivals_le x) 2) hb) _) le_rfl)

theorem rival_columns {ι : Type*} [Fintype ι] {Zp : P →L[ℝ] Lattice}
    {B : U →L[ℝ] P} {Y : U →L[ℝ] Lattice} {τ : ℝ} (e : OrthonormalBasis ι ℝ P)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ τ) :
    ∑ i, ‖(rivals.comp Zp) (e i) - (rivals.comp Y) (adjoint B (e i))‖ ^ 2 ≤ τ := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) columns
  rw [comp_apply, comp_apply, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (rivals_le _) 2

end Observation

/-- Nineteen inclusive node bounds. Each uses the same orthogonal complement. -/
def RivalNodes : Prop :=
  ∀ i : ℕ, 47 ≤ i → i ≤ 65 → ‖(weightedFlow (i / (200 : ℝ))).comp rivals‖ ≤ 1.0142

def candidateGainSq (t : ℝ) : ℝ := ‖(weightedFlow t).comp candidate‖ ^ 2

theorem candidate_included (t : ℝ) : candidateGainSq t ≤ ‖weightedFlow t‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (restricted_le _ _ candidate_le) 2

variable {t : ℝ}

theorem RivalNodes.ceiling (h : RivalNodes) (ht : t ∈ Icc (47 / 200 : ℝ) (13 / 40)) :
    ‖(weightedFlow t).comp rivals‖ ^ 2 < 1.029 := by
  obtain ⟨i, ha, hb, mem⟩ := cell_cover (a := 47) (b := 65) (n := 200) (t := t)
    (by norm_num) (by decide) (by norm_num; exact ht.1) (by norm_num; linarith only [ht.2])
  have width : ((i + 1 : ℕ) : ℝ) / 200 - i / 200 = 1 / 200 := by push_cast; ring
  let b : ℝ := 1.0142 ^ 2 / (1 - 207698 / 1875 * (1 / 200) ^ 2 / 8)
  have bp : 0 ≤ b := by norm_num [b]
  refine lt_of_le_of_lt ?_ (show b < 1.029 by norm_num [b])
  apply (Real.le_sqrt (norm_nonneg _) bp).mp
  refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
  apply (Real.le_sqrt (norm_nonneg _) bp).mpr
  have node (j : ℕ) (lo : 47 ≤ j) (hi : j ≤ 65) :
      ‖weightedFlow (j / (200 : ℝ)) (rivals x)‖ ^ 2 ≤ 1.0142 ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [comp_apply, hx, mul_one] using
      ((weightedFlow (j / (200 : ℝ))).comp rivals).le_of_opNorm_le (h j lo hi) x
  have bound := cell_bound_vector (mem.1.trans mem.2) (by rw [width]; norm_num) (rivals x)
    (node i ha hb.le) (node (i+1) (by omega) hb) mem
  rw [width] at bound
  exact bound

theorem RivalNodes.dominance (h : RivalNodes) (ht : t ∈ Icc (47 / 200 : ℝ) (13 / 40))
    (high : peakLower < ‖weightedFlow t‖) : ‖weightedFlow t‖ ^ 2 = candidateGainSq t := by
  have low := (h.ceiling ht).trans (show (1.029 : ℝ) < ‖weightedFlow t‖ ^ 2 from
    lt_trans (by norm_num [peakLower] : (1.029 : ℝ) < peakLower ^ 2)
      (pow_lt_pow_left₀ high (by norm_num [peakLower]) (by decide)))
  have lt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) low
  rw [norm_flow] at lt ⊢
  rw [max_eq_left (lt_of_not_ge (fun e => lt.ne (max_eq_right e).symm)).le]
  rfl

theorem candidate_positive {s : ℝ} (high : 0 < candidateGainSq s) (t : ℝ) :
    0 < candidateGainSq t := by
  apply pow_pos
  apply norm_pos_iff.mpr
  intro h
  have hz : (weightedFlow s).comp candidate = 0 := by
    change weightedFlow t * candidate = 0 at h
    change weightedFlow s * candidate = 0
    rw [← sub_add_cancel s t, weightedFlow_add, mul_assoc, h, mul_zero]
  simp [candidateGainSq, hz] at high

theorem RivalNodes.comparison (h : RivalNodes) (high : 1.0159738 ^ 2 ≤ candidateGainSq 0.27609) :
    PeakCellComparison candidateGainSq where
  high := high
  positive t _ := candidate_positive (lt_of_lt_of_le (by norm_num) high) t
  included t _ := candidate_included t
  rivals t ht above := (h.dominance ⟨by linarith only [ht.1], by linarith only [ht.2]⟩ above).le

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rival_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rival_energy

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.rival_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.rival_columns

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.ceiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.ceiling

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.dominance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.dominance

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.comparison
