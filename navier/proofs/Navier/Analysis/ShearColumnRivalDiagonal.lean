import Navier.Analysis.ShearColumnRival
import Navier.Analysis.ShearColumnImbalance

/-!
#. The two-sided compression passes the diagonal tests

Take the real roll z(±1,0) = -B. At (1,1), (1,-1), and (0,1) put
P, -M, and -iL. This phase choice aligns the central mode with the
source. The diagonal convolution uses all six scalar coefficients.
The high scalar and the roll outside the unit waves vanish.
-/

namespace Navier.Shear.Nonlinear.Column.Rival.Orbit

open Set Real Pair

set_option autoImplicit false
noncomputable section

variable {T t L P M B : ℝ}

private theorem feeds (hP : 0 ≤ P) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    Feeds (B * (P - M)) P M B 0 0 := by
  have hd : Domain 0 0 0 0 0 :=
    ⟨by simp, by simp, by simp, by unfold mass; simp,
      ⟨by simp, by simp, by unfold cost; simp⟩⟩
  refine ⟨P, -↑M, 0, -↑B, 0, 0, 0, (Complex.norm_of_nonneg hP).symm,
    by rw [norm_neg, Complex.norm_of_nonneg hM], hd, ?_, hB, le_rfl, ?_⟩
  · simp
  · norm_num [transferSq, axial, outer, tail, Complex.sq_norm, Complex.normSq_apply]
    exact le_of_eq (by ring)

private def scalar (L P M : ℝ) (k : Index) : ℂ :=
  if k = (0,1) then -Complex.I * L else if k = (0,-1) then Complex.I * L else
  if k = (1,1) ∨ k = (-1,-1) then P else
  if k = (1,-1) ∨ k = (-1,1) then -↑M else 0

private def velocity (B : ℝ) (k : Index) : ℂ :=
  if k = (1,0) ∨ k = (-1,0) then -↑B else 0

private theorem drives (hE : L^2 + P^2 + M^2 ≤ 1) :
    Drives (-2 * B * L) B := by
  let S : Finset Index := {(0,1), (0,-1), (1,1), (-1,-1), (1,-1), (-1,1)}
  let V : Finset Index := {(1,0), (-1,0)}
  have hs : HasSum (fun k => ‖scalar L P M k‖^2) (2 * (L^2 + P^2 + M^2)) := by
    have off : ∀ k ∉ S, ‖scalar L P M k‖^2 = 0 := by
      intro k hk
      simp [S] at hk
      simp [scalar, hk]
    convert hasSum_sum_of_ne_finset_zero off using 1
    norm_num [S, scalar, Prod.ext_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
    infer_instance
  have hv : HasSum (mass 0 (velocity B)) (2 * B^2) := by
    have off : ∀ k ∉ V, mass 0 (velocity B) k = 0 := by
      intro k hk
      simp [V] at hk
      simp [mass, velocity, hk]
    convert hasSum_sum_of_ne_finset_zero off using 1
    norm_num [V, mass, velocity, Prod.ext_iff, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
    infer_instance
  refine ⟨_, _, _, hs.summable, hv.summable, hs.tsum_eq.trans_le (by linarith only [hE]),
    hv.tsum_eq.le, ?_⟩
  rw [tsum_eq_sum (s := V), tsum_eq_sum (s := V)]
  · norm_num [V, velocity, scalar, Prod.ext_iff, Prod.mk_sub_mk, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    linarith only [(le_abs_self (B*L)).trans_eq (abs_mul B L)]
  all_goals
    intro k hk
    simp [V] at hk
    simp [velocity, hk]

private theorem drop {f : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 T, ∃ d, HasDerivWithinAt f d (Icc 0 T) s ∧ d ≤ 0) :
    f t ≤ f 0 := by
  have ct : ContinuousOn f (Icc 0 T) := fun s hs => (h s hs).choose_spec.1.continuousWithinAt
  apply PassivePath.decreases ht.1 (ct.mono (Icc_subset_Icc_right ht.2))
  intro s hs
  have le := hs.2.trans_le ht.2
  obtain ⟨d, hd, neg⟩ := h s ⟨hs.1, le.le⟩
  exact ⟨d, hd.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE le) (Icc_subset_Icc_left hs.1)), neg⟩

variable (o : Orbit T)

/-- Both indicated signed coefficients are nonnegative in the oscillator
coordinates, so their difference really is the difference of moduli. -/
theorem sides (peak : LinearPeak T) (ht : t ∈ Icc 0 T) : 0 ≤ o.P t ∧ 0 ≤ o.M t := by
  have low (s : ℝ) (hs : s ∈ Icc 0 T) : o.L s ≤ 0.62 := by
    have cap := drop (f := fun u => o.L u - 0.94 * u) hs fun u hu =>
      ⟨_, (o.low u hu).sub ((hasDerivWithinAt_id u _).const_mul 0.94),
        by linarith only [o.bound u hu]⟩
    linarith only [cap, hs.2, peak.time.2, o.initial.1]
  have cap := drop (f := fun u => -o.D u - 0.62 * exp u ^ 2) ht (by
    intro s hs
    refine ⟨_, (o.diff s hs).neg.sub
      (((hasDerivAt_exp s).fun_pow 2).const_mul 0.62).hasDerivWithinAt, ?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (low s hs) (sq_nonneg (exp s)), sq_nonneg (exp s)])
  have top : exp t ≤ 2 := by
    refine (exp_le_exp.mpr ht.2).trans ?_
    apply le_of_mul_le_mul_left _ (exp_pos (-T))
    rw [← exp_add, neg_add_cancel, exp_zero]
    linarith only [peak.coordinate.1]
  rw [o.initial.2.1, exp_zero] at cap
  have p : 0 ≤ 1 + o.D t := by
    linarith only [cap, pow_le_pow_left₀ (exp_pos _).le top 2]
  have m := sub_nonneg.mpr (o.bound t ht)
  unfold Orbit.P Orbit.M
  constructor <;> positivity

/-- The energy, low coordinate and source are literally those of the
earlier passive path. The roll has no higher components. -/
def diagonal (peak : LinearPeak T) : DiagonalPath o.response T where
  toPassivePath := o.path
  gap := fun s => o.P s - o.M s
  continuous := by
    intro s hs
    obtain ⟨p, m, _⟩ := o.equations hs
    exact (p.sub m).continuousWithinAt
  detector := by rw [o.start.1, o.start.2.1, sub_zero]
  coupled := by
    intro s hs
    have h := Ico_subset_Icc_self hs
    have nh : Icc 0 T ∈ nhdsWithin s (Ici s) :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)
    obtain ⟨p, m, l, w⟩ := o.equations h
    obtain ⟨hp, hm⟩ := o.sides peak h
    have hb : 0 ≤ Rival.rate T s := by unfold Rival.rate roll; positivity
    refine ⟨_, _, _, _, o.P s, o.M s, Rival.rate T s, 0, 0,
      (o.dissipation h).mono_of_mem_nhdsWithin nh, l.mono_of_mem_nhdsWithin nh,
      w.mono_of_mem_nhdsWithin nh, (p.sub m).mono_of_mem_nhdsWithin nh, rfl,
      by rw [zero_pow (by decide : 2 ≠ 0), add_zero]; exact le_rfl,
      by rw [add_zero], feeds hp hm hb, ?_, le_rfl⟩
    rw [show -o.P s - Rival.rate T s * o.L s - (-o.M s + Rival.rate T s * o.L s) +
      (o.P s - o.M s) = -2 * Rival.rate T s * o.L s by ring]
    have e := drop (f := o.E) h fun u hu =>
      ⟨_, o.dissipation hu, by linarith only [sq_nonneg (o.P u), sq_nonneg (o.M u)]⟩
    exact drives (P := o.P s) (M := o.M s) (e.trans_eq o.path.initial.1)

/-- The diagonal relaxation itself contains a budget-four overshoot. -/
theorem diagonal_violates (peak : LinearPeak T) :
    ∃ c : Response ℝ, Nonempty (DiagonalPath c T) ∧
      c.energy (launch T) = 4 ∧ 2.45613 < c.amplitude (launch T) ∧
      ¬c.Supports 1.68 0.192 := by
  obtain ⟨q, _, e, h, no⟩ := Rival.violates peak
  exact ⟨q.response, ⟨q.diagonal peak⟩, e, h, no⟩

end
end Navier.Shear.Nonlinear.Column.Rival.Orbit

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.sides' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.sides

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.diagonal

/-- info: 'Navier.Shear.Nonlinear.Column.Rival.Orbit.diagonal_violates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Rival.Orbit.diagonal_violates
