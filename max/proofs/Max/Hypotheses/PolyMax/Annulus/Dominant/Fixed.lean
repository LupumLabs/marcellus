import Max.Hypotheses.PolyMax.Annulus.Dominant.Step
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! # Existence, uniqueness and regularity at an active weak site -/

namespace Max.Hypotheses.PolyMax.Annulus.Dominant

open Electrostatics Finset Metric Conditioned.WeakSite Filter Topology
open scoped NNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o i : Fin n} {M : ℝ} {x : Space}

namespace Background

variable {r : ℝ} (h : Background p q o i M r)

include h

theorem of_root (hx : x ∈ closedBall (p i) r) (root : Equilibrium p q x) :
    q i ≠ 0 ∧ step p q i x = x - p i := by
  have e := root.2
  rw [split_field p q i, sub_eq_zero] at e
  have a : q i ≠ 0 := by
    intro eq
    exact h.target_ne hx (by rw [← e, source, eq, zero_div, zero_smul])
  exact ⟨a, by rw [step, ← e, inverse_source a (sub_ne_zero.mpr (root.1 i))]⟩

private theorem of_fixed (nz : q i ≠ 0) (hx : x ∈ closedBall (p i) r)
    (fix : p i + step p q i x = x) : Equilibrium p q x := by
  have hm := h.pos
  have eq : x - p i = step p q i x := sub_eq_iff_eq_add'.mpr fix.symm
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      exact sub_ne_zero.mp (eq ▸ h.step_ne nz hx)
    exact dist_pos.mp <| lt_trans (by positivity) (h.separated hx j hj)
  · rw [split_field p q i, eq, h.step_source nz hx, sub_self]

theorem regular (hx : x ∈ closedBall (p i) r) (root : Equilibrium p q x) :
    Nondegenerate p q x := by
  obtain ⟨nz, -⟩ := h.of_root hx root
  obtain ⟨D, d, bd⟩ := h.step_deriv nz hx
  have dh : HasFDerivAt (recover p q i) (ContinuousLinearMap.id ℝ Space - D) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub d
  have jr := (recover_deriv (a := p i) (p := p) nz
    (by simpa only [Function.update_eq_self] using root)).2
  rw [Function.update_eq_self, dh.fderiv] at jr
  refine ⟨root, ?_⟩
  rw [fderiv_field root.1]
  suffices inj : Function.Injective (jacobian p q x) from
    ⟨inj, (LinearMap.injective_iff_surjective (f := (jacobian p q x).toLinearMap)).mp inj⟩
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  change jacobian p q x v = 0 at hv
  rw [jr, sub_apply, ContinuousLinearMap.id_apply] at hv
  have hu := sub_ne_zero.mpr (root.1 i)
  have z := derivative_lower (q i) hu (v - D v)
  rw [hv, norm_zero] at z
  have e : v = D v := sub_eq_zero.mp <| norm_le_zero_iff.mp <|
    nonpos_of_mul_nonpos_right z <| div_pos (abs_pos.mpr nz) (pow_pos (norm_pos_iff.mpr hu) _)
  have f := bd v
  rw [← e] at f
  exact norm_le_zero_iff.mp (by linarith)

/-- Exactly one equilibrium in the closed ball of each active weak site. -/
theorem unique (nz : q i ≠ 0) :
    ∃ z ∈ closedBall (p i) r, Equilibrium p q z ∧
      ∀ y ∈ closedBall (p i) r, Equilibrium p q y → y = z := by
  have hm := h.pos
  let S := closedBall (p i) r
  let T := fun z => p i + step p q i z
  have inv : Set.MapsTo T S S := by
    intro y hy
    rw [show T y ∈ S ↔ dist (p i + step p q i y) (p i) ≤ r from mem_closedBall,
      dist_eq_norm, add_sub_cancel_left]
    refine (h.step_small nz hy).trans (le_trans ?_ h.reach)
    have l := pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ M) (by decide : 1 ≤ 10)
    rw [pow_one] at l
    gcongr
  have der (y) (hy : y ∈ S) : HasFDerivWithinAt T (fderiv ℝ T y) S y ∧
      ‖fderiv ℝ T y‖ ≤ (1 / 2 : ℝ) := by
    obtain ⟨D, d, bd⟩ := h.step_deriv nz hy
    have dt : HasFDerivAt T D y := d.const_add _
    rw [dt.fderiv]
    exact ⟨dt.hasFDerivWithinAt, D.opNorm_le_bound (by norm_num) bd⟩
  have lip (y) (hy : y ∈ S) (z) (hz : z ∈ S) : dist (T y) (T z) ≤ 1 / 2 * dist y z := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (der w hw).1) (fun w hw => (der w hw).2) hz hy
  have contract : ContractingWith (⟨1 / 2, by norm_num⟩ : ℝ≥0) (inv.restrict T S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun y z => lip y y.property z z.property⟩
    change (1 / 2 : ℝ) < 1
    norm_num
  have hc : p i ∈ S := mem_closedBall_self ((div_pos zero_lt_one hm).le.trans h.reach)
  obtain ⟨z, hz, fix, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete inv contract hc (edist_ne_top _ _)
  have zfix : T z = z := fix
  refine ⟨z, hz, h.of_fixed nz hz zfix, fun y hy root => ?_⟩
  have yfix : T y = y := by simp [T, (h.of_root hy root).2]
  have a := lip y hy z hz
  rw [yfix, zfix] at a
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

end Background

variable (h : Dominant p q o M)

include h

theorem of_root (hi : i ≠ o) (hx : x ∈ closedBall (p i) (1/M)) (root : Equilibrium p q x) :
    q i ≠ 0 ∧ step p q i x = x - p i :=
  (h.background hi).of_root hx root

theorem regular (hi : i ≠ o) (hx : x ∈ closedBall (p i) (1/M)) (root : Equilibrium p q x) :
    Nondegenerate p q x :=
  (h.background hi).regular hx root

theorem unique (hi : i ≠ o) (nz : q i ≠ 0) :
    ∃ z ∈ closedBall (p i) (1/M), Equilibrium p q z ∧
      ∀ y ∈ closedBall (p i) (1/M), Equilibrium p q y → y = z :=
  (h.background hi).unique nz

end
end Max.Hypotheses.PolyMax.Annulus.Dominant
