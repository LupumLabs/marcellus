import Max.Hypotheses.PolyMax.Realization.Arcs
import Max.Hypotheses.PolyMax.Realization.Integer
import Max.Hypotheses.PolyMax.Realization.Pair
import Max.Hypotheses.PolyMax.Realization.Regular

/-! # Positive and mixed-sign lower bounds on rational unit sites -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Inversion Filter Topology

set_option autoImplicit false
noncomputable section

variable {D N : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {b r : ℝ}

theorem positiveSize_four (hd : 3 ≤ D) : 4 ≤ positiveSize D := by
  unfold positiveSize gridSize
  have : 4 ≤ (D+1)^2 := by nlinarith
  omega

theorem clusterSize_pos (hd : 3 ≤ D) : 0 < clusterSize D := by
  have h : 3 * 2 * 1 ≤ D * (D-1) * (D-2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hd (by omega)) (by omega)
  unfold clusterSize
  omega

/-- The number of selected roots plus the index contribution. -/
def positiveCount (N D : ℕ) := N - 1 + clusterSize D + HarmonicJet.δ D

/-- Rational unit sites and rational strictly positive charges.
The local and global counts hold for the same physical configuration. -/
theorem positive_example (hd : 3 ≤ D) (size : positiveSize D ≤ N) (hr : 0 < r) :
    ∃ (p : Fin N → Space) (q : Fin N → ℝ), RationalSites p ∧ RegularWeights p q ∧
      (∀ i, 0 < q i) ∧ Cluster p q D (Metric.ball 0 r) ∧
      positiveCount N D ≤ {x | Equilibrium p q x}.ncard := by
  have four := (positiveSize_four hd).trans size
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨_, inj, unit, all⟩ := positive_cluster size
  obtain ⟨_, pos, cl⟩ := all r hr
  obtain ⟨u, w, sites, good, pw, near⟩ := cl.positive_near Metric.isOpen_ball four inj unit pos
  exact ⟨u, w, sites, good, pw, near, near.positive_count sites.inj pw good.regular⟩

private theorem mixed [NeZero N] (hd : 3 ≤ D) {U : Set Space}
    (high : ∀ i, b < p i 1) (nz : ∀ i, q i ≠ 0) (cl : Cluster p q D U)
    (low : ∀ x ∈ U, x 1 < b) : (∃ i, 0 < q i) ∧ ∃ i, q i < 0 := by
  obtain ⟨x, _, good, _⟩ := cl
  obtain ⟨inside, reg⟩ := good ⟨0, clusterSize_pos hd⟩
  exact both_signs_of_below nz high reg.1 (low _ inside)

/-- One fixed rational configuration of sites works for every pair
of observation scales. The two clusters and the stated total count
hold simultaneously, with all equilibria regular. -/
theorem signed_example (hd : 3 ≤ D) (size : 4*D ≤ N) (cap : b < 1) :
    ∃ p : Fin N → Space, RationalSites p ∧ (∀ i, b < p i 1) ∧
      (∀ i, p i 0 = 0 ∨ p i 2 = 0) ∧
      ∀ r : ℝ, 0 < r → ∀ R : ℝ, ∃ q : Fin N → ℝ, RegularWeights p q ∧
        ((∃ i, 0 < q i) ∧ ∃ i, q i < 0) ∧
        Cluster p q D {x | 0 < ‖x‖ ∧ ‖x‖ < r} ∧ Cluster p q D {x | R < ‖x‖} ∧
        2 * clusterSize D ≤ {x | Equilibrium p q x}.ncard := by
  letI : NeZero N := ⟨by omega⟩
  let c := max b (1/2)
  have hc : c < 1 := max_lt cap (by norm_num)
  have cp : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (le_max_right _ _)
  obtain ⟨p, inj, unit, span, rat, high, flat, cover⟩ := arcs (by omega : 2 ≤ D) size hc
  have sites : RationalSites p := ⟨inj, unit, span, rat⟩
  refine ⟨p, sites, fun i => lt_of_le_of_lt (le_max_left _ _) (high i), flat, ?_⟩
  intro r hr R
  have rp : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨a, ha, small⟩ := exists_between (lt_min (lt_min hr cp) (inv_pos.mpr rp))
  obtain ⟨⟨ar, ac⟩, far⟩ := (lt_min_iff.mp small).imp_left lt_min_iff.mp
  have h1 := ac.trans hc
  let U := {x : Space | (0 < ‖x‖ ∧ ‖x‖ < min r 1) ∧ x 1 < c}
  let V := {x : Space | max 1 R < ‖x‖}
  have hu : IsOpen U :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter
        (isOpen_lt (PiLp.continuous_apply _ _ _) continuous_const)
  have hv : IsOpen V := isOpen_lt continuous_const continuous_norm
  have u : a • e ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [norm_axis ha]
      exact ⟨ha, lt_min ar h1⟩
    · simpa [e, PiLp.smul_apply] using ac
  have v : a⁻¹ • e ∈ V := by
    change max 1 R < ‖a⁻¹ • e‖
    rw [norm_axis (inv_pos.mpr ha)]
    exact (lt_inv_comm₀ rp ha).mpr far
  obtain ⟨_, first, second⟩ := Covered.pair cover inj unit ha h1 (hu.mem_nhds u) (hv.mem_nhds v)
  obtain ⟨q, good, left, right⟩ := (sites.signed_near first second hu hv).exists
  have disj : Disjoint U V := Set.disjoint_left.mpr fun x hx hy =>
    (lt_min_iff.mp hx.1.2).2.not_ge (le_trans (le_max_left _ _) (le_of_lt hy))
  exact ⟨q, good, mixed hd high good.nonzero left (fun _ h => h.2),
    left.mono (fun _ h => ⟨h.1.1, (lt_min_iff.mp h.1.2).1⟩),
    right.mono (fun x h => lt_of_le_of_lt (le_max_right 1 R) (show max 1 R < ‖x‖ from h)),
    left.pair_count right disj good.finite⟩

end
end Max.Hypotheses.PolyMax.Realization
