import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedGain

/-! # A local gain separates the entire spacetime component of a fold

A pointwise condition on four rows suffices. The intervening region
may leave the actual moving zero set, may go backwards in time and
may contain regular equilibria from other components.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIsolation

open Electrostatics Set Conditioned JointMixedTube JointMixedRegions JointMixedComponent
open JointWeakDeleteSpine JointMixedGain

set_option autoImplicit false
noncomputable section

def reach (m : ℕ) := ((2:ℝ)^(m+41))⁻¹

theorem positive (m : ℕ) : 0 < reach m := by unfold reach; positivity

private theorem small (m : ℕ) : reach m ≤ 1/2 := by
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ m+41 by omega)
  rw [pow_one] at h
  rw [reach,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

private theorem shrink {ρ δ : ℝ} {m : ℕ} (nn : 0 ≤ ρ) (le : ρ ≤ reach m)
    (est : ρ ≤ (2:ℝ)^m * (2048*δ + 2^40*ρ^2)) : ρ ≤ 2^(m+12)*δ := by
  unfold reach at le
  rw [← one_div,le_div_iff₀ (by positivity),pow_add] at le
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right le nn,est]

private theorem fine {m L : ℕ} (h : 2*m+54 ≤ L) :
    (2:ℝ)^(m+12) * ((2:ℝ)^L)⁻¹ < reach m := by
  unfold reach
  rw [← div_eq_mul_inv,← one_div,div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ} {w z : ℝ × Space}

def offset (p : Fin n → Space) (q Q : Fin n → ℝ) (w z : ℝ × Space) :=
  JointMixedGain.radius p (load q Q w.1) (Q-q) w.2 (z.1-w.1) (z.2-w.2)

theorem cont (p : Fin n → Space) (q Q : Fin n → ℝ) (w : ℝ × Space) :
    Continuous (offset p q Q w) := by
  unfold offset JointMixedGain.radius
  fun_prop

theorem center (p : Fin n → Space) (q Q : Fin n → ℝ) (w : ℝ × Space) :
    offset p q Q w w = 0 := by simp [offset,JointMixedGain.radius]

omit [NeZero n] in
theorem travel (q Q : Fin n → ℝ) (s t : ℝ) :
    load q Q s = load q Q t + (s-t) • (Q-q) := by
  unfold load
  rw [sub_smul]
  abel

def Controlled (p : Fin n → Space) (q Q : Fin n → ℝ) (w : ℝ × Space) (m : ℕ) :=
  Gain p (load q Q w.1) (Q-q) w.2 m

theorem contract {δ : ℝ} (live : ActiveLine q Q) (s : w ∈ singular p q Q)
    (gain : Controlled p q Q w m) (nonneg : 0 ≤ δ) (band : Band p (load q Q z.1) z.2 δ)
    (close : offset p q Q w z ≤ reach m) :
    offset p q Q w z ≤ 2^(m+12)*δ := by
  rw [travel q Q z.1 w.1] at band
  have st := step s.2.1 (live _ s.1) (close.trans (small m))
  exact shrink st.nonneg close (estimate s.2.1 s.2.2 (live _ s.1) gain nonneg band
    (close.trans (small m)))

theorem confined (live : ActiveLine q Q) (s : w ∈ singular p q Q)
    (gain : Controlled p q Q w m) (depth : 2*m+54 ≤ L) (hz : z ∈ region p q Q L w) :
    offset p q Q w z < reach m := by
  by_contra! le
  have hw : w ∈ region p q Q L w :=
    mem_connectedComponentIn (inside live s (by positivity))
  have mid := isPreconnected_connectedComponentIn.intermediate_value hw hz
    (cont p q Q w).continuousOn
  obtain ⟨v,hv,e⟩ := mid (show reach m ∈ Icc (offset p q Q w w) (offset p q Q w z)
    from ⟨by rw [center]; exact (positive _).le,le⟩)
  have low := (connectedComponentIn_subset _ _ hv).2
  exact (fine depth).not_ge (e ▸ contract (z := v) live s gain (by positivity) (of_near low) e.le)

/-- No other singular point can be reached, even through the whole
outer tube at the indicated precision. -/
theorem unique (live : ActiveLine q Q) (move : ∃ i, (Q-q) i ≠ 0)
    (s : w ∈ singular p q Q) (gain : Controlled p q Q w m) (depth : 2*m+54 ≤ L)
    (other : z ∈ singular p q Q) (hz : z ∈ region p q Q L w) : z = w := by
  have close := confined live s gain depth hz
  have lo := contract live s gain le_rfl (of_fold other.2.1 other.2.2) close.le
  rw [mul_zero,offset,JointMixedGain.radius,max_le_iff] at lo
  have sp := slope_pos (live _ s.1) s.2.1.1
  have bp := slope_pos move s.2.1.1
  have gp := Resolution.SplitScale.gap_pos s.2.1.1
  rw [div_le_iff₀ sp,div_le_iff₀ gp,zero_mul,zero_mul] at lo
  apply Prod.ext
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left lo.2 bp))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp lo.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIsolation
