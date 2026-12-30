import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Radial
import Max.Hypotheses.PolyMax.Energy.Flux.Limits

/-! # Exclusion at the poles during a split

The old field has nonzero inverse-square coefficient at every pole.
Near the split site the correction can balance this coefficient only
at bounded distance in units of the separation. Near every other pole
the correction is bounded.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Metric
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {t : ℝ}

private theorem lower (hp : Function.Injective p) (hi : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (p i), x ≠ p i → |q i| / 2 < ‖x - p i‖ ^ 2 * ‖field p q x‖ := by
  have h := (Energy.Flux.pole_field hp q i).eventually
    (lt_mem_nhds (half_lt_self (abs_pos.mpr hi)))
  simpa only [dist_eq_norm, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff] using
    eventually_nhdsWithin_iff.mp h

theorem away_from_unsplit (hp : Function.Injective p) (hj : q j ≠ 0)
    (ne : j ≠ i) (e : Space) (t : ℝ) :
    ∀ᶠ z : ℝ × Space in 𝓝 (0,p j),
      ¬ Equilibrium (shift p i e z.1) (split q i t) z.2 := by
  have near (l : ℝ × Space → ℝ) (hc : ContinuousAt l (0,p j)) (h0 : l (0,p j) = 0) :
      ContinuousAt (fun z => radial e (l z) (z.2 - p i)) (0,p j) := by
    have h := (continuousAt_snd.sub (continuousAt_const (y := p i))).sub
      (hc.smul (continuousAt_const (y := e)))
    exact (continuousAt_const.div (h.norm.pow 3)
      (by simp [h0, sub_ne_zero.mpr (hp.ne ne)])).smul h
  have corr : ContinuousAt (fun z : ℝ × Space => ‖z.2 - p j‖ ^ 2 *
      ‖t • (radial e z.1 (z.2 - p i) - radial e 0 (z.2 - p i))‖) (0,p j) :=
    ((continuousAt_snd.sub continuousAt_const).norm.pow 2).mul
      (continuousAt_const.smul ((near _ continuousAt_fst rfl).sub
        (near _ continuousAt_const rfl))).norm
  have small := corr.eventually (gt_mem_nhds (a := |q j| / 2)
    (by simpa using half_pos (abs_pos.mpr hj)))
  filter_upwards [small, continuousAt_snd.eventually (lower hp hj)] with z h hz root
  have he := root.2
  rw [shift_field] at he
  apply (hz (by simpa using root.1 j.succ)).not_ge
  rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  exact le_of_lt h

theorem bounded_at_split (hp : Function.Injective p) (hi : q i ≠ 0)
    (e : Space) (ht : 0 < t) :
    ∃ R : ℝ, ∀ᶠ z : ℝ × Space in 𝓝 (0,p i),
      Equilibrium (shift p i e z.1) (split q i t) z.2 → ‖z.2 - p i‖ ≤ R * |z.1| := by
  obtain ⟨ρ,hρ,small⟩ := Metric.eventually_nhds_iff.mp
    (radial_near e (div_pos (half_pos (abs_pos.mpr hi)) ht))
  refine ⟨ρ⁻¹, ?_⟩
  filter_upwards [continuousAt_snd.eventually (lower hp hi)] with z hz root
  have off : z.2 ≠ p i := by simpa using root.1 i.succ
  let r := ‖z.2 - p i‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr off)
  let u := r⁻¹ • (z.2 - p i)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact inv_mul_cancel₀ hr.ne'
  have hx : p i + r • u = z.2 := by
    rw [show r • u = z.2 - p i from smul_inv_smul₀ hr.ne' _, add_sub_cancel]
  by_contra! bad
  have rel : dist (z.1 / r) 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    exact (inv_mul_lt_iff₀ hρ).mp bad
  have low : |q i| / 2 < ‖r ^ 2 • field p q z.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact hz off
  have eq := shift_radial p q i e t hr (z.1 / r) hu
  rw [mul_div_cancel₀ _ hr.ne', hx, root.2, smul_zero] at eq
  rw [eq_neg_of_add_eq_zero_left eq.symm, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at low
  exact ((lt_div_iff₀' ht).mp (small rel u hu)).not_ge low.le

end
end Max.Hypotheses.PolyMax.Challenge.Record
