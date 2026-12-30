import Max.Hypotheses.PolyMax.Challenge.Record.Birth.Basic

/-! # The correction field of a split charge

In units of the distance to the fixed member of the pair, the correction
depends only on direction and the relative separation of the sites.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Metric
set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def radial (e : Space) (l : ℝ) (u : Space) : Space :=
  (1 / ‖u - l • e‖ ^ 3) • (u - l • e)

/-- Small relative separation changes the unit field uniformly in direction. -/
theorem radial_near (e : Space) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l in 𝓝 (0 : ℝ), ∀ u : Space, ‖u‖ = 1 → ‖radial e l u - u‖ < δ := by
  suffices ∀ᶠ l in 𝓝 (0 : ℝ), ∀ u ∈ sphere (0 : Space) 1, ‖radial e l u - u‖ < δ by
    simpa only [mem_sphere, dist_zero_right] using this
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  rw [mem_sphere, dist_zero_right] at hu
  have h : ContinuousAt (fun z : ℝ × Space => z.2 - z.1 • e) (0,u) :=
    continuousAt_snd.sub (continuousAt_fst.smul continuousAt_const)
  have hc : ContinuousAt (fun z : ℝ × Space => ‖radial e z.1 z.2 - z.2‖) (0,u) :=
    (((continuousAt_const.div (h.norm.pow 3) (by simp [hu])).smul h).sub continuousAt_snd).norm
  exact hc.eventually (gt_mem_nhds (by simpa [radial, hu] using hδ))

/-- Subtract the coincident configuration. Only the moving head changes. -/
theorem shift_field (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (e : Space)
    (t s : ℝ) (x : Space) :
    field (shift p i e s) (split q i t) x = field p q x +
      t • (radial e s (x - p i) - radial e 0 (x - p i)) := by
  have head (a : Space) :
      field (Fin.cons a p) (split q i t) x =
      t • ((1 / ‖x - a‖ ^ 3) • (x - a)) +
        ∑ j, (split q i t j.succ / dist x (p j) ^ 3) • (x - p j) := by
    rw [field, Fin.sum_univ_succ]
    simp [weight, dist_eq_norm, smul_smul, div_eq_mul_inv]
  rw [← same p q i t, shift, duplicate, head, head, smul_sub t (radial ..)]
  simp only [radial, zero_smul, sub_zero, ← sub_sub]
  exact (show ∀ a b c : Space, a + c = b + c + (a - b) by intros; abel) _ _ _

private theorem scale_radial (e : Space) {r : ℝ} (hr : 0 < r) (l : ℝ) (u : Space) :
    r ^ 2 • radial e (r * l) (r • u) = radial e l u := by
  rw [radial, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    mul_pow, smul_smul, smul_smul, radial]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, one_mul]
  field_simp

/-- Compare the two fields at radius r for a separation of r times l. -/
theorem shift_radial (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (e : Space) (t : ℝ) {r : ℝ} (hr : 0 < r) (l : ℝ) {u : Space} (hu : ‖u‖ = 1) :
    r ^ 2 • field (shift p i e (r * l)) (split q i t) (p i + r • u) =
    r ^ 2 • field p q (p i + r • u) + t • (radial e l u - u) := by
  have zero := scale_radial e hr 0 u
  rw [mul_zero] at zero
  rw [shift_field, add_sub_cancel_left, smul_add, smul_comm (r ^ 2) t, smul_sub,
    scale_radial e hr, zero]
  simp [radial, hu]

end
end Max.Hypotheses.PolyMax.Challenge.Record
