import Mhd.Hall.Layer.InverseTransfer

/-! Inverse error to continuous and matching midpoint error in the common mass norm. -/

noncomputable section

namespace Mhd.HallLayer.SpectralCut

open Propagation

/-- τ is total absolute guide-weighted time, and r² the eigenvalue cutoff. -/
def cost (η τ r : ℝ) : ℝ := 2 * r⁻¹ + 2 * η * r + τ * η * r ^ 3

namespace Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A B : E →ₗ[ℂ] E} {η r g t : ℝ}
  (h : Comparison A B η)

private theorem finish {τ : ℝ} (hr : 0 < r) {x y v : E} (keep : Conserved A x y)
    (step : ‖h.lift r y - v‖ ≤ ‖h.lift r x - x‖ +
      τ * (η * r ^ 3 * √(energy A x))) :
    ‖y - v‖ ≤ cost η τ r * √(energy A x) := by
  have init := (h.estimates hr (x := x) (y := x) (fun _ _ ↦ rfl)).1
  rw [norm_sub_rev] at init
  refine (norm_sub_le_norm_sub_add_norm_sub y (h.lift r y) v).trans ?_
  refine (add_le_add (h.estimates hr keep).1 (step.trans (add_le_add init le_rfl))).trans_eq ?_
  unfold cost
  ring

private theorem forcing (g : ℝ) {x y : E}
    (bound : ‖h.defect r y‖ ≤ η * r ^ 3 * √(energy A x)) :
    ‖(Complex.I * (g : ℂ)) • h.defect r y‖ ≤ |g| * (η * r ^ 3 * √(energy A x)) := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)

include h in
/-- Both endpoint transfers and the accumulated residual use the reference energy. -/
theorem flow {u v : ℝ → E} (hu : Flow A g u) (hv : Flow B g v)
    (init : v 0 = u 0) (ht : 0 ≤ t) (hr : 0 < r) :
    ‖u t - v t‖ ≤ cost η (t * |g|) r * √(energy A (u 0)) := by
  have keep := flow_conserved h.reference.isSymmetric hu
  apply h.finish hr (keep t)
  let z := fun s ↦ h.lift r (u s) - v s
  let R := fun s ↦ (Complex.I * (g : ℂ)) • h.defect r (u s)
  have hz (s : ℝ) : HasDerivAt z ((Complex.I * (g : ℂ)) • B (z s) + R s) s := by
    have d := (map_deriv (h.lift r) hu s).sub (hv s)
    rw [h.intertwine, smul_add, add_sub_right_comm, ← smul_sub, ← map_sub] at d
    exact d
  have result := flow_bound h.target.isSymmetric hz
    (fun s ↦ h.forcing g (h.estimates hr (keep s)).2) ht
  simpa only [z, init, mul_assoc t] using result

omit [FiniteDimensional ℂ E] in
private theorem average_bound {x y : E} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) :
    ‖(2 : ℂ)⁻¹ • (x + y)‖ ≤ c := by
  rw [norm_smul, norm_inv, Complex.norm_two]
  linarith [norm_add_le x y]

include h in
/-- The same signed schedule drives both generators. -/
theorem midpoint_schedule {u v : ℕ → E} {d : ℕ → ℝ} (hu : Schedule A d u) (hv : Schedule B d v)
    (init : v 0 = u 0) (m : ℕ) (hr : 0 < r) :
    ‖u m - v m‖ ≤ cost η (∑ j ∈ Finset.range m, |d j|) r * √(energy A (u 0)) := by
  have keep := schedule_conserved h.reference.isSymmetric hu
  apply h.finish hr (keep m)
  let z := fun n ↦ h.lift r (u n) - v n
  let avg := fun n ↦ (2 : ℂ)⁻¹ • (u (n + 1) + u n)
  let R := fun n ↦ (Complex.I * (d n : ℂ)) • h.defect r (avg n)
  have hz (n : ℕ) : z (n + 1) - z n =
      (Complex.I * (d n : ℂ)) • B ((2 : ℂ)⁻¹ • (z (n + 1) + z n)) + R n := by
    unfold z R avg
    rw [sub_sub_sub_comm, ← map_sub, hu n, hv n, map_smul, h.intertwine,
      smul_add, add_sub_right_comm, ← smul_sub, ← map_sub, map_smul, map_add,
      ← smul_sub, sub_add_sub_comm]
  have bound (n : ℕ) : ‖h.defect r (avg n)‖ ≤ η * r ^ 3 * √(energy A (u 0)) := by
    simp only [avg, map_smul, map_add]
    exact average_bound (h.estimates hr (keep _)).2 (h.estimates hr (keep _)).2
  have result := schedule_bound h.target.isSymmetric hz (fun n ↦ h.forcing (d n) (bound n)) m
  simpa only [z, init] using result

include h in
/-- The signed step d already includes the guide. There is no restriction on d. -/
theorem midpoint {u v : ℕ → E} {d : ℝ} (hu : Steps A d u) (hv : Steps B d v)
    (init : v 0 = u 0) (m : ℕ) (hr : 0 < r) :
    ‖u m - v m‖ ≤ cost η (m * |d|) r * √(energy A (u 0)) := by
  simpa using h.midpoint_schedule (d := fun _ ↦ d) hu hv init m hr

end Comparison

end Mhd.HallLayer.SpectralCut
