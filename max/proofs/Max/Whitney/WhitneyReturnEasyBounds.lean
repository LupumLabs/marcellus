import Max.Whitney.WhitneySharpReturnLimit
import Max.Whitney.WhitneyReturnSwitchBound

/-! # Physical bounds outside the finite mixed-run region

A single peripheral gives a two-projection word with normalized coefficient one. Ten
switches give a coefficient of 12033/10285. The norm on each typed active space is
inherited from the Whitney fields, so the certified bridge bound is in the correct metric.
-/

namespace Max.WhitneyReturnEasyBounds

open WhitneyReturnRuns
open WhitneyReturnFanTransfer (Coord state label state_range transfer transfer_on_fields)
open WhitneyReturnFanCover (centerMetric centerRead runWord run_on_fields centerMetric_psd)
open WhitneyFiniteReturnControls (etaSq)
open WhitneyFiniteReturnPhysical (fanProjection fanProjection_eq_mesh physical_eta_sq)
open WhitneyFanGeometry (activeField commonSpace read box tables block_31_inner activeField_orthogonal)
open RemeshingProjectionCycle (wordMap loss word_loss two_targets_bound)
open WhitneyFiniteReturnCover (endpointSlack)
open PlanarL2 (Plane)
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

private abbrev Active (v : Visit) := ↥(LinearMap.range (state v))
private abbrev field (v : Visit) (x : Coord v) : Active v := ⟨state v x, x, rfl⟩

private theorem in_span (v : Visit) (z : Active v) :
    (z : Plane box) ∈ Submodule.span ℝ (Set.range (activeField (label v))) := by
  rw [← state_range]
  exact z.property

private def edge : Transfer Active := fun t s z =>
  ⟨fanProjection (label t) z, by
    obtain ⟨x, hx⟩ := z.property
    rw [← hx, transfer_on_fields]
    exact ⟨_, rfl⟩⟩

private theorem edge_field (t s : Visit) (x : Coord s) :
    edge t s (field s x) = field t (transfer t s x) := Subtype.ext (transfer_on_fields t s x)

private theorem edge_contracts (t s : Visit) (z : Active s) : ‖edge t s z‖ ≤ ‖z‖ := by
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((fanProjection (label t)).sq_contraction z)

private theorem bridge_contracts (b : Bridge) (p : Peripheral) (z : Active (.outer p)) :
    ‖b.apply edge p z‖ ≤ 10 / 13 * ‖z‖ := by
  have hz := in_span (.outer p) z
  cases p <;> cases b
  · change ‖fanProjection 3 (z : Plane box)‖ ≤ _
    rw [fanProjection_eq_mesh]
    exact FanBridgeGain.direct_bound commonSpace tables block_31_inner activeField_orthogonal hz
  · change ‖fanProjection 3 (fanProjection 0 (z : Plane box))‖ ≤ _
    simp only [fanProjection_eq_mesh]
    exact FanBridgeGain.centre_bound commonSpace tables activeField_orthogonal hz
  · change ‖fanProjection 1 (z : Plane box)‖ ≤ _
    rw [fanProjection_eq_mesh]
    exact FanBridgeGain.direct_bound_back commonSpace tables block_31_inner activeField_orthogonal hz
  · change ‖fanProjection 1 (fanProjection 0 (z : Plane box))‖ ≤ _
    simp only [fanProjection_eq_mesh]
    exact FanBridgeGain.centre_bound_back commonSpace tables activeField_orthogonal hz

private abbrev readField : Active .center →ₗ[ℝ] ℝ :=
  (innerₗ (Plane box) read).comp (LinearMap.range (state .center)).subtype

private abbrev η : ℝ := ‖(Submodule.span ℝ (Set.range (activeField 0))).starProjection read‖

private theorem read_bound (z : Active .center) : |readField z| ≤ η * ‖z‖ := by
  let K := Submodule.span ℝ (Set.range (activeField 0))
  have e := K.starProjection_inner_eq_zero read (z : Plane box) (in_span .center z)
  rw [inner_sub_left, sub_eq_zero] at e
  change |⟪read, (z : Plane box)⟫_ℝ| ≤ _
  rw [e]
  exact abs_real_inner_le_norm _ _

private theorem center_mass (x : Coord .center) : centerMetric x x = ‖state .center x‖ ^ 2 := by
  simp only [centerMetric, LinearMap.BilinForm.comp_apply, innerₗ_apply_apply, real_inner_self_eq_norm_sq]

private theorem field_read (x : Coord .center) : readField (field .center x) = centerRead x := rfl

private theorem field_replay (s : Visit) (w : List Visit) (x : Coord s) :
    replay edge s w (field s x) = field .center (replay transfer.toTransfer s w x) := by
  induction w generalizing s with
  | nil => exact edge_field .center _ _
  | cons t w ih =>
    rw [replay, edge_field, ih, replay]
    rfl

private theorem field_return {p : Peripheral} (r : Runs p) (x : Coord .center) :
    r.apply edge (edge (.outer p) .center (field .center x)) =
      field .center (r.linearReturn transfer x) := by
  rw [Runs.apply_eq_replay, edge_field, field_replay, Runs.linearReturn_apply, Runs.apply_eq_replay]

/-- The ten-switch cutoff holds with the older comparison coefficient and the correct read norm. -/
theorem ten_switch_gain {p : Peripheral} (r : Runs p) (count : 10 ≤ r.switches) (x : Coord .center) :
    let y := r.linearReturn transfer x
    (centerRead y - centerRead x) ^ 2 ≤ (12033 / 10285 : ℝ) * (etaSq : ℝ) *
      (centerMetric x x - centerMetric y y) := by
  dsimp only
  have h := gain_of_ten_switches (V := Active) edge edge_contracts bridge_contracts
    (read := readField) (η := η) (norm_nonneg _) read_bound r count (field .center x)
  dsimp only at h
  rw [field_return, field_read, field_read] at h
  change _ ≤ (12033 / 10285 : ℝ) * η ^ 2 *
    (‖state .center x‖ ^ 2 - ‖state .center (r.linearReturn transfer x)‖ ^ 2) at h
  simpa only [center_mass, physical_eta_sq] using h

private theorem member_repeats {p : Peripheral} (n : ℕ) {v : Visit} (hv : v ∈ repeats p n) :
    v = .center ∨ v = .outer p := by
  induction n with
  | zero => simp [repeats] at hv
  | succ n ih =>
    simp only [repeats, List.mem_cons] at hv
    exact hv.elim Or.inl (fun h => h.elim Or.inr ih)

private theorem single_displacement (p : Peripheral) (n : ℕ) (x : Coord .center) :
    let r := Runs.last (p := p) n
    let y := state .center x
    ‖wordMap (runWord r) y - y‖ ^ 2 ≤ 2 * loss (runWord r) y := by
  dsimp only
  refine two_targets_bound (fanProjection 0) (fanProjection (label (.outer p)))
    (state .center x) ?_ _ ?_ ?_
  · rw [fanProjection_eq_mesh]
    exact FanBridgeGain.mesh_fix_span commonSpace 0 (in_span .center (field .center x))
  · intro P hP
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hP
    change v ∈ (.outer p :: repeats p n) ++ [Visit.center] at hv
    have member : v = .center ∨ v = .outer p := by
      rcases List.mem_append.mp hv with ha | hb
      · rcases List.mem_cons.mp ha with hd | hr
        · exact Or.inr hd
        · exact member_repeats n hr
      · exact Or.inl (List.mem_singleton.mp hb)
    rcases member with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [run_on_fields, fanProjection_eq_mesh]
    exact FanBridgeGain.mesh_fix_span commonSpace 0 (in_span .center (field .center _))

/-- The one-run bound includes the fixed directions of the two projections. -/
theorem zero_switch_gain {p : Peripheral} (r : Runs p) (count : r.switches = 0) (x : Coord .center) :
    let y := r.linearReturn transfer x
    (centerRead y - centerRead x) ^ 2 ≤ (etaSq : ℝ) * (centerMetric x x - centerMetric y y) := by
  cases r with
  | next n b rest => simp [Runs.switches] at count
  | last n =>
    let r := Runs.last (p := p) n
    let y := r.linearReturn transfer x
    let z := field .center y - field .center x
    have cs := pow_le_pow_left₀ (abs_nonneg _) (read_bound z) 2
    rw [sq_abs, mul_pow, physical_eta_sq] at cs
    have disp := single_displacement p n x
    dsimp only at disp
    rw [word_loss, run_on_fields] at disp
    have e : readField z = centerRead y - centerRead x := by rw [map_sub, field_read, field_read]
    rw [e] at cs
    dsimp only
    rw [center_mass, center_mass]
    exact cs.trans (mul_le_mul_of_nonneg_left disp (by
      rw [WhitneyFiniteReturnControls.etaSq_value]
      norm_num))

private theorem loss_nonneg {p : Peripheral} (r : Runs p) (x : Coord .center) :
    0 ≤ centerMetric x x - centerMetric (r.linearReturn transfer x) (r.linearReturn transfer x) := by
  rw [center_mass, center_mass]
  have h := RemeshingProjectionCycle.wordMap_sq_contraction (runWord r) (state .center x)
  rw [run_on_fields] at h
  exact sub_nonneg.mpr h

private theorem endpoint_of_bound {p : Peripheral} (r : Runs p) (k : ℝ)
    (hk : k ≤ (WhitneySharpReturn.sharpGain : ℝ))
    (h : ∀ x : Coord .center, let y := r.linearReturn transfer x
      (centerRead y - centerRead x) ^ 2 ≤ k * (etaSq : ℝ) * (centerMetric x x - centerMetric y y)) :
    (endpointSlack centerMetric centerRead ((WhitneySharpReturn.sharpGain * etaSq : ℚ) : ℝ)
      LinearMap.id (r.linearReturn transfer)).IsPosSemidef := by
  apply (WhitneyFiniteReturnCover.endpointSlack_psd_iff centerMetric_psd.isSymm _).2
  intro x
  simp only [RemeshingSignedReturn.defect_apply, RemeshingSignedReturn.lossForm_apply,
    LinearMap.id_apply, Rat.cast_mul]
  exact (h x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by
    rw [WhitneyFiniteReturnControls.etaSq_value]; norm_num)) (loss_nonneg r x))

theorem zero_switch_psd {p : Peripheral} (r : Runs p) (count : r.switches = 0) :
    (endpointSlack centerMetric centerRead ((WhitneySharpReturn.sharpGain * etaSq : ℚ) : ℝ)
      LinearMap.id (r.linearReturn transfer)).IsPosSemidef := by
  apply endpoint_of_bound r 1
  · exact_mod_cast (show (1 : ℚ) ≤ WhitneySharpReturn.sharpGain by decide +kernel)
  · intro x
    simpa only [one_mul] using zero_switch_gain r count x

theorem ten_switch_psd {p : Peripheral} (r : Runs p) (count : 10 ≤ r.switches) :
    (endpointSlack centerMetric centerRead ((WhitneySharpReturn.sharpGain * etaSq : ℚ) : ℝ)
      LinearMap.id (r.linearReturn transfer)).IsPosSemidef := by
  apply endpoint_of_bound r (12033 / 10285)
  · calc
      (12033 / 10285 : ℝ) = ((12033 / 10285 : ℚ) : ℝ) := by norm_num
      _ ≤ _ := Rat.cast_le.mpr WhitneySharpReturn.sharpGain_exceeds_synchronized.2.le
  · exact ten_switch_gain r count

end

end Max.WhitneyReturnEasyBounds
