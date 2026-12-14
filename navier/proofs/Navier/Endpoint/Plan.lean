import Navier.Endpoint.Radius
import Navier.Endpoint.TailBound

/-! One request fixes the source, operator, duration and finite arithmetic plan. -/

namespace Navier.Endpoint.Uniformization

open Navier.SourceProofs

def requestStiffness (request : Request) : Stiffness :=
  ⟨request.duration * request.ring.outgoing, mul_nonneg request.duration_positive.le
    (add_nonneg (decode_nonneg _) (decode_nonneg _))⟩

structure Plan (request : Request) where
  active : 0 < request.ring.outgoing
  scale : ℚ
  scale_positive : 0 < scale
  normalized : request.source.mass ≤ scale
  grid : Grid
  resolved : (requestStiffness request).val ≤ grid.scale
  tail : TailBound (requestStiffness request)

abbrev Plan.kernel {request : Request} (plan : Plan request) : Kernel := ⟨request.ring, plan.active⟩

def Plan.source {request : Request} (plan : Plan request) : Vector plan.kernel :=
  fun i => request.source.rational i / plan.scale

theorem Plan.source_nonnegative {request : Request} (plan : Plan request) : ∀ i, 0 ≤ plan.source i :=
  fun _ => div_nonneg (decode_nonneg _) plan.scale_positive.le

theorem Plan.source_mass {request : Request} (plan : Plan request) :
    (∑ i, plan.source i) = request.source.mass / plan.scale := by
  change (∑ i : Fin request.ring.cells, request.source.rational i / plan.scale) =
    (∑ i : Fin request.ring.cells, request.source.rational i) / plan.scale
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem Plan.source_normalized {request : Request} (plan : Plan request) : (∑ i, plan.source i) ≤ 1 := by
  rw [plan.source_mass]
  exact (div_le_one plan.scale_positive).mpr plan.normalized

theorem Plan.source_scaled {request : Request} (plan : Plan request) :
    (fun i => plan.scale * plan.source i) = request.source.rational := by
  funext i
  exact mul_div_cancel₀ _ (ne_of_gt plan.scale_positive)

def Plan.run {request : Request} (plan : Plan request) :=
  plan.grid.run plan.kernel (requestStiffness request) plan.source plan.source_nonnegative plan.tail.degree

def Plan.lower {request : Request} (plan : Plan request) : Vector plan.kernel :=
  fun i => plan.scale * plan.run.vectors.center i

def Plan.finite {request : Request} (plan : Plan request) : Vector plan.kernel :=
  plan.kernel.center (requestStiffness request) request.source.rational plan.tail.degree

theorem Plan.finite_scaled {request : Request} (plan : Plan request) :
    plan.finite = fun i => plan.scale * plan.kernel.center (requestStiffness request) plan.source plan.tail.degree i := by
  rw [Plan.finite, ← plan.source_scaled, plan.kernel.center_scale]

theorem Plan.lower_nonnegative {request : Request} (plan : Plan request) : ∀ i, 0 ≤ plan.lower i :=
  fun i => mul_nonneg plan.scale_positive.le (plan.run.vectors.center_nonneg i)

theorem Plan.lower_below {request : Request} (plan : Plan request) : ∀ i, plan.lower i ≤ plan.finite i := by
  rw [plan.finite_scaled]
  exact fun i => mul_le_mul_of_nonneg_left (plan.run.vectors.center_below i) plan.scale_positive.le

theorem Plan.finite_mass {request : Request} (plan : Plan request) :
    (∑ i, plan.finite i) = request.source.mass := plan.kernel.center_mass _ _ _

def Plan.arithmeticRadius {request : Request} (plan : Plan request) : ℚ :=
  plan.scale * (radiusCoefficient request.ring.cells (requestStiffness request) plan.tail.degree : ℚ) / plan.grid.scale

def Plan.tailRadius {request : Request} (plan : Plan request) : ℚ :=
  2 * request.source.mass * plan.tail.fraction

def Plan.candidateDistance {request : Request} (plan : Plan request) : ℚ :=
  ∑ i, |request.candidate.rational i - plan.lower i|

def Plan.upper {request : Request} (plan : Plan request) : ℚ :=
  plan.candidateDistance + plan.arithmeticRadius + plan.tailRadius

theorem Plan.arithmetic_bound {request : Request} (plan : Plan request) :
    request.source.mass - (∑ i, plan.lower i) ≤ plan.arithmeticRadius := by
  have bound := mul_le_mul_of_nonneg_left
    (plan.grid.run_loss plan.kernel (requestStiffness request) plan.source
      plan.source_nonnegative plan.source_normalized plan.resolved plan.tail.degree).2 plan.scale_positive.le
  change plan.scale * ((∑ i, plan.source i) - ∑ i, plan.run.vectors.center i) ≤ _ at bound
  rw [plan.source_mass, mul_sub, mul_div_cancel₀ _ (ne_of_gt plan.scale_positive)] at bound
  simpa only [Plan.lower, ← Finset.mul_sum, Plan.arithmeticRadius, Plan.kernel, mul_div_assoc] using bound

noncomputable section

def Plan.lowerCenter {request : Request} (plan : Plan request) : LowerCenter request where
  normalized := fun i => (plan.finite i : ℝ)
  center := fun i => (plan.lower i : ℝ)
  nonnegative i := by exact_mod_cast plan.lower_nonnegative i
  below i := by exact_mod_cast plan.lower_below i
  mass := by exact_mod_cast plan.finite_mass
  tail := plan.tailRadius
  tail_nonneg := by
    have nonnegative : 0 ≤ plan.tailRadius := mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) request.source.mass_nonneg) plan.tail.fraction_nonneg
    exact_mod_cast nonnegative
  tail_bound := by
    exact plan.kernel.center_tail_bound request.duration request.duration_positive.le request.source.rational
      (fun i => decode_nonneg _) plan.tail

theorem Plan.candidateDistance_cast {request : Request} (plan : Plan request) :
    (plan.candidateDistance : ℝ) = plan.lowerCenter.candidateDistance := by
  simp [Plan.candidateDistance, LowerCenter.candidateDistance, Plan.lowerCenter, Field.real, distance]

theorem Plan.deficit_bound {request : Request} (plan : Plan request) :
    plan.lowerCenter.deficit ≤ (plan.arithmeticRadius : ℝ) := by
  have bound := plan.arithmetic_bound
  change request.source.mass - (∑ i, plan.lower i) ≤ _ at bound
  change (request.source.mass : ℝ) - (∑ i, (plan.lower i : ℝ)) ≤ (plan.arithmeticRadius : ℝ)
  exact_mod_cast bound

theorem Plan.error_upper {request : Request} (plan : Plan request) : request.error ≤ (plan.upper : ℝ) := by
  have error := plan.lowerCenter.error_upper
  have deficit := plan.deficit_bound
  change request.error ≤ plan.lowerCenter.candidateDistance + plan.lowerCenter.deficit + (plan.tailRadius : ℝ) at error
  rw [← plan.candidateDistance_cast] at error
  dsimp [Plan.upper]
  push_cast
  linarith

theorem Plan.upper_nonnegative {request : Request} (plan : Plan request) : 0 ≤ plan.upper := by
  exact_mod_cast le_trans (distance_nonneg _ _) plan.error_upper

theorem Plan.accepts {request : Request} (plan : Plan request) (policy : Policy)
    (within : plan.upper ≤ policy.threshold request.source) : request.Acceptable policy := by
  exact plan.error_upper.trans (by exact_mod_cast within)

end
end Navier.Endpoint.Uniformization

/-- info: 'Navier.Endpoint.Uniformization.requestStiffness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.requestStiffness

/-- info: 'Navier.Endpoint.Uniformization.Plan.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.kernel

/-- info: 'Navier.Endpoint.Uniformization.Plan.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source

/-- info: 'Navier.Endpoint.Uniformization.Plan.source_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Plan.source_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source_mass

/-- info: 'Navier.Endpoint.Uniformization.Plan.source_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source_normalized

/-- info: 'Navier.Endpoint.Uniformization.Plan.source_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.source_scaled

/-- info: 'Navier.Endpoint.Uniformization.Plan.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.run

/-- info: 'Navier.Endpoint.Uniformization.Plan.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.lower

/-- info: 'Navier.Endpoint.Uniformization.Plan.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.finite

/-- info: 'Navier.Endpoint.Uniformization.Plan.finite_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.finite_scaled

/-- info: 'Navier.Endpoint.Uniformization.Plan.lower_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.lower_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Plan.lower_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.lower_below

/-- info: 'Navier.Endpoint.Uniformization.Plan.finite_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.finite_mass

/-- info: 'Navier.Endpoint.Uniformization.Plan.arithmeticRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.arithmeticRadius

/-- info: 'Navier.Endpoint.Uniformization.Plan.tailRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.tailRadius

/-- info: 'Navier.Endpoint.Uniformization.Plan.candidateDistance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.candidateDistance

/-- info: 'Navier.Endpoint.Uniformization.Plan.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.upper

/-- info: 'Navier.Endpoint.Uniformization.Plan.arithmetic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.arithmetic_bound

/-- info: 'Navier.Endpoint.Uniformization.Plan.lowerCenter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.lowerCenter

/-- info: 'Navier.Endpoint.Uniformization.Plan.candidateDistance_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.candidateDistance_cast

/-- info: 'Navier.Endpoint.Uniformization.Plan.deficit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.deficit_bound

/-- info: 'Navier.Endpoint.Uniformization.Plan.error_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.error_upper

/-- info: 'Navier.Endpoint.Uniformization.Plan.upper_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.upper_nonnegative

/-- info: 'Navier.Endpoint.Uniformization.Plan.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Uniformization.Plan.accepts
