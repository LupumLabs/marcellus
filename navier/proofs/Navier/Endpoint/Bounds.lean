import Navier.Endpoint.Reference

/-! Candidate distance and conditional lower-center bounds. The recurrence,
tail estimator and bounded native arithmetic must establish these premises. -/

namespace Navier.Endpoint

noncomputable section

def distance {n : Nat} (left right : Fin n → ℝ) : ℝ := ∑ i, |left i - right i|

theorem distance_nonneg {n : Nat} (left right : Fin n → ℝ) : 0 ≤ distance left right :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem distance_symm {n : Nat} (left right : Fin n → ℝ) :
    distance left right = distance right left := by
  unfold distance
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

theorem distance_triangle {n : Nat} (left middle right : Fin n → ℝ) :
    distance left right ≤ distance left middle + distance middle right := by
  rw [distance, distance, distance, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le (left i) (middle i) (right i)

theorem distance_zero_iff {n : Nat} (left right : Fin n → ℝ) :
    distance left right = 0 ↔ left = right := by
  simp only [distance, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (left i - right i)),
    Finset.mem_univ, forall_true_left, abs_eq_zero, sub_eq_zero, funext_iff]

theorem distance_mass {n : Nat} (left right : Fin n → ℝ) :
    |(∑ i, left i) - ∑ i, right i| ≤ distance left right := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem distance_of_below {n : Nat} (upper lower : Fin n → ℝ)
    (below : ∀ i, lower i ≤ upper i) :
    distance upper lower = (∑ i, upper i) - ∑ i, lower i := by
  simp only [distance, abs_of_nonneg (sub_nonneg.mpr (below _)), Finset.sum_sub_distrib]

def Field.rationalDistance {ring : Ring} (left right : Field ring) : ℚ :=
  ∑ i, |left.rational i - right.rational i|

theorem Field.distance_cast {ring : Ring} (left right : Field ring) :
    (left.rationalDistance right : ℝ) = distance left.real right.real := by
  simp [Field.rationalDistance, Field.real, distance]

def Request.endpoint (request : Request) : State request.ring :=
  request.ring.endpoint request.duration request.source.real

def Request.error (request : Request) : ℝ := distance request.candidate.real request.endpoint

def Request.Acceptable (request : Request) (policy : Policy) : Prop :=
  request.error ≤ (policy.threshold request.source : ℝ)

theorem Request.error_mass (request : Request) :
    |(request.candidate.mass : ℝ) - (request.source.mass : ℝ)| ≤ request.error := by
  have bound := distance_mass request.candidate.real request.endpoint
  rw [Request.endpoint, request.ring.endpoint_mass] at bound
  simpa [Field.mass, Field.real, Request.error, Request.endpoint] using bound

theorem Request.stationary_error (request : Request)
    (stationary : request.ring.generator request.source.real = 0) :
    request.error = (request.candidate.rationalDistance request.source : ℝ) := by
  rw [Request.error, Request.endpoint, request.ring.endpoint_stationary _ _ stationary]
  exact (request.candidate.distance_cast request.source).symm

theorem Request.stationary_acceptance (request : Request) (policy : Policy)
    (stationary : request.ring.generator request.source.real = 0) :
    request.Acceptable policy ↔
      request.candidate.rationalDistance request.source ≤ policy.threshold request.source := by
  unfold Request.Acceptable
  rw [request.stationary_error stationary]
  exact Rat.cast_le

theorem Request.zero_rates_error (request : Request)
    (right : Navier.SourceProofs.Word.magnitude request.ring.right.val = 0)
    (left : Navier.SourceProofs.Word.magnitude request.ring.left.val = 0) :
    request.error = (request.candidate.rationalDistance request.source : ℝ) := by
  apply request.stationary_error
  rw [request.ring.generator_zero_rates right left]
  rfl

theorem Request.uniform_error (request : Request) (value : ℚ)
    (uniform : ∀ i, request.source.rational i = value) :
    request.error = (request.candidate.rationalDistance request.source : ℝ) := by
  apply request.stationary_error
  have source_eq : request.source.real = fun _ => (value : ℝ) := by
    funext i
    simp [Field.real, uniform]
  rw [source_eq]
  exact request.ring.generator_constant _

theorem Request.zero_policy_stationary (request : Request)
    (stationary : request.ring.generator request.source.real = 0) :
    request.Acceptable ⟨0, 0, le_rfl, le_rfl⟩ ↔
      request.candidate.real = request.source.real := by
  simp only [Request.Acceptable, Policy.threshold, zero_mul, add_zero, Rat.cast_zero]
  rw [Request.error, Request.endpoint, request.ring.endpoint_stationary _ _ stationary]
  constructor
  · intro within
    exact (distance_zero_iff _ _).mp (le_antisymm within (distance_nonneg _ _))
  · intro same
    rw [same]
    simp [distance]

/-- The center uses original mass units; the normalized finite-series vector
has exact source mass. Its tail obligation refers to this request's endpoint. -/
structure LowerCenter (request : Request) where
  normalized : State request.ring
  center : State request.ring
  nonnegative : ∀ i, 0 ≤ center i
  below : ∀ i, center i ≤ normalized i
  mass : (∑ i, normalized i) = (request.source.mass : ℝ)
  tail : ℝ
  tail_nonneg : 0 ≤ tail
  tail_bound : distance normalized request.endpoint ≤ tail

def LowerCenter.deficit {request : Request} (bound : LowerCenter request) : ℝ :=
  (request.source.mass : ℝ) - ∑ i, bound.center i

def LowerCenter.candidateDistance {request : Request} (bound : LowerCenter request) : ℝ :=
  distance request.candidate.real bound.center

def LowerCenter.upper {request : Request} (bound : LowerCenter request) : ℝ :=
  bound.candidateDistance + bound.deficit + bound.tail

def LowerCenter.lower {request : Request} (bound : LowerCenter request) : ℝ :=
  max (max 0 (bound.candidateDistance - bound.deficit - bound.tail))
    |(request.candidate.mass : ℝ) - (request.source.mass : ℝ)|

theorem LowerCenter.deficit_exact {request : Request} (bound : LowerCenter request) :
    distance bound.normalized bound.center = bound.deficit := by
  rw [distance_of_below _ _ bound.below, bound.mass]
  rfl

theorem LowerCenter.deficit_nonneg {request : Request} (bound : LowerCenter request) :
    0 ≤ bound.deficit := by
  rw [← bound.deficit_exact]
  exact distance_nonneg _ _

theorem LowerCenter.center_bound {request : Request} (bound : LowerCenter request) :
    distance bound.center request.endpoint ≤ bound.deficit + bound.tail := by
  calc
    distance bound.center request.endpoint ≤
        distance bound.center bound.normalized + distance bound.normalized request.endpoint :=
      distance_triangle _ _ _
    _ ≤ bound.deficit + bound.tail := by
      rw [distance_symm bound.center, bound.deficit_exact]
      exact add_le_add le_rfl bound.tail_bound

theorem LowerCenter.error_upper {request : Request} (bound : LowerCenter request) :
    request.error ≤ bound.upper := by
  calc
    request.error ≤ bound.candidateDistance + distance bound.center request.endpoint :=
      distance_triangle _ _ _
    _ ≤ bound.upper := by
      have := bound.center_bound
      dsimp [LowerCenter.upper]
      linarith

theorem LowerCenter.error_lower {request : Request} (bound : LowerCenter request) :
    bound.lower ≤ request.error := by
  unfold LowerCenter.lower
  apply max_le
  · apply max_le
    · exact distance_nonneg _ _
    · have triangle := distance_triangle request.candidate.real request.endpoint bound.center
      rw [distance_symm request.endpoint] at triangle
      have center := bound.center_bound
      change bound.candidateDistance ≤ request.error + distance bound.center request.endpoint at triangle
      linarith
  · exact request.error_mass

theorem LowerCenter.accepts {request : Request} (bound : LowerCenter request) (policy : Policy)
    (within : bound.upper ≤ (policy.threshold request.source : ℝ)) :
    request.Acceptable policy := le_trans bound.error_upper within

theorem LowerCenter.excessive {request : Request} (bound : LowerCenter request) (policy : Policy)
    (outside : (policy.threshold request.source : ℝ) < bound.lower) :
    ¬request.Acceptable policy := not_le.mpr (lt_of_lt_of_le outside bound.error_lower)

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.distance_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_nonneg

/-- info: 'Navier.Endpoint.distance_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_symm

/-- info: 'Navier.Endpoint.distance_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_triangle

/-- info: 'Navier.Endpoint.distance_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_zero_iff

/-- info: 'Navier.Endpoint.distance_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_mass

/-- info: 'Navier.Endpoint.distance_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.distance_of_below

/-- info: 'Navier.Endpoint.Field.distance_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.distance_cast

/-- info: 'Navier.Endpoint.Request.error_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.error_mass

/-- info: 'Navier.Endpoint.Request.stationary_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.stationary_error

/-- info: 'Navier.Endpoint.Request.stationary_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.stationary_acceptance

/-- info: 'Navier.Endpoint.Request.zero_rates_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.zero_rates_error

/-- info: 'Navier.Endpoint.Request.uniform_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.uniform_error

/-- info: 'Navier.Endpoint.Request.zero_policy_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.zero_policy_stationary

/-- info: 'Navier.Endpoint.LowerCenter.deficit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.deficit_exact

/-- info: 'Navier.Endpoint.LowerCenter.deficit_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.deficit_nonneg

/-- info: 'Navier.Endpoint.LowerCenter.center_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.center_bound

/-- info: 'Navier.Endpoint.LowerCenter.error_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.error_upper

/-- info: 'Navier.Endpoint.LowerCenter.error_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.error_lower

/-- info: 'Navier.Endpoint.LowerCenter.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.accepts

/-- info: 'Navier.Endpoint.LowerCenter.excessive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.LowerCenter.excessive
