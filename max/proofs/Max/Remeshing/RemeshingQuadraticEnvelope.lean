import Max.Remeshing.RemeshingPhaseCertificate

/-! # Finite envelope certificates for typed remeshing paths

Pieces are represented by their pointwise values. In particular a rational
quadratic checker can supply a row by evaluating its coefficient identity and
its positive semidefinite slack on every source vector.
-/

namespace Max.RemeshingQuadraticEnvelope

set_option autoImplicit false

open scoped BigOperators

variable {I X : Type*} [Fintype I]

/-- The maximum of a nonempty finite family of piece values at the given state. -/
noncomputable def maxValue [Nonempty I] (P : I → X → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => P i x

theorem piece_le_maxValue [Nonempty I] (P : I → X → ℝ) (x : X) (i : I) :
    P i x ≤ maxValue P x :=
  Finset.le_sup' (fun j => P j x) (Finset.mem_univ i)

theorem maxValue_le_iff [Nonempty I] (P : I → X → ℝ) (x : X) (a : ℝ) :
    maxValue P x ≤ a ↔ ∀ i, P i x ≤ a := by
  simp [maxValue, Finset.sup'_le_iff]

/-- Each destination piece can choose a source piece at the current input. -/
theorem maxValue_le_maxValue_iff [Nonempty I] {J Y : Type*} [Fintype J] [Nonempty J]
    (P : I → X → ℝ) (Q : J → Y → ℝ) (x : X) (y : Y) :
    maxValue Q y ≤ maxValue P x ↔ ∀ j, ∃ i, Q j y ≤ P i x := by
  rw [maxValue_le_iff]
  simp [maxValue, Finset.le_sup'_iff]

/-- A single convex combination with a nonnegative slack on the full source space. -/
structure ConvexRow (P : I → X → ℝ) (target : X → ℝ) where
  weight : I → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  sum_weight : ∑ i, weight i = 1
  slack : X → ℝ
  slack_nonneg : ∀ x, 0 ≤ slack x
  identity : ∀ x, ∑ i, weight i * P i x = target x + slack x

theorem ConvexRow.le_maxValue [Nonempty I] {P : I → X → ℝ} {target : X → ℝ}
    (row : ConvexRow P target) (x : X) : target x ≤ maxValue P x := by
  calc
    target x ≤ target x + row.slack x := le_add_of_nonneg_right (row.slack_nonneg x)
    _ = ∑ i, row.weight i * P i x := (row.identity x).symm
    _ ≤ ∑ i, row.weight i * maxValue P x := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (piece_le_maxValue P x i) (row.weight_nonneg i)
    _ = maxValue P x := by rw [← Finset.sum_mul, row.sum_weight, one_mul]

section Typed

variable {V : Type*} {Edge : V → V → Type*} {State Index : V → Type*}
variable [∀ v, AddCommGroup (State v)] [∀ v, Module ℝ (State v)]
variable [∀ v, Fintype (Index v)] [∀ v, Nonempty (Index v)]

/-- A lower comparison row, one upper check per piece, and one descent row per
edge and destination piece supply a typed phase certificate. -/
theorem toPhaseCertificate (F : ∀ v w, Edge v w → State v →ₗ[ℝ] State w)
    (H : (v : V) → State v → ℝ) (P : (v : V) → Index v → State v → ℝ)
    (alpha beta : V → ℝ) (alpha_pos : ∀ v, 0 < alpha v) (beta_pos : ∀ v, 0 < beta v)
    (lower : ∀ v, ConvexRow (P v) (fun x => alpha v * H v x))
    (upper : ∀ v i x, P v i x ≤ beta v * H v x)
    (descent : ∀ {v w} (e : Edge v w) (j : Index w),
      ConvexRow (P v) (fun x => P w j (F v w e x))) :
    RemeshingPhaseCertificate.Certificate F H (fun v => maxValue (P v)) alpha beta where
  alpha_pos := alpha_pos
  beta_pos := beta_pos
  lower v x := (lower v).le_maxValue x
  upper v x := (maxValue_le_iff (P v) x _).2 fun i => upper v i x
  edge_le {v w} e x :=
    (maxValue_le_iff (P w) (F v w e x) _).2 fun j => (descent e j).le_maxValue x

end Typed

end Max.RemeshingQuadraticEnvelope

/-- info: 'Max.RemeshingQuadraticEnvelope.maxValue_le_maxValue_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.maxValue_le_maxValue_iff

/-- info: 'Max.RemeshingQuadraticEnvelope.ConvexRow.le_maxValue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.ConvexRow.le_maxValue

/-- info: 'Max.RemeshingQuadraticEnvelope.toPhaseCertificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.toPhaseCertificate
