import Max.Fracture.FrozenPatchReachableSummary
import Max.Heat.BranchHeatProjection

/-! Exact polynomial bounds on finite weighted drive observations. -/

namespace Max.FrozenPatchMomentCertificates

open Polynomial
open scoped BigOperators
open BranchHeatProjection (Endpoints)

set_option autoImplicit false

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The linear evaluation functional of the labeled faces. Faces with an equal
drive may contribute separately to the same moment. -/
def weightedEval (e g : ι → ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ i, g i * p.eval (e i)
  map_add' p q := by
    simp only [eval_add, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Polynomial.smul_eq_C_mul, eval_mul, eval_C, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem weightedEval_apply (e g : ι → ℝ) (p : ℝ[X]) :
    weightedEval e g p = ∑ i, g i * p.eval (e i) := rfl

def moment (e g : ι → ℝ) (k : ℕ) : ℝ := ∑ i, g i * e i ^ k

@[simp] theorem weightedEval_X_pow (e g : ι → ℝ) (k : ℕ) :
    weightedEval e g (X ^ k) = moment e g k := by
  simp [weightedEval_apply, moment]

/-- The query for a fixed drive and the prescribed multiplicative update. -/
def heatPolynomial (h : ℕ) (v : ℝ) : ℝ[X] :=
  (1 - C (1/2) * X ^ 2) ^ h * (C v + X) ^ 2

@[simp] theorem heatPolynomial_at (h : ℕ) (v x : ℝ) :
    (heatPolynomial h v).eval x = (1 - x ^ 2 / 2) ^ h * (v + x) ^ 2 := by
  simp only [heatPolynomial, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, eval_add]
  ring

/-- The polynomial query agrees with the existing exact frozen-patch evolution. -/
theorem prescribed_heat (e g : ι → ℚ) (h : ℕ) (v : ℚ) :
    ((FrozenPatchReachableSummary.read e (FrozenPatchReachableSummary.evolve e g h) v).heat : ℝ) =
      weightedEval (fun i => e i) (fun i => g i) (heatPolynomial h v) := by
  rw [FrozenPatchReachableSummary.read_faces]
  simp only [weightedEval_apply, heatPolynomial_at, FrozenPatchReachableSummary.evolve_apply]
  push_cast
  simp only [mul_assoc]

theorem weightedEval_nonnegative {e g : ι → ℝ} {p : ℝ[X]}
    (weights : ∀ i, 0 ≤ g i) (values : ∀ i, 0 ≤ p.eval (e i)) :
    0 ≤ weightedEval e g p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (weights i) (values i)

theorem weightedEval_eq_zero_iff {e g : ι → ℝ} {p : ℝ[X]}
    (weights : ∀ i, 0 ≤ g i) (values : ∀ i, 0 ≤ p.eval (e i)) :
    weightedEval e g p = 0 ↔ ∀ i, 0 < g i → p.eval (e i) = 0 := by
  rw [weightedEval_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (weights i) (values i))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero]
  constructor
  · intro zeros i positive
    exact (zeros i).resolve_left positive.ne'
  · intro zeros i
    rcases (weights i).eq_or_lt with zero | positive
    · exact Or.inl zero.symm
    · exact Or.inr (zeros i positive)

theorem weightedEval_eq_zero_iff_of_positive {e g : ι → ℝ} {p : ℝ[X]}
    (weights : ∀ i, 0 < g i) (values : ∀ i, 0 ≤ p.eval (e i)) :
    weightedEval e g p = 0 ↔ ∀ i, p.eval (e i) = 0 := by
  simpa [weights] using weightedEval_eq_zero_iff (fun i => (weights i).le) values

/-- A plain measured majorant certifies the bound and exposes its equality support. -/
theorem majorant_bound {e g : ι → ℝ} {q p : ℝ[X]} {bound : ℝ}
    (weights : ∀ i, 0 ≤ g i) (measured : weightedEval e g q = bound)
    (slack : ∀ i, 0 ≤ (q - p).eval (e i)) :
    weightedEval e g p ≤ bound ∧
      (weightedEval e g p = bound ↔ ∀ i, 0 < g i → (q - p).eval (e i) = 0) := by
  have nonnegative := weightedEval_nonnegative weights slack
  have zeros := weightedEval_eq_zero_iff weights slack
  rw [map_sub, measured] at nonnegative zeros
  exact ⟨sub_nonneg.mp nonnegative, (eq_comm.trans sub_eq_zero.symm).trans zeros⟩

/-- Lower guards enter the upper-guard form by negating both polynomial and cutoff. -/
structure UpperGuard where
  polynomial : ℝ[X]
  limit : ℝ
  tag : Endpoints

def slackPolynomial (q p : ℝ[X]) (guards : κ → UpperGuard) (η : κ → ℝ) : ℝ[X] :=
  q + ∑ j, η j • (guards j).polynomial - p

def guardBound (measured : ℝ) (guards : κ → UpperGuard) (η : κ → ℝ) : ℝ :=
  measured + ∑ j, η j * (guards j).limit

theorem guard_slack_identity (e g : ι → ℝ) (q p : ℝ[X]) (guards : κ → UpperGuard)
    (η : κ → ℝ) (measured : ℝ) (known : weightedEval e g q = measured) :
    guardBound measured guards η - weightedEval e g p =
      weightedEval e g (slackPolynomial q p guards η) +
        ∑ j, η j * ((guards j).limit - weightedEval e g (guards j).polynomial) := by
  simp only [guardBound, slackPolynomial, map_sub, map_add, map_sum, map_smul, smul_eq_mul, known,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- Equality of a guarded bound needs every positive multiplier to meet its tag
at equality and every positive face to lie on a slack zero. -/
theorem guard_bound_and_contact {e g : ι → ℝ} {q p : ℝ[X]} {guards : κ → UpperGuard}
    {η : κ → ℝ} {measured : ℝ}
    (weights : ∀ i, 0 ≤ g i) (known : weightedEval e g q = measured)
    (multipliers : ∀ j, 0 ≤ η j)
    (admitted : ∀ j, (guards j).tag.allows (weightedEval e g (guards j).polynomial) (guards j).limit)
    (slack : ∀ i, 0 ≤ (slackPolynomial q p guards η).eval (e i)) :
    weightedEval e g p ≤ guardBound measured guards η ∧
      (weightedEval e g p = guardBound measured guards η ↔
        (∀ i, 0 < g i → (slackPolynomial q p guards η).eval (e i) = 0) ∧
        ∀ j, 0 < η j → weightedEval e g (guards j).polynomial = (guards j).limit) := by
  let loss := weightedEval e g (slackPolynomial q p guards η)
  let guardTerms (j : κ) := η j * ((guards j).limit - weightedEval e g (guards j).polynomial)
  have hLoss : 0 ≤ loss := weightedEval_nonnegative weights slack
  have hGuard (j : κ) : 0 ≤ guardTerms j :=
    mul_nonneg (multipliers j) (sub_nonneg.mpr (Endpoints.allows_le (admitted j)))
  have identity := guard_slack_identity e g q p guards η measured known
  change guardBound measured guards η - weightedEval e g p = loss + ∑ j, guardTerms j at identity
  have sumNonnegative : 0 ≤ ∑ j, guardTerms j := Finset.sum_nonneg fun j _ => hGuard j
  constructor
  · linarith
  · have contacts : (∑ j, guardTerms j) = 0 ↔
        ∀ j, 0 < η j → weightedEval e g (guards j).polynomial = (guards j).limit := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hGuard j)]
      simp only [Finset.mem_univ, true_implies, guardTerms, mul_eq_zero, sub_eq_zero]
      constructor
      · intro all j pos
        exact ((all j).resolve_left pos.ne').symm
      · intro all j
        rcases (multipliers j).eq_or_lt with eqn | pos
        · exact Or.inl eqn.symm
        · exact Or.inr (all j pos).symm
    have allZeros : loss = 0 ↔ ∀ i, 0 < g i → (slackPolynomial q p guards η).eval (e i) = 0 :=
      weightedEval_eq_zero_iff weights slack
    rw [← allZeros, ← contacts]
    constructor
    · intro eqn
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩
      linarith

/-- A positive multiplier on a strict guard supplies strict inequality at the bound. -/
theorem guard_strict_bound {e g : ι → ℝ} {q p : ℝ[X]} {guards : κ → UpperGuard}
    {η : κ → ℝ} {measured : ℝ}
    (weights : ∀ i, 0 ≤ g i) (known : weightedEval e g q = measured)
    (multipliers : ∀ j, 0 ≤ η j)
    (admitted : ∀ j, (guards j).tag.allows (weightedEval e g (guards j).polynomial) (guards j).limit)
    (slack : ∀ i, 0 ≤ (slackPolynomial q p guards η).eval (e i))
    (j : κ) (active : 0 < η j) (strict : (guards j).tag = .openInterval) :
    weightedEval e g p < guardBound measured guards η := by
  obtain ⟨bound, contact⟩ := guard_bound_and_contact weights known multipliers admitted slack
  apply lt_of_le_of_ne bound
  intro reaches
  have eqn := (contact.mp reaches).2 j active
  have premise := admitted j
  rw [strict, Endpoints.allows, eqn] at premise
  exact (lt_irrefl _ premise)

end

end Max.FrozenPatchMomentCertificates

/-- info: 'Max.FrozenPatchMomentCertificates.prescribed_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.prescribed_heat

/-- info: 'Max.FrozenPatchMomentCertificates.guard_bound_and_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.guard_bound_and_contact

/-- info: 'Max.FrozenPatchMomentCertificates.guard_strict_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMomentCertificates.guard_strict_bound
