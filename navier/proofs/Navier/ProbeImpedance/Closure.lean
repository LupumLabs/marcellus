import Navier.ProbeImpedance.Certificate

/-! Fixed-load work bounds for sealing two faces of a finite grounded graph. -/

namespace Navier.ProbeImpedance

open LocalVelocity
open scoped BigOperators

variable {V E : Type*}

structure SealPair (E : Type*) where
  left : E
  right : E
  distinct : left ≠ right

namespace SealPair

abbrev Retained (faces : SealPair E) := {e : E // e ≠ faces.left ∧ e ≠ faces.right}

/-- Sealing removes just the selected edges, retaining all active vertices. -/
def openGraph (faces : SealPair E) (G : GroundedGraph V E) : GroundedGraph V faces.Retained where
  tail e := G.tail e.val
  head e := G.head e.val
  conductance e := G.conductance e.val
  conductance_pos e := G.conductance_pos e.val

private theorem sum_retained [Fintype E] [DecidableEq E] (faces : SealPair E) (f : E → ℝ) :
    (∑ e : faces.Retained, f e.val) = (∑ e, f e) - f faces.left - f faces.right := by
  have membership (e : E) :
      e ∈ Finset.univ \ ({faces.left, faces.right} : Finset E) ↔
        e ≠ faces.left ∧ e ≠ faces.right := by
    simp
  rw [← Finset.sum_subtype _ membership f]
  have split := Finset.sum_sdiff (f := f)
    (Finset.subset_univ ({faces.left, faces.right} : Finset E))
  rw [Finset.sum_pair faces.distinct] at split
  linarith

theorem openGraph_apply [DecidableEq V] [DecidableEq E] [Fintype E] (faces : SealPair E)
    (G : GroundedGraph V E) (x : V → ℝ) (v : V) :
    (faces.openGraph G).apply x v = G.apply x v -
      G.incidence faces.left v * G.ohmicCurrent x faces.left -
      G.incidence faces.right v * G.ohmicCurrent x faces.right :=
  faces.sum_retained (fun e => G.incidence e v * G.ohmicCurrent x e)

theorem openGraph_energy [DecidableEq E] [Fintype E] (faces : SealPair E)
    (G : GroundedGraph V E) (x : V → ℝ) :
    (faces.openGraph G).potentialEnergy x = G.potentialEnergy x -
      G.conductance faces.left * G.drop x faces.left ^ 2 -
      G.conductance faces.right * G.drop x faces.right ^ 2 :=
  faces.sum_retained (fun e => G.conductance e * G.drop x e ^ 2)

end SealPair

/-- A unit potential drop drives the conductance-weighted incidence load. -/
def faceLoad [DecidableEq V] (G : GroundedGraph V E) (e : E) (v : V) : ℝ :=
  G.conductance e * G.incidence e v

private theorem pairing_faceLoad [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (e : E) :
    pairing x (faceLoad G e) = G.ohmicCurrent x e := by
  have single : G.divergence (fun j => if j = e then G.conductance e else 0) = faceLoad G e := by
    funext v
    simp [GroundedGraph.divergence, faceLoad, mul_ite, mul_comm]
  rw [← single, G.integration_by_parts]
  simp [GroundedGraph.ohmicCurrent, mul_ite, mul_comm]

private theorem pairing_combine [Fintype V] (x f g : V → ℝ) (a b : ℝ) :
    pairing x (combine a b f g) = a * pairing x f + b * pairing x g := by
  simp only [pairing, combine, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

private theorem ohmic_sub (G : GroundedGraph V E) (x y : V → ℝ) (e : E) :
    G.ohmicCurrent (fun v => x v - y v) e = G.ohmicCurrent x e - G.ohmicCurrent y e := by
  unfold GroundedGraph.ohmicCurrent GroundedGraph.drop
  cases G.head e <;> simp only [Option.elim_none, Option.elim_some] <;> ring

private theorem dual_le_currentEnergy [DecidableEq V] [Fintype V] [Fintype E]
    (G : GroundedGraph V E) (x : V → ℝ) (flow : E → ℝ) :
    2 * pairing x (G.divergence flow) - G.potentialEnergy x ≤ G.currentEnergy flow := by
  rw [G.integration_by_parts, GroundedGraph.potentialEnergy, GroundedGraph.currentEnergy,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  apply (le_div_iff₀ (G.conductance_pos e)).2
  nlinarith only [sq_nonneg (G.conductance e * G.drop x e - flow e)]

/-- The checked solution of a semidefinite two-row margin in the nominal drop direction. -/
structure SealingCorrection (mLeft mCross mRight dLeft dRight : ℝ) where
  left : ℝ
  right : ℝ
  nonneg : ∀ a b : ℝ, 0 ≤ mLeft * a ^ 2 + 2 * a * b * mCross + mRight * b ^ 2
  solvesLeft : mLeft * left + mCross * right = dLeft
  solvesRight : mCross * left + mRight * right = dRight

namespace SealingCorrection

variable {mLeft mCross mRight dLeft dRight : ℝ}

/-- The principal minors and the two solve equations suffice even at a singular margin. -/
def ofMinors (left right : ℝ) (hLeft : 0 ≤ mLeft) (hRight : 0 ≤ mRight)
    (det : mCross ^ 2 ≤ mLeft * mRight)
    (solvesLeft : mLeft * left + mCross * right = dLeft)
    (solvesRight : mCross * left + mRight * right = dRight) :
    SealingCorrection mLeft mCross mRight dLeft dRight where
  left := left
  right := right
  nonneg a b := by
    rcases eq_or_lt_of_le hLeft with zero | positive
    · have crossSq : mCross ^ 2 ≤ 0 := by simpa only [← zero, zero_mul] using det
      have crossZero : mCross = 0 := by
        by_contra hn
        exact (not_lt_of_ge crossSq) (sq_pos_of_ne_zero hn)
      simpa only [← zero, crossZero, zero_mul, mul_zero, add_zero, zero_add] using
        mul_nonneg hRight (sq_nonneg b)
    · have identity :
          mLeft * (mLeft * a ^ 2 + 2 * a * b * mCross + mRight * b ^ 2) =
            (mLeft * a + mCross * b) ^ 2 + (mLeft * mRight - mCross ^ 2) * b ^ 2 := by ring
      have product : 0 ≤ mLeft * (mLeft * a ^ 2 + 2 * a * b * mCross + mRight * b ^ 2) := by
        rw [identity]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr det) (sq_nonneg _))
      exact (mul_le_mul_iff_right₀ positive).mp (by rw [mul_zero]; exact product)
  solvesLeft := solvesLeft
  solvesRight := solvesRight

def work (correction : SealingCorrection mLeft mCross mRight dLeft dRight) : ℝ :=
  dLeft * correction.left + dRight * correction.right

private theorem controls (correction : SealingCorrection mLeft mCross mRight dLeft dRight)
    (a b : ℝ) :
    2 * (a * dLeft + b * dRight) - (mLeft * a ^ 2 + 2 * a * b * mCross + mRight * b ^ 2) ≤
      correction.work := by
  have identity (left right : ℝ) (hl : mLeft * left + mCross * right = dLeft)
      (hr : mCross * left + mRight * right = dRight) :
      dLeft * left + dRight * right -
        (2 * (a * dLeft + b * dRight) - (mLeft * a ^ 2 + 2 * a * b * mCross + mRight * b ^ 2)) =
      mLeft * (a - left) ^ 2 + 2 * (a - left) * (b - right) * mCross + mRight * (b - right) ^ 2 := by
    rw [← hl, ← hr]
    ring
  rw [← sub_nonneg, work, identity correction.left correction.right correction.solvesLeft correction.solvesRight]
  exact correction.nonneg _ _

end SealingCorrection

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- Every trial on the sealed graph is bounded by nominal work and the checked correction.
The prescribed load is held fixed when sealing. -/
theorem sealed_trial_work_le (G : GroundedGraph V E) (faces : SealPair E)
    {load nominal : V → ℝ} (nominalSolves : G.apply nominal = load)
    {leftFlow rightFlow : E → ℝ}
    (leftBalance : G.divergence leftFlow = faceLoad G faces.left)
    (rightBalance : G.divergence rightFlow = faceLoad G faces.right)
    (correction : SealingCorrection
      (G.conductance faces.left - G.currentEnergy leftFlow)
      (-transfer G leftFlow rightFlow)
      (G.conductance faces.right - G.currentEnergy rightFlow)
      (G.ohmicCurrent nominal faces.left) (G.ohmicCurrent nominal faces.right))
    (trial : V → ℝ) :
    2 * pairing trial load - (faces.openGraph G).potentialEnergy trial ≤
      pairing nominal load + correction.work := by
  let a := G.drop trial faces.left
  let b := G.drop trial faces.right
  let s := fun v => nominal v - trial v
  have dual := dual_le_currentEnergy G s (combine (-a) (-b) leftFlow rightFlow)
  rw [divergence_combine, leftBalance, rightBalance, pairing_combine,
    pairing_faceLoad, pairing_faceLoad, currentEnergy_combine] at dual
  have ohmLeft : G.ohmicCurrent s faces.left =
      G.ohmicCurrent nominal faces.left - G.conductance faces.left * a :=
    ohmic_sub G nominal trial faces.left
  have ohmRight : G.ohmicCurrent s faces.right =
      G.ohmicCurrent nominal faces.right - G.conductance faces.right * b :=
    ohmic_sub G nominal trial faces.right
  rw [ohmLeft, ohmRight] at dual
  have intactWork : pairing nominal load = G.potentialEnergy nominal := by
    rw [← nominalSolves, pairing_apply]
  have variational : G.potentialEnergy nominal - (2 * pairing trial load - G.potentialEnergy trial) =
      G.potentialEnergy s := variational_identity G nominal trial load nominalSolves
  rw [faces.openGraph_energy, intactWork]
  have bound := correction.controls a b
  change 2 * pairing trial load -
    (G.potentialEnergy trial - G.conductance faces.left * a ^ 2 - G.conductance faces.right * b ^ 2) ≤ _
  nlinarith only [dual, variational, bound]

/-- Any sealed solution under the same load satisfies the checked upper work bound. -/
theorem sealed_work_le (G : GroundedGraph V E) (faces : SealPair E)
    {load nominal closed : V → ℝ} (nominalSolves : G.apply nominal = load)
    (closedSolves : (faces.openGraph G).apply closed = load)
    {leftFlow rightFlow : E → ℝ}
    (leftBalance : G.divergence leftFlow = faceLoad G faces.left)
    (rightBalance : G.divergence rightFlow = faceLoad G faces.right)
    (correction : SealingCorrection
      (G.conductance faces.left - G.currentEnergy leftFlow)
      (-transfer G leftFlow rightFlow)
      (G.conductance faces.right - G.currentEnergy rightFlow)
      (G.ohmicCurrent nominal faces.left) (G.ohmicCurrent nominal faces.right)) :
    pairing closed load ≤ pairing nominal load + correction.work := by
  have h := sealed_trial_work_le G faces nominalSolves leftBalance rightBalance correction closed
  have energy : pairing closed load = (faces.openGraph G).potentialEnergy closed := by
    rw [← closedSolves, pairing_apply]
  rw [← energy] at h
  linarith only [h]

theorem sealed_work_nondecreasing (G : GroundedGraph V E) (faces : SealPair E)
    {load nominal closed : V → ℝ}
    (nominalSolves : G.apply nominal = load) (closedSolves : (faces.openGraph G).apply closed = load) :
    pairing nominal load ≤ pairing closed load := by
  have nominalEq : pairing nominal load = G.potentialEnergy nominal := by
    rw [← nominalSolves, pairing_apply]
  have closedEq : pairing closed load = (faces.openGraph G).potentialEnergy closed := by
    rw [← closedSolves, pairing_apply]
  have lower := variational_lower (faces.openGraph G) closed nominal load closedSolves
  rw [faces.openGraph_energy, ← nominalEq, ← closedEq] at lower
  linarith only [lower, mul_nonneg (G.conductance_pos faces.left).le (sq_nonneg (G.drop nominal faces.left)),
    mul_nonneg (G.conductance_pos faces.right).le (sq_nonneg (G.drop nominal faces.right))]

end Navier.ProbeImpedance
