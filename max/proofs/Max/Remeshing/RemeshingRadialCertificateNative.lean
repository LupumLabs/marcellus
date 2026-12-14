import Max.Remeshing.RemeshingRadialCertificateControls

/-! # Changing full spaces for the radial certificate

Refinement adds a residual coordinate, coarsening drops one, and the fine reset
can repeat. Native coordinate order differs at the two vertices. The gain uses
the full mass with sector scale four.
-/

namespace Max.RemeshingRadialCertificate

set_option autoImplicit false

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)
open Controls (PlanarSector anisotropy anisotropy_admitted quarterFeed quarter_reset_admitted)

namespace Native

noncomputable section

abbrev State : Bool → Type
  | false => (ℝ × ℂ) × ℝ
  | true => (ℝ × ℝ) × PlanarSector

abbrev Residual : Bool → Type
  | false => ℝ
  | true => ℝ × ℝ

instance (v : Bool) : AddCommGroup (State v) := by cases v <;> infer_instance
instance (v : Bool) : Module ℝ (State v) := by cases v <;> infer_instance
instance (v : Bool) : AddCommGroup (Residual v) := by cases v <;> infer_instance
instance (v : Bool) : Module ℝ (Residual v) := by cases v <;> infer_instance

def physicalMass : (v : Bool) → State v → ℝ
  | false, x => x.2 ^ 2 + 4 * (x.1.1 ^ 2 + ‖x.1.2‖ ^ 2)
  | true, x => 4 * ‖x.2.1‖ ^ 2 + 4 * x.2.2 ^ 2 + x.1.1 ^ 2 + x.1.2 ^ 2

def residualMass : (v : Bool) → Residual v → ℝ
  | false, r => r ^ 2
  | true, r => r.1 ^ 2 + r.2 ^ 2

def coordinates : (v : Bool) → State v ≃ₗ[ℝ] PlanarSector × Residual v
  | false => (LinearEquiv.prodComm ℝ ℝ ℂ).prodCongr (LinearEquiv.refl ℝ ℝ)
  | true => LinearEquiv.prodComm ℝ (ℝ × ℝ) PlanarSector

def massSplit : MassSplit ℂ Residual physicalMass where
  coordinates := coordinates
  scale := 4
  scale_pos := by norm_num
  residualEnergy := residualMass
  residual_nonneg v r := by cases v <;> unfold residualMass <;> positivity
  residual_zero v := by cases v <;> norm_num [residualMass]
  mass_eq v x := by
    cases v
    · change x.2 ^ 2 + 4 * (x.1.1 ^ 2 + ‖x.1.2‖ ^ 2) =
        4 * (‖x.1.2‖ ^ 2 + x.1.1 ^ 2) + x.2 ^ 2
      ring
    · change 4 * ‖x.2.1‖ ^ 2 + 4 * x.2.2 ^ 2 + x.1.1 ^ 2 + x.1.2 ^ 2 =
        4 * (‖x.2.1‖ ^ 2 + x.2.2 ^ 2) + (x.1.1 ^ 2 + x.1.2 ^ 2)
      ring

inductive Edge : Bool → Bool → Type
  | refine : Edge false true
  | coarsen : Edge true false
  | resetFine : Edge true true

private def refineResidual : ℝ →ₗ[ℝ] ℝ × ℝ :=
  let half : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
  half.prod half

private def residualDilation (k : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (k • LinearMap.id).prodMap LinearMap.id

/-- Native actions in their registered coordinate order. The fine reset has a parameter
on the first residual coordinate. The valid menu uses k = 1. -/
def action (k : ℝ) : ∀ v w, Edge v w → State v →ₗ[ℝ] State w
  | _, _, .refine =>
    let residual := refineResidual.comp (LinearMap.snd ℝ (ℝ × ℂ) ℝ)
    let coarsePair := LinearMap.fst ℝ (ℝ × ℂ) ℝ
    let horizontal := anisotropy.comp ((LinearMap.snd ℝ ℝ ℂ).comp coarsePair)
    let axis := (LinearMap.fst ℝ ℝ ℂ).comp coarsePair
    residual.prod (horizontal.prod axis)
  | _, _, .coarsen =>
    let pair := (LinearEquiv.prodComm ℝ ℂ ℝ).toLinearMap.comp
      (LinearMap.snd ℝ (ℝ × ℝ) PlanarSector)
    let residual := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) PlanarSector)
    pair.prod residual
  | _, _, .resetFine => (residualDilation k).prodMap (resetAction quarterFeed)

def checks : ∀ {v w} (e : Edge v w), CheckedEdge massSplit (1 / 4) (action 1 v w e)
  | _, _, .refine =>
    { sector := transverseAction anisotropy
      admissible := anisotropy_admitted _
      residual := refineResidual
      residual_le r := by
        change ((1 / 2 : ℝ) * r) ^ 2 + ((1 / 2 : ℝ) * r) ^ 2 ≤ r ^ 2
        nlinarith [sq_nonneg r]
      action_eq _ := rfl }
  | _, _, .coarsen =>
    { sector := transverseAction LinearMap.id
      admissible := Admitted.transverse _ (fun _ => le_rfl)
      residual := LinearMap.fst ℝ ℝ ℝ
      residual_le r := by
        change r.1 ^ 2 ≤ r.1 ^ 2 + r.2 ^ 2
        linarith [sq_nonneg r.2]
      action_eq _ := rfl }
  | _, _, .resetFine =>
    { sector := resetAction quarterFeed
      admissible := quarter_reset_admitted
      residual := residualDilation 1
      residual_le r := by
        change ((1 : ℝ) * r.1) ^ 2 + r.2 ^ 2 ≤ r.1 ^ 2 + r.2 ^ 2
        simp
      action_eq _ := rfl }

/-- Refinement exercises both transverse factors and populates the new residual slot. -/
theorem refine_probe :
    action 1 false true .refine ((1, ⟨2, 3⟩), 2) = ((1, 1), (⟨1, 1⟩, 1)) := by
  change (((1 / 2 : ℝ) * 2, (1 / 2 : ℝ) * 2), ((⟨2 / 2, 3 / 3⟩ : ℂ), 1)) = _
  norm_num

theorem physical_gain {v w : Bool} (p : Path Edge v w) (x : State v) :
    physicalMass w (propagate (action 1) p x) ≤ (17 / 16 : ℝ) * physicalMass v x := by
  convert massSplit.physical_propagate_le (action 1) (by norm_num) checks p x using 1
  norm_num [squaredGain]

/-- A legal single reset in the fine space attains the gain in the full native mass. -/
theorem fine_reset_attains_gain :
    ∃ x : State true, 0 < physicalMass true x ∧
      physicalMass true (propagate (action 1) (Path.nil.snoc Edge.resetFine) x) =
        (17 / 16 : ℝ) * physicalMass true x := by
  have attained := (checks Edge.resetFine).reset_attains_gain (f := quarterFeed) (u := (1 : ℂ))
    rfl (by simp) (by simp)
  have gainValue : squaredGain (1 / 4) = (17 / 16 : ℝ) := by norm_num [squaredGain]
  rw [gainValue] at attained
  simpa only [RemeshingPhaseCertificate.propagate_snoc, RemeshingPhaseCertificate.propagate_nil]
    using attained

/-- Doubling the first residual coordinate keeps the exact intertwining on the lifted sector. -/
theorem growing_residual_intertwines (x : PlanarSector) :
    action 2 true true .resetFine (massSplit.lift true x) =
      massSplit.lift true (resetAction quarterFeed x) := by
  change (((2 : ℝ) * 0, 0), resetAction quarterFeed x) = ((0, 0), resetAction quarterFeed x)
  simp

def repeatedFineReset : ℕ → Path Edge true true
  | 0 => .nil
  | n + 1 => (repeatedFineReset n).snoc .resetFine

private theorem growing_probe (n : ℕ) :
    propagate (action 2) (repeatedFineReset n) ((1, 0), (0, 0)) = (((2 : ℝ) ^ n, 0), (0, 0)) := by
  induction n with
  | zero => simp [repeatedFineReset]
  | succ n ih =>
    rw [repeatedFineReset, RemeshingPhaseCertificate.propagate_snoc, ih]
    change (((2 : ℝ) * 2 ^ n, 0), resetAction quarterFeed (0, 0)) = _
    simp [pow_succ']

/-- An independently growing residual makes the squared physical gain unbounded. -/
theorem growing_residual_no_uniform_gain (g : ℝ) :
    ∃ p : Path Edge true true, ∃ x : State true,
      g * physicalMass true x < physicalMass true (propagate (action 2) p x) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt g (show (1 : ℝ) < 4 by norm_num)
  refine ⟨repeatedFineReset n, ((1, 0), (0, 0)), ?_⟩
  rw [growing_probe]
  have power : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by norm_num
  simpa [physicalMass, power] using hn

end

end Native

end Max.RemeshingRadialCertificate

/-- info: 'Max.RemeshingRadialCertificate.Native.physical_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Native.physical_gain

/-- info: 'Max.RemeshingRadialCertificate.Native.fine_reset_attains_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Native.fine_reset_attains_gain

/-- info: 'Max.RemeshingRadialCertificate.Native.growing_residual_no_uniform_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingRadialCertificate.Native.growing_residual_no_uniform_gain
