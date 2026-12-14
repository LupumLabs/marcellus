import Mhd.Bridges.HallReversal.Check
import Mhd.Hall.Reversal.Lift
import Mhd.Hall.Reversal.Observation

/-! From a captured certificate to a uniform physical comparison. -/

namespace Mhd.HallReversal.Check

open Mhd.Generated.HallReversal
open Aeneas Aeneas.Std Result Set

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {g : LiftGram} {l : U32} {b : LiftBound}

noncomputable def radius (b : LiftBound) : ℝ :=
  Real.sqrt ((b.limit.val : ℝ) / b.gram.scale.val)

/-- Each bound concerns the columns of this particular lift defect. -/
def Encloses (g : LiftGram) (D : PairState →L[ℂ] X) : Prop :=
  GramEnclosure D g.scale.val g.visible.val g.companion.val g.cross_re.val g.cross_im.val

theorem lift_bound (run : certify g l = ok (.Ok b)) {D : PairState →L[ℂ] X}
    (cols : Encloses g D) (x : PairState) : ‖D x‖ ≤ radius b * ‖x‖ := by
  obtain ⟨rfl, hs, hp, hq, hc⟩ := accepted run
  exact GramEnclosure.bound cols hs hp hq hc x

/-- Right generator data for a single direction, without a global domain assumption. -/
def GeneratorAt (F : ContractiveFlow X) (E J : PairState →L[ℂ] X)
    (H : PairState →L[ℂ] PairState) (x : PairState) : Prop :=
  HasDerivWithinAt (fun s => F.S s (J x)) (E (H x)) (Ici 0) 0

theorem on_pair {F : ContractiveFlow X} {E J : PairState →L[ℂ] X}
    {H : PairState →L[ℂ] PairState} (u : GeneratorAt F E J H !₂[1, 0])
    (v : GeneratorAt F E J H !₂[0, 1]) (x : PairState) : GeneratorAt F E J H x := by
  have split : x = x 0 • (!₂[1, 0] : PairState) + x 1 • (!₂[0, 1] : PairState) := by
    ext j
    fin_cases j <;> simp
  unfold GeneratorAt at *
  rw [split]
  simp only [map_add, map_smul]
  exact (u.const_smul (x 0)).add (v.const_smul (x 1))

/-- Only the two lifted directions require generator data. The observed field
and the microscopic initial condition need not belong to the generator domain. -/
theorem field_error (run : certify g l = ok (.Ok b)) (F : ContractiveFlow X)
    (E J : PairState →L[ℂ] X) (cols : Encloses g (J - E))
    {ω d h T δ : ℝ} {z : ℝ → PairState} (hz : CompanionFlow ω d h z) (hd : 0 ≤ d)
    (u : GeneratorAt F E J (companionGenerator ω d h) !₂[1, 0])
    (w : GeneratorAt F E J (companionGenerator ω d h) !₂[0, 1])
    {v : X} (init : ‖v - E (z 0)‖ ≤ δ) :
    ∀ t ∈ Icc 0 T, ‖F.S t v - E (z t)‖ ≤
      δ + radius b * (2 + T * ‖companionGenerator ω d h‖) * ‖z 0‖ :=
  F.field_error_le_on E J _ z v (Real.sqrt_nonneg _) (lift_bound run cols) (on_pair u w)
    (fun s _ => (hz s).continuousAt.continuousWithinAt)
    (fun s _ => (hz s).hasDerivWithinAt) (fun _ hs => hz.norm_le hd hs.1) init

/-- For unit prepared data a single check controls complex readout, residual
mass and the discrepancy from an independently balanced loss measurement. -/
theorem observations (run : certify g l = ok (.Ok b)) (F : ContractiveFlow X)
    (E : PairState →ₗᵢ[ℂ] X) (J : PairState →L[ℂ] X)
    (cols : Encloses g (J - E.toContinuousLinearMap))
    {ω d h T : ℝ} {z : ℝ → PairState} (hz : CompanionFlow ω d h z) (hd : 0 ≤ d)
    (u : GeneratorAt F E.toContinuousLinearMap J (companionGenerator ω d h) !₂[1, 0])
    (w : GeneratorAt F E.toContinuousLinearMap J (companionGenerator ω d h) !₂[0, 1])
    (unit : ‖z 0‖ = 1) {t : ℝ} (ht : t ∈ Icc 0 T)
    (y : PairState) (proj : ∀ x, inner ℂ (F.S t (E (z 0)) - E y) (E x) = 0)
    {loss : ℝ} (hl : 0 ≤ loss) (balance : ‖F.S t (E (z 0))‖ ^ 2 + loss = 1) :
    let ε := radius b * (2 + T * ‖companionGenerator ω d h‖)
    ‖F.S t (E (z 0)) - E y‖ ^ 2 + ‖y - z t‖ ^ 2 ≤ ε ^ 2 ∧
    |loss - 2 * d * ∫ s in (0 : ℝ)..t, ‖z s 1‖ ^ 2| ≤ 2 * ε := by
  have bound := field_error run F E.toContinuousLinearMap J cols hz hd u w
    (v := E (z 0)) (δ := 0) (by simp) t ht
  simp only [LinearIsometry.coe_toContinuousLinearMap, unit, mul_one, zero_add] at bound
  exact ⟨(projection_error E _ y (z t) proj).symm.trans_le
    (pow_le_pow_left₀ (norm_nonneg _) bound 2),
    (loss_error hz hd ht.1 unit E _ hl balance).trans (by gcongr)⟩

end Mhd.HallReversal.Check
