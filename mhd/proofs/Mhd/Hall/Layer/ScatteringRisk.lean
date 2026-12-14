import Mhd.Hall.Layer.ResonantReports
import Mhd.Hall.Layer.ScatteringLoss
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The every-integer risk implication, conditional on aligned modes and a phase split. -/

namespace Mhd.HallLayer.ScatteringRisk

open Real Filter Topology ResonantWord ResonantReports ScatteringLoss

noncomputable section

def mode (ξ γ : ℝ) (N : ℕ) : ℕ := ⌊ξ * (N : ℝ) ^ γ⌋₊

/-- The floor is eventually admissible on the whole tail of resolutions. -/
theorem admissible {ξ γ : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (hu : γ < 1) :
    ∀ᶠ N : ℕ in atTop, 0 < mode ξ γ N ∧ 4 * mode ξ γ N < N := by
  have a := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have b := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, a.eventually (eventually_ge_atTop (1 / ξ)),
    b.eventually (eventually_gt_atTop (4 * ξ))] with N hn ha hb
  change 1 / ξ ≤ (N : ℝ) ^ γ at ha
  change 4 * ξ < (N : ℝ) ^ (1 - γ) at hb
  have hpos : 0 < (N : ℝ) := by positivity
  have lower := (div_le_iff₀' hξ).mp ha
  refine ⟨Nat.floor_pos.mpr lower, ?_⟩
  have upper : (mode ξ γ N : ℝ) ≤ ξ * (N : ℝ) ^ γ := Nat.floor_le (by positivity)
  have strict := mul_lt_mul_of_pos_right hb (rpow_pos_of_pos hpos γ)
  rw [← rpow_add hpos, sub_add_cancel, Real.rpow_one] at strict
  exact_mod_cast (show 4 * (mode ξ γ N : ℝ) < N by linarith)

variable {E H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- At fixed resistance this is the only property of the observations used below. -/
def Blind (read : ℝ → ℝ → E) : Prop :=
  ∀ (N m : ℕ) (α : ℝ), array N read α (sign N m) = array N read α (-sign N m)

theorem instruments : Blind cubic ∧ Blind quintic :=
  ⟨fun N m α ↦ (collision (binary N m) (binary N m).neg N α).1,
   fun N m α ↦ (collision (binary N m) (binary N m).neg N α).2⟩

/-- For fixed common data and time the predictor may still depend on the
resolution and the whole array. Physical mode alignment and the phase
limit are independent inputs, never inferred from the array collision. -/
theorem eventual_loss {read : ℝ → ℝ → E} (blind : Blind read) (α : ℝ)
    {ξ γ D : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ) (hu : γ < 1)
    {U V : ℕ → H →ₗᵢ[ℂ] H} {φ : ℕ → H} {θ ω ε δ : ℕ → ℝ}
    (halign : ∀ᶠ N in atTop, ‖φ N‖ = 1 ∧ Aligned (U N) (φ N) (θ N) (ε N) ∧
      Aligned (V N) (φ N) (ω N) (δ N))
    (hgap : Tendsto (fun N ↦ θ N - ω N) atTop (𝓝 D))
    (herr : Tendsto (fun N ↦ ε N + δ N) atTop (𝓝 0)) (hs : 0 < |sin (D / 2)|) :
    ∀ᶠ N : ℕ in atTop, ∀ predict : (Fin N → E) → H,
      let m := mode ξ γ N
      let a := datum m (φ N)
      |sin (D / 2)| / (4 * π * ξ) / (N : ℝ) ^ γ ≤
        max ‖predict (array N read α (sign N m)) - U N a‖
            ‖predict (array N read α (-sign N m)) - V N a‖ := by
  filter_upwards [admissible hξ hγ hu, halign, eventual_margin hgap herr hs]
    with N hN hA hS
  intro predict m a
  rw [← blind N m α]
  refine le_trans ?_ (predictor_margin hN.1 hA.1 hA.2.1 hA.2.2 hS.1 hS.2 _)
  rw [div_div, mul_assoc (4 * π)]
  exact div_le_div_of_nonneg_left hs.le (by have := hN.1; positivity)
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))

end

end Mhd.HallLayer.ScatteringRisk
