import Max.Hypotheses.PolyMax.Realization.Matching
import Max.Hypotheses.PolyMax.Realization.Model

/-! # Matching a small multiple of a prescribed jet -/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D M N : ℕ} {t δ : ℝ} {p : ℝ → Fin M → Space} {q : ℝ → Fin M → ℝ}

/-- The common positive factor can be chosen after a local inverse for
the moment map. It is absorbed into the potential normalization. -/
theorem Family.normalized (F : Family D N t) (pos : 0 < δ)
    (smooth_p : ContDiffAt ℝ 2 p 0) (smooth_q : ContDiffAt ℝ 2 q 0)
    (unit : ∀ᶠ s in 𝓝 0, ∀ i, ‖p s i‖ = 1)
    (moments : ∀ᶠ s in 𝓝 0, ∀ x : Space, ∀ k ≤ D,
      ∑ i, q s i * ⟪x,p s i⟫^k = δ * ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k) :
    ∃ L : LimitProfile D t (fun s => Kelvin.potential (p s) (q s)), L.mass = F.mass := by
  have hs : ContDiffAt ℝ 2 (fun s => δ⁻¹ • q s) 0 := by fun_prop
  have eq : ∀ᶠ s in 𝓝 0, ∀ x : Space, ∀ k ≤ D,
      ∑ i, (δ⁻¹ • q s) i * ⟪x,p s i⟫^k =
        ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k := by
    filter_upwards [moments] with s h x k hk
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h x k hk,
      inv_mul_cancel_left₀ pos.ne']
  obtain ⟨P, smooth, limit, realizes⟩ := F.matched smooth_p hs unit eq
  refine ⟨⟨δ⁻¹, inv_pos.mpr pos, F.mass, P, fun {x} => smooth x, limit, ?_⟩, rfl⟩
  intro x hx
  filter_upwards [realizes x hx] with z h hz
  rw [← h hz]
  simp only [Kelvin.potential, Pi.smul_apply, smul_eq_mul, mul_sum, mul_div_assoc]

end
end Max.Hypotheses.PolyMax.Realization
