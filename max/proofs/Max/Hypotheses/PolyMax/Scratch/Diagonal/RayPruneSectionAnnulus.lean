import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBounds
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMenu

/-! # Simultaneously pay all crossings of a source-controlled annulus

The net inner monopole need only dominate the spread of the inner
charges and the fourth-order exterior cost. No exterior constant
or linear term enters the condition. Each chosen annulus costs two
positions per direction, regardless of the sign of the monopole
and the number of starting branches.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAnnulus

open Electrostatics Level RayPruneSectionModel RayPruneSectionSupport RayPruneSection
open RayPruneSectionBounds RayPruneSectionSpectrum JointTailSlice RayPruneSectionMenu
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {t R : ℝ}

structure Good (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) : Prop where
  pos : 0 < R
  clear : ∀ i, Clear c R (p i)
  live : net p q c R ≠ 0
  paid : 131072 * fee p q c R ≤ |net p q c R|

theorem works (h : Good p q c R) (lo : R ≤ t) (hi : t ≤ 4*R)
    (ok : Gain (outer p q c R).toLinearMap (net p q c R / t^3)) :
    Layout p q c t := by
  have tp := h.pos.trans_le lo
  have small : 131072 * t * bill p q c t ≤ |net p q c R / t^3| := by
    rw [abs_div,abs_of_pos (pow_pos tp 3),le_div_iff₀ (by positivity)]
    linarith only [bound h.pos h.clear lo hi q,h.paid]
  have live := abs_pos.mpr (div_ne_zero h.live (pow_ne_zero 3 tp.ne'))
  refine ⟨tp,fun i => (classified h.pos (h.clear i) lo hi).2,fun v nv => ?_⟩
  have eq := fixed h.pos h.clear lo hi q
  rw [RayPruneSection.split,eq.1,eq.2]
  have gain := ok v
  rw [ContinuousLinearMap.coe_coe] at gain
  linarith only [gain,mul_le_mul_of_nonneg_right small (norm_nonneg v),
    mul_pos live (norm_pos_iff.mpr nv)]

theorem sphere (h : Good p q c R) : ∃ t, R ≤ t ∧ t ≤ 4*R ∧ Layout p q c t := by
  have rp := h.pos
  have nz := div_ne_zero h.live (pow_ne_zero 3 rp.ne')
  rcases RayPruneSectionHarmonic.alternative p q c R nz with ok|ok|ok
  · have le : R ≤ 4*R := by linarith
    exact ⟨R,le_rfl,le,works h le_rfl le ok⟩
  · have lo : R ≤ 2*R := by linarith
    have hi : 2*R ≤ 4*R := by linarith
    refine ⟨2*R,lo,hi,works h lo hi ?_⟩
    rwa [show (net p q c R)/(2*R)^3 = (net p q c R)/R^3/8 by ring]
  have le : R ≤ 4*R := by linarith
  refine ⟨4*R,le,le_rfl,works h le le_rfl ?_⟩
  rwa [show (net p q c R)/(4*R)^3 = (net p q c R)/R^3/64 by ring]

theorem debit {ι : Type} [Fintype ι] [NeZero n] {z : Fin m → Space}
    {c : ι → Space} {r : ι → ℝ} (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (d : ℕ) (ok : ∀ i, Good p q (c i) (r i)) :
    let S := paid s τ d c r (fun i => 4*r i)
    unpaid s τ d = RayApart.charge p q (core s τ d \ S) + RayApart.charge p q S ∧
      RayApart.charge p q S ≤ ↑(Fintype.card ι * 2) :=
  RayPruneSectionMenu.debit hp hq s τ d fun i => sphere (ok i)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAnnulus
