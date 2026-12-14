import Mhd.Hall.Layer.LinkPencil
import Mathlib.Tactic.Linarith

/-! Endpoint-only restart on the spatially constant sector of a repeated pencil. -/

namespace Mhd.HallLayer.LinkPencil

open Complex (I)

variable {D t v w z μ : ℝ}

/-- Every site has the same endpoint value and every link the same internal value.
Difference rows cancel at shared sites. The internal row is divided by w. -/
def UniformStep (D w μ d : ℝ) (x a x' a' : ℂ) : Prop :=
  (D : ℂ) * (x' - x) + w * (a' - a) = 0 ∧
  x' - x + μ * (a' - a) = I * (d : ℂ) / 2 * (a' + a)

/-- A quarter turn of the internal mode leaves a visible endpoint signal. -/
theorem quarter_turn (hD : 0 < D) (w μ : ℝ) (a : ℂ) :
    UniformStep D w μ (2 * (μ - w / D)) 0 a ((w / D : ℝ) * (1 - I) * a) (I * a) := by
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold UniformStep
  push_cast
  constructor
  · field_simp
    ring
  · rw [sub_zero, show I * (2 * ((μ : ℂ) - w / D)) / 2 * (I * a + a) =
        (I * I + I) * ((μ : ℂ) - w / D) * a by ring, Complex.I_mul_I]
    ring

/-- Equal endpoints, enlarged mass and stiffness do not determine the next endpoints.
The two histories are arbitrary enlarged states, with no zero-bubble preparation premise. -/
theorem no_endpoint_restart (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) :
    ∃ d : ℝ, 0 < d ∧ ¬ ∃ predict : ℂ → ℝ → ℝ → ℂ,
      ∀ x a x' a' : ℂ, UniformStep D w μ d x a x' a' →
        predict x (complexMass D t v w z μ x 0 a)
          (stiffness D w 0 a.re + stiffness D w 0 a.im) = x' := by
  have margin : 0 < μ - w / D := by
    have h := mass_pos hD hdet hw hμ (x := -w) (y := 0) (a := D) (Or.inr (Or.inr hD.ne'))
    rw [sub_pos, div_lt_iff₀ hD]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ w * D)
    unfold mass staticMass at h
    linarith only [h]
  refine ⟨2 * (μ - w / D), by positivity, ?_⟩
  rintro ⟨predict, good⟩
  have pos := good _ _ _ _ (quarter_turn hD w μ 1)
  have neg := good _ _ _ _ (quarter_turn hD w μ (-1))
  simp [complexMass, mass, staticMass, stiffness] at pos neg
  have eq := congrArg Complex.re (pos.symm.trans neg)
  simp at eq
  linarith [div_pos hw hD]

end Mhd.HallLayer.LinkPencil
