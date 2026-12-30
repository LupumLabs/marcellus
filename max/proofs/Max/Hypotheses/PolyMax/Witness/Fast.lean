import Max.Hypotheses.PolyMax.Witness.Fast.Variation

/-! # Checking a box using only central derivatives

Use one quarter for the central defect and at most one quarter for its
variation. The coarser estimate suits boxes with small radii and reduces
the number of polarized derivative samples from `(2D)^4` to `2D`.
-/

namespace Max.Hypotheses.PolyMax.Witness.Fast

open Lift

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constants `P`, `Q` and `M` bound the absolute values of the probe
and site coordinates, the charges and the approximate inverse entries. -/
def Central (P Q M : ℚ) (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ) : Prop :=
  0 < B.radius ∧
  (∀ i, B.radius < B.center (.inr i)) ∧
  (∀ i, |B.center i| + Fintype.card (Coord ι) * B.radius ≤ P) ∧
  (∀ i j, |B.left i j| ≤ M) ∧
  4 * variation ι P Q M B.radius ≤ 1 ∧
  (∀ i, 2 * |applyRows B.left (system p q B.center) i| < B.radius) ∧
  ∀ d i, 4 * |defect p q B.left B.center B.center B.center (probe 0 1 d) i| < 1

instance (P Q M : ℚ) (p : ι → Fin 3 → ℚ) (q : ι → ℚ) (B : Box (Coord ι) ℚ) :
    Decidable (Central P Q M p q B) := by
  unfold Central
  infer_instance

theorem Central.passes {P Q M : ℚ} {p : ι → Fin 3 → ℚ} {q : ι → ℚ}
    {B : Box (Coord ι) ℚ} (test : Central P Q M p q B)
    (p0 : 0 ≤ P) (q0 : 0 ≤ Q) (hp : ∀ i j, |p i j| ≤ P) (hq : ∀ i, |q i| ≤ Q) :
    Passes p q B := by
  obtain ⟨hr, pos, size, left, budget, correction, central⟩ := test
  refine ⟨hr, pos, correction, fun a b c d i => ?_⟩
  have h := defect_variation hp hq p0 q0 hr size left a b c d i
  have triangle (u v : ℚ) : |u| ≤ |u-v| + |v| := by simpa using abs_sub_le u v 0
  have est := triangle (defect p q B.left (probe B.center B.radius a)
      (probe B.center B.radius b) (probe B.center B.radius c) (probe 0 1 d) i)
    (defect p q B.left B.center B.center B.center (probe 0 1 d) i)
  linarith only [h, budget, central d i, est]

end Max.Hypotheses.PolyMax.Witness.Fast
