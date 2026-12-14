import Navier.Grid3.VortexStretching

/-! Full signed MAC edge curl and divergence determine the common-cell
gradient on one periodic grid. -/

namespace Navier.Grid3.VortexStretching

open Aeneas Aeneas.Std Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (s : Axis3 → ℝ≥0)

private theorem backward_eq_forward_shift (j : Fin 3) (f : Cells grid → ℝ) (cell : Cells grid) :
    backward grid admitted s j f cell =
      forward grid admitted s j f (shift grid admitted j false cell) := by
  simp only [backward, forward, shift_forward_backward]

private theorem forward_face_sub (u v : Faces grid → ℝ) (i j : Fin 3) (cell : Cells grid) :
    forward grid admitted s j (faceValue grid admitted (u - v) i) cell =
      forward grid admitted s j (faceValue grid admitted u i) cell -
        forward grid admitted s j (faceValue grid admitted v i) cell := by
  simp only [forward, faceValue, Pi.sub_apply]
  ring

private theorem edgeCurl_sub (u v : Faces grid → ℝ) (i : Fin 3) (cell : Cells grid) :
    curl grid admitted s (u - v) i cell =
      curl grid admitted s u i cell - curl grid admitted s v i cell := by
  fin_cases i <;> simp only [curl, forward_face_sub] <;> ring

private theorem divergence_sub (u v : Faces grid → ℝ) (cell : Cells grid) :
    divergence grid admitted s (u - v) cell =
      divergence grid admitted s u cell - divergence grid admitted s v cell := by
  simp only [divergence_backward, backward_eq_forward_shift, forward_face_sub]
  ring

private theorem forward_face_eq_of_edgeCurl_divergence_eq (u v : Faces grid → ℝ)
    (sameCurl : curl grid admitted s u = curl grid admitted s v)
    (sameDivergence : divergence grid admitted s u = divergence grid admitted s v)
    (i j : Fin 3) (cell : Cells grid) :
    forward grid admitted s j (faceValue grid admitted u i) cell =
      forward grid admitted s j (faceValue grid admitted v i) cell := by
  have zeroCurl (k : Fin 3) (c : Cells grid) : curl grid admitted s (u - v) k c = 0 := by
    rw [edgeCurl_sub, sameCurl, sub_self]
  have zeroDivergence (c : Cells grid) : divergence grid admitted s (u - v) c = 0 := by
    rw [divergence_sub, sameDivergence, sub_self]
  have zeroNorm : gradientNorm grid admitted s (u - v) = 0 := by
    simp [hodge_identity, curlNorm, divergenceNorm, zeroCurl, zeroDivergence]
  simp only [gradientNorm] at zeroNorm
  have atComponent := (sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp zeroNorm i (mem_univ i)
  have atDirection := (sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp atComponent j (mem_univ j)
  have atCell := (sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp atDirection cell (mem_univ cell)
  exact sub_eq_zero.mp (by simpa only [forward_face_sub] using sq_eq_zero_iff.mp atCell)

/-- The full signed edge curl and divergence on a common periodic grid
determine every entry of the centered gradient. -/
theorem centeredGradient_eq_of_edgeCurl_divergence_eq (u v : Faces grid → ℝ)
    (sameCurl : curl grid admitted s u = curl grid admitted s v)
    (sameDivergence : divergence grid admitted s u = divergence grid admitted s v) :
    centeredGradient grid admitted s u = centeredGradient grid admitted s v := by
  have forwardEquality := forward_face_eq_of_edgeCurl_divergence_eq grid admitted s u v
    sameCurl sameDivergence
  funext i j cell
  by_cases diagonal : i = j
  · subst j
    simp only [centeredGradient_diagonal, backward_eq_forward_shift, forwardEquality]
  · simp only [centeredGradient_off_diagonal grid admitted s _ i j cell diagonal,
      edgeAverage, forwardEquality]

theorem mean_eq_of_edgeCurl_divergence_eq (u v : Faces grid → ℝ)
    (sameCurl : curl grid admitted s u = curl grid admitted s v)
    (sameDivergence : divergence grid admitted s u = divergence grid admitted s v) :
    mean grid admitted s u = mean grid admitted s v := by
  have equal := centeredGradient_eq_of_edgeCurl_divergence_eq grid admitted s u v sameCurl sameDivergence
  simp only [mean, density, centeredCurl, equal]

end

end Navier.Grid3.VortexStretching
