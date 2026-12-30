import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanPoly
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPack

/-! # Exact signs for every pair of positive ratios

The determinant of the curvature matrix has degree bounds 42 in t and 88
in r. Every coefficient is nonnegative in the original variables. The
kernel checks a packed integer with 128 bits per coefficient. None of the
four tests uses a restricted ratio interval.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCheck

open Packed PackedExpr SegmentPoly SpanPoly
open PackedExpr.E (h u)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

private def plain (b : ℕ) : Context :=
  let c := term b 1 0
  ⟨term b 1 (0,1,0),term b 1 (1,0,0),c,c,c,c⟩

private def Pass (b : ℕ) (e : E) : Prop :=
  let p := (compile b (plain b) e).p
  p.deg.2.2 = 0 ∧ Valid b (SegmentPack.pad p)

private instance (b : ℕ) (e : E) : Decidable (Pass b e) := by unfold Pass; infer_instance

private theorem invertible : Pass 15 (solve h u) := by decide +kernel
private theorem base : Pass 31 (Q h u).val := by decide +kernel
private theorem pivot : Pass 63 (first h u) := by decide +kernel
private theorem full : Pass 127 (determinant h u) := by decide +kernel

variable {r t : ℝ}

private theorem positive {e : E} {b : ℕ} (hr : 0 < r) (ht : 0 < t) (test : Pass b e) :
    0 < eval (r,t,1) e := by
  have c := const b 1 (t,r,1)
  have real : Realizes b (plain b) (t,r,1) (r,t,1) (1,1,1) := by
    constructor
    · simpa [plain,value] using single b 1 (t,r,1) (0,1,0)
    · simpa [plain,value] using single b 1 (t,r,1) (1,0,0)
    all_goals simpa [plain] using c
  have cor := SegmentPack.recode (real.correct e) test.1
  have sign := (cor.sign test.2 ht.le hr.le (pow_nonneg hr.le 32)).2 ht hr (pow_pos hr 32)
  exact pos_of_mul_pos_left sign (by unfold value; positivity)

theorem solve_pos (hr : 0 < r) (ht : 0 < t) : 0 < solve r t := positive hr ht invertible

theorem Q_pos (hr : 0 < r) (ht : 0 < t) : 0 < (Q r t).val := positive hr ht base

theorem first_pos (hr : 0 < r) (ht : 0 < t) : 0 < first r t := positive hr ht pivot

theorem det_pos (hr : 0 < r) (ht : 0 < t) : 0 < determinant r t := positive hr ht full

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanCheck
