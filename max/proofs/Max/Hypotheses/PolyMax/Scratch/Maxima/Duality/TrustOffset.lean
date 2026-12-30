import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustRadial

/-! # Simultaneous interpolation of the two multipliers

The last two entries of a weight vector only change the representation.
When the marked radii and the anchor radius are mutually distinct, these
entries can impose the exact contact rows at both marks at once. There
is no assertion that the adjusted block itself is positive for other radii.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustOffset

open WindowBlock TrustRay TrustBasis TrustRadial Schur
open TrustCircle (gx gy multiplier Least)

set_option autoImplicit false
noncomputable section

variable {W : Data} {z : Ray}

/-- Adjust the two free entries. -/
def adjust (W : Data) (r s : ℝ) : Data :=
  ![W 0,W 1,W 2,W 3,W 4,W 5,W 6,W 7,W 8 + r,W 9 + s]

theorem physical_adjust (W : Data) (r s : ℝ) : physical (adjust W r s) = physical W := rfl

theorem invariant (W : Data) (r s k x y : ℝ) (unit : x ^ 2 + y ^ 2 = 1) :
    form (matrix (adjust W r s) k) x y (height k) =
      form (matrix W k) x y (height k) := by
  rw [unchanged _ _ _ _ unit, unchanged W _ _ _ unit]
  rfl

theorem test_adjust (r s : ℝ) (t : Test W) : Test (adjust W r s) := by
  rw [test_iff]
  intro k hk x y u
  rw [invariant _ _ _ _ _ _ u]
  exact test_iff.mp t k hk x y u

theorem touch_adjust (r s : ℝ) (hz : Valid z) (h : Touch W z) : Touch (adjust W r s) z := by
  unfold Touch
  rw [invariant _ _ _ _ _ _ hz.unit]
  exact h

/-- The shift in the third and the first two diagonal entries has opposite signs. -/
theorem shifted (W : Data) (k r s : ℝ) :
    slice (adjust W r s) k =
      TrustCircle.shift (slice W k) (-(height k ^ 2 * k) * (r + s * k)) := by
  have e : offset (adjust W r s) k = offset W k + k * (r + s * k) := by
    change W 0 + (W 8 + r) * k + (W 9 + s) * k ^ 2 = _
    unfold offset
    ring
  simp only [slice, matrix, e, TrustCircle.shift]
  congr 1 <;> ring!

theorem least (hz : Valid z) (t : Test W) (h : Touch W z) :
    Least (slice W z.1) z.2.1 z.2.2 := by
  refine ⟨hz.unit, ?_⟩
  intro u v hv
  unfold Touch at h
  rw [pull, h, pull]
  exact test_iff.mp t _ hz.interior u v hv

private theorem hit (hz : Valid z) (t : Test W) (h : Touch W z)
    (a : gx (slice W z.1) z.2.1 z.2.2 = 0)
    (b : gy (slice W z.1) z.2.1 z.2.2 = 0) : Hit W z := by
  simp only [gx, gy, slice] at a b
  have l : last (matrix W z.1) z.2.1 z.2.2 (height z.1) = 0 := by
    apply mul_left_cancel₀ hz.height_pos.ne'
    rw [mul_zero]
    unfold last
    unfold Touch form at h
    linear_combination h - z.2.1 * a - z.2.2 * b
  funext i
  fin_cases i
  exacts [a,b,l,slope_zero hz t h l]

/-- Value to interpolate by the affine change r + s k in the offset. -/
def target (W : Data) (z : Ray) :=
  multiplier (slice W z.1) z.2.1 z.2.2 / (-(height z.1 ^ 2 * z.1))

theorem hit_adjust {r s : ℝ} (hz : Valid z) (ne : z.1 ≠ 0) (t : Test W) (h : Touch W z)
    (e : r + s * z.1 = target W z) : Hit (adjust W r s) z := by
  have p := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hz.height_pos.ne') ne)
  have l := (least hz t h).normal
  apply hit hz (test_adjust r s t) (touch_adjust r s hz h)
  · rw [shifted, e, target, mul_div_cancel₀ _ p]
    simp only [gx,TrustCircle.shift] at l ⊢
    linear_combination l.1
  rw [shifted, e, target, mul_div_cancel₀ _ p]
  simp only [gy,TrustCircle.shift] at l ⊢
  linear_combination l.2

/-- Distinct interior rays with distinct compact radii away from zero. -/
structure Regular (p : Pair) : Prop where
  first : Valid p.1
  second : Valid p.2
  left : p.1.1 ≠ 0
  right : p.2.1 ≠ 0
  diff : p.1.1 ≠ p.2.1

/-- The two true contacts force eight linear equations after the adjustment. -/
theorem interpolate {p : Pair} (reg : Regular p) (h : TrustProblem.Solution W p) :
    ∃ r s, Hit (adjust W r s) p.1 ∧ Hit (adjust W r s) p.2 := by
  let s := (target W p.1 - target W p.2) / (p.1.1 - p.2.1)
  let r := target W p.1 - s * p.1.1
  have d := div_mul_cancel₀ (target W p.1 - target W p.2) (sub_ne_zero.mpr reg.diff)
  refine ⟨r,s,hit_adjust reg.first reg.left h.sign h.first (sub_add_cancel _ _),
    hit_adjust reg.second reg.right h.sign h.second ?_⟩
  unfold r s
  linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustOffset
