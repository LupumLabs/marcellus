import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicTriad
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicScale

/-! # Normalized planar equations for an arbitrary nonzero harmonic cubic

In the adapted frame the two planar equations are Ay²−Bz² and −2Byz,
with A/2 ≤ B ≤ 5A. A bounded rescaling of y makes these multiples
of y²−z² and yz. Shrinking the unused coordinate suppresses all
other terms in the moment operator norm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPlane

open Electrostatics BranchBinarySlice BranchFlatNormal BranchFlatDualMatrix
open BranchHarmonicPeak BranchHarmonicTriad BranchHarmonicScale BranchFlatDualPhysical

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x : Space} {A B r : ℝ} {ι : Type} {v w : ι → Space}

/-- Coefficients and rescaling of the distinguished plane. -/
structure Plane (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (A B r : ℝ) : Prop where
  frame : FrameData p q x A
  positive : 0 < A
  second : tensor p q x 1 2 2 = -B
  lower : A/2 ≤ B
  adjust : r^2 * A = B
  left : 1/2 ≤ r
  right : r ≤ 3

theorem plane (off : ∀ i, x ≠ p i) (frame : FrameData p q x A) (pos : 0 < A) :
    ∃ B r, Plane p q x A B r := by
  let B := -tensor p q x 1 2 2
  have lo : A/2 ≤ B := by unfold B; linarith only [frame.negative]
  have hi : B ≤ 5*A := (neg_le_abs _).trans (bound off frame.toTop 1 2 2)
  have bp : 0 < B := by linarith
  let r := Real.sqrt (B/A)
  have rp : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have eq : r^2 * A = B := by
    rw [show r^2 = B/A from Real.sq_sqrt (by positivity),div_mul_cancel₀ B pos.ne']
  refine ⟨B,r,frame,pos,by simp [B],lo,eq,?_,?_⟩
  · have lhs : 1/2 ≤ r^2 := le_of_mul_le_mul_right (by linarith only [lo,eq]) pos
    nlinarith
  have rhs : r^2 ≤ 5 := le_of_mul_le_mul_right (by linarith only [hi,eq]) pos
  nlinarith

def factor : ℝ := 1 / 262144

def width (r : ℝ) : Axis → ℝ := ![factor,r/4,1/4]

theorem widths (h : Plane p q x A B r) (k : Axis) :
    factor ≤ width r k ∧ width r k ≤ 1 := by
  fin_cases k
  · change factor ≤ factor ∧ factor ≤ 1
    norm_num [factor]
  · change factor ≤ r/4 ∧ r/4 ≤ 1
    unfold factor
    constructor <;> linarith only [h.left,h.right]
  change factor ≤ 1/4 ∧ (1:ℝ)/4 ≤ 1
  norm_num [factor]

def Linked (v w : ι → Space) (r : ℝ) : Prop := ∀ i k, v i k = width r k * w i k

theorem compression (h : Plane p q x A B r) (link : Linked v w r) : Compression v w := by
  refine ⟨width r,fun k => ?_,link⟩
  have nn := (show 0 ≤ factor by norm_num [factor]).trans (widths h k).1
  exact (abs_of_nonneg nn).le.trans (widths h k).2

def leakage (T : Tensor) (a : Axis) (z : Space) :=
  T a 0 0 * (z 0 * z 0) + 2 * T a 0 1 * (z 0 * z 1) + 2 * T a 0 2 * (z 0 * z 2)

theorem identity (off : ∀ i, x ≠ p i) (h : Plane p q x A B r)
    (link : Linked v w r) (i : ι) :
    leading p q x (v i) 1 - leakage (tensor p q x) 1 (v i) =
      B/16 * (w i 1 ^ 2 - w i 2 ^ 2) ∧
    leading p q x (v i) 2 - leakage (tensor p q x) 2 (v i) =
      -(B*r/8) * (w i 1 * w i 2) := by
  have one := h.frame.value
  have two := h.frame.zero
  rw [value off] at one two
  have sym := harmonic off q
  have zero := tangent off h.frame.toTop 2 (by decide)
  have u : v i 1 = r/4 * w i 1 := link i 1
  have z : v i 2 = 1/4 * w i 2 := link i 2
  rw [represents _ _ _ (v i) 1,represents _ _ _ (v i) 2]
  simp only [Fin.sum_univ_three,leakage]
  rw [sym.right 1 1 0,sym.right 1 2 0,sym.right 1 2 1,sym.right 2 1 0,sym.right 2 2 0,
    sym.right 2 2 1,sym.left 2 1 2,← sym.right 1 2 1,← sym.left 2 1 1,one,two,zero,
    h.second,u,z,← h.adjust]
  constructor <;> ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPlane
