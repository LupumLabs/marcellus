import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanSquares
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentContact

/-! # Contact with a second arbitrary marked ray

The same interpolation coefficients work on the full positive ratio
interval. The right sides now contain the coupled axial rows. Only the
transverse component of the second mark is divided out. A purely axial
pair of marks is handled by the transverse test from SegmentContact.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanContact

open SegmentPoly (solve E F L M A)
open SegmentSquares (Data raw weights evaluated)
open SpanPoly SpanSquares SpanSupport
open Jet (radius dot)
open Angular (test twist)

set_option autoImplicit false
noncomputable section

variable {r s u v t x y : ℝ} {d θ φ : Jet.V}

theorem interpolate (hr : 0 < r) (hs : 0 < s) (a b : ℝ) :
    ∃ n z, (SegmentSupport.X r n z s).val = a ∧ (SegmentSupport.Y r n z s).val = b := by
  have nz := (SpanCheck.solve_pos hr hs).ne'
  refine ⟨(a * (M r s).val - b * (F r s).val) / solve r s,
    (b * (E r s).val - a * (L r s).val) / solve r s,?_⟩
  simp only [SegmentSupport.X,SegmentSupport.Y,SegmentCurves.mix]
  constructor <;> field_simp <;> unfold solve <;> ring

/-- The supporting line is strict away from its chosen ratio. -/
structure Contact (w : Data) (r s u v : ℝ) : Prop where
  first : left w r s u v = 0
  second : right w r s u v = 0
  touch : cost r w.n w.v s = T r * (w.c + w.w * s ^ 5)
  bound : ∀ t > 0, t ≠ s → cost r w.n w.v t < T r * (w.c + w.w * t ^ 5)

theorem exists_contact (hr : 0 < r) (hs : 0 < s) (hv : v ≠ 0) (u : ℝ) :
    ∃ w, Contact w r s u v := by
  obtain ⟨n,z,h,j⟩ := interpolate hr hs
    (-(top r s u) / (2 * T r * v)) (-(bottom r s u) / (2 * T r * v))
  obtain ⟨c,w,e,g⟩ := line hr hs n z
  have := T_pos hr
  refine ⟨⟨n,z,c,w⟩,?_,?_,e,g⟩
  · simp only [left,h]
    field_simp
    ring
  simp only [right,j]
  field_simp
  ring

variable {w : Data}

theorem Contact.zero (h : Contact w r s u v) (hr : 0 < r) (hs : 0 < s)
    (unit : u ^ 2 + v ^ 2 = 1) : raw w r s u v = 0 := by
  have eq := squares w hr hs unit
  have a := (SpanCheck.Q_pos hr hs).ne'
  have b := (T_pos hr).ne'
  simpa [h.first,h.second,h.touch,adj,a,b] using eq

theorem Contact.nonnegative (h : Contact w r s u v) (hr : 0 < r) (ht : 0 < t)
    (unit : x ^ 2 + y ^ 2 = 1) : 0 ≤ raw w r t x y := by
  have m := T_pos hr
  have n := SpanCheck.Q_pos hr ht
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * T r by positivity)
  apply nonneg_of_mul_nonneg_right _ n
  rw [squares w hr ht unit]
  apply add_nonneg (adj_nonnegative hr ht _ _)
  have p : 0 ≤ T r * (w.c + w.w * t ^ 5) - cost r w.n w.v t := by
    rcases eq_or_ne t s with rfl | ne
    · rw [h.touch,sub_self]
    exact (sub_pos.mpr (h.bound t ht ne)).le
  positivity

/-- One negative-axis mark, one arbitrary mark, no radius restrictions
beyond positivity. The linear form works for all source rays. -/
theorem rays (hd : d ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (f : dot d θ = -1) (g : dot (twist d) θ = 0) :
    ∃ L, Pencil.Fits d (r • θ) (s • φ) L := by
  by_cases h : dot (twist d) φ = 0
  · exact SegmentContact.collinear hd hr hs hθ hφ g h
  obtain ⟨w,c⟩ := exists_contact hr hs h (dot d φ)
  have pos : 0 < (weights r w).a := by
    simp only [weights,A]
    positivity
  refine ⟨test d (weights r w),Angular.nonzero hd pos,?_,?_,?_⟩
  · intro k hk z hz
    rw [evaluated w hd r k hz]
    exact c.nonnegative hr hk (Angular.unit hz)
  · rw [Pencil.value_ray _ _ hr hθ,evaluated w hd r r hθ,f,g,SegmentContact.axial]
  rw [Pencil.value_ray _ _ hs hφ,evaluated w hd r s hφ]
  exact c.zero hr hs (Angular.unit hφ)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SpanContact
