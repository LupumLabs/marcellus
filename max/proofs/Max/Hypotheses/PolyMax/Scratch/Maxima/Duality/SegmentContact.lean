import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentSquares
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustBasis

/-! # Contact interpolation for the central band

The two angular squares can be set equal to zero simultaneously at any
nonaxial second mark. This uses a two-by-two system with strictly positive
determinant in the band. Its two coefficients are then held fixed while
a supporting line determines the remaining diagonals. Collinear marks
admit a single transverse test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentContact

open SegmentPack SegmentPoly SegmentSupport SegmentSquares
open Jet (radius dot)
open Angular (test twist)

set_option autoImplicit false
noncomputable section

variable {r s u v t x y : ℝ} {d θ φ : Jet.V}

/-- The angular constraints after removing the two axial factors. -/
theorem interpolate (a : Band r) (hs : 0 < s) (p q : ℝ) :
    ∃ n z, (X r n z s).val = p ∧ (Y r n z s).val = q := by
  have nz := (SegmentCheck.solve_pos a hs).ne'
  refine ⟨(p * (M r s).val - q * (F r s).val) / solve r s,
    (q * (E r s).val - p * (L r s).val) / solve r s,?_⟩
  simp only [X,Y,SegmentCurves.mix]
  constructor <;> field_simp <;> unfold solve <;> ring

/-- Contact together with the scalar support for all source ratios. -/
structure Contact (Z : Data) (r s u v : ℝ) : Prop where
  first : top Z r s u v = 0
  second : bottom Z r s u v = 0
  touch : cost r Z.n Z.v s = Z.c + Z.w * s ^ 5
  bound : ∀ t > 0, cost r Z.n Z.v t ≤ Z.c + Z.w * t ^ 5

theorem exists_contact (a : Band r) (hs : 0 < s) (hv : v ≠ 0) (u : ℝ) :
    ∃ Z, Contact Z r s u v := by
  obtain ⟨n,z,h,j⟩ := interpolate a hs
    (-((s - 1) * (U r s).val * (1 + u)) / (2 * v))
    (-((s - r) * (V r s).val * (1 - u)) / (2 * v))
  obtain ⟨c,w,e,g⟩ := line a hs n z
  refine ⟨⟨n,z,c,w⟩,?_,?_,e,g⟩
  · simp only [top,h]
    field_simp
    ring
  simp only [bottom,j]
  field_simp
  ring

theorem axial (Z : Data) (r : ℝ) : raw Z r r (-1) 0 = 0 := by simp [raw,below]

variable {Z : Data}

theorem Contact.zero (h : Contact Z r s u v) (a : Band r) (hs : 0 < s)
    (unit : u ^ 2 + v ^ 2 = 1) : raw Z r s u v = 0 := by
  rw [squares Z a.pos hs unit, h.first, h.second, h.touch]
  simp

theorem Contact.nonnegative (h : Contact Z r s u v) (a : Band r) (ht : 0 < t)
    (unit : x ^ 2 + y ^ 2 = 1) : 0 ≤ raw Z r t x y := by
  rw [squares Z a.pos ht unit]
  have m := U_pos a.pos ht
  have n := V_pos a.pos ht
  have p := sub_nonneg.mpr (h.bound t ht)
  positivity

/-- The pure transverse test handles all axial marks and all positive radii. -/
theorem collinear (hd : d ≠ 0) (hr : 0 < r) (hs : 0 < s)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (f : dot (twist d) θ = 0) (g : dot (twist d) φ = 0) :
    ∃ L, Pencil.Fits d (r • θ) (s • φ) L := by
  let W : WindowBlock.Data := ![0,0,0,0,1,0,0,0,0,0]
  let L := test d (WindowBlock.weights W)
  have nz : L ≠ 0 := (TrustBasis.nonzero_iff hd).mpr fun e =>
    one_ne_zero (show (1 : ℝ) = 0 from congrFun e 4)
  have val (k : ℝ) (z : Jet.V) : Pencil.radial d L k z = dot (twist d) z ^ 2 := by
    change Pencil.radial d (test d ⟨0,0,0,0,1,0,0,0⟩) k z = _
    rw [Angular.expand hd]
    simp
  refine ⟨L,nz,?_,?_,?_⟩
  · intro k _ z _
    rw [val]
    exact sq_nonneg _
  · rw [Pencil.value_ray _ _ hr hθ,val,f]; norm_num
  rw [Pencil.value_ray _ _ hs hφ,val,g]; norm_num

/-- The negative angular axis and one arbitrary marked ray. -/
theorem rays (hd : d ≠ 0) (a : Band r) (hs : 0 < s)
    (hθ : radius d * radius θ = 1) (hφ : radius d * radius φ = 1)
    (f : dot d θ = -1) (g : dot (twist d) θ = 0) :
    ∃ L, Pencil.Fits d (r • θ) (s • φ) L := by
  by_cases h : dot (twist d) φ = 0
  · exact collinear hd a.pos hs hθ hφ g h
  obtain ⟨T,c⟩ := exists_contact a hs h (dot d φ)
  have pos : 0 < (weights r T).a := by
    have := a.pos
    simp only [weights,A]
    positivity
  refine ⟨test d (weights r T),Angular.nonzero hd pos,?_,?_,?_⟩
  · intro k hk z hz
    rw [evaluated T hd r k hz]
    exact c.nonnegative a hk (Angular.unit hz)
  · rw [Pencil.value_ray _ _ a.pos hθ,evaluated T hd r r hθ,f,g,axial]
  rw [Pencil.value_ray _ _ hs hφ,evaluated T hd r s hφ]
  exact c.zero a hs (Angular.unit hφ)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentContact
