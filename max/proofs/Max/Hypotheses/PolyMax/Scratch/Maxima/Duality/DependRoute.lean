import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependPath

/-! # Deforming an observation with rational distances

Given two moving marks and two specified observations at the ends of a
parameter interval, use the intersection of two moving lines. Parametrize
each direction by a complex square in real coordinates. The scales are
positive at both ends. Thus both Euclidean distances are fractions there,
even if the intersection becomes singular in between.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRoute

open Jet DependPath DependRays Filter Topology

set_option autoImplicit false
noncomputable section

/-- Planar motion with two rational coordinate functions at the ends. -/
structure Motion (A : ℝ → V) : Prop where
  fst : Fraction fun t => (A t).1
  snd : Fraction fun t => (A t).2

/-- A nonsingular displacement between two moving points at the ends. -/
structure Displacement (A : ℝ → V) : Prop extends Motion A where
  dist : Fraction fun t => radius (A t)
  away : ∀ᶠ t in ends, radius (A t) ≠ 0

variable {A B U W : ℝ → V} {c : ℝ → ℝ}

def line (a b : V) (t : ℝ) := a + t • (b - a)

@[simp] theorem start (a b : V) : line a b 0 = a := by simp [line]
@[simp] theorem finish (a b : V) : line a b 1 = b := by simp [line]

theorem Motion.fixed (v : V) : Motion (fun _ => v) :=
  ⟨Fraction.const _,Fraction.const _⟩

theorem Motion.cont (h : Motion A) : ContinuousAt A 0 :=
  h.fst.continuous.prodMk_nhds h.snd.continuous

theorem Motion.add (a : Motion A) (b : Motion B) : Motion (fun t => A t + B t) :=
  ⟨a.fst.add b.fst, a.snd.add b.snd⟩

theorem Motion.sub (a : Motion A) (b : Motion B) : Motion (fun t => A t - B t) :=
  ⟨a.fst.sub b.fst, a.snd.sub b.snd⟩

theorem Motion.smul (h : Fraction c) (a : Motion A) : Motion (fun t => c t • A t) :=
  ⟨h.mul a.fst, h.mul a.snd⟩

theorem segment (a b : V) : Motion (line a b) :=
  (Motion.fixed a).add (Motion.smul Fraction.arg (Motion.fixed (b-a)))

theorem Motion.square (h : Motion U) : Motion (fun t => ray (U t)) :=
  ⟨(h.fst.pow 2).sub (h.snd.pow 2), ((Fraction.const 2).mul h.fst).mul h.snd⟩

theorem Motion.length (h : Motion U) : Fraction (fun t => size (U t)) :=
  (h.fst.pow 2).add (h.snd.pow 2)

theorem Motion.cross (a : Motion A) (b : Motion B) :
    Fraction (fun t => area (A t) (B t)) :=
  (a.fst.mul b.snd).sub (a.snd.mul b.fst)

/-- The signed scale can be used without an absolute value near the endpoints. -/
theorem along (a : Motion A) (b : Motion B) (u : Motion U) (f : Fraction c)
    (h : ∀ᶠ t in ends, 0 < c t ∧ B t = A t + c t • ray (U t))
    (ne : A 0 ≠ B 0) (ne' : A 1 ≠ B 1) :
    Displacement (fun t => A t - B t) := by
  have r : Fraction (fun t => radius (A t - B t)) := by
    refine (f.mul u.length).congr ?_
    filter_upwards [h] with t ht
    rw [ht.2, ← neg_sub, add_sub_cancel_left, ← neg_smul, DependGrid.radius_mul,
      abs_neg, abs_of_pos ht.1, DependRays.length]
  exact ⟨a.sub b,r,r.nonzero (radius_pos (sub_ne_zero.mpr ne)).ne'
    (radius_pos (sub_ne_zero.mpr ne')).ne'⟩

/-- The endpoint assumptions exclude collinearity of the two marks and the
observation. No incidence or smoothness is required in the middle. -/
theorem deform (a : Motion A) (b : Motion B) {x y : V}
    (h : area (x - A 0) (x - B 0) ≠ 0) (k : area (y - A 1) (y - B 1) ≠ 0) :
    ∃ X : ℝ → V, X 0 = x ∧ X 1 = y ∧ Motion X ∧
      Displacement (fun t => A t - X t) ∧ Displacement (fun t => B t - X t) := by
  obtain ⟨u,v,d,f,g,eq⟩ := DependRays.choose h
  obtain ⟨w,z,d',f',g',eq'⟩ := DependRays.choose k
  let U := line u w
  let W := line v z
  let X := fun t => meet (A t) (B t) (U t) (W t)
  have x₀ : X 0 = x := by simpa [X,U,W] using eq
  have x₁ : X 1 = y := by simpa [X,U,W] using eq'
  have m : Motion U := segment _ _
  have n : Motion W := segment _ _
  have den : Fraction (fun t => denom (U t) (W t)) := m.square.cross n.square
  have nz := den.nonzero (by simpa [U,W] using d) (by simpa [U,W] using d')
  have c : Fraction (fun t => fstScale (A t) (B t) (U t) (W t)) :=
    ((b.sub a).cross n.square).div den nz
  have c' : Fraction (fun t => sndScale (A t) (B t) (U t) (W t)) :=
    ((b.sub a).cross m.square).div den nz
  have mx : Motion X := a.add (Motion.smul c m.square)
  refine ⟨X,x₀,x₁,mx,along a mx m c ?_ ?_ ?_,along b mx n c' ?_ ?_ ?_⟩
  · exact (c.positive (by simp [U,W,f]) (by simp [U,W,f'])).mono fun _ ht => ⟨ht,rfl⟩
  · rw [x₀]
    intro e
    apply h
    rw [e]
    simp [area]
  · rw [x₁]
    intro e
    apply k
    rw [e]
    simp [area]
  · exact ((c'.positive (by simp [U,W,g]) (by simp [U,W,g'])).and nz).mono
      fun _ ht => ⟨ht.1,other ht.2⟩
  · rw [x₀]
    intro e
    apply h
    rw [e]
    simp [area]
  rw [x₁]
  intro e
  apply k
  rw [e]
  simp [area]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependRoute
