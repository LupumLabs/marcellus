import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustSolve
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependLinear

/-! # A rational test for the generic locus

Along any motion with rational compact ray coordinates, the determinant of
the interpolation system and the three radial differences are fractions.
A single nonzero product therefore propagates to every neighborhood of the
initial position. Only the two ends of the motion are constrained.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustPath

open DependPath WindowBlock WindowSolve Schur

set_option autoImplicit false
noncomputable section

/-- The compact radius and both components of a moving angle are fractions. -/
structure Path (z : ℝ → Ray) : Prop where
  k : Fraction fun t => (z t).1
  x : Fraction fun t => (z t).2.1
  y : Fraction fun t => (z t).2.2

private structure BlockPath (B : ℝ → Block) : Prop where
  x : Fraction fun t => (B t).x
  y : Fraction fun t => (B t).y
  z : Fraction fun t => (B t).z
  p : Fraction fun t => (B t).p
  q : Fraction fun t => (B t).q
  c : Fraction fun t => (B t).c

variable {k : ℝ → ℝ} {z : ℝ → Ray} {p : ℝ → Pair}

private theorem half (h : Fraction k) : Fraction (fun t => k t / 2) := by
  simp only [div_eq_mul_inv]
  exact h.mul (Fraction.const _)

private theorem neg (h : Fraction k) : Fraction (fun t => -k t) := by
  simpa only [zero_sub] using (Fraction.const 0).sub h

private theorem level (h : Fraction k) : Fraction (fun t => height (k t)) :=
  (Fraction.const 1).sub (h.pow 2)

private theorem change (W : Data) (h : Fraction k) : Fraction (fun t => offset W (k t)) :=
  ((Fraction.const _).add ((Fraction.const _).mul h)).add ((Fraction.const _).mul (h.pow 2))

private theorem block (W : Data) (h : Fraction k) : BlockPath (fun t => matrix W (k t)) := by
  have f := (Fraction.const 1).sub h
  have g := (Fraction.const 1).add h
  have a := half (f.pow 5)
  have b := half (g.pow 5)
  have c := half (f.pow 3)
  have d := half (g.pow 3)
  have m := ((level h).pow 2).mul (change W h)
  exact ⟨((a.mul (Fraction.const _)).add (b.mul (Fraction.const _))).add m,
    ((a.mul (Fraction.const _)).add (b.mul (Fraction.const _))).add m,
    ((neg a).mul (Fraction.const _)).add (b.mul (Fraction.const _)),
    ((neg c).mul (Fraction.const _)).sub (d.mul (Fraction.const _)),
    (c.mul (Fraction.const _)).sub (d.mul (Fraction.const _)),
    ((Fraction.const _).add (half ((f.mul (Fraction.const _)).add
      (g.mul (Fraction.const _))))).sub (change W h)⟩

private theorem derivative (W : Data) (h : Fraction k) :
    BlockPath (fun t => slope W (k t)) := by
  have f := (Fraction.const 1).sub h
  have g := (Fraction.const 1).add h
  have a := half ((Fraction.const (-5)).mul (f.pow 4))
  have b := half ((Fraction.const 5).mul (g.pow 4))
  have c := half ((Fraction.const (-3)).mul (f.pow 2))
  have d := half ((Fraction.const 3).mul (g.pow 2))
  have e := (Fraction.const (W 8)).add ((Fraction.const (2 * W 9)).mul h)
  have m := ((((Fraction.const (-4)).mul h).mul (level h)).mul (change W h)).add
    (((level h).pow 2).mul e)
  exact ⟨((a.mul (Fraction.const _)).add (b.mul (Fraction.const _))).add m,
    ((a.mul (Fraction.const _)).add (b.mul (Fraction.const _))).add m,
    ((neg a).mul (Fraction.const _)).add (b.mul (Fraction.const _)),
    ((neg c).mul (Fraction.const _)).sub (d.mul (Fraction.const _)),
    (c.mul (Fraction.const _)).sub (d.mul (Fraction.const _)),
    (Fraction.const _).sub e⟩

theorem Path.row (h : Path z) (W : Data) (i : Fin 4) :
    Fraction (fun t => rows W (z t) i) := by
  have B := block W h.k
  have D := derivative W h.k
  have w := level h.k
  fin_cases i
  · exact ((B.x.mul h.x).add (B.z.mul h.y)).add (B.p.mul w)
  · exact ((B.z.mul h.x).add (B.y.mul h.y)).add (B.q.mul w)
  · exact ((B.p.mul h.x).add (B.q.mul h.y)).add (B.c.mul w)
  exact ((((D.x.mul (h.x.pow 2)).add
    ((((Fraction.const 2).mul D.z).mul h.x).mul h.y)).add (D.y.mul (h.y.pow 2))).add
    (((Fraction.const 2).mul ((D.p.mul h.x).add (D.q.mul h.y))).mul w)).add
    (D.c.mul (w.pow 2))

theorem system_entry (a : Path fun t => (p t).1) (b : Path fun t => (p t).2)
    (W : Data) (i : Fin 10) : Fraction (fun t => system (p t) W i) := by
  fin_cases i
  exacts [Fraction.const (W 0), Fraction.const (W 1), a.row W 0, a.row W 1, a.row W 2,
    a.row W 3, b.row W 0, b.row W 1, b.row W 2, b.row W 3]

/-- A polynomial detecting three distinct radii and invertibility. -/
def witness (p : Pair) :=
  p.1.1 * p.2.1 * (p.1.1 - p.2.1) * (coeff p).det

theorem rational (a : Path fun t => (p t).1) (b : Path fun t => (p t).2) :
    Fraction (fun t => witness (p t)) := by
  have f : Fraction (fun t => (coeff (p t)).det) := by
    apply DependLinear.determinant
    intro i j
    simp only [coeff, LinearMap.toMatrix'_apply]
    exact system_entry a b _ i
  exact ((a.k.mul b.k).mul (a.k.sub b.k)).mul f

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.TrustPath
