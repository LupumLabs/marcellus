import Max.Remeshing.RemeshingScalarAffine

/-!
# Constant-scalar rigidity on a three-triangle star

Midpoint agreement and homogeneous rotated-gradient traces force the three
affine pieces to coincide. The jump coefficients around the interior vertex
satisfy two vector-coordinate equations and one midpoint equation. Their
determinant is positive for a counterclockwise star.
-/

namespace Max.RemeshingScalarThreeStar

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)
open Max.RemeshingScalarAffine (PlaneAffine dot_self_pos eq_of_gradient_and_value
  eq_of_three_vertex_values)

set_option autoImplicit false

noncomputable section

/-- Both homogeneous CR matching conditions on the spoke from `p` to `x`. -/
def SpokeMatch (f g : PlaneAffine) (p x : Point) : Prop :=
  f.midpoint p x = g.midpoint p x ∧ f.trace p x = g.trace p x

private theorem ray_norm_pos {u v : Point} (orientation : 0 < det u v) : 0 < dot u u := by
  apply dot_self_pos
  rintro rfl
  simp [det] at orientation

/-- A trace-matched gradient jump is parallel to its spoke. Its coefficient
also determines the jump of the two extrapolated values at the central vertex. -/
private theorem spoke_jump {f g : PlaneAffine} {p x : Point} (positive : 0 < dot (x - p) (x - p))
    (matched : SpokeMatch f g p x) :
    ∃ t : ℝ, f.gradient - g.gradient = t • (x - p) ∧
      2 * (f.value p - g.value p) = -t * dot (x - p) (x - p) := by
  obtain ⟨midpoint, trace⟩ := matched
  let u := x - p
  let jump := f.gradient - g.gradient
  have parallel : det jump u = 0 := by
    simp only [PlaneAffine.trace_eq_det, det] at trace
    dsimp only [jump, u, det, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination trace
  let t := dot jump u / dot u u
  have nonzero : dot u u ≠ 0 := positive.ne'
  have gradient : jump = t • u := by
    apply Prod.ext
    · change jump.1 = dot jump u / dot u u * u.1
      field_simp [nonzero]
      simp only [dot, det] at parallel ⊢
      linear_combination u.2 * parallel
    · change jump.2 = dot jump u / dot u u * u.2
      field_simp [nonzero]
      simp only [dot, det] at parallel ⊢
      linear_combination -u.1 * parallel
  refine ⟨t, gradient, ?_⟩
  calc
    2 * (f.value p - g.value p) = -dot jump u := by
      have hf := f.value_sub p x
      have hg := g.value_sub p x
      simp only [PlaneAffine.midpoint] at midpoint
      simp only [jump, u, dot, Prod.fst_sub, Prod.snd_sub] at hf hg ⊢
      linear_combination 2 * midpoint - hf + hg
    _ = -t * dot (x - p) (x - p) := by
      rw [gradient]
      change -(t * u.1 * u.1 + t * u.2 * u.2) = -t * (u.1 * u.1 + u.2 * u.2)
      ring

/-- A common midpoint and trace determine the gradient jump from its value
at one endpoint. A zero midpoint still imposes both matching conditions. -/
theorem spoke_gradient_sub {f g : PlaneAffine} {p x : Point} (distinct : x ≠ p)
    (matched : SpokeMatch f g p x) :
    f.gradient - g.gradient =
      ((-2 * (f.value p - g.value p)) / dot (x - p) (x - p)) • (x - p) := by
  have positive := dot_self_pos (sub_ne_zero.mpr distinct)
  obtain ⟨t, gradient, value⟩ := spoke_jump positive matched
  have coeff : t = (-2 * (f.value p - g.value p)) / dot (x - p) (x - p) :=
    (eq_div_iff positive.ne').mpr (by linarith only [value])
  rw [gradient, coeff]

/-- The signed minors of the vector balance have the same sign, and the last
row adds positive squared spoke lengths. -/
private theorem coefficients_zero {u v w : Point} {a b c : ℝ}
    (uv : 0 < det u v) (vw : 0 < det v w) (wu : 0 < det w u)
    (balance : a • u + b • v + c • w = 0)
    (normBalance : a * dot u u + b * dot v v + c * dot w w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have first := congrArg Prod.fst balance
  have second := congrArg Prod.snd balance
  change a * u.1 + b * v.1 + c * w.1 = 0 at first
  change a * u.2 + b * v.2 + c * w.2 = 0 at second
  have aMinor : a * det u v = c * det v w := by
    dsimp only [det]
    linear_combination v.2 * first - v.1 * second
  have bMinor : b * det u v = c * det w u := by
    dsimp only [det]
    linear_combination u.1 * second - u.2 * first
  have last : c * (det v w * dot u u + det w u * dot v v + det u v * dot w w) = 0 := by
    linear_combination det u v * normBalance - dot u u * aMinor - dot v v * bMinor
  have positive : 0 < det v w * dot u u + det w u * dot v v + det u v * dot w w :=
    add_pos (add_pos (mul_pos vw (ray_norm_pos uv)) (mul_pos wu (ray_norm_pos vw)))
      (mul_pos uv (ray_norm_pos wu))
  have cZero := (mul_eq_zero.mp last).resolve_right positive.ne'
  rw [cZero, zero_mul] at aMinor bMinor
  exact ⟨(mul_eq_zero.mp aMinor).resolve_right uv.ne',
    (mul_eq_zero.mp bMinor).resolve_right uv.ne', cZero⟩

/-- Three counterclockwise children of a triangle have a single affine piece
when the midpoint values and rotated traces match on all internal spokes. -/
theorem threeStar_affine {p x y z : Point} {fxy fyz fzx : PlaneAffine}
    (xy : 0 < det (x - p) (y - p)) (yz : 0 < det (y - p) (z - p))
    (zx : 0 < det (z - p) (x - p))
    (atX : SpokeMatch fzx fxy p x) (atY : SpokeMatch fxy fyz p y)
    (atZ : SpokeMatch fyz fzx p z) : fxy = fyz ∧ fyz = fzx := by
  obtain ⟨a, gx, dx⟩ := spoke_jump (ray_norm_pos xy) atX
  obtain ⟨b, gy, dy⟩ := spoke_jump (ray_norm_pos yz) atY
  obtain ⟨c, gz, dz⟩ := spoke_jump (ray_norm_pos zx) atZ
  obtain ⟨_, bZero, cZero⟩ := coefficients_zero (a := a) (b := b) (c := c) xy yz zx
    (by rw [← gx, ← gy, ← gz]; abel) (by linear_combination dx + dy + dz)
  rw [bZero, zero_smul, sub_eq_zero] at gy
  rw [cZero, zero_smul, sub_eq_zero] at gz
  rw [bZero, neg_zero, zero_mul] at dy
  rw [cZero, neg_zero, zero_mul] at dz
  exact ⟨eq_of_gradient_and_value (x := p) gy (by linarith only [dy]),
    eq_of_gradient_and_value (x := p) gz (by linarith only [dz])⟩

/-- Zero mean on each child forces the common affine piece to vanish.
All spokes carry both matching conditions, including a spoke of midpoint value zero. -/
theorem threeStar_zero {p x y z : Point} {fxy fyz fzx : PlaneAffine}
    (xy : 0 < det (x - p) (y - p)) (yz : 0 < det (y - p) (z - p))
    (zx : 0 < det (z - p) (x - p))
    (atX : SpokeMatch fzx fxy p x) (atY : SpokeMatch fxy fyz p y)
    (atZ : SpokeMatch fyz fzx p z)
    (sumXY : fxy.value p + fxy.value x + fxy.value y = 0)
    (sumYZ : fyz.value p + fyz.value y + fyz.value z = 0)
    (sumZX : fzx.value p + fzx.value z + fzx.value x = 0) :
    fxy = ⟨0, 0⟩ ∧ fyz = ⟨0, 0⟩ ∧ fzx = ⟨0, 0⟩ := by
  obtain ⟨hxy, hyz⟩ := threeStar_affine xy yz zx atX atY atZ
  subst fyz
  subst fzx
  have outerArea : det (y - x) (z - x) =
      det (x - p) (y - p) + det (y - p) (z - p) + det (z - p) (x - p) := by
    simp only [det, Prod.fst_sub, Prod.snd_sub]
    ring
  have outer : 0 < det (y - x) (z - x) := outerArea ▸ add_pos (add_pos xy yz) zx
  let constant : PlaneAffine := ⟨0, fxy.value x⟩
  have val (u : Point) : constant.value u = fxy.value x := by
    simp [constant, PlaneAffine.value]
  have same : fxy = constant := eq_of_three_vertex_values outer.ne' ((val x).symm)
    (by rw [val]; linarith only [sumYZ, sumZX]) (by rw [val]; linarith only [sumXY, sumYZ])
  have atP : fxy.value p = fxy.value x := (congrArg (fun f : PlaneAffine => f.value p) same).trans (val p)
  have zeroX : fxy.value x = 0 := by linarith only [atP, sumXY, sumYZ, sumZX]
  have zeroPiece : fxy = ⟨0, 0⟩ := same.trans (by simp only [constant, zeroX])
  exact ⟨zeroPiece, zeroPiece, zeroPiece⟩

end
end Max.RemeshingScalarThreeStar

/-- info: 'Max.RemeshingScalarThreeStar.threeStar_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarThreeStar.threeStar_affine

/-- info: 'Max.RemeshingScalarThreeStar.threeStar_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarThreeStar.threeStar_zero
