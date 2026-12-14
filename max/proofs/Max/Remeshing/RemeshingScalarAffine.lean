import Max.Remeshing.RemeshingScalarCycle

/-! The local real-plane affine geometry of constant-scalar Whitney admission. -/

namespace Max.RemeshingScalarAffine

open Max.RemeshingWhitneyNoDwellGeometry (Point dot)
open Max.RemeshingScalarCycle (det)

set_option autoImplicit false

noncomputable section

@[ext]
structure PlaneAffine where
  gradient : Point
  offset : ℝ

namespace PlaneAffine

def value (f : PlaneAffine) (x : Point) : ℝ :=
  f.gradient.1 * x.1 + f.gradient.2 * x.2 + f.offset

/-- Tangential integral of the counterclockwise quarter turn of the affine gradient. -/
def trace (f : PlaneAffine) (x y : Point) : ℝ :=
  dot (-f.gradient.2, f.gradient.1) (y - x)

def midpoint (f : PlaneAffine) (x y : Point) : ℝ :=
  (f.value x + f.value y) / 2

theorem value_sub (f : PlaneAffine) (x y : Point) :
    f.value y - f.value x = dot f.gradient (y - x) := by
  simp only [value, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem trace_eq_det (f : PlaneAffine) (x y : Point) :
    f.trace x y = det f.gradient (y - x) := by
  simp only [trace, dot, det]
  ring

theorem trace_add (f : PlaneAffine) (x y z : Point) :
    f.trace x y + f.trace y z = f.trace x z := by
  simp only [trace_eq_det, det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem trace_swap (f : PlaneAffine) (x y : Point) :
    f.trace y x = -f.trace x y := by
  simp only [trace_eq_det, det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem value_eq_neg_two_midpoint_of_sum_zero {f : PlaneAffine} {x y z : Point}
    (zeroSum : f.value x + f.value y + f.value z = 0) :
    f.value x = -2 * f.midpoint y z := by
  unfold midpoint
  linarith

end PlaneAffine

theorem eq_of_gradient_and_value {f g : PlaneAffine} {x : Point}
    (gradient : f.gradient = g.gradient) (value : f.value x = g.value x) : f = g := by
  apply PlaneAffine.ext gradient
  simp only [PlaneAffine.value, gradient] at value
  exact add_left_cancel value

theorem dot_self_pos {v : Point} (nonzero : v ≠ 0) : 0 < dot v v := by
  by_cases first : v.1 = 0
  · have second : v.2 ≠ 0 := fun h => nonzero (Prod.ext first h)
    simpa only [dot, first, zero_mul, zero_add] using mul_self_pos.mpr second
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr first) (mul_self_nonneg v.2)

/-- Values at two distinct endpoints and the rotated tangential integral along
their side determine the affine extension to the plane. -/
theorem eq_of_endpoint_values_and_trace {f g : PlaneAffine} {x y : Point}
    (distinct : x ≠ y) (valX : f.value x = g.value x) (valY : f.value y = g.value y)
    (trace : f.trace x y = g.trace x y) : f = g := by
  apply eq_of_gradient_and_value ?_ valX
  let v := y - x
  have normal : det f.gradient v = det g.gradient v := by
    simpa only [PlaneAffine.trace_eq_det] using trace
  have tangent : dot f.gradient v = dot g.gradient v := by
    rw [← f.value_sub, ← g.value_sub, valX, valY]
  have nonzero : dot v v ≠ 0 := (dot_self_pos (fun zero => distinct (sub_eq_zero.mp zero).symm)).ne'
  have first : (f.gradient.1 - g.gradient.1) * dot v v = 0 := by
    simp only [dot, det] at tangent normal ⊢
    linear_combination v.1 * tangent + v.2 * normal
  have second : (f.gradient.2 - g.gradient.2) * dot v v = 0 := by
    simp only [dot, det] at tangent normal ⊢
    linear_combination v.2 * tangent - v.1 * normal
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_right nonzero))
    (sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_right nonzero))

private theorem eq_of_two_dots {a b u v : Point} (nonparallel : det u v ≠ 0)
    (dotU : dot a u = dot b u) (dotV : dot a v = dot b v) : a = b := by
  have first : (a.1 - b.1) * det u v = 0 := by
    simp only [dot, det] at dotU dotV ⊢
    linear_combination v.2 * dotU - u.2 * dotV
  have second : (a.2 - b.2) * det u v = 0 := by
    simp only [dot, det] at dotU dotV ⊢
    linear_combination u.1 * dotV - v.1 * dotU
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_right nonparallel))
    (sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_right nonparallel))

/-- Rotated traces on two nonparallel spokes determine the gradient. The value at
the midpoint of one spoke fixes the offset. -/
theorem eq_of_midpoint_and_two_traces {f g : PlaneAffine} {x y z : Point}
    (nonparallel : det (y - x) (z - x) ≠ 0) (midpoint : f.midpoint x y = g.midpoint x y)
    (traceY : f.trace x y = g.trace x y) (traceZ : f.trace x z = g.trace x z) : f = g := by
  have rotated : (-f.gradient.2, f.gradient.1) = (-g.gradient.2, g.gradient.1) :=
    eq_of_two_dots nonparallel traceY traceZ
  have gradient : f.gradient = g.gradient :=
    Prod.ext (congrArg Prod.snd rotated) (neg_inj.mp (congrArg Prod.fst rotated))
  apply PlaneAffine.ext gradient
  simp only [PlaneAffine.midpoint, PlaneAffine.value, gradient] at midpoint
  linarith

/-- Agreement at the vertices of a nondegenerate triangle determines its affine piece. -/
theorem eq_of_three_vertex_values {f g : PlaneAffine} {x y z : Point}
    (nonparallel : det (y - x) (z - x) ≠ 0) (valX : f.value x = g.value x)
    (valY : f.value y = g.value y) (valZ : f.value z = g.value z) : f = g := by
  refine eq_of_gradient_and_value (eq_of_two_dots nonparallel ?_ ?_) valX
  · rw [← f.value_sub, ← g.value_sub, valX, valY]
  · rw [← f.value_sub, ← g.value_sub, valX, valZ]

private theorem apex_value_zero {f : PlaneAffine} {x y z : Point}
    (zeroSum : f.value x + f.value y + f.value z = 0) (rim : f.midpoint y z = 0) :
    f.value x = 0 := by
  rw [f.value_eq_neg_two_midpoint_of_sum_zero zeroSum, rim, mul_zero]

/-- Zero cell means and zero rim midpoints give endpoint agreement when the
shared midpoint agrees. A matching rotated trace on the nondegenerate spoke
then identifies the two affine pieces. -/
theorem eq_of_common_apex_seam {f g : PlaneAffine} {x u y v : Point}
    (distinct : x ≠ y) (sumF : f.value x + f.value u + f.value y = 0)
    (sumG : g.value x + g.value y + g.value v = 0)
    (rimF : f.midpoint u y = 0) (rimG : g.midpoint y v = 0)
    (spoke : f.midpoint x y = g.midpoint x y) (trace : f.trace x y = g.trace x y) : f = g := by
  have valX := (apex_value_zero sumF rimF).trans (apex_value_zero sumG rimG).symm
  have valY : f.value y = g.value y := by
    unfold PlaneAffine.midpoint at spoke
    linarith
  exact eq_of_endpoint_values_and_trace distinct valX valY trace

/-- Cell `i` has vertices `x`, `rim i`, and `rim (i + 1)`.
Zero cell means, zero rim midpoints, and matching midpoints and rotated
traces on the nondegenerate shared spokes give one affine piece. -/
theorem common_apex_chain_affine {n : ℕ} (x : Point) (rim : ℕ → Point)
    (piece : ℕ → PlaneAffine)
    (zeroSum : ∀ i < n, (piece i).value x + (piece i).value (rim i) +
      (piece i).value (rim (i + 1)) = 0)
    (zeroRim : ∀ i < n, (piece i).midpoint (rim i) (rim (i + 1)) = 0)
    (distinct : ∀ i, i + 1 < n → x ≠ rim (i + 1))
    (spoke : ∀ i, i + 1 < n → (piece i).midpoint x (rim (i + 1)) =
      (piece (i + 1)).midpoint x (rim (i + 1)))
    (trace : ∀ i, i + 1 < n → (piece i).trace x (rim (i + 1)) =
      (piece (i + 1)).trace x (rim (i + 1))) :
    ∀ i < n, piece i = piece 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    rfl
  | succ i ih =>
    intro hi
    have before : i < n := Nat.lt_of_succ_lt hi
    have seam := eq_of_common_apex_seam (distinct i hi) (zeroSum i before) (zeroSum (i + 1) hi)
      (zeroRim i before) (zeroRim (i + 1) hi) (spoke i hi) (trace i hi)
    exact seam.symm.trans (ih before)

/-- Directions that enter the interior of the sector spanned by two independent rays. -/
def positiveCone (u v : Point) : Set Point :=
  {w | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ w = a • u + b • v}

/-- The points with all three barycentric weights strictly positive. -/
def strictTriangle (x y z : Point) : Set Point :=
  {w | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ w = x + a • (y - x) + b • (z - x)}

/-- A shared cone direction would enter both triangle interiors near the apex. -/
theorem positiveCone_disjoint_of_strictTriangle_disjoint {x y z u v : Point}
    (inside : Disjoint (strictTriangle x y z) (strictTriangle x u v)) :
    Disjoint (positiveCone (y - x) (z - x)) (positiveCone (u - x) (v - x)) := by
  refine Set.disjoint_left.mpr fun w first second => ?_
  obtain ⟨a, b, ha, hb, left⟩ := first
  obtain ⟨c, d, hc, hd, right⟩ := second
  let denom := a + b + c + d + 1
  let scale := denom⁻¹
  have denom_pos : 0 < denom := by dsimp [denom]; positivity
  have scale_pos : 0 < scale := inv_pos.mpr denom_pos
  have lower (s t : ℝ) (fits : s + t < denom) : scale * s + scale * t < 1 := calc
    _ = (s + t) / denom := by rw [div_eq_mul_inv]; dsimp [scale]; ring
    _ < 1 := (div_lt_one denom_pos).mpr fits
  have leftPoint : x + scale • w ∈ strictTriangle x y z := by
    refine ⟨scale * a, scale * b, mul_pos scale_pos ha, mul_pos scale_pos hb,
      lower a b (by dsimp [denom]; linarith only [hc, hd]), ?_⟩
    rw [left, smul_add, smul_smul, smul_smul, add_assoc]
  have rightPoint : x + scale • w ∈ strictTriangle x u v := by
    refine ⟨scale * c, scale * d, mul_pos scale_pos hc, mul_pos scale_pos hd,
      lower c d (by dsimp [denom]; linarith only [ha, hb]), ?_⟩
    rw [right, smul_add, smul_smul, smul_smul, add_assoc]
  exact Set.disjoint_left.mp inside leftPoint rightPoint

private theorem quarterTurn_mem_or_neg {gradient u v : Point}
    (nonparallel : det u v ≠ 0) (opposite : dot gradient u * dot gradient v < 0) :
    (-gradient.2, gradient.1) ∈ positiveCone u v ∨
      -(-gradient.2, gradient.1) ∈ positiveCone u v := by
  let a := -dot gradient v / det u v
  let b := dot gradient u / det u v
  have expansion : (-gradient.2, gradient.1) = a • u + b • v := by
    apply Prod.ext <;>
      simp only [a, b, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [nonparallel] <;> simp only [det, dot] <;> ring
  have product : 0 < a * b := by
    dsimp only [a, b]
    rw [div_mul_div_comm, neg_mul, mul_comm (dot gradient v)]
    exact div_pos (neg_pos.mpr opposite) (mul_self_pos.mpr nonparallel)
  rcases mul_pos_iff.mp product with ⟨pa, pb⟩ | ⟨pa, pb⟩
  · exact Or.inl ⟨a, b, pa, pb, expansion⟩
  · refine Or.inr ⟨-a, -b, neg_pos.mpr pa, neg_pos.mpr pb, ?_⟩
    simp only [expansion, neg_add, neg_smul]

/-- If each sector crosses the zero line through the apex of one affine function,
pairwise disjoint open sectors can use its two directions at most once each. -/
theorem two_ray_bound {ι : Type*} [Fintype ι] (f : PlaneAffine) (x : Point)
    (y z : ι → Point) (apex : f.value x = 0)
    (nonparallel : ∀ i, det (y i - x) (z i - x) ≠ 0)
    (opposite : ∀ i, f.value (y i) * f.value (z i) < 0)
    (disjoint : ∀ ⦃i j⦄, i ≠ j →
      Disjoint (positiveCone (y i - x) (z i - x)) (positiveCone (y j - x) (z j - x))) :
    Fintype.card ι ≤ 2 := by
  classical
  let ray := (-f.gradient.2, f.gradient.1)
  let cone (i : ι) := positiveCone (y i - x) (z i - x)
  have someRay (i : ι) : ray ∈ cone i ∨ -ray ∈ cone i := by
    apply quarterTurn_mem_or_neg (nonparallel i)
    rw [← f.value_sub, ← f.value_sub, apex, sub_zero, sub_zero]
    exact opposite i
  let side (i : ι) : Bool := if ray ∈ cone i then true else false
  have contains (i : ι) : (if side i then ray else -ray) ∈ cone i := by
    by_cases h : ray ∈ cone i
    · simp [side, h]
    · simp [side, h, (someRay i).resolve_left h]
  have injective : Function.Injective side := by
    intro i j same
    by_contra distinct
    have left := contains i
    rw [same] at left
    exact Set.disjoint_left.mp (disjoint distinct) left (contains j)
  simpa using Fintype.card_le_of_injective side injective

/-- A zero rim midpoint and an active spoke make the two rim vertex values opposite. -/
theorem opposite_rim_values_of_zero_rim {f : PlaneAffine} {x y z : Point}
    (apex : f.value x = 0) (rim : f.midpoint y z = 0) (spoke : f.midpoint x y ≠ 0) :
    f.value y * f.value z < 0 := by
  have valY : f.value y ≠ 0 := by
    intro zero
    apply spoke
    simp [PlaneAffine.midpoint, apex, zero]
  have valZ : f.value z = -f.value y := by
    unfold PlaneAffine.midpoint at rim
    linarith
  rw [valZ, mul_neg]
  exact neg_lt_zero.mpr (mul_self_pos.mpr valY)

/-- Zero cell means and rim midpoints give opposite rim signs on each active
cell. Matching midpoints and rotated traces fuse the chain. Disjoint interiors
of its nondegenerate cells then limit the chain to two cells. -/
theorem common_apex_chain_length_le_two {n : ℕ} (x : Point) (rim : ℕ → Point)
    (piece : ℕ → PlaneAffine)
    (zeroSum : ∀ i < n, (piece i).value x + (piece i).value (rim i) +
      (piece i).value (rim (i + 1)) = 0)
    (zeroRim : ∀ i < n, (piece i).midpoint (rim i) (rim (i + 1)) = 0)
    (spoke : ∀ i, i + 1 < n → (piece i).midpoint x (rim (i + 1)) =
      (piece (i + 1)).midpoint x (rim (i + 1)))
    (trace : ∀ i, i + 1 < n → (piece i).trace x (rim (i + 1)) =
      (piece (i + 1)).trace x (rim (i + 1)))
    (active : ∀ i < n, (piece i).midpoint x (rim i) ≠ 0)
    (nonparallel : ∀ i < n, det (rim i - x) (rim (i + 1) - x) ≠ 0)
    (disjoint : ∀ ⦃i j : Fin n⦄, i ≠ j →
      Disjoint (strictTriangle x (rim i) (rim (i.val + 1)))
        (strictTriangle x (rim j) (rim (j.val + 1)))) : n ≤ 2 := by
  obtain rfl | nonempty := Nat.eq_zero_or_pos n
  · exact Nat.zero_le 2
  have distinct (i : ℕ) (hi : i + 1 < n) : x ≠ rim (i + 1) := by
    intro equal
    have sector := nonparallel (i + 1) hi
    rw [← equal, sub_self] at sector
    exact sector (by simp [det])
  have common := common_apex_chain_affine x rim piece zeroSum zeroRim distinct spoke trace
  have apex (i : ℕ) (hi : i < n) : (piece i).value x = 0 :=
    apex_value_zero (zeroSum i hi) (zeroRim i hi)
  have opposite (i : Fin n) : (piece 0).value (rim i) * (piece 0).value (rim (i.val + 1)) < 0 := by
    rw [← common i i.isLt]
    exact opposite_rim_values_of_zero_rim (apex i i.isLt) (zeroRim i i.isLt) (active i i.isLt)
  simpa using two_ray_bound (piece 0) x (fun i : Fin n => rim i) (fun i => rim (i.val + 1))
    (apex 0 nonempty) (fun i => nonparallel i i.isLt) opposite
    (by
      intro i j distinctCells
      exact positiveCone_disjoint_of_strictTriangle_disjoint (disjoint distinctCells))

end
end Max.RemeshingScalarAffine

/-- info: 'Max.RemeshingScalarAffine.PlaneAffine.trace_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.PlaneAffine.trace_add

/-- info: 'Max.RemeshingScalarAffine.PlaneAffine.value_eq_neg_two_midpoint_of_sum_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.PlaneAffine.value_eq_neg_two_midpoint_of_sum_zero

/-- info: 'Max.RemeshingScalarAffine.eq_of_endpoint_values_and_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.eq_of_endpoint_values_and_trace

/-- info: 'Max.RemeshingScalarAffine.eq_of_midpoint_and_two_traces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.eq_of_midpoint_and_two_traces

/-- info: 'Max.RemeshingScalarAffine.eq_of_three_vertex_values' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.eq_of_three_vertex_values

/-- info: 'Max.RemeshingScalarAffine.common_apex_chain_affine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.common_apex_chain_affine

/-- info: 'Max.RemeshingScalarAffine.two_ray_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.two_ray_bound

/-- info: 'Max.RemeshingScalarAffine.common_apex_chain_length_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingScalarAffine.common_apex_chain_length_le_two
