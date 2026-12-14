import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Lebesgue work and heat of the affine three-component box fixture. -/

namespace Max.NonmatchingAffinePhysical

open MeasureTheory Set

set_option autoImplicit false

noncomputable section

abbrev Point := ℝ × ℝ × ℝ
abbrev Cell := Fin 2 × Fin 2 × Fin 2

def dot (a b : Point) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def field (p : Point) : Point := (1 + p.2.1 - p.2.2, p.2.2 - p.1, p.1 - p.2.1 - 1)

def gradient : Point := (9, -9, 0)

def current (s : ℝ) (p : Point) : Point := field p - s • gradient

def center (i : Cell) : Point :=
  (i.1.val / 2 + 1 / 4, i.2.1.val / 2 + 1 / 4, i.2.2.val / 2 + 1 / 4)

def cellCurrent (s : ℝ) (i : Cell) : Point := current s (center i)

/-- Closed product box with the indicated center and half-width. -/
def cube (c : Point) (r : ℝ) : Set Point :=
  Icc (c.1 - r) (c.1 + r) ×ˢ
    (Icc (c.2.1 - r) (c.2.1 + r) ×ˢ Icc (c.2.2 - r) (c.2.2 + r))

def unitCube : Set Point := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)

def conductorCell (i : Cell) : Set Point := cube (center i) (1 / 4)

def exactWork (s : ℝ) : ℝ := -(∫ p in unitCube, dot (current s p) (field p))

def exactHeat (s : ℝ) : ℝ := ∫ p in unitCube, dot (current s p) (current s p)

def circuitWork (s : ℝ) : ℝ :=
  -(∑ i : Cell, ∫ p in conductorCell i, dot (cellCurrent s i) (field p))

def circuitHeat (s : ℝ) : ℝ :=
  ∑ i : Cell, ∫ _p in conductorCell i, dot (cellCurrent s i) (cellCurrent s i)

/-- Each axis section is a polynomial of degree at most two with specified
quadratic coefficient. The values at zero and one fix the other coefficients. -/
def QuadraticSection (f : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ t, f t = f 0 + (f 1 - f 0 - q) * t + q * t ^ 2

private theorem quadratic_mean (f : ℝ → ℝ) (q c r w d : ℝ) (h : QuadraticSection f q) :
    (∫ t in c-r..c+r, w * (f t + d)) = w * (2*r) * (f c + d + q*r^2/3) := by
  let a := f 0 + d
  let b := f 1 - f 0 - q
  have point (t : ℝ) : f t + d = a + b*t + q*t^2 := by
    calc
      _ = (f 0 + (f 1 - f 0 - q) * t + q * t^2) + d := congrArg (· + d) (h t)
      _ = _ := by dsimp [a, b]; ring
  have continuousLinear : Continuous (fun t : ℝ => a + b*t) := by fun_prop
  have continuousSquare : Continuous (fun t : ℝ => q*t^2) := by fun_prop
  have continuousTerm : Continuous (fun t : ℝ => b*t) := by fun_prop
  rw [intervalIntegral.integral_const_mul]
  simp_rw [point]
  rw [intervalIntegral.integral_add (continuousLinear.intervalIntegrable _ _)
      (continuousSquare.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (continuousTerm.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

private theorem cartesian_integral (c : Point) (r : ℝ) (hr : 0 ≤ r)
    (f : Point → ℝ) (hf : Continuous f) :
    (∫ p in cube c r, f p) =
      ∫ x in c.1-r..c.1+r, ∫ y in c.2.1-r..c.2.1+r, ∫ z in c.2.2-r..c.2.2+r, f (x,y,z) := by
  have hxyz : IntegrableOn f (cube c r) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hyz (x : ℝ) : IntegrableOn (fun yz : ℝ × ℝ => f (x, yz))
      (Icc (c.2.1-r) (c.2.1+r) ×ˢ Icc (c.2.2-r) (c.2.2+r)) :=
    (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  unfold cube at hxyz ⊢
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod f hxyz]
  simp_rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ (hyz _), integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [intervalIntegral.integral_of_le (show c.2.1-r ≤ c.2.1+r by linarith),
    intervalIntegral.integral_of_le (show c.2.2-r ≤ c.2.2+r by linarith)]

/-- Tensor midpoint variance for the actual three-dimensional product Lebesgue
measure. Mixed quadratic terms are integrated exactly by their midpoint. -/
theorem cube_quadratic_mean (c : Point) (r : ℝ) (hr : 0 ≤ r) (f : Point → ℝ)
    (hf : Continuous f) (qx qy qz : ℝ)
    (hx : ∀ y z, QuadraticSection (fun x => f (x,y,z)) qx)
    (hy : ∀ x z, QuadraticSection (fun y => f (x,y,z)) qy)
    (hz : ∀ x y, QuadraticSection (fun z => f (x,y,z)) qz) :
    (∫ p in cube c r, f p) = (2*r)^3 * (f c + (qx+qy+qz)*r^2/3) := by
  have inner (x y : ℝ) :
      (∫ z in c.2.2-r..c.2.2+r, f (x,y,z)) = (2*r) * (f (x,y,c.2.2) + qz*r^2/3) := by
    simpa only [one_mul, add_zero] using quadratic_mean _ qz c.2.2 r 1 0 (hz x y)
  rw [cartesian_integral c r hr f hf]
  simp_rw [inner, quadratic_mean _ qy c.2.1 r (2*r) (qz*r^2/3) (hy _ _)]
  simp_rw [add_assoc (f (_, _, _))]
  rw [quadratic_mean _ qx c.1 r (2*r*(2*r)) (qz*r^2/3 + qy*r^2/3) (hx _ _)]
  ring

/-- Exact product moment for two constant shifts and multiples of the motional
field. Its variance on a cube is twice the square of the half-width. -/
theorem cube_field_pair (c : Point) (r : ℝ) (hr : 0 ≤ r) (a b : ℝ) (u v : Point) :
    (∫ p in cube c r, dot (a • field p + u) (b • field p + v)) =
      (2*r)^3 * (dot (a • field c + u) (b • field c + v) + 2*a*b*r^2) := by
  have hf : Continuous (fun p => dot (a • field p + u) (b • field p + v)) := by
    unfold dot field
    fun_prop
  rw [cube_quadratic_mean c r hr _ hf (2*a*b) (2*a*b) (2*a*b)]
  · ring
  all_goals
    intro _ _ t
    dsimp [dot, field]
    ring

private theorem unit_box : unitCube = cube (1/2, 1/2, 1/2) (1/2) := by
  norm_num [cube, unitCube]

theorem exactWork_eq (s : ℝ) : exactWork s = 9*s - 5/2 := by
  have h := cube_field_pair (1/2,1/2,1/2) (1/2) (by norm_num) 1 1 (-(s • gradient)) 0
  simp only [one_smul, add_zero, ← sub_eq_add_neg, ← unit_box] at h
  rw [exactWork]
  simp only [current]
  rw [h]
  dsimp [field, gradient, dot]
  ring

theorem exactHeat_eq (s : ℝ) : exactHeat s = 162*s^2 - 18*s + 5/2 := by
  have h := cube_field_pair (1/2,1/2,1/2) (1/2) (by norm_num) 1 1 (-(s • gradient)) (-(s • gradient))
  simp only [one_smul, ← sub_eq_add_neg, ← unit_box] at h
  rw [exactHeat]
  simp only [current]
  rw [h]
  dsimp [field, gradient, dot]
  ring

/-- Each reconstructed cell current pairs exactly with the affine field at
the center because every linear fluctuation has zero mean on the cell. -/
theorem cell_work_pairing (s : ℝ) (i : Cell) :
    (∫ p in conductorCell i, dot (cellCurrent s i) (field p)) =
      dot (cellCurrent s i) (field (center i)) / 8 := by
  have h := cube_field_pair (center i) (1/4) (by norm_num) 0 1 (cellCurrent s i) 0
  simp only [zero_smul, one_smul, zero_add, add_zero, mul_zero, zero_mul] at h
  rw [conductorCell, h]
  ring

theorem cell_heat_pairing (s : ℝ) (i : Cell) :
    (∫ _p in conductorCell i, dot (cellCurrent s i) (cellCurrent s i)) =
      dot (cellCurrent s i) (cellCurrent s i) / 8 := by
  have h := cube_field_pair (center i) (1/4) (by norm_num) 0 0 (cellCurrent s i) (cellCurrent s i)
  simp only [zero_smul, zero_add, add_zero, mul_zero, zero_mul] at h
  rw [conductorCell, h]
  ring

theorem circuitWork_eq (s : ℝ) : circuitWork s = 9*s - 19/8 := by
  simp only [circuitWork, cell_work_pairing, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [cellCurrent, center, current, dot, field, gradient]
  ring

theorem circuitHeat_eq (s : ℝ) : circuitHeat s = 162*s^2 - 18*s + 19/8 := by
  simp only [circuitHeat, cell_heat_pairing, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [cellCurrent, center, current, dot, field, gradient]
  ring

private def halfOwner (x : ℝ) : Fin 2 := if x ≤ 1/2 then 0 else 1

/-- On an internal face the lower-index cell owns the point. -/
def cellAt (p : Point) : Cell := (halfOwner p.1, halfOwner p.2.1, halfOwner p.2.2)

def reconstructedCurrent (s : ℝ) (p : Point) : Point := cellCurrent s (cellAt p)

private def ownedHalf (i : Fin 2) : Set ℝ :=
  if i = 0 then Icc 0 (1/2) else Ioc (1/2) 1

private theorem mem_ownedHalf (i : Fin 2) (t : ℝ) :
    t ∈ ownedHalf i ↔ t ∈ Icc 0 1 ∧ halfOwner t = i := by
  fin_cases i <;> by_cases h : t ≤ 1/2 <;>
    norm_num [ownedHalf, halfOwner, h, mem_Ioc, mem_Icc] <;> grind

private def ownedCell (i : Cell) : Set Point :=
  ownedHalf i.1 ×ˢ (ownedHalf i.2.1 ×ˢ ownedHalf i.2.2)

private theorem mem_ownedCell (i : Cell) (p : Point) :
    p ∈ ownedCell i ↔ p ∈ unitCube ∧ cellAt p = i := by
  rcases i with ⟨i,j,k⟩
  simp only [ownedCell, unitCube, mem_prod, mem_ownedHalf, cellAt, Prod.mk.injEq]
  tauto

private theorem ownedCell_ae (i : Cell) : ownedCell i =ᵐ[volume] conductorCell i := by
  have axis (j : Fin 2) : ownedHalf j =ᵐ[volume] Icc
      ((j.val : ℝ)/2 + 1/4 - 1/4) ((j.val : ℝ)/2 + 1/4 + 1/4) := by
    fin_cases j <;> norm_num [ownedHalf]
    exact Ioc_ae_eq_Icc
  exact Measure.set_prod_ae_eq (axis i.1) (Measure.set_prod_ae_eq (axis i.2.1) (axis i.2.2))

/-- Integration of a cellwise continuous reconstruction on the full closed
unit cube equals the sum of Lebesgue integrals on its eight closed cells. -/
theorem integrable_conductor_partition (f : Cell → Point → ℝ) (hf : ∀ i, Continuous (f i)) :
    IntegrableOn (fun p => f (cellAt p) p) unitCube ∧
    (∫ p in unitCube, f (cellAt p) p) = ∑ i : Cell, ∫ p in conductorCell i, f i p := by
  have mh (j : Fin 2) : MeasurableSet (ownedHalf j) := by
    unfold ownedHalf
    split <;> measurability
  have mc (i : Cell) : MeasurableSet (ownedCell i) :=
    (mh _).prod ((mh _).prod (mh _))
  have equals (i : Cell) : EqOn (fun p => f (cellAt p) p) (f i) (ownedCell i) :=
    fun p hp => congrArg (fun j => f j p) ((mem_ownedCell i p).mp hp).2
  have disjointCells : Pairwise (Function.onFun Disjoint ownedCell) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (((mem_ownedCell i p).mp hi).2.symm.trans ((mem_ownedCell j p).mp hj).2)
  have integrable (i : Cell) : IntegrableOn (fun p => f (cellAt p) p) (ownedCell i) := by
    rw [integrableOn_congr_fun (equals i) (mc i), integrableOn_congr_set_ae (ownedCell_ae i)]
    exact (hf i).continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cover : unitCube = ⋃ i, ownedCell i := by
    ext p
    simp [mem_ownedCell]
  rw [cover]
  refine ⟨integrableOn_finite_iUnion.mpr integrable, ?_⟩
  rw [integral_iUnion_fintype mc disjointCells integrable]
  exact Finset.sum_congr rfl fun i _ =>
    (setIntegral_congr_fun (mc i) (equals i)).trans (setIntegral_congr_set (ownedCell_ae i))

theorem integral_conductor_partition (f : Cell → Point → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ p in unitCube, f (cellAt p) p) = ∑ i : Cell, ∫ p in conductorCell i, f i p :=
  (integrable_conductor_partition f hf).2

theorem circuitWork_integral (s : ℝ) :
    circuitWork s = -(∫ p in unitCube, dot (reconstructedCurrent s p) (field p)) := by
  rw [circuitWork, ← integral_conductor_partition (fun i p => dot (cellCurrent s i) (field p)) (by
    intro i
    unfold dot field
    fun_prop)]
  rfl

theorem circuitHeat_integral (s : ℝ) :
    circuitHeat s = ∫ p in unitCube, dot (reconstructedCurrent s p) (reconstructedCurrent s p) := by
  exact (integral_conductor_partition (fun i _ => dot (cellCurrent s i) (cellCurrent s i))
    (fun _ => continuous_const)).symm

/-- Physical fluid velocity and magnetic induction in Cartesian components. -/
def velocity (p : Point) : Point := (p.1, p.2.1 + 1, p.2.2)
def induction : Point := (1,1,1)
def cross (a b : Point) : Point :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

theorem velocity_cross_induction (p : Point) : cross (velocity p) induction = field p := by
  ext <;> dsimp [cross, induction, velocity, field] <;> ring

/-- The Lorentz force on the fluid has the displayed sign for every current. -/
theorem signed_fluid_density (p j : Point) :
    dot (velocity p) (cross j induction) = -dot j (field p) := by
  dsimp [velocity, induction, cross, field, dot]
  ring

theorem work_variance (s : ℝ) : circuitWork s - exactWork s = 1/8 := by
  rw [circuitWork_eq, exactWork_eq]
  ring

theorem heat_variance (s : ℝ) : exactHeat s - circuitHeat s = 1/8 := by
  rw [exactHeat_eq, circuitHeat_eq]
  ring

/-- Ordinary fluid work of the actual Lorentz force density on the unit cube. -/
def fluidWork (j : Point → Point) : ℝ :=
  ∫ p in unitCube, dot (velocity p) (cross (j p) induction)

theorem fluidWork_eq (j : Point → Point) :
    fluidWork j = -(∫ p in unitCube, dot (j p) (field p)) := by
  simp only [fluidWork, signed_fluid_density, integral_neg]

theorem reconstructed_fluidWork (s : ℝ) :
    fluidWork (reconstructedCurrent s) = 9*s - 19/8 := by
  rw [fluidWork_eq, ← circuitWork_integral, circuitWork_eq]

theorem continuum_fluidWork (s : ℝ) : fluidWork (current s) = 9*s - 5/2 :=
  (fluidWork_eq _).trans (exactWork_eq s)

/-- Cartesian coordinate in x, y, z order. -/
def component (d : Fin 3) (p : Point) : ℝ :=
  if d = 0 then p.1 else if d = 1 then p.2.1 else p.2.2

/-- Replace the normal coordinate, keeping the two transverse coordinates fixed. -/
def alongAxis (d : Fin 3) (p : Point) (t : ℝ) : Point :=
  if d = 0 then (t, p.2.1, p.2.2) else if d = 1 then (p.1, t, p.2.2) else (p.1, p.2.1, t)

/-- Positively oriented edge circulation starting at the physical point `p`. -/
def edgeCirculation (d : Fin 3) (p : Point) (width : ℝ) : ℝ :=
  ∫ t in component d p..component d p + width, component d (field (alongAxis d p t))

theorem edgeCirculation_eq (d : Fin 3) (p : Point) (width : ℝ) :
    edgeCirculation d p width = width * component d (field p) := by
  fin_cases d <;> simp [edgeCirculation, alongAxis, component, field, smul_eq_mul] <;> ring

/-- Linear interpolation between the two physical endpoint values. -/
def linearInterpolate (lo hi t fLo fHi : ℝ) : ℝ :=
  ((hi-t)*fLo + (t-lo)*fHi) / (hi-lo)

/-- In a tensor edge element the four parallel edge circulations are
bilinearly interpolated transversely and divided by the physical edge length. -/
def tensorComponent (normalWidth uLo uHi vLo vHi u v : ℝ) (circulation : ℝ → ℝ → ℝ) : ℝ :=
  linearInterpolate uLo uHi u
    (linearInterpolate vLo vHi v (circulation uLo vLo) (circulation uLo vHi))
    (linearInterpolate vLo vHi v (circulation uHi vLo) (circulation uHi vHi)) / normalWidth

/-- Positively oriented Cartesian edge line integrals on an arbitrary field
box. Each component reads exactly the four edges parallel to its axis. -/
def tensorEdgeField (lo hi p : Point) : Point :=
  (tensorComponent (hi.1-lo.1) lo.2.1 hi.2.1 lo.2.2 hi.2.2 p.2.1 p.2.2
    (fun y z => edgeCirculation 0 (lo.1,y,z) (hi.1-lo.1)),
   tensorComponent (hi.2.1-lo.2.1) lo.1 hi.1 lo.2.2 hi.2.2 p.1 p.2.2
    (fun x z => edgeCirculation 1 (x,lo.2.1,z) (hi.2.1-lo.2.1)),
   tensorComponent (hi.2.2-lo.2.2) lo.1 hi.1 lo.2.1 hi.2.1 p.1 p.2.1
    (fun x y => edgeCirculation 2 (x,y,lo.2.2) (hi.2.2-lo.2.2)))

/-- The local edge representation is exact on every positive-width field box,
independently of the locations of the conductor faces. -/
theorem tensorEdgeField_eq (lo hi p : Point) (hx : lo.1 < hi.1)
    (hy : lo.2.1 < hi.2.1) (hz : lo.2.2 < hi.2.2) :
    tensorEdgeField lo hi p = field p := by
  ext <;> simp [tensorEdgeField, tensorComponent, linearInterpolate, edgeCirculation_eq,
    component, field] <;>
    field_simp [sub_ne_zero.mpr hx.ne', sub_ne_zero.mpr hy.ne', sub_ne_zero.mpr hz.ne'] <;> ring

/-- Euclidean vector with the three physical components of a Cartesian triple. -/
def euclidean (j : Point) : EuclideanSpace ℝ (Fin 3) := !₂[j.1, j.2.1, j.2.2]

theorem euclidean_norm_sq (j : Point) : ‖euclidean j‖^2 = dot j j := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change j.1^2 + j.2.1^2 + j.2.2^2 = _
  simp only [dot, sq]

theorem reconstructed_heat_integral (s : ℝ) :
    (∫ p in unitCube, ‖euclidean (reconstructedCurrent s p)‖^2) = 162*s^2 - 18*s + 19/8 := by
  simp_rw [euclidean_norm_sq]
  rw [← circuitHeat_integral, circuitHeat_eq]

theorem continuum_heat_integral (s : ℝ) :
    (∫ p in unitCube, ‖euclidean (current s p)‖^2) = 162*s^2 - 18*s + 5/2 := by
  simp_rw [euclidean_norm_sq]
  exact exactHeat_eq s

end
end Max.NonmatchingAffinePhysical

/-- info: 'Max.NonmatchingAffinePhysical.cube_quadratic_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.cube_quadratic_mean

/-- info: 'Max.NonmatchingAffinePhysical.circuitHeat_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.circuitHeat_integral

/-- info: 'Max.NonmatchingAffinePhysical.reconstructed_fluidWork' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.reconstructed_fluidWork

/-- info: 'Max.NonmatchingAffinePhysical.continuum_fluidWork' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.continuum_fluidWork

/-- info: 'Max.NonmatchingAffinePhysical.heat_variance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.heat_variance

/-- info: 'Max.NonmatchingAffinePhysical.tensorEdgeField_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffinePhysical.tensorEdgeField_eq
