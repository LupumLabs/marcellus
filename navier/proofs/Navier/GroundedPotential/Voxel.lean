import Navier.GroundedPotential.Model
import Mathlib.Data.Fintype.Prod

/-! A finite mask induces the unit voxel graph and original boundary rows. -/

namespace Navier.GroundedPotential

structure Cell where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

def Cell.step (p : Cell) : Face → Option Cell
  | .xMin => if p.x = 0 then none else some { p with x := p.x - 1 }
  | .xMax => some { p with x := p.x + 1 }
  | .yMin => if p.y = 0 then none else some { p with y := p.y - 1 }
  | .yMax => some { p with y := p.y + 1 }
  | .zMin => if p.z = 0 then none else some { p with z := p.z - 1 }
  | .zMax => some { p with z := p.z + 1 }

def Face.all : List Face := [.xMin, .xMax, .yMin, .yMax, .zMin, .zMax]

structure Dimensions where
  nx : Nat
  ny : Nat
  nz : Nat
  deriving Repr

def Dimensions.inBounds (size : Dimensions) (p : Cell) : Bool :=
  decide (p.x < size.nx) && decide (p.y < size.ny) && decide (p.z < size.nz)

def Dimensions.inlet (p : Cell) : Bool := p.x == 0

def Dimensions.outlet (size : Dimensions) (p : Cell) : Bool := p.x + 1 == size.nx

def Dimensions.key (size : Dimensions) (p : Cell) : Nat := (p.x * size.ny + p.y) * size.nz + p.z

structure Mask where
  size : Dimensions
  fluid : Cell → Bool

namespace Mask

def contains (mask : Mask) (p : Cell) : Bool := mask.size.inBounds p && mask.fluid p

abbrev Active (mask : Mask) := { p : Cell // mask.contains p = true }

theorem bounds (mask : Mask) (p : mask.Active) :
    p.val.x < mask.size.nx ∧ p.val.y < mask.size.ny ∧ p.val.z < mask.size.nz := by
  have h := p.property
  unfold contains Dimensions.inBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

instance (mask : Mask) : Finite mask.Active := by
  let toBox (p : mask.Active) : Fin mask.size.nx × Fin mask.size.ny × Fin mask.size.nz :=
    (⟨p.val.x, (mask.bounds p).1⟩, ⟨p.val.y, (mask.bounds p).2.1⟩, ⟨p.val.z, (mask.bounds p).2.2⟩)
  apply Finite.of_injective toBox
  intro p q equal
  apply Subtype.ext
  have hx := congrArg (fun c : Fin mask.size.nx × Fin mask.size.ny × Fin mask.size.nz => c.1.val) equal
  have hy := congrArg (fun c : Fin mask.size.nx × Fin mask.size.ny × Fin mask.size.nz => c.2.1.val) equal
  have hz := congrArg (fun c : Fin mask.size.nx × Fin mask.size.ny × Fin mask.size.nz => c.2.2.val) equal
  rcases p with ⟨⟨px, py, pz⟩, _⟩
  rcases q with ⟨⟨qx, qy, qz⟩, _⟩
  simpa only [Cell.mk.injEq] using (show px = qx ∧ py = qy ∧ pz = qz from ⟨hx, hy, hz⟩)

def graph (mask : Mask) : Graph mask.Active where
  neighbor p face := (p.val.step face).bind fun q =>
    if h : mask.contains q = true then some ⟨q, h⟩ else none
  inlet p := Dimensions.inlet p.val
  outlet p := mask.size.outlet p.val

theorem neighbor_iff_step (mask : Mask) (p q : mask.Active) (face : Face) :
    mask.graph.neighbor p face = some q ↔ p.val.step face = some q.val := by
  change ((p.val.step face).bind _) = some q ↔ _
  cases h : p.val.step face with
  | none => simp
  | some c =>
    constructor
    · intro found
      simp only [Option.bind_some] at found
      split at found
      · simpa using congrArg Subtype.val (Option.some.inj found)
      · simp at found
    · intro step
      obtain rfl := Option.some.inj step
      simp [q.property]

def FullOpenings (mask : Mask) : Prop :=
  ∀ p, mask.size.inBounds p = true →
    Dimensions.inlet p = true ∨ mask.size.outlet p = true → mask.contains p = true

structure Admissible (mask : Mask) : Prop where
  axial : 2 ≤ mask.size.nx
  lateral : 0 < mask.size.ny ∧ 0 < mask.size.nz
  openings : mask.FullOpenings
  outletReachable : mask.graph.OutletReachable

end Mask

/-- A common denominator and optional numerator/rank at each coordinate.
    An occupied coordinate is exactly one with an entry in the box. -/
structure Certificate where
  size : Dimensions
  denominator : Nat
  entry : Cell → Option (Nat × Nat)

namespace Certificate

def mask (certificate : Certificate) : Mask where
  size := certificate.size
  fluid p := (certificate.entry p).isSome

def numerator (certificate : Certificate) (p : certificate.mask.Active) : ℤ :=
  ((certificate.entry p.val).getD (0, 0)).1

def rank (certificate : Certificate) (p : certificate.mask.Active) : Nat :=
  ((certificate.entry p.val).getD (0, 0)).2

noncomputable def potential (certificate : Certificate) (p : certificate.mask.Active) : ℝ :=
  (certificate.numerator p : ℝ) / certificate.denominator

def outwardNumerator (certificate : Certificate) (p : certificate.mask.Active) (face : Face) : ℤ :=
  certificate.mask.graph.outward certificate.denominator certificate.numerator p face

noncomputable def outward (certificate : Certificate) (p : certificate.mask.Active) (face : Face) : ℝ :=
  certificate.mask.graph.outward 1 certificate.potential p face

theorem outward_eq (certificate : Certificate) (nonzero : certificate.denominator ≠ 0)
    (p : certificate.mask.Active) (face : Face) (n d : ℤ) (dNonzero : d ≠ 0)
    (cross : certificate.outwardNumerator p face * d = n * certificate.denominator) :
    certificate.outward p face = (n : ℝ) / d := by
  have scaled : certificate.outward p face =
      (certificate.outwardNumerator p face : ℝ) / certificate.denominator := by
    unfold outward outwardNumerator potential
    simpa only [Int.cast_natCast] using
      certificate.mask.graph.outward_of_integer_div certificate.numerator certificate.denominator
        (Int.natCast_ne_zero.mpr nonzero) p face
  rw [scaled]
  exact (div_eq_div_iff (by exact_mod_cast nonzero) (by exact_mod_cast dNonzero)).2 (by exact_mod_cast cross)

def lowerRank (certificate : Certificate) (p : certificate.mask.Active) (face : Face) : Bool :=
  match certificate.mask.graph.neighbor p face with
  | none => false
  | some q => decide (certificate.rank q < certificate.rank p)

def checkCell (certificate : Certificate) (p : Cell) : Bool :=
  if h : certificate.mask.contains p = true then
    let active : certificate.mask.Active := ⟨p, h⟩
    let graph := certificate.mask.graph
    decide (graph.row certificate.numerator active = graph.source (certificate.denominator : ℤ) active) &&
      (graph.outlet active || Face.all.any (certificate.lowerRank active))
  else
    !(Dimensions.inlet p || certificate.size.outlet p)

def checkPlane (certificate : Certificate) (x : Nat) : Bool :=
  (List.range certificate.size.ny).all fun y =>
    (List.range certificate.size.nz).all fun z => certificate.checkCell ⟨x, y, z⟩

def Covered (certificate : Certificate) : Prop :=
  ∀ x, x < certificate.size.nx → certificate.checkPlane x = true

theorem covered_of_check_box (certificate : Certificate)
    (check : (List.range certificate.size.nx).all certificate.checkPlane = true) : certificate.Covered :=
  fun x inside => List.all_eq_true.mp check x (List.mem_range.mpr inside)

private theorem check_at (certificate : Certificate) (covered : certificate.Covered) (p : Cell)
    (inside : certificate.size.inBounds p = true) : certificate.checkCell p = true := by
  simp only [Dimensions.inBounds, Bool.and_eq_true, decide_eq_true_eq] at inside
  have plane := covered p.x inside.1.1
  unfold checkPlane at plane
  have line := List.all_eq_true.mp plane p.y (List.mem_range.mpr inside.1.2)
  exact List.all_eq_true.mp line p.z (List.mem_range.mpr inside.2)

private theorem check_active (certificate : Certificate) (covered : certificate.Covered)
    (p : certificate.mask.Active) :
    certificate.mask.graph.row certificate.numerator p =
      certificate.mask.graph.source (certificate.denominator : ℤ) p ∧
    (certificate.mask.graph.outlet p || Face.all.any (certificate.lowerRank p)) = true := by
  have inside : certificate.size.inBounds p.val = true := by
    have h := p.property
    rw [Mask.contains, Bool.and_eq_true] at h
    exact h.1
  have checked := certificate.check_at covered p.val inside
  simp only [checkCell, dif_pos p.property, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked

theorem integer_rows (certificate : Certificate) (covered : certificate.Covered) :
    ∀ p, certificate.mask.graph.row certificate.numerator p =
      certificate.mask.graph.source (certificate.denominator : ℤ) p :=
  fun p => (certificate.check_active covered p).1

theorem solution (certificate : Certificate) (covered : certificate.Covered)
    (nonzero : certificate.denominator ≠ 0) : certificate.mask.graph.Solution certificate.potential := by
  intro p
  unfold potential
  have solved := certificate.mask.graph.solve_of_integer_rows certificate.numerator certificate.denominator
    (Int.natCast_ne_zero.mpr nonzero) (certificate.integer_rows covered)
  simpa only [Int.cast_natCast] using solved p

theorem full_openings (certificate : Certificate) (covered : certificate.Covered) :
    certificate.mask.FullOpenings := by
  intro p inside mouth
  have checked := certificate.check_at covered p inside
  change Dimensions.inlet p = true ∨ certificate.size.outlet p = true at mouth
  have opened : (Dimensions.inlet p || certificate.size.outlet p) = true := by
    simpa only [Bool.or_eq_true] using mouth
  by_contra missing
  simp only [checkCell, dif_neg missing, opened, Bool.not_true, Bool.false_eq_true] at checked

theorem outlet_reachable (certificate : Certificate) (covered : certificate.Covered) :
    certificate.mask.graph.OutletReachable := by
  intro p
  induction p using (measure certificate.rank).wf.induction with
  | h p ih =>
    have checked : certificate.mask.graph.outlet p = true ∨ Face.all.any (certificate.lowerRank p) = true := by
      simpa only [Bool.or_eq_true] using (certificate.check_active covered p).2
    rcases checked with outlet | move
    · exact ⟨p, outlet, .refl⟩
    · obtain ⟨face, _, decreasing⟩ := List.any_eq_true.mp move
      unfold lowerRank at decreasing
      cases edge : certificate.mask.graph.neighbor p face with
      | none => simp [edge] at decreasing
      | some q =>
        simp only [edge, decide_eq_true_eq] at decreasing
        obtain ⟨r, outlet, path⟩ := ih q decreasing
        exact ⟨r, outlet, path.head ⟨face, edge⟩⟩

end Certificate
end Navier.GroundedPotential
