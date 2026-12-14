import Navier.CyclicTail.FractionBlock
import Mathlib.Data.Nat.Sqrt

/-! Partition the 36 signed walks into the return, six straight walks and
twelve corners. Keep both orientations of a corner until the final norm test. -/

namespace Navier.CyclicTail.Lattice.TwoHop

set_option autoImplicit false

abbrev Dir := Fin 3 × Bool
abbrev Path := Dir × Dir

def dirs : List Dir := [0, 1, 2].flatMap fun j => [(j, true), (j, false)]

structure Group where
  first : Path
  rest : List Path

def Group.paths (g : Group) := g.first :: g.rest

private def back (a : Dir) : Path := (a, a.1, !a.2)

def groups : List Group :=
  [⟨back (0, true), dirs.tail.map back⟩] ++
  (dirs.map fun a => ⟨(a, a), []⟩) ++
  dirs.flatMap fun a => [true, false].map fun t =>
    let b := (a.1 + 1, t)
    ⟨(a, b), [(b, a)]⟩

def endpoint (k : Wave) (p : Path) : Wave :=
  neighbor (neighbor k p.1.1 p.1.2) p.2.1 p.2.2

def pathBlock (k : Wave) (p : Path) : FractionBlock :=
  (edgeFraction k p.1.1 p.1.2).mul (edgeFraction (neighbor k p.1.1 p.1.2) p.2.1 p.2.2)

def combine (k : Wave) : List Path → FractionBlock
  | [] => .zero
  | p :: ps => (pathBlock k p).add (combine k ps)

/-- The projected blocks have rank at most two. This quadratic estimate
only proposes a cap. The full three-dimensional Gram check decides it. -/
def guess (A : FractionBlock) : ℕ :=
  let m := A.num
  let g := fun i j => m 0 i * m 0 j + m 1 i * m 1 j + m 2 i * m 2 j
  let a := g 0 0
  let b := g 1 1
  let c := g 2 2
  let x := g 0 1
  let y := g 0 2
  let z := g 1 2
  let t := (a + b + c).toNat
  let u := (a*b + b*c + c*a - x*x - y*y - z*z).toNat
  let grid := 1000000000000
  let root := ((t*t - 4*u)*grid*grid).sqrt
  ((t*grid + root) / (2*A.den*A.den)).sqrt + 1

def cap (k : Wave) (g : Group) : ℕ := guess (combine k g.paths)

def checkRow (w : Wave → ℕ) (k : Wave) : Bool :=
  (groups.all fun g =>
    let A := combine k g.paths
    gramFits A.num A.den (cap k g)) &&
  decide ((groups.map fun g => cap k g * w (endpoint k g.first)).sum ≤ 129600 * w k)

private theorem coverage : (groups.flatMap Group.paths).Perm (dirs.product dirs) := by
  decide +kernel

private theorem same_offset :
    ∀ g ∈ groups, ∀ p ∈ g.paths, endpoint 0 p = endpoint 0 g.first := by
  decide +kernel

private theorem translate (k : Wave) (p : Path) :
    endpoint k p = k + endpoint 0 p := by
  funext i
  simp only [endpoint, Pi.add_apply, neighbor, Pi.zero_apply]
  split_ifs <;> ring

private theorem ends (k : Wave) {g : Group} (hg : g ∈ groups) {p : Path} (hp : p ∈ g.paths) :
    endpoint k p = endpoint k g.first := by
  rw [translate, same_offset g hg p hp, ← translate]

private theorem flat_sum (f : Path → Vec) (gs : List Group) :
    ((gs.flatMap Group.paths).map f).sum =
      (gs.map fun g => (g.paths.map f).sum).sum := by
  induction gs with
  | nil => rfl
  | cons a gs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

private theorem walks (f : Path → Vec) :
    (groups.map fun g => (g.paths.map f).sum).sum =
      ∑ j, ∑ s, ∑ i, ∑ t, f ((j, s), (i, t)) := by
  rw [← flat_sum, (coverage.map f).sum_eq]
  have nodup : (dirs.product dirs).Nodup := by decide +kernel
  have full : (dirs.product dirs).toFinset = Finset.univ := by decide +kernel
  rw [← List.sum_toFinset _ nodup, full]
  simp only [Fintype.sum_prod_type]

theorem combine_pos (k : Wave) (ps : List Path) : 0 < (combine k ps).den := by
  induction ps with
  | nil => exact FractionBlock.zero_pos
  | cons p ps ih =>
    exact FractionBlock.add_pos
      (FractionBlock.mul_pos (edgeFraction_pos _ _ _) (edgeFraction_pos _ _ _)) ih

theorem combine_apply (k : Wave) (ps : List Path) (v : Vec) :
    (combine k ps).apply v = (ps.map fun p => (pathBlock k p).apply v).sum := by
  induction ps with
  | nil => exact FractionBlock.zero_apply v
  | cons p ps ih =>
    have hp : 0 < (pathBlock k p).den :=
      FractionBlock.mul_pos (edgeFraction_pos _ _ _) (edgeFraction_pos _ _ _)
    rw [combine, FractionBlock.add_apply hp (combine_pos k ps), ih, List.map_cons, List.sum_cons]

/-- Both orders of a corner, and all six paths back to the origin, are added
with their signs before applying a norm. -/
theorem grouped (k m : Wave) (v : Vec) :
    symDrift (symDrift (lp.single 2 m v)) k = (groups.map fun g =>
      if endpoint k g.first = m then (combine k g.paths).apply v else 0).sum := by
  let f := fun p : Path => if endpoint k p = m then (pathBlock k p).apply v else 0
  trans (groups.map fun g => (g.paths.map f).sum).sum
  · rw [symSquare_apply, walks]
    simp only [f, pathBlock, FractionBlock.mul_apply, edgeFraction_apply, endpoint]
  congr 1
  refine List.map_congr_left fun g hg => ?_
  rw [combine_apply]
  split
  · rename_i h
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact if_pos ((ends k hg hp).trans h)
  · rename_i h
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact if_neg (show endpoint k p ≠ m by rwa [ends k hg hp])

end Navier.CyclicTail.Lattice.TwoHop
