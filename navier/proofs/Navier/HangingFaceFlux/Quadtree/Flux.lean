import Navier.HangingFaceFlux.Quadtree.Mesh
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingEnergy

/-! Exact RT₀ face fields on a leaf list. Each cell carries four constant positive
coordinate normals, in the orientation of `Rt0Faces` and without its word encoding; the physical
L² mismatch is `Faces.meanSq` times area. -/

namespace Navier.HangingFaceFlux.Quadtree

open RepairContract.OldOptimum (Side Faces)
open Cell

/-- Positive coordinate normals on the four sides of every cell. -/
abbrev Field := Cell → Side → ℚ

/-- Physical side length `2 ^ (-l)`. -/
def side (K : Cell) : ℚ := 1 / 2 ^ K.l

theorem side_pos (K : Cell) : 0 < side K := by unfold side; positivity

def net (u : Field) (K : Cell) : ℚ := u K .east - u K .west + (u K .north - u K .south)

/-- Integrated divergence, the outward flux through the four sides. -/
def rate (u : Field) (K : Cell) : ℚ := side K * net u K

/-- Physical cellwise divergence `net / side`. A source word of the fixed-point repair verifier
is this value only after chart-local length normalization (coarse side one) and encoding. -/
def div (u : Field) (K : Cell) : ℚ := net u K / side K

/-- Symmetric form whose diagonal is `Faces.meanSq`. -/
def bil (f g : Side → ℚ) : ℚ :=
  (2 * f .west * g .west + f .west * g .east + f .east * g .west + 2 * f .east * g .east +
    2 * f .south * g .south + f .south * g .north + f .north * g .south +
    2 * f .north * g .north) / 6

def meanSq (f : Side → ℚ) : ℚ :=
  (f .west ^ 2 + f .west * f .east + f .east ^ 2 + f .south ^ 2 + f .south * f .north +
    f .north ^ 2) / 3

theorem bil_self (f : Side → ℚ) : bil f f = meanSq f := by unfold bil meanSq; ring

theorem meanSq_nonneg (f : Side → ℚ) : 0 ≤ meanSq f := by
  unfold meanSq
  nlinarith [sq_nonneg (f .west + f .east), sq_nonneg (f .south + f .north),
    sq_nonneg (f .west), sq_nonneg (f .east), sq_nonneg (f .south), sq_nonneg (f .north)]

/-- The physical faces of `Ring.lean`. -/
noncomputable def toFaces (f : Side → ℚ) : Faces := ⟨f .west, f .east, f .south, f .north⟩

theorem meanSq_toFaces (f : Side → ℚ) : (toFaces f).meanSq = ((meanSq f : ℚ) : ℝ) := by
  simp only [toFaces, Faces.meanSq, meanSq]; push_cast; ring

theorem net_toFaces (u : Field) (K : Cell) :
    (toFaces (u K)).net = ((net u K : ℚ) : ℝ) := by
  simp only [toFaces, RepairContract.OldOptimum.Faces.net, net]; push_cast; ring

/-- Area-weighted form over the cells of `L`, each counted as often as it occurs. -/
def inner (L : List Cell) (f g : Field) : ℚ := (L.map fun K => side K ^ 2 * bil (f K) (g K)).sum

/-- Squared physical L² mismatch over the cells of `L`, each counted as often as it occurs. It is
the mesh mismatch only when `L` is the leaf list. -/
def energy (L : List Cell) (u q : Field) : ℚ :=
  (L.map fun K => side K ^ 2 * meanSq fun s => u K s - q K s).sum

theorem energy_eq_inner (L : List Cell) (u q : Field) :
    energy L u q = inner L (u - q) (u - q) := by
  unfold energy inner
  congr 1
  apply List.map_congr_left
  intro K _
  rw [bil_self]
  rfl

theorem inner_add_left (L : List Cell) (f f' g : Field) :
    inner L (f + f') g = inner L f g + inner L f' g := by
  unfold inner
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro K _
  simp only [bil, Pi.add_apply]
  ring

theorem inner_smul_left (L : List Cell) (t : ℚ) (f g : Field) :
    inner L (t • f) g = t * inner L f g := by
  unfold inner
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro K _
  simp only [bil, Pi.smul_apply, smul_eq_mul]
  ring

theorem inner_comm (L : List Cell) (f g : Field) : inner L f g = inner L g f := by
  unfold inner
  congr 1
  apply List.map_congr_left
  intro K _
  simp only [bil]
  ring

theorem inner_self_nonneg (L : List Cell) (f : Field) : 0 ≤ inner L f f := by
  unfold inner
  apply List.sum_nonneg
  intro x hx
  obtain ⟨K, _, rfl⟩ := List.mem_map.1 hx
  rw [bil_self]
  have : 0 ≤ meanSq (f K) := by
    unfold meanSq
    nlinarith [sq_nonneg (f K .west + f K .east), sq_nonneg (f K .south + f K .north),
      sq_nonneg (f K .west), sq_nonneg (f K .east), sq_nonneg (f K .south), sq_nonneg (f K .north)]
  have := side_pos K
  positivity

/-- Exact expansion of the mismatch along two directions. -/
theorem energy_add_two (L : List Cell) (u q φ ψ : Field) (t r : ℚ) :
    energy L (u + t • φ + r • ψ) q = energy L u q + 2 * t * inner L (u - q) φ +
      2 * r * inner L (u - q) ψ + t ^ 2 * inner L φ φ + 2 * t * r * inner L φ ψ +
        r ^ 2 * inner L ψ ψ := by
  rw [energy_eq_inner, energy_eq_inner]
  have h : u + t • φ + r • ψ - q = (u - q) + t • φ + r • ψ := by abel
  rw [h]
  have hr (f g g' : Field) : inner L f (g + g') = inner L f g + inner L f g' := by
    rw [inner_comm, inner_add_left, inner_comm L g, inner_comm L g']
  have hs (f g : Field) (c : ℚ) : inner L f (c • g) = c * inner L f g := by
    rw [inner_comm, inner_smul_left, inner_comm]
  simp only [inner_add_left, inner_smul_left, hr, hs]
  rw [inner_comm L φ (u - q), inner_comm L ψ (u - q), inner_comm L ψ φ]
  ring

/-! ## Admissibility -/

/-- Pointwise normal continuity on every atomic subface; a hanging coarse face equals both halves. -/
def Strong (D : ℕ) (L : List Cell) (u : Field) : Prop :=
  ∀ K ∈ L, ∀ M ∈ L, ∀ s : Side, SideAdj D K s M → u K s = u M (opposite s)

instance (D : ℕ) (L : List Cell) (u : Field) : Decidable (Strong D L u) := by
  unfold Strong; infer_instance

/-- Weak normal continuity: neighbours of equal level share their normal, and on a side of `K`
that meets a strictly finer leaf, twice `K`'s normal is the sum of the normals of the leaves of
`L` meeting that side. The factor two matches integrated fluxes only when that side meets two
half-size leaves, as on a balanced tiling. The predicate itself does not assume balance. -/
def Weak (D : ℕ) (L : List Cell) (u : Field) : Prop :=
  (∀ K ∈ L, ∀ M ∈ L, ∀ s : Side, SideAdj D K s M → M.l = K.l → u K s = u M (opposite s)) ∧
    ∀ K ∈ L, ∀ s : Side, (∃ M ∈ L, SideAdj D K s M ∧ K.l < M.l) →
      2 * u K s = ∑ M ∈ L.toFinset with SideAdj D K s M, u M (opposite s)

instance (D : ℕ) (L : List Cell) (u : Field) : Decidable (Weak D L u) := by
  unfold Weak; infer_instance

/-- A side of `K` meeting no cell of `L`. On a tiling these are the sides on the boundary of the
unit square; that identification is not proved here. -/
def Boundary (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Prop := ∀ M ∈ L, ¬ SideAdj D K s M

instance (D : ℕ) (L : List Cell) (K : Cell) (s : Side) : Decidable (Boundary D L K s) := by
  unfold Boundary; infer_instance

/-- Equal sources on every cell of `L` and equal normals on every side meeting no cell of `L`. -/
def SameData (D : ℕ) (L : List Cell) (u v : Field) : Prop :=
  (∀ K ∈ L, net u K = net v K) ∧ ∀ K ∈ L, ∀ s : Side, Boundary D L K s → u K s = v K s

instance (D : ℕ) (L : List Cell) (u v : Field) : Decidable (SameData D L u v) := by
  unfold SameData; infer_instance

/-- Finite table of nonzero face values; for a repeated key the first entry is used. -/
def table (t : List ((Cell × Side) × ℚ)) : Field := fun c s => (t.lookup (c, s)).getD 0

def allSides : List Side := [.west, .east, .south, .north]

theorem mem_allSides (s : Side) : s ∈ allSides := by cases s <;> simp [allSides]

end Navier.HangingFaceFlux.Quadtree
