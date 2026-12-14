import Navier.HangingFaceFluxSource.RT0Mesh.Geometry
import Navier.HangingFaceFluxSource.RT0Mesh.LinkControl

/-! Controls for `certified_geometry`: each of two certification checks is needed.

* Without the area sum: 64 root leaves with exterior claims pass every other check, and the
  cells repeat, so they do not tile.
* Without `across = none` for `Exterior`: three quarters and a second copy of the south-west one
  have area one, and every claim holds except the two exterior claims facing the missing
  north-east quarter, which no leaf occupies. The cells do not tile, and certification refuses
  the first of those claims. -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Navier.HangingFaceFluxSource.RT0Mesh

open NavierRt0RepairSource

deriving instance DecidableEq for rt0_mesh.Rt0SideClaim

theorem not_tiles_of_dup {D : ℕ} {L : List QCell} (h : ¬ L.Nodup) :
    ¬ Navier.HangingFaceFlux.Quadtree.Tiles D L :=
  fun ht => h (Navier.HangingFaceFlux.Quadtree.tiles_nodup ht)

/-- Control for the area sum: the 64 roots pass the range and claim checks, yet repeat. -/
theorem roots_area_control :
    RangeOK rootsInput ∧ ClaimsOK rootsInput ∧ areaOf rootsInput ≠ 4 ^ rootsInput.depth.val ∧
      ¬ Navier.HangingFaceFlux.Quadtree.Tiles rootsInput.depth.val (cells rootsInput) := by
  obtain ⟨-, -, hr, hcl, ha⟩ := (certify_refusal_iff _ _).1 roots_not_certified
  refine ⟨hr, hcl, ha, not_tiles_of_dup fun hnd => ?_⟩
  have h0 : (0 : ℕ) < (cells rootsInput).length := by rw [length_cells]; decide
  have h1 : (1 : ℕ) < (cells rootsInput).length := by rw [length_cells]; decide
  have := (hnd.getElem_inj_iff (hi := h0) (hj := h1)).1 (by
    simp only [cells, List.getElem_map, List.getElem_range]
    rw [roots_leaf 0 (by decide), roots_leaf 1 (by decide)])
  omega

/-- Three quarters and the south-west quarter again, with the north-east quarter missing. -/
def holedLeaves : List Leaf :=
  [⟨⟨1#u8, 0#u16, 0#u16⟩, ⟨.Exterior, .Equal 1#u16, .Exterior, .Equal 2#u16⟩⟩,
   ⟨⟨1#u8, 1#u16, 0#u16⟩, ⟨.Equal 0#u16, .Exterior, .Exterior, .Exterior⟩⟩,
   ⟨⟨1#u8, 0#u16, 1#u16⟩, ⟨.Exterior, .Exterior, .Equal 0#u16, .Exterior⟩⟩,
   ⟨⟨1#u8, 0#u16, 0#u16⟩, ⟨.Exterior, .Equal 1#u16, .Exterior, .Equal 2#u16⟩⟩]

def holedInput : Input :=
  ⟨1#u8, 4#u16, ⟨holedLeaves ++ List.replicate 60 default, by simp [holedLeaves]⟩⟩

/-- An `Exterior` claim that holds in the weaker sense that no leaf occupies the square across. -/
def NoLeafAcross (input : Input) (k : ℕ) (s : Side) : Prop :=
  ∀ B, (cellOf (leafAt input k).cell).across (toSide s) = some B →
    ∀ m < input.len.val, cellOf (leafAt input m).cell ≠ B

instance (input : Input) (k : ℕ) (s : Side) : Decidable (NoLeafAcross input k s) :=
  inferInstanceAs (Decidable (∀ B, _ = some B → _))

/-- Control for `across = none` in `Exterior`: every check of certification passes on the holed
list except the two exterior claims facing the missing quarter, which hold in the weaker sense
`NoLeafAcross`; the cells do not tile, and certification refuses at the first of them. -/
theorem holed_control :
    RangeOK holedInput ∧ areaOf holedInput = 4 ^ holedInput.depth.val ∧
      (∀ k < holedInput.len.val, ∀ s,
        (claimOf (leafAt holedInput k).sides s = .Exterior ∧ NoLeafAcross holedInput k s) ∨
          SideValid holedInput k s) ∧
      ¬ SideValid holedInput 1 .North ∧ ¬ SideValid holedInput 2 .East ∧
      ¬ Navier.HangingFaceFlux.Quadtree.Tiles holedInput.depth.val (cells holedInput) ∧
      rt0_mesh.certify_rt0_quadtree holedInput = ok (.Err (.SideClaim 1#u16 .North)) := by
  refine ⟨by unfold RangeOK; decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, not_tiles_of_dup (by decide +kernel), ?_⟩
  rw [certify_refusal_iff]
  unfold MeshRefusal FirstBadClaim RangeOK
  decide +kernel

end Navier.HangingFaceFluxSource.RT0Mesh
