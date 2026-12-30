import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReached

/-! # Complex doubling on the reduced physical bias

The test compares two nested complex disks in a single transverse
chart. No lower bound on the oscillation of the real trace is needed.
Each critical position with field on the ray costs one bit of the
growth, up to one bit for comparing two complex values.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayDouble

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayReached
open Diagonal.RayAngle Diagonal.RayIntegral
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchPairsRayOscCount BranchPairsRayOscReached
open BranchChartLine (radius)
open BranchComplexChart (box)
open Metric Set

set_option autoImplicit false
noncomputable section

variable {n L m J k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {C : Frame p q x c L} {ρ M : ℝ} (D : Lift C)

def Slow (ρ : ℝ) (J : ℕ) :=
  ∃ u : ℂ, ‖u‖ ≤ ρ ∧ Bound D ρ (2^J * ‖bias D u‖)

theorem center (rp : 0 < ρ) (fit : ρ ≤ radius p x L) : bias D 0 = 0 := by
  have near := (dist_self x).trans_lt (rp.trans (room rp fit).1)
  have h := identify D (y := x) (r := 0) (by rw [sub_self,zero_smul]) near
  simpa [param,BranchPairsRayOscLift.position] using h

theorem price (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (cap : Bound D ρ M)
    (many : m ≤ (contacts p q x c ρ).encard) {u : ℂ} (hu : ‖u‖ ≤ ρ) :
    2^m * ‖bias D u‖ ≤ 2*M := by
  classical
  obtain ⟨U,sub,card⟩ := Set.exists_subset_encard_eq many
  let T := (finite_of_encard_eq_coe card).toFinset
  have entry (y) (hy : y ∈ T) : y ∈ contacts p q x c ρ := sub (by simpa [T] using hy)
  obtain ⟨big,step⟩ := room rp fit
  have small : ρ ≤ box p x L/4 := by linarith
  have nk (y) (hy : y ∈ T) : dist y x < box p x L := (entry _ hy).1.trans_lt big
  have inj : Set.InjOn (param C) T := fun _ ha _ hb e =>
    BranchPairsRayOscGraph.inj D (entry _ ha).2.1 (entry _ hb).2.1 (nk _ ha) (nk _ hb) e
  have size : (T.image (param C)).card = m := by
    rw [Finset.card_image_of_injOn inj]
    exact Nat.cast_injective (R := ℕ∞) (by
      rw [← card]
      exact (Set.Finite.encard_eq_coe_toFinset_card _).symm)
  have le : 2^(T.image (param C)).card * ‖bias D u - bias D 0‖ ≤ 2*M := by
    refine BranchPairsRayOscComplex.variation rp (fun _ h => hol D (h.trans step))
      cap ?_ ?_ (by simpa using rp.le) hu
    · intro w hw
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      exact (lower C y).trans (entry _ hy).1
    intro w hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact BranchPairsRayOscZero.flat D (entry _ hy).2.2 (entry _ hy).2.1
      ((entry _ hy).1.trans small)
  rwa [size,center D rp fit,sub_zero] at le

theorem count (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (dynamic : ¬Bound D ρ 0)
    (slow : Slow D ρ J) :
    (contacts p q x c ρ).encard ≤ ↑(J+1) := by
  by_contra! beyond
  have next : ↑(J+2) ≤ (contacts p q x c ρ).encard := by
    rw [show J+2 = (J+1)+1 by rfl,Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr beyond
  obtain ⟨u,hu,cap⟩ := slow
  have ne : 0 < ‖bias D u‖ := lt_of_le_of_ne (norm_nonneg _) fun h =>
    dynamic (by rwa [← h,mul_zero] at cap)
  have big := price D rp fit cap next hu
  rw [pow_add] at big
  linarith only [mul_pos (show (0:ℝ) < 2^J by positivity) ne,big]

theorem reached {a : Plane} {C : Frame p q x (dir a) L} (D : Lift C)
    {z : Fin k → Space} (base : Base p q x a) (s : Sample p q 0 z)
    (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (slow : Slow D ρ J) :
    ((ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x ρ).encard ≤ ↑(J+1) := by
  by_cases some : ((ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x ρ).Nonempty
  · obtain ⟨y,hy⟩ := some
    refine (encard_mono ?_).trans (count D rp fit
      (BranchPairsRayOscReached.live D base hy.1.1 hy.1.2 rp fit hy.2) slow)
    exact fun _ h => ⟨h.2,along base h.1.1 h.1.2,h.1.1.1.1⟩
  simp [not_nonempty_iff_eq_empty.mp some]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayDouble
