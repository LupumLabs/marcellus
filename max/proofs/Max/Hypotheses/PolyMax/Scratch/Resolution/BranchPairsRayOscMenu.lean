import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReached

/-! # One payment for every eligible position at a center

Both the transverse frame and the radius can depend on the position.
In any finite family at the same center and bearing, the witness for
a farthest member controls the whole family. In particular no count
of possible radii, inverse norms or parameterizations enters the bill.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscMenu

open Electrostatics Diagonal Diagonal.Level Diagonal.RaySurface Diagonal.RayReached
open Diagonal.RayAngle Diagonal.RayIntegral Diagonal.RayPartition
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscSignal
open BranchPairsRayOscReached
open BranchChartLine (radius)
open Metric Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n m k J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {a : Plane} {x y : Space} {s : Sample p q 0 z}

/-- The inverse, precision and two physical levels can all be
selected after seeing the terminal position. -/
def Eligible (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (a : Plane) (J : ℕ)
    (y : Space) :=
  Base p q x a ∧ ∃ (L : ℕ) (C : Frame p q x (dir a) L) (D : Lift C) (ρ : ℝ),
    0 < ρ ∧ ρ ≤ radius p x L ∧ Visible D ρ J ∧ dist y x ≤ ρ

def row (s : Sample p q 0 z) (x : Space) (a : Plane) (J : ℕ) :=
  (ends s ∩ bearing p q ⁻¹' {a}) ∩ {y | Eligible p q x a J y}

theorem before (s : Sample p q 0 z) (ok : Eligible p q x a J y) :
    ((ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x (dist y x)).encard ≤ ↑(J+1) := by
  obtain ⟨base,L,C,D,ρ,rp,fit,signal,close⟩ := ok
  exact (encard_mono (inter_subset_inter_right _ (closedBall_subset_closedBall close))).trans
    (reached D base s rp fit signal)

theorem amount (s : Sample p q 0 z) (x : Space) (a : Plane) (J : ℕ) :
    (row s x a J).encard ≤ ↑(J+1) := by
  classical
  by_contra! many
  have le : ↑(J+2) ≤ (row s x a J).encard := by
    rw [show J+2 = (J+1)+1 by rfl,Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr many
  obtain ⟨U,sub,card⟩ := exists_subset_encard_eq le
  have finite := finite_of_encard_eq_coe card
  have nonempty : U.Nonempty := nonempty_iff_ne_empty.mpr fun e => by
    rw [e,encard_empty] at card
    exact (show (0:ℕ) ≠ J+2 by omega) (by exact_mod_cast card)
  obtain ⟨u,hu,maximal⟩ := finite.isCompact.exists_isMaxOn nonempty
    (continuous_id.dist (continuous_const (y := x))).continuousOn
  have bound : U ⊆ (ends s ∩ bearing p q ⁻¹' {a}) ∩ closedBall x (dist u x) := by
    intro v hv
    refine ⟨(sub hv).1,mem_closedBall.mpr ?_⟩
    exact maximal hv
  have bad := (encard_mono bound).trans (before s (sub hu).2)
  rw [card] at bad
  exact (show ¬(J+2 ≤ J+1) by omega) (by exact_mod_cast bad)

/-- A center and budget menu can vary arbitrarily with the bearing. -/
def paid (s : Sample p q 0 z) (X : Plane → Fin k → Space) (b : Plane → Fin k → ℕ) :=
  {y ∈ ends s | ∃ i, Eligible p q (X (bearing p q y) i) (bearing p q y)
    (b (bearing p q y) i) y}

theorem all (s : Sample p q 0 z) (X : Plane → Fin k → Space) (b : Plane → Fin k → ℕ)
    (a : Plane) : number (paid s X b) (bearing p q) a ≤ ↑(∑ i, (b a i + 1)) := by
  let T := fun i => row s (X a i) a (b a i)
  have sub : paid s X b ∩ bearing p q ⁻¹' {a} ⊆ ⋃ i, T i := by
    rintro y ⟨⟨hy,i,ok⟩,ang⟩
    change bearing p q y = a at ang
    rw [ang] at ok
    exact mem_iUnion.mpr ⟨i,⟨hy,ang⟩,ok⟩
  have le := ((encard_mono sub).trans (encard_iUnion_le_of_fintype T)).trans
    (Finset.sum_le_sum fun i _ => amount s (X a i) a (b a i))
  rw [← Nat.cast_sum] at le
  simpa only [number,ENat.toENNReal_coe] using ENat.toENNReal_mono le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscMenu
