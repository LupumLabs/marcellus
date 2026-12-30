import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscZero
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscComplex

/-! # Counting every critical point on an affine bias line in one chart

Two physical levels observed in the closed ball provide the
oscillation signal. If their difference is within J bits of the
complex maximum, there are at most J+1 distinct critical positions.
There is no genericity condition on the line or the contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscCount

open Electrostatics BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchComplexChart (box)
open BranchChartLine (radius)
open Metric Set

set_option autoImplicit false
noncomputable section

def contacts {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (ρ : ℝ) :=
  {y : Space | dist y x ≤ ρ ∧ OnLine p q x c y ∧ Discriminant.critical p q y}

def observed {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (ρ t : ℝ) :=
  ∃ y, dist y x ≤ ρ ∧ field p q y - field p q x = t • c

variable {n L m J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {C : Frame p q x c L} {ρ M s t : ℝ} (D : Lift C)

theorem room (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    ρ < box p x L ∧ 6*ρ ≤ box p x L/4 := by
  unfold radius at fit
  unfold box
  constructor <;> linarith

def Bound (ρ M : ℝ) := ∀ z : ℂ, ‖z‖ ≤ 6*ρ → ‖bias D z‖ ≤ M

theorem maximum (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    ∃ z : ℂ, ‖z‖ ≤ 6*ρ ∧ Bound D ρ ‖bias D z‖ :=
  BranchPairsRayOscComplex.maximum rp fun _ h => hol D (h.trans (room rp fit).2)

theorem amount (rp : 0 < ρ) (fit : ρ ≤ radius p x L) (cap : Bound D ρ M)
    (many : m ≤ (contacts p q x c ρ).encard)
    (lo : observed p q x c ρ s) (hi : observed p q x c ρ t) :
    2^m * |t-s| ≤ 2*M := by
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
  obtain ⟨u,hu,eu⟩ := lo
  obtain ⟨v,hv,ev⟩ := hi
  have le : 2^(T.image (param C)).card * ‖bias D (param C v) - bias D (param C u)‖ ≤
      2*M := by
    refine BranchPairsRayOscComplex.variation rp (fun z hz => hol D (hz.trans step))
      cap ?_ ?_ ((lower C u).trans hu) ((lower C v).trans hv)
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact (lower C y).trans (entry _ hy).1
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact BranchPairsRayOscZero.flat D (entry _ hy).2.2 (entry _ hy).2.1
      ((entry _ hy).1.trans small)
  rwa [size,identify D ev (hv.trans_lt big),identify D eu (hu.trans_lt big),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at le

theorem count (rp : 0 < ρ) (fit : ρ ≤ radius p x L)
    (lo : observed p q x c ρ s) (hi : observed p q x c ρ t) (ne : t ≠ s)
    (signal : Bound D ρ (2^J * |t-s|)) :
    (contacts p q x c ρ).encard ≤ ↑(J+1) := by
  by_contra! beyond
  have next : ↑(J+2) ≤ (contacts p q x c ρ).encard := by
    rw [show J+2 = (J+1)+1 by rfl,Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr beyond
  have big := amount D rp fit signal next lo hi
  have pos : 0 < 2^J * |t-s| := mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr ne))
  rw [pow_add] at big
  linarith only [pos,big]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscCount
