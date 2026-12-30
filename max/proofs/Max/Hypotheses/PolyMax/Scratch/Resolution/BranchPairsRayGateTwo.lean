import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGate

/-! # At most two outside starts per polar chart

The terminal field heights may be chosen independently by the starts.
Rescale all paths to one common length before testing the two entrances.
There is no transversality condition at their limiting positions, and
two different labels are charged separately even if they have the same
terminal point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateTwo

open Electrostatics Diagonal Diagonal.Level Diagonal.RayChart Diagonal.RayCount
open Diagonal.RayDirection Diagonal.RayEnd Diagonal.RayFinite
open BranchPairsRayOscFrame BranchPairsRayOscLift BranchPairsRayOscGraph
open BranchPairsRayGate
open BranchChartLine (radius)
open BranchComplexChart (box)
open Metric Set

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x c : Space} {ρ R : ℝ} {C : Frame p q x c L}

def incoming (s : Sample p q 0 z) (c x : Space) (ρ : ℝ) : Set (Fin m) :=
  {j | ∃ R t y, 0 < R ∧ hit c s j R t y ∧ dist y x ≤ ρ}

def remote (s : Sample p q 0 z) (c x : Space) (ρ : ℝ) : Set (Fin m) :=
  {j ∈ incoming s c x ρ | 8*ρ ≤ dist (z j) x}

variable (s : Sample p q 0 z)

theorem common (x c : Space) (ρ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ j ∈ incoming s c x ρ, ∃ t y, hit c s j R t y ∧ dist y x ≤ ρ := by
  classical
  let U := incoming s c x ρ
  have test (j : U) : ∃ R t y, 0 < R ∧ hit c s j R t y ∧ dist y x ≤ ρ := j.property
  choose A t y pos hits near using test
  obtain ⟨b,high⟩ := (finite_range A).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro j hj
  let k : U := ⟨j,hj⟩
  have le : A k ≤ max 1 b := (high (mem_range_self k)).trans (le_max_right _ _)
  obtain ⟨u,hu⟩ := align (pos k) le (hits k)
  exact ⟨u,y k,hu,near k⟩

variable [NeZero n] (D : Lift C)
include D

theorem separation (base : ∃ b : ℝ, field p q x = b • c) (rp : 0 < R)
    {u v : locus p q (path c R)} (left : dist (point u) x < box p x L)
    (right : dist (point v) x < box p x L)
    (eq : position C (point u) = position C (point v)) : u = v := by
  obtain ⟨b,e⟩ := base
  have line' (w : locus p q (path c R)) : OnLine p q x c (point w) := by
    refine ⟨(time w : ℝ)*R-b,?_⟩
    rw [(reg w).value,e,path,sub_smul]
  exact RayCapacity.same (line C.ray rp)
    (inj D (line' u) (line' v) left right (congrArg Complex.ofReal eq))

theorem capacity (base : ∃ b : ℝ, field p q x = b • c) (pos : 0 < R)
    (U : Set (Fin m)) (each : ∀ j : U,
      ∃ w ∈ connectedComponent (starts (path c R) (sample c R s) j),
        dist (point w) x < box p x L ∧ |position C (point w)| = 2*ρ) :
    U.encard ≤ 2 := by
  classical
  choose w join near eq using each
  let sign (j : U) := decide (0 ≤ position C (point (w j)))
  have inject : Function.Injective sign := by
    intro i j he
    have same : position C (point (w i)) = position C (point (w j)) := by
      unfold sign at he
      simp only [decide_eq_decide] at he
      rcases abs_eq_abs.mp ((eq i).trans (eq j).symm) with h | h
      · exact h
      by_cases a : 0 ≤ position C (point (w i))
      · linarith only [a,he.mp a,h]
      linarith only [a,mt he.mpr a,h]
    have id := separation D base pos (near i) (near j) same
    have both := join j
    rw [← id] at both
    have origin := same_start (line C.ray pos).cont
      (a := starts (path c R) (sample c R s) i)
      (b := starts (path c R) (sample c R s) j) rfl (join i) both
    exact Subtype.ext (s.inj (congrArg point origin))
  have card := Fintype.card_le_of_injective sign inject
  rw [Fintype.card_bool] at card
  rw [← Set.coe_fintypeCard]
  exact_mod_cast card

theorem two (base : ∃ b : ℝ, field p q x = b • c) (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    (remote s c x ρ).encard ≤ 2 := by
  classical
  obtain ⟨R,pos,all⟩ := common s x c ρ
  let U := remote s c x ρ
  have each (j : U) : ∃ w ∈ connectedComponent (starts (path c R) (sample c R s) j),
      dist (point w) x < box p x L ∧ |position C (point w)| = 2*ρ := by
    obtain ⟨t,y,start,near⟩ := all j j.property.1
    exact enter D base rp fit j.property.2 start near
  exact capacity s D base pos U each

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayGateTwo
