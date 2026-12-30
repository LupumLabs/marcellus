import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionArea

/-! # One component with many original regular roots

The same component witnesses failure of both projective tests.
It consists of genuine spatial positions in the complete annulus.
All of its selected roots belong to the given original sample.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMany

open Electrostatics Level JointTailRoster RayPruneSectionGraph RayPruneSectionEvent
open RayPruneSectionTrace RayPruneSectionPiece RayPruneSectionTicket Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {f : Frame p q} {r R v : ℝ}

def starts (_s : Sample p q 0 z) (f : Frame p q) (r R : ℝ) :=
  axial f '' (strip f r R ∩ Set.range z)

def part (s : Sample p q 0 z) (f : Frame p q) (r R v : ℝ) :=
  starts s f r R ∩ connectedComponentIn (patch f r R) v

theorem on (s : Sample p q 0 z) (h : Complete f r R)
    {y : Space} (hy : y ∈ strip f r R ∩ Set.range z) : y ∈ line f := by
  obtain ⟨hy,j,rfl⟩ := hy
  exact ⟨h _ hy,0,by simp [(s.reg j).value]⟩

theorem real (s : Sample p q 0 z) (h : Complete f r R)
    {u : ℝ} (hu : u ∈ starts s f r R) :
    u ∈ patch f r R ∧ height f u = 0 ∧ rate f u ≠ 0 ∧ ∃ j, z j = location f u := by
  obtain ⟨y,hy,rfl⟩ := hu
  have loc := on s h hy
  have mem : axial f y ∈ patch f r R := ⟨y,⟨hy.1,loc⟩,rfl⟩
  obtain ⟨j,rfl⟩ := hy.2
  have eq := recover f loc
  have reg := (root f (RayPruneSectionTrace.subset mem)).mp (eq.symm ▸ zero_iff.mp (s.reg j))
  exact ⟨mem,reg.1,reg.2,j,eq.symm⟩

theorem numerous (s : Sample p q 0 z) (h : Complete f r R)
    (wide : 4*(6*d+2) < (roster z (strip f r R)).card) :
    ∃ v ∈ frontier (patch f r R), ↑(6*d+2 : ℕ) < (part s f r R v).encard := by
  by_contra! small
  have cap := four h (T := starts s f r R) (fun _ hu => (real s h hu).1) small
  let W := (↑(roster z (strip f r R)) : Set (Fin m))
  have inc (j) (hj : j ∈ W) : z j ∈ strip f r R ∩ range z :=
    ⟨(Finset.mem_filter.mp hj).2,mem_range_self j⟩
  have le : W.encard ≤ (starts s f r R).encard := by
    apply encard_le_encard_of_injOn (f := axial f ∘ z)
    · exact fun j hj => mem_image_of_mem _ (inc j hj)
    exact fun j hj k hk eq => s.inj (unique f (on s h (inc j hj)) (on s h (inc k hk)) eq)
  rw [show W = _ from rfl,encard_coe_eq_coe_finsetCard] at le
  exact wide.not_ge (ENat.coe_le_coe.mp (le.trans cap))

theorem fail (s : Sample p q 0 z) (h : Complete f r R)
    (high : ↑(6*d+2 : ℕ) < (part s f r R v).encard) :
    ¬ Ticket (height f) (connectedComponentIn (patch f r R) v) d ∧
    ¬ Ticket (rate f) (connectedComponentIn (patch f r R) v) d := by
  have high₁ : ↑(6*d+1 : ℕ) < (part s f r R v).encard :=
    lt_trans (ENat.coe_lt_coe.mpr (by omega)) high
  have zero (u) (hu : u ∈ part s f r R v) := (real s h hu.1).2.1
  constructor
  · exact fun pay => high₁.not_ge (piece pay inter_subset_right zero)
  exact fun pay => high.not_ge (RayPruneSectionRolle.level
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans
      RayPruneSectionTrace.subset) pay inter_subset_right zero)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionMany
