import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPayment
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionInterval
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRoster

/-! # Original starts in annuli detected by any one field line

Once a prefix and nearest site are fixed, a single comparison on
one complete annulus controls all the original equilibrium labels
there. Neither the frame nor its bearing is charged a second time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRoster

open Electrostatics Level JointTailRoster RayPruneSectionInterval
open RayPruneSectionGraph RayPruneSectionTrace RayPruneSectionPayment
open Set Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n m d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {i l : Fin n} {j : Fin m}

def Seen (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (M d : ℕ) :=
  ∃ f : Frame p q, f.c = p i ∧ Comparison f (left p q i l M) (right p i l M) d

def shell (p : Fin n → Space) (q : Fin n → ℝ) (i l : Fin n) (M : ℕ) :=
  {x | dist x (p i) ∈ Icc (left p q i l M) (right p i l M)}

def Cheap (_s : Sample p q 0 z) (i l : Fin n) (M d : ℕ) :=
  (roster z (shell p q i l M)).card ≤ 4*(6*d+2)

def slot (s : Sample p q 0 z) (M d : ℕ) (k : Fin n × Fin n) :=
  if Cheap s k.1 k.2 M d then roster z (shell p q k.1 k.2 M) else ∅

def group (s : Sample p q 0 z) (μ : Fin n × Fin n → ℕ) (d : ℕ) :=
  Finset.univ.biUnion fun k => slot s (μ k) d k

theorem paid (s : Sample p q 0 z) (μ : Fin n × Fin n → ℕ)
    (pos : dist (z j) (p i) ∈ Icc (left p q i l (μ (i,l))) (right p i l (μ (i,l))))
    (cheap : Cheap s i l (μ (i,l)) d) :
    j ∈ group s μ d := by
  refine mem_biUnion.mpr ⟨(i,l),mem_univ _,?_⟩
  simp only [slot,if_pos cheap]
  exact mem_filter.mpr ⟨mem_univ _,pos⟩

theorem one (s : Sample p q 0 z) {M : ℕ} (seen : Seen p q i l M d) :
    Cheap s i l M d := by
  obtain ⟨f,eq,test⟩ := seen
  apply ENat.coe_le_coe.mp
  apply (counts s _).trans
  apply RayPruneSectionPayment.bound test _ (fun _ hx => hx.2.2)
  intro x hx
  change dist x f.c ∈ Icc (left p q i l M) (right p i l M)
  rw [eq]
  exact hx.1

theorem all (s : Sample p q 0 z) (μ : Fin n × Fin n → ℕ) (d : ℕ) :
    (group s μ d).card ≤ n^2 * (4*(6*d+2)) := by
  have bound (k) : (slot s (μ k) d k).card ≤ 4*(6*d+2) := by
    unfold slot
    split
    · exact ‹Cheap ..›
    simp
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun k _ => bound k)).trans_eq
  simp [sq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRoster
