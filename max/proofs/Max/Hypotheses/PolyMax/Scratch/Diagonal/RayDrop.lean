import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCapacity
import Mathlib.Combinatorics.Pigeonhole

/-! # Count distinct reachable transverse positions

Debit a start exceptionally only if it reaches a singularity but no
transverse one. Each remaining lost start can be assigned to a reachable
transverse position. No position is assigned more than twice, regardless
of how many unrelated branches or other positions occur at the same level.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrop

open Electrostatics Level LevelPeak RayChart RayEnd RayCount RayZero
open RayTransverse RayCapacity Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {z : Fin m → Space} {w : Fin k → Space} {c x : Space}

def assigned (v : unitInterval → Space) (c : Space) (s : Sample p q (v 0) z) (j : Fin m) :=
  ∃ x, Transverse p q c x ∧ ∃ t, Reaches (starts v s j) t x

def exceptions (v : unitInterval → Space) (c : Space) (s : Sample p q (v 0) z) :=
  (events v s).filter fun j => ¬assigned v c s j

def Position (v : unitInterval → Space) (c : Space) (s : Sample p q (v 0) z) (x : Space) :=
  Transverse p q c x ∧ ∃ j t, Reaches (starts v s j) t x

theorem selects (h : Line v c) (s : Sample p q (v 0) z) :
    ∃ P : Finset Space, (events v s).card ≤ 2 * P.card + (exceptions v c s).card ∧
      ∀ x ∈ P, Position v c s x := by
  let D := (events v s).filter (assigned v c s)
  choose! f trans hit using fun j (hj : j ∈ D) => (mem_filter.mp hj).2
  let P := D.image f
  have cover (j) (hj : j ∈ D) : f j ∈ P := mem_image_of_mem f hj
  have le : D.card ≤ P.card * 2 := by
    by_contra! bad
    obtain ⟨x,hx,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to cover bad
    let T := D.filter fun j => f j = x
    have val (j : T) : j.val ∈ D ∧ f j.val = x := mem_filter.mp j.property
    have tx : Transverse p q c x := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact trans j hj
    have inj : Function.Injective (fun j : T => starts v s j) := by
      intro j l eq
      exact Subtype.ext (s.inj (congrArg point eq))
    have all (j : T) : ∃ t, Reaches (starts v s j) t x := by
      rw [← (val j).2]
      exact hit _ (val j).1
    have bound := two h tx _ inj (fun _ => rfl) all
    rw [Fintype.card_coe] at bound
    exact large.not_ge bound
  have sum : D.card + (exceptions v c s).card = (events v s).card :=
    card_filter_add_card_filter_not _
  refine ⟨P,by omega,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨trans j hj,j,hit j hj⟩

theorem count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Line v c) (live : ∀ t, 0 < t → v t ≠ 0)
    (s : Sample p q (v 0) z) (e : Exact p q (v 1) w) :
    ∃ P : Finset Space, m ≤ k + 2 * P.card + (exceptions v c s).card ∧
      ∀ x ∈ P, Position v c s x := by
  have le := RayZero.count hp hq h.cont live s e
  obtain ⟨P,bd,hit⟩ := selects h s
  exact ⟨P,by omega,hit⟩

theorem clean (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Line v c) (live : ∀ t, 0 < t → v t ≠ 0)
    (s : Sample p q (v 0) z) (e : Exact p q (v 1) w)
    (ok : ∀ j t x, Reaches (starts v s j) t x → Transverse p q c x) :
    ∃ P : Finset Space, m ≤ k + 2 * P.card ∧ ∀ x ∈ P, Position v c s x := by
  obtain ⟨P,le,hit⟩ := count hp hq h live s e
  have emp : exceptions v c s = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨mem,bad⟩ := mem_filter.mp hj
    obtain ⟨t,x,hx⟩ := (mem_filter.mp mem).2
    exact bad ⟨x,ok j t x hx,t,hx⟩
  exact ⟨P,by simpa [emp] using le,hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDrop
