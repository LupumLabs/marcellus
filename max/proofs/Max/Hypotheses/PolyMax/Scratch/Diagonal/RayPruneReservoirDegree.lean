import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirShort
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteIndex
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClaim

/-! # Keeping all selected roots on one shortened configuration

A single regular perturbation suffices. Each original root contributes
degree one in absolute value inside its own open ball. A surviving zero
in that ball is strictly closer to this root than to any other original
equilibrium. No assumptions are required on unselected old roots.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirDegree

open Electrostatics Conditioned Resolution.SplitScale JointWeakDeleteRegion
open JointWeakDeleteIndex JointWeakDeleteClaim Metric Index Filter

set_option autoImplicit false
noncomputable section

variable {n m k L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {P : Fin m → Space} {Q : Fin m → ℝ} {x : Space}

theorem original (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (gain : Gain p q x L) (y : Space) :
    y ∈ ({x} : Finset Space) ↔ y ∈ ball x (reach p x L) ∧ field p q y = 0 := by
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨mem_ball_self (reach_pos root.1 L),root.2⟩
  rintro ⟨h,eq⟩
  have close := mem_ball.mp h
  rw [dist_comm] at close
  exact (JointWeakDeleteGain.same active root gain (by
    linarith only [close,reach_pos root.1 L]) eq).symm

theorem one (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (ok : Regular P Q)
    (h : Region p q P Q (ball x (reach p x L))) :
    ∃ y, Nondegenerate P Q y ∧ Owns p q x y := by
  let V := ball x (reach p x L)
  have e := degree h (original active root.1 gain) (zeros ok h.after)
    (by simpa using root) (regular ok V)
  have live : (part P Q V).Nonempty := by
    by_contra! none
    rw [show ball x (reach p x L) = V from rfl,signed,signed,none,
      Finset.sum_empty,Finset.sum_singleton] at e
    have nz := (det_ne_iff_bijective _).mpr root.2
    rcases nz.lt_or_gt with neg|pos
    · simp [orientation,neg,neg.not_gt] at e
    simp [orientation,pos,pos.not_gt] at e
  obtain ⟨y,hy⟩ := live
  have close := mem_ball.mp ((mem ok).mp hy).1
  rw [dist_comm] at close
  exact ⟨y,regular ok V _ hy,inside active root.1 gain close.le⟩

theorem joint (active : ∃ i, q i ≠ 0) (hm : 0 < m)
    {z : Fin k → Space} (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) {L : Fin k → ℕ}
    (gain : ∀ i, Gain p q (z i) (L i))
    (h : ∀ i, Region p q P Q (ball (z i) (reach p (z i) (L i)))) :
    ∃ᶠ B in nhds (P,Q), ∃ y : Fin k → Space, Function.Injective y ∧
      ∀ i, Nondegenerate B.1 B.2 (y i) ∧ Owns p q (z i) (y i) := by
  apply (JointWeakDeleteStable.joint (A := (P,Q)) hm h).mono
  intro B hb
  choose y ok own using fun i => one active (reg i) (gain i) hb.1.good.regular (hb.2 i)
  refine ⟨y,?_,fun i => ⟨ok i,own i⟩⟩
  intro i j eq
  exact inj (unique (reg i).1 (reg j).1 (own i) (by rw [eq]; exact own j))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirDegree
