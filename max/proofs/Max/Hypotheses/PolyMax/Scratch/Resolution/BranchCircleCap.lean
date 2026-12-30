import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrder
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCone

/-! # At most three roots near a circle under a detected perturbation

A nonzero moment triple yields a rate on one common real chart
and a cap of zero, one or three. The input before perturbation may
itself vary, provided infinitely many roots remain in the fixed ball.
The radius is local and need not be uniform as the three moments
approach zero. Higher variations in their common kernel remain open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCap

open Electrostatics BranchCircleInverse BranchCircleFrame BranchCircleVariation
open BranchCircleTerms BranchCircleCone BranchCircleOrder Filter Topology Set

set_option autoImplicit false
noncomputable section

def order (a b z : ℝ) : ℕ := if z = 0 then (if 21*a+8*b = 0 then 3 else 1) else 0

def signal (a b z : ℝ) : ℝ :=
  if z = 0 then (if 21*a+8*b = 0 then -28*b else -(21*a+8*b)) else -z

theorem bound (a b z : ℝ) : order a b z ≤ 3 := by
  unfold order
  split_ifs <;> decide

theorem visible {a b z : ℝ} (hit : ¬ (a = 0 ∧ b = 0 ∧ z = 0)) :
    signal a b z ≠ 0 := by
  unfold signal
  split_ifs with hz line
  · intro h
    exact hit ⟨by linarith,by linarith,hz⟩
  · exact neg_ne_zero.mpr line
  exact neg_ne_zero.mpr hz

theorem coefficient {f : ℝ → ℝ} {a b z : ℝ}
    (eq : ∀ᶠ t in 𝓝 (0:ℝ), den t*f t = numerator a b z t) :
    Coeff f (order a b z) (signal a b z) := by
  unfold order signal
  split_ifs with hz line
  · exact cubic eq hz line
  · exact linear eq hz
  exact constant eq

variable {n L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x e u : Space} {C : BranchChartLine.Param p q x e L M} (H : Chart C)
  {d : Data n}

def Detected (p : Fin n → Space) (q : Fin n → ℝ) (x e u : Space) (d : Data n) :=
  ¬ (A p q x d = 0 ∧ B p q x u d = 0 ∧ Z p q x e d = 0)

theorem rate (h : Frame p x e u) (zero : BranchCircleField.value p q x = 0)
    (hit : Detected p q x e u d) :
    let k := order (A p q x d) (B p q x u d) (Z p q x e d)
    let c := signal (A p q x d) (B p q x u d) (Z p q x e d)
    ∃ ρ > 0, Cap (p,q) x d ρ k ∧ Cone (p,q) x d ρ fun v s =>
      ∀ t ∈ Icc (-ρ) ρ, |s| * (|(k.factorial : ℝ)*c| / 2) ≤
        |iteratedDeriv k (fun t => BranchCirclePath.response H (v,t)) t| := by
  intro k c
  have eq : Coeff (variation H d) k c := coefficient ((formula H h zero).mono fun _ ht => ht d)
  have pos : 0 < |(k.factorial:ℝ)*c| :=
    abs_pos.mpr (mul_ne_zero (by positivity) (visible hit))
  apply uniform H (by positivity)
  rw [eq.2]
  linarith

include C in
theorem obstruction (h : Frame p x e u) (zero : BranchCircleField.value p q x = 0)
    (crowded : ∀ ρ > 0, ¬ Cap (p,q) x d ρ 3) :
    A p q x d = 0 ∧ B p q x u d = 0 ∧ Z p q x e d = 0 := by
  by_contra bad
  obtain ⟨H⟩ := exists_chart C
  obtain ⟨ρ,rp,cap,_⟩ := rate H h zero (d := d) bad
  apply crowded ρ rp
  intro b hb many v hv s nz hs
  exact (cap b hb many v hv s nz hs).trans (Nat.cast_le.mpr (bound ..))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCap
