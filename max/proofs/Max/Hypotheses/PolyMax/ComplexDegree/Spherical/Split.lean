import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Capture
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Split

/-! # The spherical trace split by real position -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Spherical

open Filter Topology Finset Annulus ComplexRoots
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Lift Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def realMass (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset (Fin n)) (y : Space) :=
  ∑ z ∈ Angular.realLifts p q, (kernel p s y z).re

/-- Only the sum of real parts across the entire nonreal set matters. -/
def nonrealMass (p : Fin n → Space) (q : Fin n → ℝ) (s : Finset (Fin n)) (y : Space) :=
  ∑ z ∈ (universal p).fiber (fun i => (q i : ℂ)) with ¬ RealPosition z, (kernel p s y z).re

theorem split (gp : General p) (four : 4 ≤ n) (hq : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) (s : Finset (Fin n)) (y : Space) :
    8 * (realMass p q s y + nonrealMass p q s y) =
      2^(n-s.card) * ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  have ha := Moments.full_mem gp (universal p) full (fun i => Complex.ofReal_ne_zero.mpr (hq i))
  exact Angular.split_of_total p q s _ (kernel_total gp four ha s y)

theorem witness (hp : Function.Injective p) (full : Full p (fun i => (q i : ℂ)))
    (s : Finset (Fin n)) (o : Fin n) (pos : 0 < (positiveFiber p q).ncard) :
    ∃ y, Equilibrium p q y ∧
      ((positiveFiber p q).ncard : ℝ) ≤ cost s.card * realMass p q s y := by
  refine Angular.witness_of_capture full (fun y z => (kernel p s y z).re) (cost s.card)
    ?_ (fun off => exists_center hp off s o) pos
  intro y eq z hz
  obtain ⟨root,real⟩ := Angular.mem_realLifts.mp hz
  obtain ⟨v,pos,_,ev⟩ := real_range root.root real s eq.1
  rwa [ev,Complex.ofReal_re]

end
end Max.Hypotheses.PolyMax.ComplexDegree.Spherical
