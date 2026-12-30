import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Full
import Max.Hypotheses.PolyMax.ComplexDegree.RealCount

/-! # Restricting a full fiber to the physical sign -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics Lift

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem Full.regular (h : Full p (fun i => (q i : ℂ))) {x : Space}
    (hx : Equilibrium p q x) : Nondegenerate p q x :=
  simple_iff.mp (h.simple _ (system_physical hx))

theorem Full.regular_sign (h : Full p (fun i => (q i : ℂ))) (s : Sheet.Signs n)
    {x : Space} (hx : Equilibrium p (Sheet.charges q s) x) :
    Nondegenerate p (Sheet.charges q s) x := by
  refine signed_iff.mp (h.simple _ ?_)
  have root := system_physical hx
  rw [← charges_complex,system_sign,Function.comp_apply] at root
  exact root

/-- A real position and positive inverse distances. -/
def positiveFiber (p : Fin n → Space) (q : Fin n → ℝ) : Set (Point n) :=
  {z | system p (fun i => (q i : ℂ)) z = 0 ∧ RealPosition z ∧
    ∀ i, 0 < (z (.inr i)).re}

theorem Full.positive (h : Full p (fun i => (q i : ℂ))) :
    positiveFiber p q = physical p '' {x | Equilibrium p q x} := by
  ext z
  constructor
  · rintro ⟨root,real,pos⟩
    obtain ⟨s,x,rfl⟩ := lift_of_real root real
    have plus (i) : s i = true := by
      have hi := pos i
      cases e : s i with
      | true => rfl
      | false =>
        rw [signed_right,if_neg (by simp [e]),neg_one_mul,Complex.neg_re,
          ← Complex.ofReal_inv,Complex.ofReal_re] at hi
        exact ((neg_nonpos.mpr (by positivity)).not_gt hi).elim
    have eq : signed p s x = physical p x := by
      funext j
      cases j with
      | inl j => rfl
      | inr i => simp [plus]
    rw [eq] at root ⊢
    exact ⟨x,(simple_iff.mp (h.simple _ root)).1,rfl⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨system_physical hx,fun _ => rfl,fun i => ?_⟩
  rw [physical_right,← Complex.ofReal_inv,Complex.ofReal_re]
  exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1 i)))

theorem Full.card_positive (h : Full p (fun i => (q i : ℂ))) :
    (positiveFiber p q).encard = {x | Equilibrium p q x}.encard := by
  rw [h.positive,(physical_injective p).encard_image]

end
end Max.Hypotheses.PolyMax.ComplexDegree
