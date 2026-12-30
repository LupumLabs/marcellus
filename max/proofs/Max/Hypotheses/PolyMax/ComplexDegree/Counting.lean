import Max.Hypotheses.PolyMax.ComplexDegree.Exact
import Max.Hypotheses.PolyMax.ComplexDegree.Transfer
import Max.Hypotheses.PolyMax.ComplexDegree.RealCount
import Max.Hypotheses.PolyMax.ComplexDegree.Contrast

/-! # The exact simple degree as a real Coulomb budget -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Electrostatics

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- Specializing either sites or strengths can only lower the simple count. -/
theorem universal (p : Fin n → Space) : Bounded (Lift.system p) (degree n) :=
  transfer (fun _ gp => bounded gp) p

/-- One may include singular isolated roots and zero charges off the anchor. -/
theorem mean (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    8 * (∑ s : Sheet.Signs n, (isolatedLocus p (Sheet.charges q s)).ncard) ≤
      2^n * (n-1) * (9 * (n-1) * (n-2) + 16) :=
  (Nat.mul_le_mul_left 8 (all_signs universal hp j hq)).trans_eq (degree_eq n)

/-- A single signing and its global reversal have equal counts. -/
theorem worst (hp : Function.Injective p) (j : Fin n) (hq : q j ≠ 0) :
    16 * (isolatedLocus p q).ncard ≤ 2^n * (n-1) * (9 * (n-1) * (n-2) + 16) := by
  rw [show 16 = 8 * 2 by decide,mul_assoc]
  exact (Nat.mul_le_mul_left 8 (twice universal hp j hq)).trans_eq (degree_eq n)

/-- All signings count separately, including a signing and its negative. -/
theorem real_uniform {a : Fin n → ℕ} {k : ℕ}
    (reg : ∀ w : Fin n → ℝ, (∀ i, |w i| = a i) →
      {x | Equilibrium p w x}.encard = k ∧
      ∀ x, Equilibrium p w x → Nondegenerate p w x) :
    (realFiber p (fun i => (a i : ℝ))).ncard = 2^n * k := by
  let q : Fin n → ℝ := fun i => a i
  have card (s : Sheet.Signs n) : {x | Nondegenerate p (Sheet.charges q s) x}.ncard = k := by
    obtain ⟨num,all⟩ := reg (Sheet.charges q s) (fun i => by
      cases e : s i <;> simp [Sheet.charges,Sheet.polarity,e,q])
    have eq : {x | Nondegenerate p (Sheet.charges q s) x} =
        {x | Equilibrium p (Sheet.charges q s) x} :=
      Set.ext fun x => ⟨fun h => h.1,all x⟩
    rw [eq,Set.ncard_def,num,ENat.toNat_coe]
  rw [real_count]
  change ∑ s : Sheet.Signs n, {x | Nondegenerate p (Sheet.charges q s) x}.ncard = _
  simp [card,Sheet.Signs]

/-- At these integer strengths every signing contributes exactly n−1
real positions, even though the simple complex count attains the full degree. -/
theorem exact_contrast (gp : General p) (o : Fin n) (L : ℕ) :
    ∃ a : Fin n → ℕ, L ≤ a o ∧ (∀ i, 0 < a i) ∧
      ((universal p).fiber (fun i => (a i : ℂ))).card = degree n ∧
      (realFiber p (fun i => (a i : ℝ))).ncard = 2^n * (n-1) ∧
      ∀ w : Fin n → ℝ, (∀ i, |w i| = a i) →
        {x | Equilibrium p w x}.encard = ((n-1:ℕ) : ℕ∞) ∧
        ∀ x, Equilibrium p w x → Nondegenerate p w x := by
  obtain ⟨a,le,pos,good,_,reg⟩ := contrast gp.injective o (universal p) L
  exact ⟨a,le,pos,generic_eq gp _ good,real_uniform reg,reg⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
