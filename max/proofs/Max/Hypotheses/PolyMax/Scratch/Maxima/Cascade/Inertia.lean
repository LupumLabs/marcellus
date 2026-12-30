import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Coordinates
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Reading the orientation as a Hessian signature

The Hessian is minus the field derivative. At an equilibrium the
derivative is symmetric with trace zero. A negative determinant is
equivalent to two strictly negative and one strictly positive eigenvalue
of the actual second derivative, counted with multiplicity.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Inertia

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Frame
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- An orthonormal eigenbasis for the Hessian of f with signs −,−,+. -/
def IndexTwo (f : Space → ℝ) (x : Space) : Prop :=
  ∃ (E : OrthonormalBasis (Fin 3) ℝ Space) (d : Fin 3 → ℝ),
    d 0 < 0 ∧ d 1 < 0 ∧ 0 < d 2 ∧
      ∀ i z, iteratedFDeriv ℝ 2 f x ![E i,z] = d i * ⟪E i,z⟫

private theorem axes (E : OrthonormalBasis (Fin 3) ℝ Space) : Axes (E 0) (E 1) (E 2) :=
  ⟨E.orthonormal.1 _,E.orthonormal.1 _,E.orthonormal.1 _,
    E.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
    E.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
    E.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)⟩

theorem orientation (away : ∀ i, x ≠ p i) :
    (linear p q x).det < 0 ↔ IndexTwo (potential q p) x := by
  constructor
  · intro neg
    let L := linear p q x
    have sym : L.toLinearMap.IsSymmetric := symmetric_fderiv_field away q
    have dim : Module.finrank ℝ Space = 3 := by simp [Space]
    let E := sym.eigenvectorBasis dim
    let d := sym.eigenvalues dim
    have eigen (i : Fin 3) : L (E i) = d i • E i := sym.apply_eigenvectorBasis dim i
    obtain ⟨prod,tr⟩ := (axes E).diagonal (eigen 0) (eigen 1) (eigen 2)
    have sum : d 0 + d 1 + d 2 = 0 := tr.symm.trans (trace_fderiv_field away q)
    have sign : d 0 * d 1 * d 2 < 0 := prod.symm.trans_lt neg
    have order : Antitone d := sym.eigenvalues_antitone dim
    have lt := order (show (0 : Fin 3) ≤ 1 by decide)
    have rt := order (show (1 : Fin 3) ≤ 2 by decide)
    have a : 0 ≤ d 0 := by linarith
    have b : d 2 ≤ 0 := by linarith
    have c : 0 < d 0 * d 1 := pos_of_mul_neg_left sign b
    have m : 0 < d 1 := pos_of_mul_pos_right c a
    have last := neg_of_mul_neg_right sign c.le
    refine ⟨E,-d,neg_neg_of_pos (m.trans_le lt),neg_neg_of_pos m,neg_pos.mpr last,?_⟩
    intro i z
    rw [hessian_apply away]
    change -⟪L (E i),z⟫ = -d i * ⟪E i,z⟫
    rw [eigen,real_inner_smul_left,neg_mul]
  rintro ⟨E,d,a,b,c,h⟩
  have eigen (i : Fin 3) : linear p q x (E i) = (-d i) • E i := by
    apply ext_inner_right ℝ
    intro z
    have form := h i z
    rw [hessian_apply away] at form
    rw [real_inner_smul_left,neg_mul,linear]
    exact neg_eq_iff_eq_neg.mp form
  rw [((axes E).diagonal (eigen 0) (eigen 1) (eigen 2)).1]
  exact mul_neg_of_pos_of_neg (mul_pos (neg_pos.mpr a) (neg_pos.mpr b)) (neg_neg_of_pos c)

theorem crest_iff : Crest p q x ↔
    Equilibrium p q x ∧ mass p q x ≤ 0 ∧ IndexTwo (potential q p) x := by
  constructor
  · rintro ⟨⟨root,low⟩,d⟩
    exact ⟨mem_iff.mp root,low,(orientation (mem_iff.mp root).1).mp d⟩
  rintro ⟨root,low,d⟩
  exact ⟨⟨mem_iff.mpr root,low⟩,(orientation root.1).mpr d⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Inertia
