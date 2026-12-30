import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteDirect
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMatrix
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRoot

/-! # Local tests on the physical sender, receiver and starting root

The increment is the signed donor strength times the difference of
the two Coulomb kernels. The matrix alternative requires no gain test.
The witness radius, matrix and linear solution may all depend on the
start and the sender. No unseen root on the shortened array enters.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCertificate

open Electrostatics Challenge Resolution.SplitScale RaySignedPair
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteFlight JointWeakDeleteMatrix
open JointWeakDeleteDirect JointMixedReached Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n}

omit [NeZero n] in
def MatrixTest (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (x : Space) (R : ℝ) (A : Map) :=
  Base p q x R A ∧ 2 * ‖A (change (q i) x (p j) (p i))‖ < R ∧
    ∀ y, dist x y ≤ R → ∀ v,
      ‖v - A (fderiv ℝ (field p q) y v) - A (response (q i) y (p j) (p i) v)‖ ≤ 1 / 2 * ‖v‖

def Checked (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  (∃ L, Gain p q x L ∧ Aligned p q i j x L) ∨ ∃ R A, MatrixTest p q i j x R A

omit [NeZero n] in
theorem matrix {R : ℝ} {A : Map} (root : Equilibrium p q x)
    (test : MatrixTest p q i j x R A) : Guarded p q (merge q i j) x R := by
  apply JointWeakDeleteMatrix.guarded root test.1
  refine ⟨by rw [value]; exact test.2.1,?_⟩
  intro y hy v
  have a := test.2.2 y hy v
  rw [← JointWeakDeleteMerge.derivative (test.1.clear _ hy),map_sub,sub_sub_sub_cancel_right] at a
  exact a

theorem paid {L : ℕ} (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (gain : Gain p q x L) (cost : Paid p q i j x L) : Checked p q i j x :=
  Or.inl ⟨L,gain,aligned active root gain cost⟩

theorem chart (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (test : Checked p q i j x) :
    ∃ R, Guarded p q (merge q i j) x R := by
  rcases test with ⟨L,gain,small,price⟩|⟨R,A,h⟩
  · exact ⟨_,JointWeakDeleteProjected.projected active root gain small price⟩
  exact ⟨_,matrix root h⟩

theorem path (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x) (test : Checked p q i j x) :
    ∃ γ : unitInterval → Space, Continuous γ ∧ γ 0 = x ∧ ∀ t,
      (t,γ t) ∈ arc root (merge q i j) ∧ Nondegenerate p (w q (merge q i j) t) (γ t) := by
  obtain ⟨_,guard⟩ := chart active root.1 test
  obtain ⟨γ,ct,init,h⟩ := trajectory guard root
  exact ⟨γ,ct,init,fun t => (h t).2⟩

theorem survives (active : ∃ i, q i ≠ 0) (test : Checked p q i j x) :
    ¬stopsAt p q i j x := by
  rintro ⟨t,y,h,e⟩
  obtain ⟨_,guard⟩ := chart active h.1 test
  exact avoids guard ⟨t,y,h,e⟩

theorem finite (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    {x | Nondegenerate p q x ∧ Checked p q i j x}.Finite :=
  (isolated_equilibria_finite p q).1.subset
    (le_isolated _ fun _ h => mem_nondegenerate_iff.mpr h.1)

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) :
    MeasurableSet {x | Nondegenerate p q x ∧ Checked p q i j x} :=
  (finite p q i j).measurableSet

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCertificate
