import Max.Hypotheses.PolyMax.ComplexDegree.Frame.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Counting independent complex radicals over the labels -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

open Polynomial

theorem card_roots {k : ℕ} (pos : 0 < k) {a : ℂ} (nz : a ≠ 0) :
    (nthRootsFinset k a).card = k := by
  classical
  have h := Complex.isPrimitiveRoot_exp k pos.ne'
  rw [nthRootsFinset_def, Multiset.toFinset_card_of_nodup (h.nthRoots_nodup nz),
    h.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq a pos)]

/-- Each label in the selected set contributes a `k`-th root, the
remaining labels each contribute a square root. -/
theorem power_choices {n k : ℕ} (s : Finset (Fin n)) (pos : 0 < k)
    {a : Fin n → ℂ} (nz : ∀ i, a i ≠ 0) :
    ∃ F : Finset (Fin n → ℂ), F.card = k^s.card * 2^(n-s.card) ∧
      ∀ y, y ∈ F ↔ ∀ i, y i ^ (if i ∈ s then k else 2) = a i := by
  classical
  let d (i : Fin n) := if i ∈ s then k else 2
  have hp (i) : 0 < d i := by unfold d; split <;> omega
  refine ⟨Fintype.piFinset (fun i => nthRootsFinset (d i) (a i)), ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    simp_rw [fun i => card_roots (hp i) (nz i)]
    rw [← Finset.prod_mul_prod_compl s d]
    have l : ∏ i ∈ s, d i = ∏ _i ∈ s, k :=
      Finset.prod_congr rfl fun i hi => if_pos hi
    have r : ∏ i ∈ sᶜ, d i = ∏ _i ∈ sᶜ, 2 :=
      Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_compl.mp hi)
    rw [l, r, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  intro y
  simp only [Fintype.mem_piFinset, mem_nthRootsFinset (hp _)]
  rfl

end
end Max.Hypotheses.PolyMax.ComplexDegree
