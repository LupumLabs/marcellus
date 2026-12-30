import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSymmetry
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetExpansion

/-! # The harmonic scalar primitive of every physical vector coefficient

The primitive is ⟨x,Pₖ(x)⟩/(k+1), with Pₖ the Taylor polynomial of
the field. Its gradient is Pₖ with no sign reversal. Curl and divergence
give the polynomial identities needed for the real section test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrimitive

open MvPolynomial Finset BranchFormShear BranchFormGaussian BranchJetTensor
open BranchJetExpansion BranchJetSymmetry

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {r : ℝ}

def form (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) : Form :=
  C ((k:ℝ)+1)⁻¹ * ∑ i, X i * jet p q c r k i

theorem homogeneous (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (r : ℝ) (k : ℕ) :
    (form p q c r k).IsHomogeneous (k+1) := by
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.sum
  intro i _
  rw [Nat.add_comm k]
  exact (isHomogeneous_X ℝ i).mul (jet_form ..)

theorem gradient (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ) (hk : 0 < k) (j : Fin 3) :
    pderiv j (form p q c r k) = jet p q c r k j := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let D := jet p q c r (l+1)
  have swap (i : Fin 3) : pderiv j (D i) = pderiv i (D j) := symmetric off q r l i j
  have eq : pderiv j (∑ i, X i * D i) = C (↑(l+1:ℕ)+1:ℝ) * D j := by
    rw [map_sum]
    simp only [pderiv_mul,swap,sum_add_distrib]
    have euler : ∑ i, X i * pderiv i (D j) = (l+1) • D j :=
      (jet_form p q c r (l+1) j).sum_X_mul_pderiv
    have same : ∑ i, pderiv j (X i) * D i = D j := by
      simp [pderiv_X,Pi.single_apply,ite_mul]
    rw [euler,same,nsmul_eq_mul,map_add,map_one,map_natCast,add_mul,one_mul,add_comm]
  rw [form,pderiv_mul,pderiv_C,zero_mul,zero_add,eq,← mul_assoc,← map_mul,
    inv_mul_cancel₀ (by positivity),map_one,one_mul]

theorem harmonic (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (r : ℝ) (hk : 0 < k) :
    Harmonic (form p q c r k) := by
  unfold Harmonic lap
  simp_rw [gradient off q r hk]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact divergence off q r l

theorem free (off : ∀ i, c ≠ p i) (hk : 0 < k)
    (active : ∃ j, jet p q c r k j ≠ 0) : Squarefree (form p q c r k) := by
  apply BranchFormSquarefree.squarefree (homogeneous ..) (harmonic off q r hk)
  obtain ⟨j,nz⟩ := active
  intro h
  exact nz (by rw [← gradient off q r hk j,h,map_zero])

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrimitive
