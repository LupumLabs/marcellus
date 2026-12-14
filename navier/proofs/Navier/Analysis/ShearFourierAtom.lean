import Navier.Analysis.ShearFourierEmbed
import Navier.Analysis.ShearFourierTransport
import Navier.Analysis.ShearFourierStress

/-!
# Full transport against a plane test and its real atoms

Skew symmetry transfers the derivative to the test field. The resulting
stress retains every streamwise frequency of the three-dimensional
velocity. For a single atom the two reflected rows have equal real parts.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {T : ℝ}

theorem transport_test (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) :
    transport x x (insert s y) = stress x.val y.val s := by
  have hi : Function.Injective (fun k : K => ((0, k) : Wave)) :=
    fun _ _ h => congrArg Prod.snd h
  have hz : Function.support (fun m => ∑' l, transportTerm x (insert s y) x l m) ⊆
      range (fun k : K => ((0, k) : Wave)) := by
    intro m hm
    by_cases h : m.1 = 0
    · exact ⟨m.2, Prod.ext h.symm rfl⟩
    exact False.elim (hm (by simp [transportTerm, insert_apply, h]))
  have he (k : K) (l : Wave) :
      transportTerm x (insert s y) x l (0, k) = -stressTerm x.val y.val s k l := by
    simp [transportTerm, insert_apply, waveFreq_plane, stressTerm]
  rw [transport_skew, transport_sum_swap, ← hi.tsum_eq hz]
  simp only [he, tsum_neg, Complex.neg_re, stress, neg_div, neg_neg]

private theorem stress_neg (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) (k : K) :
    (∑' l, stressTerm x.val y.val s (-k) l) = conj (∑' l, stressTerm x.val y.val s k l) := by
  have hy : Hermitian y.val := y.property.1
  have eq (l : Wave) : stressTerm x.val y.val s (-k) (-l) =
      conj (stressTerm x.val y.val s k l) := by
    have h : -l + (0, -k) = -(l + (0, k)) := by simp [add_comm]
    have hf : freq (-k) = -freq k := by ext i; fin_cases i <;> simp [freq]
    rw [stressTerm, stressTerm, h, ← form_real, ← form_real, ← hy.coeff_apply,
      ← Complex.star_def, ← reflect_inner_complex, reflect_smul, star_mul', reflect_pair,
      reflect_freq, hf, pair_neg]
    simp
  rw [← (Equiv.neg Wave).tsum_eq (stressTerm x.val y.val s (-k)), Complex.conj_tsum]
  exact tsum_congr eq

private theorem transport_row (x z : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) (k : K)
    (hk : z.val (0, k) = (1 / 2 : ℝ) • coeff k y.val s) :
    (∑' l, transportTerm x z x l (0, k)) =
      (-1 / 2 : ℂ) * ∑' l, stressTerm x.val y.val s k l := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro l
  rw [transportTerm, stressTerm, hk, waveFreq_plane, inner_smul_right,
    inner_smul_right, ← Complex.coe_smul, inner_smul_right]
  push_cast
  ring

theorem transport_atom (x : Form) (y : Trajectory T) (s : Icc (0 : ℝ) T) (k : K) :
    transport x x (atom k (coeff k y.val s)) = (∑' l, stressTerm x.val y.val s k l).re / 2 := by
  by_cases hk : k = 0
  · subst k
    have hzero : coeff 0 y.val s = 0 := by
      simpa using (Transverse.coeff_apply y.property.2 0 s).symm
    simp [stressTerm, hzero]
  have hne : k ≠ -k := by
    intro h
    apply hk
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_neg, Prod.snd_neg] at h₁ h₂
    exact Prod.ext (by change k.1 = 0; omega) (by change k.2 = 0; omega)
  let z := atom k (coeff k y.val s)
  have hy : Hermitian y.val := y.property.1
  have ht : Transverse y.val := y.property.2
  have hp : z.val (0, k) = (1 / 2 : ℝ) • coeff k y.val s := by
    simp [z, atom_apply, ht.coeff_apply, hne]
  have hm : z.val (0, -k) = (1 / 2 : ℝ) • coeff (-k) y.val s := by
    simp [z, atom_apply, ht.coeff_apply, hy.coeff_apply, Ne.symm hne]
  rw [transport_skew, transport_sum_swap, tsum_eq_sum (s := {(0, k), (0, -k)})]
  · rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
      transport_row x z y s k hp, transport_row x z y s (-k) hm, stress_neg]
    simp [Complex.mul_re]
    ring
  · intro m hm'
    simp at hm'
    simp [transportTerm, atom_apply, hm']

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_test

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_atom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_atom
