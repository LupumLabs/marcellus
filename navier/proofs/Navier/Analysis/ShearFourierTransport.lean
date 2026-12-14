import Navier.Analysis.ShearFourierFormSpace
import Navier.Analysis.ShearFourierTransportSum

/-!
# The convection form on the full real Fourier domain

The two independent wave numbers range over the whole three-dimensional
lattice. Absolute convergence justifies both orders of summation. Reality
and solenoidality of the first slot give skew symmetry in the other two.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

def transportTerm (x y z : Form) (l m : Wave) : ℂ :=
  ⟪z.val (l + m), (-Complex.I * pair (waveFreq m) (x.val l)) • y.val m⟫_ℂ

private theorem shifted_sum (x : Form) :
    Summable fun l => (1 + weight l) * ‖x.val l‖^2 := by
  simp_rw [add_mul, one_mul]
  exact (form_energy x).add (form_diss x)

theorem transport_absolute (x y z : Form) :
    Summable (fun r : Wave × Wave => ‖transportTerm x y z r.1 r.2‖) := by
  have hb : Summable fun m => (‖waveFreq m‖ * ‖y.val m‖)^2 := by
    simp_rw [mul_pow, waveFreq_norm, Real.sq_sqrt (weight_nonneg _)]
    exact form_diss y
  have hs := transport_product (fun l => ‖x.val l‖) (fun m => ‖waveFreq m‖ * ‖y.val m‖)
    (fun k => ‖z.val k‖) (shifted_sum x) hb (shifted_sum z) (by intros; positivity)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨l,m⟩
  unfold transportTerm
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pair_le _ _) (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  ring

theorem transport_summable (x y z : Form) :
    Summable (Function.uncurry (transportTerm x y z)) :=
  (transport_absolute x y z).of_norm

theorem waveFreq_pair (l : Wave) (u : Vec) :
    pair (waveFreq l) u = ⟪waveFreq l, u⟫_ℂ := by
  rw [pair_comm, PiLp.inner_apply]
  simp [pair, RCLike.inner_apply, waveFreq, Fin.sum_univ_three, Matrix.cons_val_two]

theorem waveFreq_add (l m : Wave) : waveFreq (l + m) = waveFreq l + waveFreq m := by
  ext i
  fin_cases i <;> simp [waveFreq]

theorem transportTerm_skew (x y z : Form) (l m : Wave) :
    transportTerm x z y (-l) (l + m) = -conj (transportTerm x y z l m) := by
  have h (k : Wave) : reflect (waveFreq k) = waveFreq k := by
    ext i
    fin_cases i <;> simp [reflect_apply, waveFreq]
  have hp : pair (waveFreq (l + m)) (x.val (-l)) = conj (pair (waveFreq m) (x.val l)) := by
    rw [← form_real, ← h (l + m), ← reflect_pair, waveFreq_add, pair_add_left,
      waveFreq_pair l, form_div, zero_add, Complex.star_def]
  rw [transportTerm, transportTerm, neg_add_cancel_left, hp, inner_smul_right, inner_smul_right,
    map_mul, inner_conj_symm]
  simp

private def total (x y z : Form) : ℝ :=
  (∑' r, Function.uncurry (transportTerm x y z) r).re / 2

private theorem total_add {x y z x' y' z' a b c : Form}
    (h : ∀ l m, transportTerm a b c l m = transportTerm x y z l m + transportTerm x' y' z' l m) :
    total a b c = total x y z + total x' y' z' := by
  unfold total
  have e : Function.uncurry (transportTerm a b c) = fun r =>
      Function.uncurry (transportTerm x y z) r + Function.uncurry (transportTerm x' y' z') r :=
    funext fun _ => h _ _
  rw [e, (transport_summable x y z).tsum_add (transport_summable x' y' z'),
    Complex.add_re, add_div]

private theorem total_smul {x y z a b c : Form} {r : ℝ}
    (h : ∀ l m, transportTerm a b c l m = (r : ℂ) * transportTerm x y z l m) :
    total a b c = r • total x y z := by
  unfold total
  have e : Function.uncurry (transportTerm a b c) = fun p =>
      (r : ℂ) * Function.uncurry (transportTerm x y z) p := funext fun _ => h _ _
  rw [e, (transport_summable x y z).tsum_mul_left]
  simp [mul_div_assoc]

private def last (x y : Form) : Form →ₗ[ℝ] ℝ where
  toFun z := total x y z
  map_add' z w := by
    apply total_add
    intro l m
    simp [transportTerm, inner_add_left, add_comm]
  map_smul' r z := by
    apply total_smul
    intro l m
    simp [transportTerm, ← Complex.coe_smul, inner_smul_left]

/-- The physical `-(x · ∇)y` pairing, normalized by half the signed sum. -/
def transport : Form →ₗ[ℝ] Form →ₗ[ℝ] Form →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ last
    (by
      intro x w y
      apply LinearMap.ext
      intro z
      change total (x + w) y z = total x y z + total w y z
      apply total_add
      intro l m
      simp [transportTerm, pair_add_right, mul_add, add_smul, inner_add_right])
    (by
      intro r x y
      apply LinearMap.ext
      intro z
      change total (r • x) y z = r • total x y z
      apply total_smul
      intro l m
      simp [transportTerm, ← Complex.coe_smul, pair_smul_right, inner_smul_right, mul_left_comm,
        mul_assoc])
    (by
      intro x y w
      apply LinearMap.ext
      intro z
      change total x (y + w) z = total x y z + total x w z
      apply total_add
      intro l m
      simp [transportTerm, smul_add, inner_add_right])
    (by
      intro r x y
      apply LinearMap.ext
      intro z
      change total x (r • y) z = r • total x y z
      apply total_smul
      intro l m
      simp [transportTerm, ← Complex.coe_smul, inner_smul_right, mul_left_comm])

theorem transport_sum (x y z : Form) :
    transport x y z = (∑' l, ∑' m, transportTerm x y z l m).re / 2 := by
  change total x y z = _
  rw [total, (transport_summable x y z).tsum_prod]
  rfl

theorem transport_sum_swap (x y z : Form) :
    transport x y z = (∑' m, ∑' l, transportTerm x y z l m).re / 2 := by
  rw [transport_sum, (transport_summable x y z).tsum_comm]

theorem transport_skew (x y z : Form) : transport x y z = -transport x z y := by
  let e : Wave × Wave ≃ Wave × Wave :=
    Equiv.prodShear (Equiv.neg Wave) (fun l => Equiv.addLeft l)
  change total x y z = -total x z y
  unfold total
  rw [← e.tsum_eq (Function.uncurry (transportTerm x z y))]
  have he : (fun r => Function.uncurry (transportTerm x z y) (e r)) =
      fun r => -conj (Function.uncurry (transportTerm x y z) r) :=
    funext fun r => transportTerm_skew x y z r.1 r.2
  rw [he, tsum_neg]
  simp [← Complex.conj_tsum, neg_div]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_absolute' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_absolute

/-- info: 'Navier.Shear.Nonlinear.Fourier.transportTerm_skew' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transportTerm_skew

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_sum

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_sum_swap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_sum_swap

/-- info: 'Navier.Shear.Nonlinear.Fourier.transport_skew' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.transport_skew
