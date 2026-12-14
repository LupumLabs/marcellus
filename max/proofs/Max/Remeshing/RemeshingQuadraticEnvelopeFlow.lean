import Max.Remeshing.RemeshingQuadraticEnvelope
import Max.Remeshing.RemeshingQuadraticEnvelopeFlowData
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # A short-flow obstruction for the quadratic projector envelope

In Instance B the identity payoff strictly wins at the rational witness. Its
derivative along the actual second flow at zero is positive. This gives a
violation of descent for every sufficiently small positive duration.
-/

namespace Max.RemeshingQuadraticEnvelope.Flow

set_option autoImplicit false

open FlowData Filter Matrix Set
open scoped BigOperators Matrix Matrix.Norms.Operator Topology

noncomputable section

section Evolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix exponential of the constant generator `-L`, acting on the state. -/
def transition (L : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  NormedSpace.exp ((-t) • L) *ᵥ x

@[simp] theorem transition_zero (L : Matrix ι ι ℝ) (x : ι → ℝ) : transition L 0 x = x := by
  simp [transition]

theorem transition_add (L : Matrix ι ι ℝ) (s t : ℝ) (x : ι → ℝ) :
    transition L (s + t) x = transition L s (transition L t x) := by
  simp only [transition, neg_add, add_smul]
  rw [Matrix.exp_add_of_commute _ _ (((Commute.refl L).smul_left (-s)).smul_right (-t)),
    Matrix.mulVec_mulVec]

private def applyTo (x : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A *ᵥ x
      map_add' := fun A C => Matrix.add_mulVec A C x
      map_smul' := fun r A => Matrix.smul_mulVec r A x }

theorem transition_hasDerivAt (L : Matrix ι ι ℝ) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => transition L s x) (-(L *ᵥ transition L t x)) t := by
  have he := hasDerivAt_exp_smul_const' (-L) t
  have h := (applyTo x).hasFDerivAt.comp_hasDerivAt t he
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -L) *ᵥ x)
    ((-L * NormedSpace.exp (t • -L)) *ᵥ x) t at h
  simpa only [transition, neg_smul, smul_neg,
    ← Matrix.mulVec_mulVec, Matrix.neg_mulVec] using h

end Evolution

section PayoffDerivative

variable {ι : Type*} [Fintype ι]

private theorem matrix_hasDerivAt (A : Matrix ι ι ℝ) {v : ℝ → ι → ℝ} {dv : ι → ℝ} {t : ℝ}
    (hv : HasDerivAt v dv t) : HasDerivAt (fun s => A *ᵥ v s) (A *ᵥ dv) t :=
  hasDerivAt_pi.mpr (fun i => HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hasDerivAt_pi.mp hv j).const_mul (A i j)))

private theorem dot_hasDerivAt {v w : ℝ → ι → ℝ} {dv dw : ι → ℝ} {t : ℝ}
    (hv : HasDerivAt v dv t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => v s ⬝ᵥ w s) (dv ⬝ᵥ w t + v t ⬝ᵥ dw) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hasDerivAt_pi.mp hv i).mul (hasDerivAt_pi.mp hw i)))

/-- Differentiate a quadratic payoff with its multiplier held fixed. -/
theorem quadratic_payoff_hasDerivAt (gram : Matrix ι ι ℝ) (load : ι → ℝ) (lam : ℝ)
    {v : ℝ → ι → ℝ} {dv : ι → ℝ} {t : ℝ} (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => v s ⬝ᵥ (gram *ᵥ v s) + 2 * lam * (load ⬝ᵥ v s))
      (dv ⬝ᵥ (gram *ᵥ v t) + v t ⬝ᵥ (gram *ᵥ dv) + 2 * lam * (load ⬝ᵥ dv)) t := by
  have hq := dot_hasDerivAt hv (matrix_hasDerivAt gram hv)
  have hf := dot_hasDerivAt (hasDerivAt_const t load) hv
  simpa only [zero_dotProduct, zero_add] using hq.fun_add (hf.const_mul (2 * lam))

end PayoffDerivative

/-- The plus-sign payoff at the anchor, with the read multiplier held fixed. -/
def payoff (x : Vec) (lam : ℝ) : ℝ := x ⬝ᵥ (G *ᵥ x) + 2 * lam * (f ⬝ᵥ x)

theorem payoff_hasDerivAt (lam : ℝ) {v : ℝ → Vec} {dv : Vec} {t : ℝ}
    (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => payoff (v s) lam)
      (dv ⬝ᵥ (G *ᵥ v t) + v t ⬝ᵥ (G *ᵥ dv) + 2 * lam * (f ⬝ᵥ dv)) t :=
  quadratic_payoff_hasDerivAt G f lam hv

private theorem metric_pair_comm (x y : Vec) : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, metric_symmetric.eq, dotProduct_comm]

/-- The second loss form gives the quadratic part of the payoff derivative. -/
theorem payoff_transition_hasDerivAt (x : Vec) (lam t : ℝ) :
    let y := transition B t x
    HasDerivAt (fun s => payoff (transition B s x) lam)
      (-2 * (y ⬝ᵥ (Q2 *ᵥ y)) - 2 * lam * (f ⬝ᵥ (B *ᵥ y))) t := by
  let y := transition B t x
  change HasDerivAt _ (-2 * (y ⬝ᵥ (Q2 *ᵥ y)) - 2 * lam * (f ⬝ᵥ (B *ᵥ y))) t
  convert payoff_hasDerivAt lam (transition_hasDerivAt B x t) using 1
  change -2 * (y ⬝ᵥ (Q2 *ᵥ y)) - 2 * lam * (f ⬝ᵥ (B *ᵥ y)) =
    (-(B *ᵥ y)) ⬝ᵥ (G *ᵥ y) + y ⬝ᵥ (G *ᵥ (-(B *ᵥ y))) + 2 * lam * (f ⬝ᵥ (-(B *ᵥ y)))
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [metric_pair_comm (B *ᵥ y) y, Matrix.mulVec_mulVec, metric_mul_generator]
  ring

/-- The six maps defining the projector envelope, in the order used by the certificate. -/
def pieceAction : Fin 6 → Mat := ![0, 1, P, Q, P * Q, Q * P]

def piece (i : Fin 6) (y : Vec × ℝ) : ℝ := payoff (pieceAction i *ᵥ y.1) y.2

def envelope (y : Vec × ℝ) : ℝ := maxValue piece y

def witness : Vec := ![-1/5, 1/10, 0, 0, 0]

private theorem P_witness : P *ᵥ witness = ![-26/165, 2/33, 13/165, -2/33, 0] := by
  funext i
  fin_cases i <;> norm_num [P, witness, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val]

private theorem Q_witness : Q *ᵥ witness = ![-1/33, -1/66, -7/165, 0, 7/165] := by
  funext i
  fin_cases i <;> norm_num [Q, witness, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val]

private theorem PQ_witness : (P * Q) *ᵥ witness = ![-4/363, -1/363, 2/363, 1/363, 0] := by
  rw [← Matrix.mulVec_mulVec, Q_witness]
  funext i
  fin_cases i <;> norm_num [P, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val]

private theorem QP_witness : (Q * P) *ᵥ witness =
    ![-104/1815, -52/1815, 26/1815, 0, -26/1815] := by
  rw [← Matrix.mulVec_mulVec, P_witness]
  funext i
  fin_cases i <;> norm_num [Q, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val]

theorem witness_pieces : (fun i => piece i (witness, 1)) =
    ![0, 2089/138600, 37/3465, 941/138600, -1/9317, 19942/2096325] := by
  funext i
  fin_cases i <;>
    simp only [piece, pieceAction, Matrix.cons_val_zero', Matrix.cons_val_succ',
      Matrix.zero_mulVec, Matrix.one_mulVec, P_witness, Q_witness,
      PQ_witness, QP_witness] <;>
    norm_num [payoff, G, f, witness, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.cons_val]

theorem witness_unique_winner (i : Fin 6) (hi : i ≠ 1) :
    piece i (witness, 1) < piece 1 (witness, 1) := by
  have h (j : Fin 6) := congrFun witness_pieces j
  rw [h i, h 1]
  fin_cases i
  · change (0 : ℝ) < 2089/138600
    norm_num
  · exact (hi rfl).elim
  · change (37/3465 : ℝ) < 2089/138600
    norm_num
  · change (941/138600 : ℝ) < 2089/138600
    norm_num
  · change (-1/9317 : ℝ) < 2089/138600
    norm_num
  · change (19942/2096325 : ℝ) < 2089/138600
    norm_num

theorem witness_envelope : envelope (witness, 1) = 2089/138600 := by
  have hmax : envelope (witness, 1) = piece 1 (witness, 1) := by
    apply le_antisymm _ (piece_le_maxValue piece (witness, 1) 1)
    apply (maxValue_le_iff piece (witness, 1) _).2
    intro i
    by_cases hi : i = 1
    · simp [hi]
    · exact (witness_unique_winner i hi).le
  rw [hmax, congrFun witness_pieces 1]
  rfl

private theorem B_witness : B *ᵥ witness = ![0, 2/15, -35/228, 2/15, 23/1140] := by
  funext i
  fin_cases i <;> norm_num [B, witness, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val]

theorem witness_payoff_derivative :
    HasDerivAt (fun t => payoff (transition B t witness) 1) (1/450) 0 := by
  have h := payoff_transition_hasDerivAt witness 1 0
  dsimp at h
  rw [transition_zero, B_witness] at h
  convert h using 1
  norm_num [Q2, f, witness, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val]

/-- The active identity derivative exceeds every nonnegative-rate comparison
at the witness. -/
theorem witness_rate_bound_fails (rate : Fin 6 → ℝ) (hr : ∀ i, 0 ≤ rate i) :
    (∑ i, rate i * (piece i (witness, 1) - piece 1 (witness, 1))) < 1/450 := by
  apply lt_of_le_of_lt (Finset.sum_nonpos fun i _ => ?_) (by norm_num : (0 : ℝ) < 1/450)
  apply mul_nonpos_of_nonneg_of_nonpos (hr i)
  by_cases hi : i = 1
  · simp [hi]
  · exact sub_nonpos.mpr (witness_unique_winner i hi).le

/-- A strict winner in a finite family remains active locally, so its derivative
is also the derivative of the envelope. -/
theorem maxValue_hasDerivAt_of_unique_active {I : Type*} [Fintype I] [Nonempty I]
    {p : I → ℝ → ℝ} {i : I} {t d : ℝ} (hd : HasDerivAt (p i) d t)
    (hc : ∀ j, ContinuousAt (p j) t) (hwin : ∀ j ≠ i, p j t < p i t) :
    HasDerivAt (maxValue p) d t := by
  refine hd.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ s in 𝓝 t, ∀ j, p j s ≤ p i s := Filter.eventually_all.2 (fun j => by
    by_cases hj : j = i
    · subst j
      exact Filter.Eventually.of_forall fun _ => le_rfl
    · exact ((hc j).eventually_lt (hc i) (hwin j hj)).mono (fun _ h => h.le))
  filter_upwards [hnear] with s hs
  exact le_antisymm ((maxValue_le_iff p s _).2 hs) (piece_le_maxValue p s i)

/-- The envelope itself has a two-sided derivative at zero. -/
theorem witness_envelope_derivative :
    HasDerivAt (fun t => envelope (transition B t witness, 1)) (1/450) 0 := by
  change HasDerivAt (maxValue (fun i t => piece i (transition B t witness, 1))) (1/450) 0
  apply maxValue_hasDerivAt_of_unique_active (i := 1)
  · simpa [piece, pieceAction, Matrix.cons_val] using witness_payoff_derivative
  · intro j
    exact (payoff_hasDerivAt 1
      (matrix_hasDerivAt (pieceAction j) (transition_hasDerivAt B witness 0))).continuousAt
  · simpa only [transition_zero] using witness_unique_winner

/-- A positive derivative yields strict increase from zero throughout some right interval. -/
theorem exists_right_strict_increase {g : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt g d 0) (hp : 0 < d) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, g 0 < g t := by
  have ht : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, smul_eq_mul] using hd.tendsto_slope_zero_right
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (g t - g 0) :=
    ht.eventually (lt_mem_nhds hp)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  exact ⟨δ, hδ, fun _ ht => sub_pos.mp ((mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp (h ht))⟩

/-- The six projector pieces fail the flow edge inequality throughout some
positive interval with left endpoint zero. -/
theorem sufficiently_short_steps_increase :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, envelope (witness, 1) < envelope (transition B t witness, 1) := by
  simpa only [transition_zero] using
    exists_right_strict_increase witness_envelope_derivative (by norm_num)

theorem arbitrarily_short_steps_increase (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, envelope (witness, 1) < envelope (transition B t witness, 1) := by
  obtain ⟨δ, hδ, h⟩ := sufficiently_short_steps_increase
  obtain ⟨t, ht, htmin⟩ := exists_between (lt_min hε hδ)
  exact ⟨t, ⟨ht, htmin.trans_le (min_le_left _ _)⟩, h t ⟨ht, htmin.trans_le (min_le_right _ _)⟩⟩

end

end Max.RemeshingQuadraticEnvelope.Flow

/-- info: 'Max.RemeshingQuadraticEnvelope.Flow.witness_rate_bound_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.Flow.witness_rate_bound_fails

/-- info: 'Max.RemeshingQuadraticEnvelope.Flow.arbitrarily_short_steps_increase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.Flow.arbitrarily_short_steps_increase
