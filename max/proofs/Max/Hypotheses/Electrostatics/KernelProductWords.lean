import Max.Hypotheses.Electrostatics.KernelGenerators
import Max.Hypotheses.Electrostatics.KernelSphereEnergyMoments

/-! # Rotation estimates for a dominated outer Gram form

Control each factor in area norm before differentiating the product.
This avoids estimating a pointwise norm of the witness.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

open Module Finset Real

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : ℕ} (dim : finrank ℝ V = 3)
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

private theorem outer_square (rad : Radial T r m) (rule : Rule x y w v T (2*m))
    (hv : ∀ i, 0 ≤ v i) (a : restrictions V m) :
    ∑ i, w i * (a.val (x i))^2 ≤ ‖a‖^2 := by
  obtain ⟨_, f, hf, rfl⟩ := a
  have h : f*f ∈ space V (2*m) := mono (by omega) (mul_mem hf hf)
  rw [← real_inner_self_eq_norm_sq]
  change (∑ i, w i * (f (x i).val)^2) ≤ Band.pair f f
  simp only [sq, Band.pair]
  exact (le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hv i)
    (rad.positive _ h (fun z _ => mul_self_nonneg _) (y i)))).trans_eq (rule _ h)

theorem outer_product (rad : Radial T r m) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (a b : restrictions V m) :
    |inner ℝ (moment dim x w (m+m)) (product a b)| ≤ ‖a‖ * ‖b‖ := by
  rw [inner_moment]
  let u (c : restrictions V m) (i : κ) := √(w i) * c.val (x i)
  have bound (c : restrictions V m) : ∑ i, (u c i)^2 ≤ ‖c‖^2 := by
    simpa only [u, mul_pow, Real.sq_sqrt (hw _)] using outer_square rad rule hv c
  have eq (i : κ) : w i * (product a b).val (x i) = u a i * u b i := by
    change w i * (a.val (x i) * b.val (x i)) = _ * _
    rw [show u a i * u b i = (√(w i))^2 * (a.val (x i) * b.val (x i)) by unfold u; ring,
      Real.sq_sqrt (hw i)]
  simp only [eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ (u a) (u b)).trans
    (mul_le_mul (bound a) (bound b) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

private theorem derive_product {C : ℝ} (hc : 0 ≤ C) (i : Fin 4)
    (h : restrictions V (m+m))
    (bound : ∀ a b : restrictions V m, |inner ℝ h (product a b)| ≤ C * ‖a‖ * ‖b‖)
    (a b : restrictions V m) :
    |inner ℝ (generator dim (m+m) i h) (product a b)| ≤
      C * (2*((m:ℝ)+1)) * ‖a‖ * ‖b‖ := by
  cases i using Fin.cases with
  | zero =>
    rw [generator_zero, real_inner_smul_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    apply (mul_le_mul_of_nonneg_left (bound a b) (by norm_num : (0:ℝ) ≤ 1/2)).trans
    rw [← mul_assoc, ← mul_assoc, mul_comm (1/2 : ℝ) C]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | succ i =>
    rw [generator_skew, abs_neg, generator_product, if_neg (Fin.succ_ne_zero i), inner_add_right]
    have le (f : restrictions V m) : ‖generator dim m i.succ f‖ ≤ (m+1 : ℝ) * ‖f‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (generator_bound dim m _) (norm_nonneg f))
    refine (abs_add_le _ _).trans ((add_le_add (bound _ _) (bound _ _)).trans ?_)
    have left := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le a) hc) (norm_nonneg b)
    have right := mul_le_mul_of_nonneg_left (le b) (mul_nonneg hc (norm_nonneg a))
    exact (add_le_add left right).trans_eq (by ring)

theorem product_word (h : restrictions V (m+m)) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ a b : restrictions V m, |inner ℝ h (product a b)| ≤ C * ‖a‖ * ‖b‖)
    (l : List (Fin 4)) (a b : restrictions V m) :
    |inner ℝ (word (fun i => (generator dim (m+m) i).toLinearMap) l h) (product a b)| ≤
      C * (2*((m:ℝ)+1))^l.length * ‖a‖ * ‖b‖ := by
  induction l generalizing h C with
  | nil => simpa [word] using bound a b
  | cons i l ih =>
    rw [List.length_cons, pow_succ', ← mul_assoc]
    exact ih _ (by positivity) (derive_product dim hc i h bound)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
