import Max.Hypotheses.Electrostatics.KernelCoshTail
import Max.Hypotheses.Electrostatics.KernelProductWords
import Max.Hypotheses.Electrostatics.KernelMomentRule

/-! # Reflection bounds for a square vanishing at both sets of sites -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Module Finset Real MeasureTheory SphereEnergy

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m : ℕ} {f : V → ℝ} {t : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ}

variable (dim : finrank ℝ V = 3) {g : Fin (m+m+1) → V → ℝ}

include dim

private theorem square_second (hf : f ∈ space V m)
    (hg : ∀ i, HarmonicLayer i.val (g i)) (eq : ∑ i, g i = f * f)
    (a : UnitNode V) (zero : f a.val = 0) :
    ∑ i, g i a.val * ((i.val : ℝ)+1/2)^2 ≤ 0 := by
  have h (i : Fin (m+m+1)) :
      g i a.val * ((i.val : ℝ)+1/2)^2 = g i a.val / 4 -
        ∑ j, Rotation.X dim j (Rotation.X dim j (g i)) a.val := by
    rw [Rotation.eigen dim (hg i) _ a.property]
    ring
  simp only [h, sum_sub_distrib, ← sum_div, ← Finset.sum_apply, eq]
  rw [sum_comm]
  simp only [← map_sum, eq, Pi.mul_apply, zero, zero_mul, zero_div, sub_nonpos]
  rw [Finset.sum_apply]
  apply sum_nonneg
  intro j _
  rw [Rotation.mul dim j hf hf, map_add, Rotation.mul dim j (Rotation.mem dim j hf) hf,
    Rotation.mul dim j hf (Rotation.mem dim j hf)]
  simp only [Pi.add_apply, Pi.mul_apply, zero, zero_mul, mul_zero, zero_add, add_zero]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem square_sign (hf : f ∈ space V m)
    (hg : ∀ i, HarmonicLayer i.val (g i)) (eq : ∑ i, g i = f * f)
    (hw : ∀ i, 0 ≤ w i) (zero : ∀ i, f (x i).val = 0) (t : ℝ) :
    ∑ i, evaluate x w (g i) * (t*((i.val : ℝ)+1/2))^2 ≤ 0 := by
  simp only [evaluate, sum_mul, mul_pow, mul_assoc, mul_left_comm (g _ _) (t^2)]
  rw [sum_comm]
  refine sum_nonpos fun j _ => ?_
  rw [← mul_sum, ← mul_sum]
  exact mul_nonpos_of_nonneg_of_nonpos (hw j) (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg t) (square_second dim hf hg eq _ (zero j)))

private theorem square_moments (rad : Radial T r m) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hf : f ∈ space V m)
    (hg : ∀ i, HarmonicLayer i.val (g i)) (eq : ∑ i, g i = f * f)
    (t : ℝ) (k : ℕ) :
    |∑ i, evaluate x w (g i) * (t*((i.val : ℝ)+1/2))^(2*k)| ≤
      (4*((m:ℝ)+1)*t)^(2*k) * ‖restrict hf‖^2 := by
  let h := moment dim x w (m+m)
  let hm (i : Fin (m+m+1)) := mono (Nat.le_of_lt_succ i.isLt) (hg i).mem
  let G i := restrict (hm i)
  have total : ∑ i, G i = product (restrict hf) (restrict hf) := by
    apply Subtype.ext
    funext a
    rw [Submodule.coe_sum, Finset.sum_apply]
    change ∑ i, g i a.val = (f*f) a.val
    rw [← Finset.sum_apply, eq]
  have eval (i) : evaluate x w (g i) = inner ℝ h (G i) := (inner_moment dim x w (G i)).symm
  have bound (a b : restrictions V m) : |inner ℝ h (product a b)| ≤ 1 * ‖a‖ * ‖b‖ := by
    rw [one_mul]
    exact outer_product dim rad rule hw hv a b
  have power := word_moment_bound (X := fun i => (generator dim (m+m) i).toLinearMap)
    (g := G) (h := h) (l := fun i => (i.val : ℝ)+1/2) (k := k)
    (C := 1 * (2*((m:ℝ)+1))^(2*k) * ‖restrict hf‖ * ‖restrict hf‖)
    (fun i => generator_eigen dim (hg i) (hm i)) (fun l hl => by
      rw [total]
      simpa only [hl] using product_word dim h zero_le_one bound l (restrict hf) (restrict hf))
  simp only [eval, mul_pow t, mul_left_comm (inner ℝ h _) (t^(2*k)), ← mul_sum, abs_mul,
    abs_of_nonneg (even_two_mul k |>.pow_nonneg t)]
  refine (mul_le_mul_of_nonneg_left power ((even_two_mul k).pow_nonneg t)).trans_eq ?_
  rw [show 4*((m:ℝ)+1)*t = t*(2*(2*((m:ℝ)+1))) by ring, mul_pow t,
    mul_pow (2:ℝ) (2*((m:ℝ)+1)), show (2:ℝ)^(2*k) = 4^k by rw [pow_mul]; norm_num]
  ring

/-- A common zero polynomial forces the reflected tail to pay its full area norm. -/
theorem square_reflection (rad : Radial T (exp (-t)) m)
    (layers : Multipliers T (exp (-t)) (2*m)) (rule : Rule x y w v T (2*m))
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hf : f ∈ space V m)
    (zx : ∀ i, f (x i).val = 0) (zy : ∀ i, f (y i).val = 0) :
    ‖restrict hf‖^2 ≤ 2 * exp (-t/2) * (coshTail (4*((m:ℝ)+1)*t) * ‖restrict hf‖^2) := by
  obtain ⟨g,hg,eq⟩ := decompose dim (mul_mem hf hf)
  have total (a : V) (_ : ‖a‖ = 1) : ∑ i, g i a = (f*f) a := by
    rw [← Finset.sum_apply, eq]
  have zx' : ∑ i, evaluate x w (g i) = 0 := by
    rw [eval_sum total]
    simp [evaluate, zx]
  have zy' : ∑ i, evaluate y v (g i) = 0 := by
    rw [eval_sum total]
    simp [evaluate, zy]
  have eig (i : Fin (m+m+1)) (a : V) (ha : ‖a‖ = 1) :
      T (g i) a = exp (-(t*i.val)) * g i a := by
    rw [show -(t*i.val) = i.val * (-t) by ring, exp_nat_mul]
    exact layers.apply rad.one (by omega) (hg i) ⟨a,ha⟩
  have bal (i : Fin (m+m+1)) (hi : i.val ≠ 0) :
      evaluate x w (g i) + exp (-(t*i.val)) * evaluate y v (g i) = 0 := by
    rw [eval_layer (eig i)]
    refine (rule _ (mono (by omega) (hg i).mem)).trans ?_
    have h := hg i
    cases hi' : i.val with
    | zero => exact (hi hi').elim
    | succ n =>
      rw [hi'] at h
      simpa [Band.pair] using (show Band.Layer n (g i) from h).2 _ (const_mem 1)
  have id := reflected_sum zx' zy' bal
  have lin (a : V) (_ : ‖a‖ = 1) : ∑ i, T (g i) a = T (f*f) a := by
    rw [← Finset.sum_apply, ← map_sum, eq]
  simp only [eval_layer (eig _) x w, eval_layer (eig _) y v, eval_sum lin] at id
  have inner : evaluate y v (T (f*f)) = ‖restrict hf‖^2 := by
    rw [← real_inner_self_eq_norm_sq, inner_restrict]
    simpa only [evaluate, Pi.mul_apply, zx, zero_mul, mul_zero, sum_const_zero,
      zero_add, Band.pair] using rule _ (mono (by omega) (mul_mem hf hf))
  have pos : 0 ≤ evaluate x w (T (f*f)) := sum_nonneg fun i _ =>
    mul_nonneg (hw i) (rad.positive _ (mono (by omega) (mul_mem hf hf))
      (fun _ _ => mul_self_nonneg _) (x i))
  rw [inner] at id
  have tail := cosh_tail_bound zx' (square_sign dim hf hg eq hw zx t)
    (square_moments dim rad rule hw hv hf hg eq t)
  exact (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le pos)).trans
    (id.le.trans (mul_le_mul_of_nonneg_left tail (by positivity)))

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
