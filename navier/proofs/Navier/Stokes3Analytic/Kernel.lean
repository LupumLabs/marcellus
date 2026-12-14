import Navier.Stokes3Analytic.Lattice
import Navier.Stokes3Analytic.Regularity

/-! The convection kernel and the kernel bilinear estimate.

For modes `p`, `q` the kernel is `kernel ρ L p q = sin θ(p, q) e^(-ρ d(p, q))` with
`sin θ = |κ p × κ q| / (|κ p| |κ q|)` and the triangle defect
`d = |κ p| + |κ q| - |κ (p + q)| ≥ 0`, so that `w (p + q) = w p w q e^(-ρ d)`. For solenoidal
`a`, `|κ q · a p| ≤ sin θ |κ q| |a p|`; hence a bound `kernel ≤ C` on the nonzero modes of a
lattice `Λ` carrying `a`, `b` gives `‖B a b‖_ρ ≤ C ‖a‖_ρ H_ρ(b)`. `kernel ≤ 1` always, so
`C = 1` is `bilinear_estimate`. For real `b` the pair sum is symmetric under `q ↦ -q`, so the
bound needs only the average `kernelReal` of the two sign channels (Rust `chi_R`). Lean backs
both certificate classes (`KernelClass`); the bounds `chi ≤ C` themselves are finite
enumerations left to the Rust certificate. On the N4 support the complex class needs
`C ≥ 0.9494`, the real class admits `237/250`. -/

namespace Navier.Stokes3Analytic.Kernel

open Bilinear Local Pressure Lattice Regularity
open scoped ENNReal

/-- The triangle defect `|κ p| + |κ q| - |κ (p + q)|`. -/
noncomputable def defect (L : Lengths) (p q : Mode) : ℝ :=
  ‖kappa L p‖ + ‖kappa L q‖ - ‖kappa L (p + q)‖

/-- `sin θ(p, q) = |κ p × κ q| / (|κ p| |κ q|)`, zero when degenerate. -/
noncomputable def sine (L : Lengths) (p q : Mode) : ℝ :=
  ‖cross L p q‖ / (‖kappa L p‖ * ‖kappa L q‖)

/-- The convection kernel `sin θ(p, q) e^(-ρ d(p, q))`. -/
noncomputable def kernel (ρ : ℝ) (L : Lengths) (p q : Mode) : ℝ :=
  sine L p q * Real.exp (-(ρ * defect L p q))

theorem defect_nonneg (L : Lengths) (p q : Mode) : 0 ≤ defect L p q := by
  have := norm_kappa_add_le L p q
  unfold defect
  linarith

theorem sine_sq (L : Lengths) (p q : Mode) :
    sine L p q ^ 2 = ‖cross L p q‖ ^ 2 / (‖kappa L p‖ ^ 2 * ‖kappa L q‖ ^ 2) := by
  rw [sine, div_pow, mul_pow]

theorem sine_nonneg (L : Lengths) (p q : Mode) : 0 ≤ sine L p q := by
  unfold sine
  positivity

theorem sine_le_one (L : Lengths) (p q : Mode) : sine L p q ≤ 1 := by
  unfold sine
  have square : ‖cross L p q‖ ^ 2 ≤ (‖kappa L p‖ * ‖kappa L q‖) ^ 2 := by
    rw [norm_cross_sq, mul_pow]
    nlinarith [sq_nonneg (inner ℝ (kappa L p) (kappa L q))]
  have bound : ‖cross L p q‖ ≤ ‖kappa L p‖ * ‖kappa L q‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp square
  exact div_le_one_of_le₀ bound (by positivity)

/-- `w (p + q) = w p w q e^(-ρ d(p, q))`. -/
theorem weight_add_eq (ρ : ℝ) (L : Lengths) (p q : Mode) :
    weight ρ L (p + q) = weight ρ L p * weight ρ L q * Real.exp (-(ρ * defect L p q)) := by
  rw [weight, weight, weight, ← Real.exp_add, ← Real.exp_add, defect]
  ring_nf

theorem kernel_nonneg (ρ : ℝ) (L : Lengths) (p q : Mode) : 0 ≤ kernel ρ L p q :=
  mul_nonneg (sine_nonneg L p q) (Real.exp_pos _).le

/-- `kernel ≤ 1` for `0 ≤ ρ`: the unweighted factor `C = 1` needs no certificate. -/
theorem kernel_le_one {ρ : ℝ} (radius : 0 ≤ ρ) (L : Lengths) (p q : Mode) :
    kernel ρ L p q ≤ 1 := by
  have decay : Real.exp (-(ρ * defect L p q)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg radius (defect_nonneg L p q)))
  exact mul_le_one₀ (sine_le_one L p q) (Real.exp_pos _).le decay

/-- For `κ p · v = 0`, `|κ q · v| ≤ sin θ(p, q) |κ q| |v|`. -/
theorem norm_dot_le_sine {L : Lengths} {p q : Mode} {v : EuclideanSpace ℂ (Fin 3)}
    (orthogonal : dot L p v = 0) (nonzero : p ≠ 0) :
    ‖dot L q v‖ ≤ sine L p q * ‖kappa L q‖ * ‖v‖ := by
  by_cases zero : q = 0
  · subst zero
    simp only [dot, kappa_zero, PiLp.zero_apply, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, norm_zero, norm_zero, mul_zero, zero_mul, le_refl]
  have positive_p : 0 < ‖kappa L p‖ :=
    norm_pos_iff.mpr fun h => nonzero ((kappa_eq_zero_iff L p).mp h)
  have positive_q : 0 < ‖kappa L q‖ :=
    norm_pos_iff.mpr fun h => zero ((kappa_eq_zero_iff L q).mp h)
  have bound := norm_dot_mul_le (q := q) orthogonal
  have identity : sine L p q * ‖kappa L q‖ * ‖v‖ = ‖cross L p q‖ * ‖v‖ / ‖kappa L p‖ := by
    unfold sine
    field_simp
  rw [identity, le_div_iff₀ positive_p]
  exact bound

/-- The per-term bound with the kernel of the pair, on no lattice:
`w l |term l m| ≤ kernel (l - m) m (w (l - m) |a (l - m)|) (w m |κ m| |b m|)`. -/
theorem weighted_term_le_kernel {ρ : ℝ} {L : Lengths} {a b : Coeff}
    (solenoidal : Solenoidal L a) (mean : MeanZero a) (l m : Mode) :
    weight ρ L l * ‖term L a b l m‖ ≤ kernel ρ L (l - m) m *
      ((weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖kappa L m‖ * ‖b m‖)) := by
  set p := l - m with p_def
  have norm_term : ‖term L a b l m‖ = ‖dot L m (a p)‖ * ‖b m‖ := by
    rw [term, norm_smul, Complex.norm_I, one_mul, norm_smul]
  by_cases zero_p : p = 0
  · rw [norm_term, zero_p, show a 0 = 0 from mean, dot_zero]
    simp
  by_cases zero_m : m = 0
  · subst zero_m
    rw [norm_term]
    simp only [dot, kappa_zero, PiLp.zero_apply, Complex.ofReal_zero, zero_mul,
      Finset.sum_const_zero, norm_zero, zero_mul, mul_zero, le_refl]
  have split : l = p + m := by rw [p_def, sub_add_cancel]
  have dot_bound := norm_dot_le_sine (q := m) (solenoidal p) zero_p
  have weights := weight_add_eq ρ L p m
  rw [← split] at weights
  rw [norm_term, weights]
  calc weight ρ L p * weight ρ L m * Real.exp (-(ρ * defect L p m)) *
        (‖dot L m (a p)‖ * ‖b m‖)
      ≤ weight ρ L p * weight ρ L m * Real.exp (-(ρ * defect L p m)) *
        (sine L p m * ‖kappa L m‖ * ‖a p‖ * ‖b m‖) := by
        have w := mul_pos (mul_pos (weight_pos ρ L p) (weight_pos ρ L m)) (Real.exp_pos
          (-(ρ * defect L p m)))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dot_bound (norm_nonneg _))
          w.le
    _ = kernel ρ L p m * ((weight ρ L p * ‖a p‖) * (weight ρ L m * ‖kappa L m‖ * ‖b m‖)) := by
        rw [kernel]
        ring

/-- A nonzero product `(w p |a p|) (w q |κ q| |b q|)` puts `p`, `q` on `Λ` and off zero. -/
theorem pair_mem {ρ : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a b : Coeff} (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) {p q : Mode}
    (nonzero : (weight ρ L p * ‖a p‖) * (weight ρ L q * ‖kappa L q‖ * ‖b q‖) ≠ 0) :
    p ∈ Λ ∧ q ∈ Λ ∧ p ≠ 0 ∧ q ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    exact nonzero (by rw [support_a p h]; simp)
  · by_contra h
    exact nonzero (by rw [support_b q h]; simp)
  · rintro rfl
    exact nonzero (by rw [show a 0 = 0 from mean]; simp)
  · rintro rfl
    exact nonzero (by rw [kappa_zero]; simp)

/-- Per term: `w l |term l m| ≤ C (w (l - m) |a (l - m)|) (w m |κ m| |b m|)` under the kernel
bound on the nonzero modes of `Λ`. -/
theorem weighted_term_le {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a b : Coeff}
    (solenoidal : Solenoidal L a) (mean : MeanZero a) (support_a : Supported Λ a)
    (support_b : Supported Λ b) (_factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ L p q ≤ C) (l m : Mode) :
    weight ρ L l * ‖term L a b l m‖ ≤
      C * ((weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖kappa L m‖ * ‖b m‖)) := by
  refine (weighted_term_le_kernel solenoidal mean l m).trans ?_
  by_cases zero : (weight ρ L (l - m) * ‖a (l - m)‖) * (weight ρ L m * ‖kappa L m‖ * ‖b m‖) = 0
  · rw [zero, mul_zero, mul_zero]
  obtain ⟨hp, hm, p0, m0⟩ := pair_mem mean support_a support_b zero
  exact mul_le_mul_of_nonneg_right (hC _ _ hp hm p0 m0)
    (mul_nonneg (term_nonneg ρ L a _) (moment_term_nonneg ρ L b m))

/-- The kernel bilinear estimate: for solenoidal mean-zero `a` and `a`, `b` supported on `Λ`,
a kernel bound `C` on the nonzero modes of `Λ` gives `‖B a b‖_ρ ≤ C ‖a‖_ρ H_ρ(b)`. `b` need
not be mean-zero, since `κ 0 = 0`. -/
theorem bilinear_estimate_kernel {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a b : Coeff}
    (radius : 0 ≤ ρ) (solenoidal : Solenoidal L a) (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) (finite : InX ρ L a)
    (moment : InH ρ L b) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ L p q ≤ C) :
    normRho ρ L (B L a b) ≤ C * normRho ρ L a * H ρ L b := by
  obtain ⟨inner, membership, -⟩ := bilinear_estimate radius finite moment
  set f : Mode → ℝ := fun p => weight ρ L p * ‖a p‖ with f_def
  set g : Mode → ℝ := fun m => weight ρ L m * ‖kappa L m‖ * ‖b m‖ with g_def
  set G : Mode × Mode → ℝ := fun p => f p.1 * g p.2 with G_def
  have G_summable : Summable G := Summable.mul_of_nonneg finite moment
    (fun p => term_nonneg ρ L a p) (fun m => moment_term_nonneg ρ L b m)
  have G_sum : ∑' p, G p = normRho ρ L a * H ρ L b :=
    (Summable.tsum_mul_tsum finite moment G_summable).symm
  set F : Mode × Mode → ℝ := G ∘ shear with F_def
  have F_summable : Summable F := shear.summable_iff.mpr G_summable
  have F_sum : ∑' p, F p = ∑' p, G p := shear.tsum_eq G
  have term_le : ∀ l m, weight ρ L l * ‖term L a b l m‖ ≤ C * F (l, m) := fun l m =>
    weighted_term_le solenoidal mean support_a support_b factor hC l m
  have CF_summable : Summable fun p => C * F p := F_summable.mul_left C
  have mode_le : ∀ l, weight ρ L l * ‖B L a b l‖ ≤ ∑' m, C * F (l, m) := by
    intro l
    calc weight ρ L l * ‖B L a b l‖
        ≤ weight ρ L l * ∑' m, ‖term L a b l m‖ :=
          mul_le_mul_of_nonneg_left ((norm_leray_le L l _).trans
            (norm_tsum_le_tsum_norm (inner l))) (weight_pos ρ L l).le
      _ = ∑' m, weight ρ L l * ‖term L a b l m‖ := tsum_mul_left.symm
      _ ≤ ∑' m, C * F (l, m) :=
          Summable.tsum_le_tsum (term_le l) ((inner l).mul_left _)
            (CF_summable.prod_factor l)
  calc normRho ρ L (B L a b) ≤ ∑' l, ∑' m, C * F (l, m) :=
        Summable.tsum_le_tsum mode_le membership CF_summable.prod
    _ = C * normRho ρ L a * H ρ L b := by
        rw [← CF_summable.tsum_prod, tsum_mul_left, F_sum, G_sum, mul_assoc]

/-- The kernel estimate in `ℝ≥0∞`: `mass (B a b) ≤ C mass a moment b`, with no moment
hypothesis on `b`. -/
theorem mass_B_le_kernel {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a b : Coeff}
    (radius : 0 ≤ ρ) (solenoidal : Solenoidal L a) (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) (finite : InX ρ L a)
    (factor : 0 ≤ C) (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ L p q ≤ C) :
    mass ρ L (B L a b) ≤ ENNReal.ofReal C * mass ρ L a * moment ρ L b := by
  by_cases hb : InH ρ L b
  · have member := (bilinear_estimate radius finite hb).2.1
    rw [mass_eq member, mass_eq finite, moment_eq hb, ← ENNReal.ofReal_mul factor,
      ← ENNReal.ofReal_mul (mul_nonneg factor (normRho_nonneg ρ L a))]
    exact ENNReal.ofReal_le_ofReal
      (bilinear_estimate_kernel radius solenoidal mean support_a support_b finite hb factor hC)
  · rw [moment_eq_top hb]
    by_cases zero : normRho ρ L a = 0
    · obtain rfl : a = 0 := (normRho_eq_zero_iff finite).mp zero
      simp [mass, B_zero_left]
    rcases factor.eq_or_lt with vanish | positive
    · have terms : ∀ l m, term L a b l m = 0 := fun l m => by
        have bound := weighted_term_le (ρ := ρ) solenoidal mean support_a support_b factor hC l m
        rw [← vanish, zero_mul] at bound
        have w := weight_pos ρ L l
        have n := norm_nonneg (term L a b l m)
        exact norm_eq_zero.mp (le_antisymm (by nlinarith) n)
      have zeroB : B L a b = 0 := funext fun l => by
        simp [B, convolve, terms, leray_zero]
      simp [zeroB, mass]
    · rw [mass_eq finite, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr positive).ne'
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (normRho_nonneg ρ L a) (Ne.symm zero))).ne')]
      exact le_top

/-! ### The real kernel

For real `b` the sum over `q` is symmetric under `q ↦ -q`, so each pair carries the average of
the two sign channels: `kernelReal ρ L p q = sin θ(p, q) (e^(-ρ d(p, q)) + e^(-ρ d(p, -q))) / 2`,
the Rust `chi_R`. -/

/-- The real-class kernel `sin θ(p, q) (e^(-ρ d(p, q)) + e^(-ρ d(p, -q))) / 2`. -/
noncomputable def kernelReal (ρ : ℝ) (L : Lengths) (p q : Mode) : ℝ :=
  sine L p q * (Real.exp (-(ρ * defect L p q)) + Real.exp (-(ρ * defect L p (-q)))) / 2

theorem norm_kappa_neg (L : Lengths) (q : Mode) : ‖kappa L (-q)‖ = ‖kappa L q‖ := by
  rw [kappa_neg, norm_neg]

theorem sine_neg (L : Lengths) (p q : Mode) : sine L p (-q) = sine L p q := by
  have square : ‖cross L p (-q)‖ ^ 2 = ‖cross L p q‖ ^ 2 := by
    rw [norm_cross_sq, norm_cross_sq, kappa_neg, norm_neg, inner_neg_right, neg_sq]
  have cross_eq : ‖cross L p (-q)‖ = ‖cross L p q‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp square
  rw [sine, sine, cross_eq, norm_kappa_neg]

/-- `kernelReal` is the average of the two complex channels. -/
theorem kernelReal_eq (ρ : ℝ) (L : Lengths) (p q : Mode) :
    kernelReal ρ L p q = (kernel ρ L p q + kernel ρ L p (-q)) / 2 := by
  rw [kernelReal, kernel, kernel, sine_neg]
  ring

theorem kernelReal_neg (ρ : ℝ) (L : Lengths) (p q : Mode) :
    kernelReal ρ L p (-q) = kernelReal ρ L p q := by
  rw [kernelReal_eq, kernelReal_eq, neg_neg, add_comm]

theorem kernelReal_le_one {ρ : ℝ} (radius : 0 ≤ ρ) (L : Lengths) (p q : Mode) :
    kernelReal ρ L p q ≤ 1 := by
  rw [kernelReal_eq]
  linarith [kernel_le_one radius L p q, kernel_le_one radius L p (-q)]

theorem kernel_le_two_kernelReal (ρ : ℝ) (L : Lengths) (p q : Mode) :
    kernel ρ L p q ≤ 2 * kernelReal ρ L p q := by
  rw [kernelReal_eq]
  linarith [kernel_nonneg ρ L p (-q)]

/-- A complex bound on `Λ` is a real bound: `chi_R` averages two `chi_C` channels. -/
theorem kernelReal_le_of_kernel_le {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ L p q ≤ C) :
    ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernelReal ρ L p q ≤ C := by
  intro p q hp hq p0 q0
  rw [kernelReal_eq]
  linarith [hC p q hp hq p0 q0, hC p (-q) hp (Λ.neg_mem hq) p0 (neg_ne_zero.mpr q0)]

/-- The real kernel bilinear estimate: with the hypotheses of `bilinear_estimate_kernel`, `b`
real and the bound `kernelReal ≤ C` on the nonzero modes of `Λ`,
`‖B a b‖_ρ ≤ C ‖a‖_ρ H_ρ(b)`. The pair sum is symmetrised under `q ↦ -q`. -/
theorem bilinear_estimate_kernel_real {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {a b : Coeff} (radius : 0 ≤ ρ) (solenoidal : Solenoidal L a) (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) (finite : InX ρ L a)
    (moment : InH ρ L b) (real : IsReal b)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernelReal ρ L p q ≤ C) :
    normRho ρ L (B L a b) ≤ C * normRho ρ L a * H ρ L b := by
  obtain ⟨inner, membership, -⟩ := bilinear_estimate radius finite moment
  set f : Mode → ℝ := fun p => weight ρ L p * ‖a p‖ with f_def
  set g : Mode → ℝ := fun m => weight ρ L m * ‖kappa L m‖ * ‖b m‖ with g_def
  set P : Mode × Mode → ℝ := fun x => f x.1 * g x.2 with P_def
  have P_nonneg : ∀ x, 0 ≤ P x := fun x =>
    mul_nonneg (term_nonneg ρ L a _) (moment_term_nonneg ρ L b _)
  have P_summable : Summable P := Summable.mul_of_nonneg finite moment
    (fun p => term_nonneg ρ L a p) (fun m => moment_term_nonneg ρ L b m)
  have P_sum : ∑' x, P x = normRho ρ L a * H ρ L b :=
    (Summable.tsum_mul_tsum finite moment P_summable).symm
  set G : Mode × Mode → ℝ := fun x => kernel ρ L x.1 x.2 * P x with G_def
  have G_summable : Summable G := P_summable.of_nonneg_of_le
    (fun x => mul_nonneg (kernel_nonneg ρ L _ _) (P_nonneg x))
    fun x => mul_le_of_le_one_left (P_nonneg x) (kernel_le_one radius L _ _)
  set F : Mode × Mode → ℝ := G ∘ shear with F_def
  have F_summable : Summable F := shear.summable_iff.mpr G_summable
  have F_sum : ∑' x, F x = ∑' x, G x := shear.tsum_eq G
  have term_le : ∀ l m, weight ρ L l * ‖term L a b l m‖ ≤ F (l, m) := fun l m =>
    weighted_term_le_kernel solenoidal mean l m
  have mode_le : ∀ l, weight ρ L l * ‖B L a b l‖ ≤ ∑' m, F (l, m) := by
    intro l
    calc weight ρ L l * ‖B L a b l‖
        ≤ weight ρ L l * ∑' m, ‖term L a b l m‖ :=
          mul_le_mul_of_nonneg_left ((norm_leray_le L l _).trans
            (norm_tsum_le_tsum_norm (inner l))) (weight_pos ρ L l).le
      _ = ∑' m, weight ρ L l * ‖term L a b l m‖ := tsum_mul_left.symm
      _ ≤ ∑' m, F (l, m) :=
          Summable.tsum_le_tsum (term_le l) ((inner l).mul_left _) (F_summable.prod_factor l)
  have bound : normRho ρ L (B L a b) ≤ ∑' x, G x := by
    calc normRho ρ L (B L a b) ≤ ∑' l, ∑' m, F (l, m) :=
          Summable.tsum_le_tsum mode_le membership F_summable.prod
      _ = ∑' x, G x := by rw [← F_summable.tsum_prod, F_sum]
  set e : Mode × Mode ≃ Mode × Mode := (Equiv.refl Mode).prodCongr (Equiv.neg Mode)
  have even : ∀ q, g (-q) = g q := fun q => by
    simp only [g, weight_neg, norm_kappa_neg, norm_neg_of_isReal real]
  have reflected : ∀ x, G (e x) = kernel ρ L x.1 (-x.2) * P x := fun x => by
    simp only [G, P, e, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id,
      Equiv.neg_apply, even]
  have reflected_summable : Summable (G ∘ e) := e.summable_iff.mpr G_summable
  have pointwise : ∀ x, G x + G (e x) ≤ 2 * C * P x := fun x => by
    rw [reflected]
    show kernel ρ L x.1 x.2 * P x + kernel ρ L x.1 (-x.2) * P x ≤ 2 * C * P x
    by_cases zero : P x = 0
    · rw [zero]
      simp
    obtain ⟨hp, hq, p0, q0⟩ := pair_mem mean support_a support_b zero
    have average := kernelReal_eq ρ L x.1 x.2
    have real_bound := hC _ _ hp hq p0 q0
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (P_nonneg x)
  have twice : ∑' x, G x + ∑' x, G x ≤ 2 * C * ∑' x, P x := by
    calc ∑' x, G x + ∑' x, G x = ∑' x, G x + ∑' x, G (e x) := by rw [e.tsum_eq G]
      _ = ∑' x, (G x + G (e x)) := (G_summable.tsum_add reflected_summable).symm
      _ ≤ ∑' x, 2 * C * P x :=
          (G_summable.add reflected_summable).tsum_le_tsum pointwise (P_summable.mul_left _)
      _ = 2 * C * ∑' x, P x := tsum_mul_left
  rw [P_sum] at twice
  linarith

/-- The real kernel estimate in `ℝ≥0∞`: `mass (B a b) ≤ C mass a moment b` for real `b`, with
no moment hypothesis on `b`. -/
theorem mass_B_le_kernel_real {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} {a b : Coeff}
    (radius : 0 ≤ ρ) (solenoidal : Solenoidal L a) (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) (finite : InX ρ L a)
    (real : IsReal b) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernelReal ρ L p q ≤ C) :
    mass ρ L (B L a b) ≤ ENNReal.ofReal C * mass ρ L a * moment ρ L b := by
  by_cases hb : InH ρ L b
  · have member := (bilinear_estimate radius finite hb).2.1
    rw [mass_eq member, mass_eq finite, moment_eq hb, ← ENNReal.ofReal_mul factor,
      ← ENNReal.ofReal_mul (mul_nonneg factor (normRho_nonneg ρ L a))]
    exact ENNReal.ofReal_le_ofReal (bilinear_estimate_kernel_real radius solenoidal mean
      support_a support_b finite hb real hC)
  · rw [moment_eq_top hb]
    by_cases zero : normRho ρ L a = 0
    · obtain rfl : a = 0 := (normRho_eq_zero_iff finite).mp zero
      simp [mass, B_zero_left]
    rcases factor.eq_or_lt with vanish | positive
    · have complex : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ L p q ≤ 0 :=
        fun p q hp hq p0 q0 => by
          linarith [kernel_le_two_kernelReal ρ L p q, hC p q hp hq p0 q0]
      have := mass_B_le_kernel radius solenoidal mean support_a support_b finite le_rfl complex
      rwa [moment_eq_top hb, vanish] at this
    · rw [mass_eq finite, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr positive).ne'
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (normRho_nonneg ρ L a) (Ne.symm zero))).ne')]
      exact le_top

/-! ### The radius buffer

Both kernels decrease in `ρ`, so a bound certified at `ρ_lo` holds at every `ρ ≥ ρ_lo`: the
Rust buffer `rho_lo = 1999/100000` covers `[ρ_lo, ρ]`. -/

/-- `kernel` is antitone in the radius, since `defect ≥ 0`. -/
theorem kernel_antitone_radius {ρ₁ ρ₂ : ℝ} (le : ρ₁ ≤ ρ₂) (L : Lengths) (p q : Mode) :
    kernel ρ₂ L p q ≤ kernel ρ₁ L p q := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sine_nonneg L p q)
  nlinarith [defect_nonneg L p q]

/-- `kernelReal` is antitone in the radius. -/
theorem kernelReal_antitone_radius {ρ₁ ρ₂ : ℝ} (le : ρ₁ ≤ ρ₂) (L : Lengths) (p q : Mode) :
    kernelReal ρ₂ L p q ≤ kernelReal ρ₁ L p q := by
  rw [kernelReal_eq, kernelReal_eq]
  linarith [kernel_antitone_radius le L p q, kernel_antitone_radius le L p (-q)]

/-- `bilinear_estimate_kernel` at `ρ` from the kernel bound at `ρ_lo ≤ ρ`. -/
theorem bilinear_estimate_kernel_of_buffer {ρ_lo ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {a b : Coeff} (radius : 0 ≤ ρ_lo) (buffer : ρ_lo ≤ ρ) (solenoidal : Solenoidal L a)
    (mean : MeanZero a) (support_a : Supported Λ a) (support_b : Supported Λ b)
    (finite : InX ρ L a) (moment : InH ρ L b) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernel ρ_lo L p q ≤ C) :
    normRho ρ L (B L a b) ≤ C * normRho ρ L a * H ρ L b :=
  bilinear_estimate_kernel (radius.trans buffer) solenoidal mean support_a support_b finite
    moment factor fun p q hp hq p0 q0 =>
      (kernel_antitone_radius buffer L p q).trans (hC p q hp hq p0 q0)

/-- `bilinear_estimate_kernel_real` at `ρ` from the real kernel bound at `ρ_lo ≤ ρ`. -/
theorem bilinear_estimate_kernel_real_of_buffer {ρ_lo ρ C : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} {a b : Coeff} (radius : 0 ≤ ρ_lo) (buffer : ρ_lo ≤ ρ)
    (solenoidal : Solenoidal L a) (mean : MeanZero a) (support_a : Supported Λ a)
    (support_b : Supported Λ b) (finite : InX ρ L a) (moment : InH ρ L b) (real : IsReal b)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → kernelReal ρ_lo L p q ≤ C) :
    normRho ρ L (B L a b) ≤ C * normRho ρ L a * H ρ L b :=
  bilinear_estimate_kernel_real (radius.trans buffer) solenoidal mean support_a support_b finite
    moment real fun p q hp hq p0 q0 =>
      (kernelReal_antitone_radius buffer L p q).trans (hC p q hp hq p0 q0)

/-! ### The certificate class -/

/-- The field class of a convection certificate: `chi_C` for complex, `chi_R` for real
fields. -/
inductive KernelClass where
  | complex
  | real

/-- The kernel of the class: `kernel` or `kernelReal`. -/
noncomputable def KernelClass.chi : KernelClass → ℝ → Lengths → Mode → Mode → ℝ
  | .complex => Kernel.kernel
  | .real => kernelReal

/-- The second input the class admits: any field, or a real one. -/
def KernelClass.Admits : KernelClass → Coeff → Prop
  | .complex, _ => True
  | .real, b => IsReal b

theorem KernelClass.admits_of_isReal (k : KernelClass) {b : Coeff} (real : IsReal b) :
    k.Admits b := by
  cases k
  · trivial
  · exact real

theorem KernelClass.Admits.sub {k : KernelClass} {u v : Coeff} (hu : k.Admits u)
    (hv : k.Admits v) : k.Admits (u - v) := by
  cases k
  · trivial
  · exact Pressure.isReal_sub hu hv

theorem KernelClass.chi_le_one (k : KernelClass) {ρ : ℝ} (radius : 0 ≤ ρ) (L : Lengths)
    (p q : Mode) : k.chi ρ L p q ≤ 1 := by
  cases k
  · exact kernel_le_one radius L p q
  · exact kernelReal_le_one radius L p q

/-- `mass_B_le_kernel` or `mass_B_le_kernel_real` by class. -/
theorem KernelClass.mass_B_le (k : KernelClass) {ρ C : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    {a b : Coeff} (radius : 0 ≤ ρ) (solenoidal : Solenoidal L a) (mean : MeanZero a)
    (support_a : Supported Λ a) (support_b : Supported Λ b) (finite : InX ρ L a)
    (admits : k.Admits b) (factor : 0 ≤ C)
    (hC : ∀ p q, p ∈ Λ → q ∈ Λ → p ≠ 0 → q ≠ 0 → k.chi ρ L p q ≤ C) :
    mass ρ L (B L a b) ≤ ENNReal.ofReal C * mass ρ L a * moment ρ L b := by
  cases k
  · exact mass_B_le_kernel radius solenoidal mean support_a support_b finite factor hC
  · exact mass_B_le_kernel_real radius solenoidal mean support_a support_b finite admits
      factor hC

end Navier.Stokes3Analytic.Kernel

/-- info: 'Navier.Stokes3Analytic.Kernel.defect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.defect_nonneg

/-- info: 'Navier.Stokes3Analytic.Kernel.sine_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.sine_le_one

/-- info: 'Navier.Stokes3Analytic.Kernel.weight_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.weight_add_eq

/-- info: 'Navier.Stokes3Analytic.Kernel.kernel_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernel_le_one

/-- info: 'Navier.Stokes3Analytic.Kernel.norm_dot_le_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.norm_dot_le_sine

/-- info: 'Navier.Stokes3Analytic.Kernel.weighted_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.weighted_term_le

/-- info: 'Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel

/-- info: 'Navier.Stokes3Analytic.Kernel.mass_B_le_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.mass_B_le_kernel

/-- info: 'Navier.Stokes3Analytic.Kernel.sine_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.sine_sq

/-- info: 'Navier.Stokes3Analytic.Kernel.sine_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.sine_nonneg

/-- info: 'Navier.Stokes3Analytic.Kernel.kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernel_nonneg

/-- info: 'Navier.Stokes3Analytic.Kernel.weighted_term_le_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.weighted_term_le_kernel

/-- info: 'Navier.Stokes3Analytic.Kernel.pair_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.pair_mem

/-- info: 'Navier.Stokes3Analytic.Kernel.norm_kappa_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.norm_kappa_neg

/-- info: 'Navier.Stokes3Analytic.Kernel.sine_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.sine_neg

/-- info: 'Navier.Stokes3Analytic.Kernel.kernelReal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernelReal_eq

/-- info: 'Navier.Stokes3Analytic.Kernel.kernelReal_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernelReal_neg

/-- info: 'Navier.Stokes3Analytic.Kernel.kernelReal_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernelReal_le_one

/-- info: 'Navier.Stokes3Analytic.Kernel.kernel_le_two_kernelReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernel_le_two_kernelReal

/-- info: 'Navier.Stokes3Analytic.Kernel.kernelReal_le_of_kernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernelReal_le_of_kernel_le

/-- info: 'Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_real

/-- info: 'Navier.Stokes3Analytic.Kernel.mass_B_le_kernel_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.mass_B_le_kernel_real

/-- info: 'Navier.Stokes3Analytic.Kernel.KernelClass.admits_of_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.KernelClass.admits_of_isReal

/-- info: 'Navier.Stokes3Analytic.Kernel.KernelClass.Admits.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.KernelClass.Admits.sub

/-- info: 'Navier.Stokes3Analytic.Kernel.KernelClass.chi_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.KernelClass.chi_le_one

/-- info: 'Navier.Stokes3Analytic.Kernel.KernelClass.mass_B_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.KernelClass.mass_B_le

/-- info: 'Navier.Stokes3Analytic.Kernel.kernel_antitone_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernel_antitone_radius

/-- info: 'Navier.Stokes3Analytic.Kernel.kernelReal_antitone_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.kernelReal_antitone_radius

/-- info: 'Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_of_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_of_buffer

/-- info: 'Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_real_of_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Kernel.bilinear_estimate_kernel_real_of_buffer
