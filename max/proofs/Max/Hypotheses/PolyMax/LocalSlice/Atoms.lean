import Max.Hypotheses.PolyMax.LocalSlice.Capacity

/-! # Independent moment arrays from distinct points in a square -/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Module Finset MvPolynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The observation associated to a discrete complex measure. -/
def atoms (z : ι → ℝ × ℝ) : (ι → ℂ) →ₗ[ℂ] Observation :=
  LinearMap.mk₂ ℂ (fun c g => ∑ i, c i * g (z i))
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_sum, mul_assoc])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_sum, mul_left_comm])

private def coords (z : ℝ × ℝ) : Fin 2 → ℂ := ![z.1, z.2]

/-- Every observation with zero monomial moments annihilates all polynomials. -/
theorem polynomial_zero {L : Observation} (zero : moments L = 0)
    (P : MvPolynomial (Fin 2) ℂ) : L (fun z => eval (coords z) P) = 0 := by
  have eq : (fun z => eval (coords z) P) =
      ∑ m ∈ P.support, P.coeff m • mon (m 0) (m 1) := by
    funext z
    conv_lhs => rw [P.as_sum, map_sum]
    rw [Finset.sum_apply]
    exact sum_congr rfl fun m _ => by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      rfl
  rw [eq, map_sum]
  exact sum_eq_zero fun m _ => by
    rw [map_smul, show L (mon (m 0) (m 1)) = 0 from congrFun (congrFun zero _) _, smul_zero]

variable {z : ι → ℝ × ℝ}

theorem atoms_injective (inj : Function.Injective z) :
    Function.Injective (moments.comp (atoms z)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c zero
  funext i
  have step (j : ι) : ∃ P : MvPolynomial (Fin 2) ℂ,
      eval (coords (z i)) P = 1 ∧ (j ≠ i → eval (coords (z j)) P = 0) := by
    by_cases eq : j = i
    · exact ⟨1, by simp, by simp [eq]⟩
    have diff : coords (z i) ≠ coords (z j) := by
      intro h
      have a := congrFun h 0
      have b := congrFun h 1
      exact eq (inj (Prod.ext (by simpa [coords] using a.symm) (by simpa [coords] using b.symm)))
    obtain ⟨l, hl⟩ := Function.ne_iff.mp diff
    exact ⟨(X l - C (coords (z j) l)) * C (coords (z i) l - coords (z j) l)⁻¹,
      by simp [sub_ne_zero.mpr hl], by simp⟩
  choose P one vanish using step
  have e : ∑ j, c j * eval (coords (z j)) (∏ l, P l) = 0 :=
    polynomial_zero (L := atoms z c) zero _
  rw [sum_eq_single_of_mem i (mem_univ _)] at e
  · simpa [one] using e
  · intro j _ ne
    rw [map_prod, prod_eq_zero (mem_univ j) (vanish j ne), mul_zero]

theorem atoms_bound (small : ∀ i, ‖z i‖ ≤ 1) (c : ι → ℂ) (a b : ℕ) :
    ‖atoms z c (mon a b)‖ ≤ ∑ i, ‖c i‖ := by
  refine (norm_sum_le _ (fun i => c i * mon a b (z i))).trans (sum_le_sum fun i _ => ?_)
  have s := small i
  rw [Prod.norm_def, max_le_iff] at s
  rw [mon, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real]
  exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀
    (pow_le_one₀ (norm_nonneg _) s.1) (by positivity) (pow_le_one₀ (norm_nonneg _) s.2))

/-- The field equations at the support imply the required series identities. -/
theorem atoms_supported {p : Series} {v w u : Space} {r : ℝ}
    (small : ∀ i, ‖z i‖ ≤ 1)
    {F : ι → Space}
    (series : ∀ i, HasSum (fun n => Leading.term p n (r • planePoint v w u r (z i))) (F i))
    (zero : ∀ i, ⟪F i, v⟫ = 0 ∧ ⟪F i, w⟫ = 0)
    (c : ι → ℂ) : Supported p v w u r (atoms z c) := by
  refine ⟨⟨_, atoms_bound small c⟩, fun a b => ?_⟩
  have vanish (q : Space) (hz : ∀ i, ⟪F i, q⟫ = 0) : Vanishes (shift (atoms z c) a b) p v w u r q := by
    have each (i : ι) : HasSum (fun n =>
        c i * (mon a b (z i) * ((r : ℂ) ^ n * sample p n v w u r q (z i)))) 0 := by
      let g := innerSL ℝ q
      have hs := (series i).map g g.continuous
      rw [show g (F i) = 0 from by simpa [g, real_inner_comm q] using hz i] at hs
      have h' := Complex.hasSum_ofReal.mpr hs
      rw [Complex.ofReal_zero] at h'
      simpa [g, Leading.term_smul, real_inner_smul_right, sample, real_inner_comm q]
        using (h'.mul_left (mon a b (z i))).mul_left (c i)
    have sum := hasSum_sum (s := univ) (fun i _ => each i)
    rw [sum_const_zero] at sum
    change HasSum (fun n => (r : ℂ) ^ n * ∑ i, c i *
      (mon a b (z i) * sample p n v w u r q (z i))) 0
    simpa only [mul_sum, mul_left_comm] using sum
  exact ⟨vanish v (fun i => (zero i).1), vanish w (fun i => (zero i).2)⟩

end
end Max.Hypotheses.PolyMax.LocalSlice
