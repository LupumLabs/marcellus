import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Zoom

/-! # Limits for any fixed set of translation weights

The same scale applies to all horizontal translates. The additive
correction can survive only in the limit on the central face.
-/

namespace Max.Hypotheses.PolyMax.Germ

open Filter Topology

set_option autoImplicit false
noncomputable section

variable {α : Type*} {l : Filter α} {t X Y : α → ℝ} {x y : ℝ}
variable {k K d u v : ℕ} {F B C : ℝ × ℝ → ℝ}

private theorem samples (w : Fin (K+1) → ℝ) (m : ℝ) (c : ContinuousAt C 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y))
    (hu : 0 < u) (hv : 0 < v) (le : d ≤ u*(K+1)) (i : ℕ) (a : ℝ)
    (terms : ∀ j : Fin (K+1), Tendsto
      (fun z => F (t z ^ u * (X z + (j : ℝ)),t z ^ v * Y z) / t z ^ d) l
      (𝓝 (a * (x + (j : ℝ)) ^ i))) :
    Tendsto (fun z => perturbed F C w m (t z ^ u) (t z ^ u * X z,t z ^ v * Y z) / t z ^ d)
      l (𝓝 (a * moment w i x + if u*(K+1) = d then m * C 0 else 0)) := by
  have sum := tendsto_finsetSum Finset.univ (fun j _ => (terms j).const_mul (w j))
  have corr := power_limit ht ((c.tendsto.comp (pair_shrink ht hx hy hu hv)).const_mul m) le
  have eq : (∑ j, w j * (a * (x + (j : ℝ)) ^ i)) = a * moment w i x := by
    rw [moment,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm ..
  rw [eq] at sum
  apply (sum.add corr).congr'
  filter_upwards with z
  simp only [Function.comp_apply,perturbed,add_div,Finset.sum_div,mul_add,← mul_div_assoc]
  ring

theorem Orders.first_limit (O : Orders F B k K) (h : Prepared F B k K)
    (w : Fin (K+1) → ℝ) (m : ℝ) (c : ContinuousAt C 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun z => perturbed F C w m (t z ^ O.u)
      (t z ^ O.u * X z,t z ^ O.v * Y z) / (t z ^ O.u)^k) l
      (𝓝 (coef F k 0 * moment w k x)) := by
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le h.le) O.u_pos
  have res := samples (F := F) w m c ht hx hy O.u_pos O.v_pos lt.le k (coef F k 0)
  simp only [if_neg lt.ne',add_zero,pow_mul] at res
  apply res
  intro j
  have lim := zoom h.first ht (hx.add_const (j : ℝ)) hy O.u_pos O.v_pos
    (le_refl (O.u*k)) (fun _ => 0) fun i hi =>
      (O.first i hi).limit (analytic_coef h.first i) ht (hx.add_const (j : ℝ)) hy O.v_pos
  simpa only [Finset.sum_const_zero,zero_add,if_true,pow_mul] using! lim

theorem Orders.second_limit (O : Orders F B k K) (h : Prepared F B k K)
    {g : ℝ → ℝ} (g0 : ContinuousAt g 0)
    (factor : ∀ᶠ y in 𝓝 0, coef B O.r y = y^O.s * g y)
    (w : Fin (K+1) → ℝ) (m : ℝ) (c : ContinuousAt C 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun z => perturbed B C w m (t z ^ O.u)
      (t z ^ O.u * X z,t z ^ O.v * Y z) / t z ^ O.d) l
      (𝓝 (g 0 * moment w O.r x * y^O.s)) := by
  have lt := O.before.trans_le (Nat.mul_le_mul_left O.u O.L_le)
  have res := samples (F := B) w m c ht hx hy O.u_pos O.v_pos lt.le O.r (g 0 * y^O.s)
  rw [mul_right_comm]
  simp only [if_neg lt.ne',add_zero] at res
  apply res
  intro j
  have xj := hx.add_const (j : ℝ)
  let a := g 0 * (x + (j : ℝ)) ^ O.r * y ^ O.s
  let val (i : ℕ) := if O.r = i then a else 0
  have terms (i) (hi : i < O.L) :
      Tendsto (fun z => coef B i (t z ^ O.v * Y z) *
        (t z ^ O.u * (X z + (j : ℝ)))^i / t z ^ O.d) l (𝓝 (val i)) := by
    by_cases eq : i = O.r
    · subst i
      simpa only [val,a,if_pos O.term,if_true] using!
        coefficient_limit ht xj hy O.v_pos factor g0 O.term.ge
    rw [show val i = 0 from if_neg (Ne.symm eq)]
    exact (O.second i hi eq).limit (analytic_coef h.second i) ht xj hy O.v_pos
  have lim := zoom h.second ht xj hy O.u_pos O.v_pos O.before.le val terms
  have sum : (∑ i ∈ Finset.range O.L, val i) = a := by
    simp [val,Finset.mem_range.mpr O.r_lt]
  rw [sum,if_neg O.before.ne',add_zero] at lim
  rw [mul_right_comm (g 0)]
  exact lim

theorem Orders.center_limit (O : Orders F B k K) (h : Prepared F B k K)
    (w : Fin (K+1) → ℝ) (m : ℝ) (c : ContinuousAt C 0)
    (ht : Tendsto t l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => perturbed B C w m (t z ^ O.u)
      (t z ^ O.u * X z,0) / (t z ^ O.u)^O.L) l
      (𝓝 (coef B O.L 0 * moment w O.L x + if O.L = K+1 then m * C 0 else 0)) := by
  have hy := tendsto_const_nhds (f := l) (x := (0 : ℝ))
  have res := samples (F := B) w m c ht hx hy O.u_pos O.v_pos
    (Nat.mul_le_mul_left O.u O.L_le) O.L (coef B O.L 0)
  have eq : O.u*(K+1) = O.u*O.L ↔ O.L = K+1 :=
    ⟨fun e => (Nat.eq_of_mul_eq_mul_left O.u_pos e).symm,fun e => by rw [e]⟩
  simp only [eq,mul_zero,pow_mul] at res
  apply res
  intro j
  have lim := zoom h.second ht (hx.add_const (j : ℝ)) hy O.u_pos O.v_pos
    (le_refl (O.u*O.L)) (fun _ => 0) (by
      intro i hi
      simp only [mul_zero,O.center i hi,zero_mul,zero_div]
      exact tendsto_const_nhds)
  simpa only [Finset.sum_const_zero,zero_add,if_true,pow_mul,mul_zero] using! lim

end
end Max.Hypotheses.PolyMax.Germ
