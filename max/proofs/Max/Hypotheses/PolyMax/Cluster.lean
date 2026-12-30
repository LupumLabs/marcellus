import Max.Hypotheses.Electrostatics.SphereBalanceKernel
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Positive interpolation of axial field values and slopes

A latitude t represents two equally charged sites at opposite ends of
a horizontal chord of the unit circle. The axial field of a unit pair
is the derivative in t of a function vanishing at both poles. So is a
linear combination of the field and its spatial derivative. The two
primitives have distinct singular orders at the first branch point.
-/

namespace Max.Hypotheses.PolyMax.Cluster

set_option autoImplicit false
noncomputable section

open Set Filter Topology Module

private def D (z t : ℝ) := 1 + z ^ 2 - 2 * z * t

/-- Axial Coulomb field of a unit pair at latitude t. -/
def pair (t z : ℝ) := (z - t) / √(1 + z ^ 2 - 2 * z * t) ^ 3

private def slope (z t : ℝ) := (D z t - 3 * (z - t) ^ 2) / √(D z t) ^ 5

private def P (z t : ℝ) := ((z * t - 1) / √(D z t) + 1) / z ^ 2
private def Q (z t : ℝ) := (1 - t ^ 2) / √(D z t) ^ 3

variable {z t : ℝ}

private theorem pos (hz : z ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < D z t := by
  unfold D
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz.2), mul_le_mul_of_nonneg_left ht.2 hz.1.le]

private theorem ends (hz : z ∈ Ioo (0 : ℝ) 1) :
    P z (-1) = 0 ∧ P z 1 = 0 ∧ Q z (-1) = 0 ∧ Q z 1 = 0 := by
  have h := sub_pos.mpr hz.2
  have g : 0 < 1 + z := by linarith [hz.1]
  have a : D z (-1) = (1 + z) ^ 2 := by unfold D; ring
  have b : D z 1 = (1 - z) ^ 2 := by unfold D; ring
  unfold P Q
  rw [a, b, Real.sqrt_sq g.le, Real.sqrt_sq h.le]
  have := hz.1
  constructor
  · field_simp
    ring
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp
  ring

private theorem deriv_pair (h : 0 < D z t) : HasDerivAt (pair t) (slope z t) z := by
  have hd : HasDerivAt (fun x => D x t) (2 * z - 2 * t) z := by
    unfold D
    convert! (((hasDerivAt_id' z).fun_pow 2).const_add 1).sub
      (((hasDerivAt_id' z).const_mul 2).mul_const t) using 1
    ring
  convert! ((hasDerivAt_id' z).sub_const t).fun_div ((hd.sqrt h.ne').fun_pow 3)
    (by positivity) using 1
  unfold slope
  norm_num
  field_simp
  rw [Real.sq_sqrt h.le]

private theorem deriv_PQ (hz : 0 < z) (h : 0 < D z t) :
    HasDerivAt (P z) (pair t z) t ∧
    HasDerivAt (Q z) (z * slope z t + 2 * pair t z) t := by
  have hd : HasDerivAt (D z) (-(2*z)) t := by
    simpa [D] using! ((hasDerivAt_id' t).const_mul (2*z)).const_sub (1 + z^2)
  have hr := hd.sqrt h.ne'
  constructor
  · convert! (((((hasDerivAt_id' t).const_mul z).sub_const 1).fun_div hr
      (by positivity)).add_const 1).div_const (z^2) using 1
    change (z - t) / √(D z t) ^ 3 = _
    field_simp
    rw [Real.sq_sqrt h.le]
    unfold D
    ring
  · convert! (((hasDerivAt_id' t).fun_pow 2).const_sub 1).fun_div (hr.fun_pow 3)
      (by positivity) using 1
    change z * slope z t + 2 * ((z - t) / √(D z t) ^ 3) = _
    unfold slope
    norm_num
    field_simp
    rw [Real.sq_sqrt h.le]
    unfold D
    ring

private def pole (z : ℝ) := (1 + z^2) / (2*z)

private theorem before (hz : 0 < z) : t < pole z ↔ 0 < D z t := by
  rw [pole, lt_div_iff₀ (by positivity)]
  unfold D
  constructor <;> intro h <;> linarith

private theorem pole_uniq {y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (he : pole z = pole y) : z = y := by
  have h : z * y < 1 := by nlinarith [mul_lt_mul_of_pos_left hy.2 hz.1, hz.2]
  have h₁ := hz.1
  have h₂ := hy.1
  unfold pole at he
  field_simp at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z - y) * (1 - z * y) = 0 by linarith)).resolve_right
  exact (sub_pos.mpr h).ne'

private def term (z a b t : ℝ) := a * P z t + b * Q z t

private theorem analytic (a b : ℝ) (h : 0 < D z t) :
    AnalyticAt ℝ (term z a b) t := by
  have hr : AnalyticAt ℝ (fun x => √(D z x)) t := by
    have ha : AnalyticAt ℝ (D z) t := by unfold D; fun_prop
    simp_rw [Real.sqrt_eq_rpow]
    have hc : AnalyticAt ℝ (fun x => Real.exp (Real.log (D z x) * (1 / 2))) t := by
      fun_prop (disch := exact h.ne')
    apply hc.congr
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact (Real.rpow_def_of_pos hx _).symm
  unfold term P Q
  simp only [div_eq_mul_inv]
  fun_prop (disch := positivity)

private theorem boundary {x : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f x)
    (he : ∀ t < x, f t = 0) : f x = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := (0 : ℝ)) (f := 𝓝[<] x))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact he t ht

private theorem singular {a b : ℝ} {g : ℝ → ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hg : ContinuousAt g (pole z))
    (he : ∀ t < pole z, term z a b t + g t = 0) : a = 0 ∧ b = 0 := by
  have hp := hz.1
  have h₁ : 1 < pole z := (before hp).mpr (pos hz (by norm_num))
  have h₂ : z * pole z < 1 := by
    unfold pole
    field_simp
    nlinarith [hz.2]
  have zero : D z (pole z) = 0 := by
    unfold D pole
    field_simp
    ring
  have hs : ContinuousAt (fun t => √(D z t)) (pole z) := by unfold D; fun_prop
  have hb := boundary (x := pole z) (f := fun t =>
    a * ((z*t-1) + √(D z t)) / z^2 * D z t + b * (1-t^2) + g t * √(D z t)^3)
    (by unfold D; fun_prop) (by
      intro t ht
      have hd := (before hp).mp ht
      have e := he t ht
      unfold term P Q at e
      calc
        _ = (a * (((z*t-1) / √(D z t) + 1) / z^2) +
              b * ((1-t^2) / √(D z t)^3) + g t) * √(D z t)^3 := by
          field_simp
          rw [Real.sq_sqrt hd.le]
          ring
        _ = 0 := by rw [e, zero_mul])
  simp only [zero, mul_zero, zero_add, Real.sqrt_zero, zero_pow (by decide : 3 ≠ 0),
    add_zero] at hb
  have h := (mul_eq_zero.mp hb).resolve_right (by nlinarith)
  subst b
  have ha := boundary (x := pole z) (f := fun t =>
    a * ((z*t-1) + √(D z t)) / z^2 + g t * √(D z t))
    (by unfold D; fun_prop) (by
      intro t ht
      have hd := (before hp).mp ht
      have e := he t ht
      simp only [term, P, zero_mul, add_zero] at e
      calc
        _ = (a * (((z*t-1) / √(D z t) + 1) / z^2) + g t) * √(D z t) := by
          field_simp
        _ = 0 := by rw [e, zero_mul])
  simp only [zero, Real.sqrt_zero, mul_zero, add_zero] at ha
  have h' := (div_eq_zero_iff.mp ha).resolve_right (by positivity)
  exact ⟨(mul_eq_zero.mp h').resolve_right (sub_neg.mpr h₂).ne, rfl⟩

variable {ι : Type*} [Fintype ι] {x a b : ι → ℝ}

/-- Continue up to the nearest singularity with an active coefficient. -/
private theorem independent (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    (vanish : ∀ᶠ t in 𝓝 0, ∑ i, term (x i) (a i) (b i) t = 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  classical
  intro k
  by_contra hk
  let s := Finset.univ.filter fun i => ¬ (a i = 0 ∧ b i = 0)
  obtain ⟨i, hi, small⟩ := s.exists_min_image (fun i => pole (x i))
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let u (i : ι) := term (x i) (a i) (b i)
  let f (t : ℝ) := ∑ j ∈ s, u j t
  have hf : AnalyticOnNhd ℝ f (Iio (pole (x i))) := by
    intro t ht
    exact Finset.analyticAt_fun_sum s fun j hj =>
      analytic _ _ ((before (hx j).1).mp (lt_of_lt_of_le ht (small j hj)))
  have hv : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [vanish] with t ht
    change (∑ j ∈ s, u j t) = 0
    rw [← ht]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hn
    have h := not_not.mp (fun h => hn (Finset.mem_filter.mpr ⟨hj, h⟩))
    simp only [u, term, h.1, h.2, zero_mul, zero_add]
  have ho : 0 ∈ Iio (pole (x i)) := (before (hx i).1).mpr (pos (hx i) (by norm_num))
  have he := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Iio ho hv
  have hg : AnalyticAt ℝ (fun t => ∑ j ∈ s.erase i, u j t) (pole (x i)) := by
    apply Finset.analyticAt_fun_sum
    intro j hj
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hlt := (small j hjs).lt_of_ne fun eq =>
      hne (inj (pole_uniq (hx j) (hx i) eq.symm))
    exact analytic _ _ ((before (hx j).1).mp hlt)
  apply (Finset.mem_filter.mp hi).2
  refine singular (hx i) hg.continuousAt fun t ht => ?_
  change u i t + ∑ j ∈ s.erase i, u j t = 0
  rw [Finset.add_sum_erase s (fun j => u j t) hi]
  exact he ht

private theorem annihilate (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    (nonpos : ∀ t ∈ Ioo (-1 : ℝ) 1,
      ∑ i, (a i * pair t (x i) + b i * (x i * slope (x i) t + 2 * pair t (x i))) ≤ 0) :
    ∀ i, a i = 0 ∧ b i = 0 := by
  let f (t : ℝ) := ∑ i, term (x i) (a i) (b i) t
  let g (t : ℝ) := ∑ i, (a i * pair t (x i) + b i * (x i * slope (x i) t + 2 * pair t (x i)))
  have hd (t) (ht : t ∈ Icc (-1 : ℝ) 1) : HasDerivAt f (g t) t := by
    unfold f g
    apply HasDerivAt.fun_sum
    intro i _
    obtain ⟨hP, hQ⟩ := deriv_PQ (hx i).1 (pos (hx i) ht)
    exact (hP.const_mul _).add (hQ.const_mul _)
  have hm : AntitoneOn f (Icc (-1 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact nonpos
  have hl : f (-1) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [term, (ends (hx i)).1, (ends (hx i)).2.2.1]
  have hr : f 1 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [term, (ends (hx i)).2.1, (ends (hx i)).2.2.2]
  apply independent hx inj
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with t ht
  exact le_antisymm ((hm (by norm_num) ht ht.1).trans hl.le)
    (hr.ge.trans (hm ht (by norm_num) ht.2))

private abbrev Data (ι : Type*) := (ι → ℝ) × (ι → ℝ)
private abbrev Latitude := Ioo (-1 : ℝ) 1

private def column (x : ι → ℝ) (t : Latitude) : Data ι :=
  (fun i => pair t (x i), fun i => x i * slope (x i) t + 2 * pair t (x i))

private theorem sign (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    (l : Dual ℝ (Data ι)) (hl : l ≠ 0) : ∃ t, 0 < l (column x t) := by
  classical
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let A (i : ι) := l (e i, 0)
  let B (i : ι) := l (0, e i)
  have coords (v : Data ι) : l v = ∑ i, (A i * v.1 i + B i * v.2 i) := by
    have expand : (∑ i, (v.1 i • (e i, (0 : ι → ℝ)) + v.2 i • ((0 : ι → ℝ), e i))) = v := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, e, Pi.single_apply]
    calc
      _ = l (∑ i, (v.1 i • (e i, (0 : ι → ℝ)) + v.2 i • ((0 : ι → ℝ), e i))) :=
        congrArg l expand.symm
      _ = _ := by simp only [map_sum, map_add, map_smul, smul_eq_mul, A, B, mul_comm]
  by_contra! h
  have hz := annihilate (a := A) (b := B) hx inj fun t ht =>
    (coords (column x ⟨t, ht⟩)).ge.trans (h _)
  apply hl
  apply LinearMap.ext
  intro v
  rw [coords, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [(hz i).1, (hz i).2, zero_mul, zero_mul, add_zero]

/-- Unit total charge suffices to realize all small values and first derivatives
at any finite set of positive axial points inside the unit circle. -/
theorem interpolate (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (inj : Function.Injective x)
    (A B : ι → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∃ m ≤ 2 * Fintype.card ι + 1,
    ∃ t w : Fin m → ℝ, Function.Injective t ∧ (∀ j, t j ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
      ∀ i, (∑ j, w j * pair (t j) (x i)) = ε * A i ∧
        HasDerivAt (fun z => ∑ j, w j * pair (t j) z) (ε * B i) (x i) := by
  letI : Nonempty Latitude := ⟨⟨0, by norm_num⟩⟩
  let v : Data ι := (A, fun i => x i * B i + 2 * A i)
  have h := Electrostatics.SpherePolynomial.Balance.interior_hull (column x) (sign hx inj)
  have hc : Continuous (fun ε : ℝ => ε • v) := continuous_id.smul continuous_const
  have ht : ∀ᶠ ε : ℝ in 𝓝 0, ε • v ∈ convexHull ℝ (range (column x)) :=
    hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (by simpa using h))
  filter_upwards [ht] with ε hε
  obtain ⟨κ, hκ, y, w, sub, indep, hw, hw1, eq⟩ := eq_pos_convex_span_of_mem_convexHull hε
  choose p hp using range_subset_iff.mp sub
  let e := (Fintype.equivFin κ).symm
  have hm : Fintype.card κ ≤ finrank ℝ (Data ι) + 1 :=
    indep.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
  rw [finrank_prod, finrank_pi, ← two_mul] at hm
  refine ⟨_, hm, fun j => p (e j), w ∘ e, ?_, fun j => (p (e j)).property,
    fun j => hw (e j), (Equiv.sum_comp e w).trans hw1, fun i => ?_⟩
  · intro j k he
    apply e.injective
    apply indep.injective
    rw [← hp, ← hp, Subtype.ext he]
  have comb : ∑ j, w (e j) • column x (p (e j)) = ε • v := by
    simp only [hp]
    rw [Equiv.sum_comp e (fun j => w j • y j), eq]
  have first := congrArg (fun u : Data ι => u.1 i) comb
  have second := congrArg (fun u : Data ι => u.2 i) comb
  simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, column, v] at first second
  refine ⟨first, ?_⟩
  have hs : ∑ j, w (e j) * slope (x i) (p (e j)) = ε * B i := by
    apply mul_left_cancel₀ (hx i).1.ne'
    calc
      _ = (∑ j, w (e j) * (x i * slope (x i) (p (e j)) + 2 * pair (p (e j)) (x i))) -
           2 * (∑ j, w (e j) * pair (p (e j)) (x i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [first, second]; ring
  rw [← hs]
  exact HasDerivAt.fun_sum fun j _ =>
    (deriv_pair (pos (hx i) (Ioo_subset_Icc_self (p (e j)).property))).const_mul _

end
end Max.Hypotheses.PolyMax.Cluster
