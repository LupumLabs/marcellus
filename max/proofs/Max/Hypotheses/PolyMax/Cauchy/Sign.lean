import Max.Hypotheses.PolyMax.Cauchy.Interpolation

/-! # The sign obstruction between adjacent samples

Clearing the poles of an extremal interpolant gives a continuous numerator
which is nonzero even at the poles. For two complementary interpolants, the
product of the numerators has constant sign between adjacent samples.
Higher-order cancellation at each endpoint forces opposite signs if one
omitted pole is inside the interval and the other outside.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Axial Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

private theorem opposite {f g h : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (af : AnalyticAt ℝ f x) (ag : AnalyticAt ℝ g x) (sum : f = g + h)
    (of' : ↑(k + 1) ≤ analyticOrderAt f x) (og : analyticOrderAt g x = ↑k) :
    ∀ᶠ y in 𝓝[≠] x, g y * h y < 0 := by
  obtain ⟨F, aF, fF⟩ := (natCast_le_analyticOrderAt af).mp of'
  obtain ⟨G, aG, nz, gG⟩ := ag.analyticOrderAt_eq_natCast.mp og
  have c : ContinuousAt (fun y => G y * ((y - x) * F y - G y)) x :=
    aG.continuousAt.mul (((continuousAt_id.sub continuousAt_const).mul
      aF.continuousAt).sub aG.continuousAt)
  have neg : G x * ((x - x) * F x - G x) < 0 := by
    simpa using neg_neg_of_pos (mul_self_pos.mpr nz)
  filter_upwards [self_mem_nhdsWithin, fF.filter_mono nhdsWithin_le_nhds,
    gG.filter_mono nhdsWithin_le_nhds,
    (c.eventually_lt continuousAt_const neg).filter_mono nhdsWithin_le_nhds] with y hy hf hg hn
  have ne : y ≠ x := hy
  have eq : h y = f y - g y := by rw [sum, Pi.add_apply, add_sub_cancel_left]
  rw [eq, hf, hg, smul_eq_mul, smul_eq_mul, pow_succ]
  calc
    _ = ((y - x) ^ k) ^ 2 * (G y * ((y - x) * F y - G y)) := by ring
    _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (pow_ne_zero k (sub_ne_zero.mpr ne))) hn

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {a c : ι → ℝ} {m : ℕ}
  {s : Finset ℝ} {l : ℝ → ℕ} {i j : ι}

private def delta (m : ℕ) (x : ℝ) := x * |x| ^ (m - 1)

private theorem delta_pos {x : ℝ} (h : 0 < x) : 0 < delta m x :=
  mul_pos h (pow_pos (abs_pos.mpr h.ne') _)

private theorem delta_neg {x : ℝ} (h : x < 0) : delta m x < 0 :=
  mul_neg_of_neg_of_pos h (pow_pos (abs_pos.mpr h.ne) _)

private theorem delta_ne {x : ℝ} (h : x ≠ 0) : delta m x ≠ 0 :=
  mul_ne_zero h (pow_ne_zero _ (abs_ne_zero.mpr h))

private theorem cancel (hm : 0 < m) (even : Even m) {x : ℝ} (hx : x ≠ 0) :
    delta m x * kernel m x = 1 := by
  rw [delta, kernel_of_even even, ← mul_div_assoc, div_eq_one_iff_eq
    (pow_ne_zero _ (abs_ne_zero.mpr hx)), mul_right_comm, ← sq, ← sq_abs, ← pow_add]
  congr 1
  omega

private def numerator (I : Finset ι) (a c : ι → ℝ) (m : ℕ) (x : ℝ) :=
  ∑ i ∈ I, c i * ∏ j ∈ I.erase i, delta m (x - a j)

private theorem continuous_numerator : Continuous (numerator I a c m) := by
  unfold numerator delta
  fun_prop

private theorem cleared (hm : 0 < m) (even : Even m) {x : ℝ}
    (off : ∀ i ∈ I, x ≠ a i) (c : ι → ℝ) :
    numerator I a c m x = (∏ i ∈ I, delta m (x - a i)) * reciprocalSum I a c m x := by
  rw [numerator, reciprocalSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase I (fun j => delta m (x - a j)) hi]
  conv_lhs => rw [← one_mul (c i), ← cancel hm even (sub_ne_zero.mpr (off i hi))]
  ring

private theorem numerator_ne (hm : 0 < m) (even : Even m) (ha : Set.InjOn a I)
    (full : Full I a c m s l) {x : ℝ} (hx : x ∉ s) : numerator I a c m x ≠ 0 := by
  by_cases off : ∀ i ∈ I, x ≠ a i
  · rw [cleared hm even off]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun i hi => delta_ne (sub_ne_zero.mpr (off i hi))) ?_
    apply (analytic_sum off c m).analyticOrderAt_eq_zero.mp
    simp [full.order x off, hx]
  push Not at off
  obtain ⟨i, hi, rfl⟩ := off
  rw [numerator, sum_eq_single_of_mem i hi]
  · refine mul_ne_zero (full.coeff i hi) (prod_ne_zero_iff.mpr fun j hj =>
      delta_ne (sub_ne_zero.mpr ?_))
    exact fun eq => (mem_erase.mp hj).1 (ha (mem_erase.mp hj).2 hi eq.symm)
  · intro j _ ne
    rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm, hi⟩) (by simp [delta]), mul_zero]

private theorem endpoint {g h : ι → ℝ} (hi : i ∈ I) (hj : j ∈ I)
    (hm : 0 < m) (even : Even m)
    (full : Full (I.erase i) a g m s l)
    (sum : reciprocalSum I a c m =
      reciprocalSum (I.erase i) a g m + reciprocalSum (I.erase j) a h m)
    {x : ℝ} (hx : x ∈ s) (away : ∀ i ∈ I, x ≠ a i)
    (extra : ↑(l x + 1) ≤ analyticOrderAt (reciprocalSum I a c m) x) :
    ∀ᶠ y in 𝓝[≠] x, (numerator (I.erase i) a g m y * numerator (I.erase j) a h m y) *
      (delta m (y - a i) * delta m (y - a j)) < 0 := by
  have off (k) (hk : k ∈ I.erase i) := away k (mem_erase.mp hk).2
  have eq := full.order x off
  rw [if_pos hx] at eq
  have opp := opposite (analytic_sum away c m) (analytic_sum off g m) sum extra eq
  have safe : ∀ᶠ y in 𝓝[≠] x, ∀ k ∈ I, y ≠ a k :=
    (eventually_all_finset I).mpr fun k hk => eventually_ne_nhdsWithin (away k hk)
  filter_upwards [opp, safe] with y hy good
  have ne : (∏ k ∈ I, delta m (y - a k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k hk => delta_ne (sub_ne_zero.mpr (good k hk))
  have clear (k) (hk : k ∈ I) (d : ι → ℝ) :
      numerator (I.erase k) a d m y * delta m (y - a k) =
        (∏ u ∈ I, delta m (y - a u)) * reciprocalSum (I.erase k) a d m y := by
    rw [cleared hm even (fun u hu => good u (mem_erase.mp hu).2), mul_right_comm,
      prod_erase_mul I (fun u => delta m (y - a u)) hk]
  rw [mul_mul_mul_comm, clear i hi g, clear j hj h, mul_mul_mul_comm, ← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ne) hy

private theorem sign_conflict {Q D : ℝ → ℝ} {r t : ℝ} (lt : r < t)
    (cQ : Continuous Q) (cD : Continuous D)
    (nz : ∀ x ∈ Set.Ioo r t, Q x ≠ 0) (change : D r * D t < 0)
    (left : ∀ᶠ x in 𝓝[≠] r, Q x * D x < 0)
    (right : ∀ᶠ x in 𝓝[≠] t, Q x * D x < 0) : False := by
  have near {x : ℝ} (h : D x ≠ 0) (neg : ∀ᶠ y in 𝓝[≠] x, Q y * D y < 0) :
      ∀ᶠ y in 𝓝[≠] x, Q y * D x < 0 := by
    have pos : ∀ᶠ y in 𝓝 x, 0 < D y * D x :=
      continuousAt_const.eventually_lt (cD.continuousAt.mul continuousAt_const) (mul_self_pos.mpr h)
    filter_upwards [neg, pos.filter_mono nhdsWithin_le_nhds] with y hn hp
    rw [mul_pos_iff] at hp
    rw [mul_neg_iff] at hn ⊢
    grind
  have left' := near (left_ne_zero_of_mul change.ne) left
  have right' := near (right_ne_zero_of_mul change.ne) right
  obtain ⟨u, hu, hu'⟩ := ((show ∀ᶠ x in 𝓝[>] r, x ∈ Set.Ioo r t from Ioo_mem_nhdsGT lt).and
    (left'.filter_mono (nhdsGT_le_nhdsNE r))).exists
  obtain ⟨v, hv, hv'⟩ := ((show ∀ᶠ x in 𝓝[<] t, x ∈ Set.Ioo r t from Ioo_mem_nhdsLT lt).and
    (right'.filter_mono (nhdsLT_le_nhdsNE t))).exists
  have inter {x y} (hx : x ∈ Set.Ioo r t) (hy : y ∈ Set.Ioo r t)
      (p : Q x < 0) (q : 0 < Q y) : False := by
    obtain ⟨z, hz, h⟩ := isPreconnected_Ioo.intermediate_value hx hy cQ.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (Q x) (Q y) from ⟨p.le, q.le⟩)
    exact nz z hz h
  rw [mul_neg_iff] at hu' hv' change
  rcases change with e | e
  · exact inter hu hv (by grind) (by grind)
  · exact inter hv hu (by grind) (by grind)

/-- Higher-order cancellation at both ends cannot occur if exactly one
of the two omitted poles lies between adjacent sample points. -/
theorem impossible_split {g h : ι → ℝ} (hi : i ∈ I) (hj : j ∈ I)
    (hm : 0 < m) (even : Even m) (ha : Set.InjOn a I)
    (fg : Full (I.erase i) a g m s l) (fh : Full (I.erase j) a h m s l)
    (sum : reciprocalSum I a c m =
      reciprocalSum (I.erase i) a g m + reciprocalSum (I.erase j) a h m)
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i)
    {r t : ℝ} (hr : r ∈ s) (ht : t ∈ s) (p : r < a i) (q : a i < t)
    (outside : a j < r ∨ t < a j) (gap : ∀ z ∈ Set.Ioo r t, z ∉ s)
    (er : ↑(l r + 1) ≤ analyticOrderAt (reciprocalSum I a c m) r)
    (et : ↑(l t + 1) ≤ analyticOrderAt (reciprocalSum I a c m) t) : False := by
  let Q (y) := numerator (I.erase i) a g m y * numerator (I.erase j) a h m y
  let D (y) := delta m (y - a i) * delta m (y - a j)
  have nz (x) (hx : x ∈ Set.Ioo r t) : Q x ≠ 0 :=
    mul_ne_zero (numerator_ne hm even (ha.mono (coe_subset.mpr (erase_subset _ _))) fg (gap x hx))
      (numerator_ne hm even (ha.mono (coe_subset.mpr (erase_subset _ _))) fh (gap x hx))
  refine sign_conflict (D := D) (p.trans q) (continuous_numerator.mul continuous_numerator)
    (by unfold D delta; fun_prop) nz ?_ (endpoint hi hj hm even fg sum hr (away _ hr) er)
      (endpoint hi hj hm even fg sum ht (away _ ht) et)
  unfold D
  rw [mul_mul_mul_comm]
  refine mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (delta_neg (sub_neg.mpr p)) (delta_pos (sub_pos.mpr q))) ?_
  rcases outside with h | h
  · exact mul_pos (delta_pos (sub_pos.mpr h)) (delta_pos (sub_pos.mpr (h.trans (p.trans q))))
  · exact mul_pos_of_neg_of_neg (delta_neg (sub_neg.mpr ((p.trans q).trans h)))
      (delta_neg (sub_neg.mpr h))

end
end Max.Hypotheses.PolyMax.Cauchy
