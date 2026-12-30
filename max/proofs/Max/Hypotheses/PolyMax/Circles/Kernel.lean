import Max.Hypotheses.PolyMax.Cauchy.Gap
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Real powers on the testing interval

Dividing by the kernel of any auxiliary node and differentiating multiplies
each coefficient by the displacement from that node, up to a common factor.
Cuts between successive changes of sign give a variation bound. Cuts placed
at the nodes themselves remove coefficients and give the Chebyshev bound.
-/

namespace Max.Hypotheses.PolyMax.Circles

open Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {b t v : ℝ}

def profile (u c : ι → ℝ) (b t : ℝ) : ℝ :=
  ∑ i, c i * (1 - u i * t) ^ (-b)

theorem base_pos (hv : v ∈ Set.Ioo (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < 1 - v * t := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg v)
  rw [← abs_mul, mul_one] at h
  exact sub_pos.mpr ((le_abs_self _).trans_lt (h.trans_lt (abs_lt.mpr hv)))

private theorem analytic_power (b : ℝ) (h : 0 < 1 - v * t) :
    AnalyticAt ℝ (fun x => (1 - v * x) ^ b) t := by
  have a : AnalyticAt ℝ (fun x => 1 - v * x) t :=
    analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)
  refine ((a.log h).mul (analyticAt_const (v := b))).rexp.congr ?_
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact (Real.rpow_def_of_pos hx _).symm

theorem analytic_profile (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (c : ι → ℝ) (b : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    AnalyticAt ℝ (profile u c b) t := by
  refine analyticAt_fun_sum univ (f := fun i x => c i * (1 - u i * x) ^ (-b)) ?_
  exact fun i _ => analyticAt_const.mul (analytic_power _ (base_pos (hu i) ht))

private theorem deriv_term {a : ℝ} (ha : 0 < 1 - a * t) (hv : 0 < 1 - v * t)
    (b d : ℝ) :
    HasDerivAt (fun x => (1 - v * x) ^ b * (d * (1 - a * x) ^ (-b)))
      (b * (1 - v * t) ^ (b - 1) * (d * (a - v) * (1 - a * t) ^ (-(b + 1)))) t := by
  have pow (x p : ℝ) (hx : 0 < 1 - x * t) :=
    (((hasDerivAt_id' t).const_mul x).const_sub 1).rpow_const (p := p) (Or.inl hx.ne')
  convert! (pow v b hv).fun_mul ((pow a (-b) ha).const_mul d) using 1
  have split (p x : ℝ) (hx : 0 < x) : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [show -(b + 1) = -b - 1 by ring, split (-b) _ ha, split b _ hv]
  ring

private theorem deriv_profile (hu : ∀ i, 0 < 1 - u i * t) (hv : 0 < 1 - v * t)
    (c : ι → ℝ) (b : ℝ) :
    HasDerivAt ((fun x => (1 - v * x) ^ b) * profile u c b)
      (b * (1 - v * t) ^ (b - 1) * profile u (fun i => c i * (u i - v)) (b + 1) t) t := by
  simp only [profile, Pi.mul_def, mul_sum]
  exact HasDerivAt.fun_sum (A := fun i x => (1 - v * x) ^ b * (c i * (1 - u i * x) ^ (-b)))
    (u := univ) fun i _ => deriv_term (hu i) hv b (c i)

private theorem cut_bound (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (hb : 0 < b) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) {n : ℕ}
    (bound : ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) →
      ∑ x ∈ s, analyticOrderAt (profile u (fun i => c i * (u i - v)) (b + 1)) x ≤ ↑n)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ x ∈ s, analyticOrderAt (profile u c b) x ≤ (↑(n+1) : ℕ∞) := by
  let g := (fun x : ℝ => (1 - v * x) ^ b) * profile u c b
  have an (x) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : AnalyticAt ℝ g x :=
    (analytic_power _ (base_pos hv hx)).mul (analytic_profile hu _ _ hx)
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (Cauchy.interval_rolle Set.ordConnected_Icc an ?_ s hs)
  · intro x hx
    have pos := base_pos hv (hs x hx)
    have nz := (Real.rpow_pos_of_pos pos b).ne'
    have ord : analyticOrderAt (fun y => (1 - v * y) ^ b) x = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr nz)
    rw [analyticOrderAt_mul (analytic_power _ pos) (analytic_profile hu c b (hs x hx)),
      ord, zero_add]
  intro t ht
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (bound t ht)
  intro x hx
  let d i := c i * (u i - v)
  have pos := base_pos hv (ht x hx)
  have factor : deriv g =ᶠ[𝓝 x]
      (fun y => b * (1 - v * y) ^ (b - 1)) * profile u d (b+1) := by
    have good (a : ℝ) (ha : a ∈ Set.Ioo (-1 : ℝ) 1) : ∀ᶠ y in 𝓝 x, 0 < 1 - a * y :=
      (show ContinuousAt (fun y => 1 - a * y) x by fun_prop).eventually
        (lt_mem_nhds (base_pos ha (ht x hx)))
    filter_upwards [good v hv, eventually_all.mpr fun i => good _ (hu i)] with y hy hy'
    exact (deriv_profile hy' hy c b).deriv
  have ord : analyticOrderAt (fun y => b * (1 - v * y) ^ (b - 1)) x = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (mul_pos hb (Real.rpow_pos_of_pos pos _)).ne')
  rw [analyticOrderAt_congr factor, analyticOrderAt_mul
    (analyticAt_const.fun_mul (analytic_power _ pos)) (analytic_profile hu d _ (ht x hx)),
    ord, zero_add]

/-- A variation bound with a finite sign certificate. Choose any cuts in the
open interval. If multiplying by the product of displacements at the cuts
leaves a nonzero list of coefficients of one weak sign, the number of cuts
bounds the total order of vanishing on the closed testing interval. -/
theorem variation_bound (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1) (hb : 0 < b)
    {κ : Type*} (J : Finset κ) (v : κ → ℝ) (hv : ∀ j ∈ J, v j ∈ Set.Ioo (-1 : ℝ) 1)
    {i : ι} (nz : c i * ∏ j ∈ J, (u i - v j) ≠ 0)
    (sign : ∀ k, 0 ≤ (c k * ∏ j ∈ J, (u k - v j)) * (c i * ∏ j ∈ J, (u i - v j)))
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ x ∈ s, analyticOrderAt (profile u c b) x ≤ (J.card : ℕ∞) := by
  classical
  induction J using Finset.induction_on generalizing c b s with
  | empty =>
    simp only [prod_empty, mul_one] at nz sign
    refine le_trans (le_of_eq (sum_eq_zero ?_)) (by simp)
    intro x hx
    apply analyticOrderAt_eq_zero.mpr
    right
    have pos (k) := Real.rpow_pos_of_pos (base_pos (hu k) (hs x hx)) (-b)
    have h : 0 < profile u c b x * c i := by
      rw [profile, sum_mul]
      simp_rw [mul_right_comm (c _) _ (c i)]
      exact sum_pos' (fun k _ => mul_nonneg (sign k) (pos k).le)
        ⟨i, mem_univ _, mul_pos (mul_self_pos.mpr nz) (pos i)⟩
    exact left_ne_zero_of_mul h.ne'
  | @insert j J hj ih =>
    rw [card_insert_of_notMem hj]
    simp only [prod_insert hj, ← mul_assoc (c _)] at nz sign
    refine cut_bound hu hb (hv j (mem_insert_self _ _)) ?_ s hs
    exact ih (by positivity) (fun k hk => hv k (mem_insert_of_mem hk)) nz sign

/-- Distinct nodes and a nontrivial coefficient vector give the sharp
Chebyshev bound, counting endpoints and all multiplicities. -/
theorem profile_order_bound (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hb : 0 < b) (nz : c ≠ 0)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ x ∈ s, analyticOrderAt (profile u c b) x ≤ ↑(Fintype.card ι - 1 : ℕ) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
  let J := univ.erase i
  rw [show Fintype.card ι - 1 = J.card by simp [J]]
  refine variation_bound hu hb J u (fun j _ => hu j)
    (i := i) (mul_ne_zero hi (prod_ne_zero_iff.mpr ?_)) ?_ s hs
  · exact fun j hj => sub_ne_zero.mpr (inj.ne (mem_erase.mp hj).1.symm)
  intro k
  by_cases hk : k = i
  · subst k
    exact mul_self_nonneg _
  rw [prod_eq_zero (show k ∈ J from mem_erase.mpr ⟨hk, mem_univ _⟩) (sub_self (u k))]
  simp

/-- The signs alternate in increasing node order, without requiring an
ordering of the ambient index type. -/
def Alternating (u c : ι → ℝ) : Prop :=
  ∀ i j, u i < u j → (∀ k, u k ≤ u i ∨ u j ≤ u k) → c i * c j < 0

private theorem pair_sign (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hb : 0 < b)
    {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1)
    (full : ↑(Fintype.card ι - 1 : ℕ) ≤ ∑ x ∈ s, analyticOrderAt (profile u c b) x)
    {i j : ι} (hi : c i ≠ 0) (ne : i ≠ j) [DecidableEq ι] :
    (c j * ∏ k ∈ (univ.erase i).erase j, (u j - u k)) *
      (c i * ∏ k ∈ (univ.erase i).erase j, (u i - u k)) < 0 := by
  let J := (univ.erase i).erase j
  have mem : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
  have small : J.card < Fintype.card ι - 1 := by
    simpa [J, card_erase_of_mem mem] using card_lt_card (erase_ssubset mem)
  by_contra! hn
  have bd := variation_bound hu hb J u (fun k _ => hu k)
    (c := c) (i := i) (mul_ne_zero hi (prod_ne_zero_iff.mpr (fun k hk =>
      sub_ne_zero.mpr (inj.ne (mem_erase.mp (mem_erase.mp hk).2).1.symm))))
  refine small.not_ge (ENat.coe_le_coe.mp (full.trans (bd ?_ s hs)))
  intro k
  by_cases ki : k = i
  · subst k
    exact mul_self_nonneg _
  by_cases kj : k = j
  · subst k
    exact hn
  have hk : k ∈ J := mem_erase.mpr ⟨kj, mem_erase.mpr ⟨ki, mem_univ _⟩⟩
  rw [prod_eq_zero hk (sub_self (u k))]
  simp

/-- Equality forces every coefficient to be nonzero and the signs to alternate. -/
theorem signs_of_full (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hb : 0 < b) (nz : c ≠ 0)
    {s : Finset ℝ} (hs : ∀ x ∈ s, x ∈ Set.Icc (-1 : ℝ) 1)
    (full : ↑(Fintype.card ι - 1 : ℕ) ≤ ∑ x ∈ s, analyticOrderAt (profile u c b) x) :
    (∀ i, c i ≠ 0) ∧ Alternating u c := by
  classical
  have all (j) : c j ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp nz
    rcases eq_or_ne i j with rfl | ne
    · exact hi
    intro h
    have neg := pair_sign hu inj hb hs full hi ne
    simp [h] at neg
  refine ⟨all, ?_⟩
  intro i j lt gap
  have neg := pair_sign hu inj hb hs full (all i) (fun e => lt.ne (congrArg u e))
  by_contra! h
  apply neg.not_ge
  rw [mul_mul_mul_comm, mul_comm (c j), ← prod_mul_distrib]
  refine mul_nonneg h (prod_nonneg fun k _ => ?_)
  rcases gap k with left | right
  · exact mul_nonneg (sub_nonneg.mpr (left.trans lt.le)) (sub_nonneg.mpr left)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr right) (sub_nonpos.mpr (lt.le.trans right))

end
end Max.Hypotheses.PolyMax.Circles
