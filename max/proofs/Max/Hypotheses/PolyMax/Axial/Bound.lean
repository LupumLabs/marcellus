import Max.Hypotheses.PolyMax.Axial.Chart

/-! # A projective zero bound for sums of signed reciprocal powers

The induction moves one pole to infinity and differentiates. There are
at most as many lost roots as intervals cut out by the remaining poles.
With even exponent the two-term stage has at most one zero, which
must be simple.
-/

namespace Max.Hypotheses.PolyMax.Axial

open Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

/-- The two-term improvement applies exactly when `m + n` is even. -/
def zeroBound (m n : ℕ) :=
  n * (n + 1) / 2 - 1 - if 2 ≤ n ∧ Even (m + n) then 1 else 0

private theorem zeroBound_step {m n : ℕ} (hn : 0 < n) (h : ¬(n = 1 ∧ Even m)) :
    zeroBound m (n+1) = zeroBound (m+1) n + n + 1 := by
  have e : (n+1) * (n+1+1) = n * (n+1) + 2 * (n+1) := by ring
  have lo : 2 * n ≤ n * (n+1) := by nlinarith
  simp only [zeroBound, e, Nat.even_iff] at *
  split_ifs <;> omega

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ}

private theorem one_kernel (hm : 0 < m) (even : Even m)
    {b c : ℝ} (hc : c ≠ 0) (d : ℝ) (s : Finset ℝ) (away : ∀ x ∈ s, x ≠ b) :
    ∑ x ∈ s, analyticOrderAt (fun x => d + c * kernel m (x - b)) x ≤ 1 := by
  let f (x) := d + c * kernel m (x - b)
  let r := s.filter fun x => f x = 0
  have ne (x) (hx : x ∈ r) := sub_ne_zero.mpr (away x (mem_filter.mp hx).1)
  have zero (x) (hx : x ∈ r) : f x = 0 := (mem_filter.mp hx).2
  have size : r.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    have eq := (zero x hx).trans (zero y hy).symm
    exact sub_left_injective (kernel_inj hm even (ne x hx) (ne y hy)
      (mul_left_cancel₀ hc (add_left_cancel eq)))
  have simple (x) (hx : x ∈ r) : analyticOrderAt f x = 1 := by
    have an : AnalyticAt ℝ f x :=
      analyticAt_const.add (analyticAt_const.mul ((analytic_kernel m (ne x hx)).comp
        (f := fun t => t - b) (analyticAt_id.sub analyticAt_const)))
    have der := (((deriv_kernel hm (ne x hx)).comp x
      ((hasDerivAt_id' x).sub_const b)).const_mul c).const_add d
    refine an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (zero x hx) ?_
    exact der.deriv.trans_ne (mul_ne_zero hc (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (by exact_mod_cast hm.ne')) (kernel_ne_zero _ (ne x hx))) one_ne_zero))
  calc
    _ = ∑ x ∈ r, analyticOrderAt f x :=
      (sum_filter_of_ne (fun _ _ h => apply_eq_zero_of_analyticOrderAt_ne_zero h)).symm
    _ = (r.card : ℕ∞) := by rw [sum_congr rfl simple]; simp
    _ ≤ 1 := by exact_mod_cast size

/-- In the chosen chart the removed term contributes only a nonzero constant.
The derivative is a signed sum with one fewer pole. -/
private theorem constant_sum_bound (hm : 0 < m) (hc : ∀ i ∈ I, c i ≠ 0)
    {d : ℝ} (hd : d ≠ 0)
    (bound : I.Nonempty → ∀ t : Finset ℝ, (∀ x ∈ t, ∀ i ∈ I, x ≠ a i) →
      ∑ x ∈ t, analyticOrderAt (reciprocalSum I a (fun i => c i * -(m : ℝ)) (m+1)) x ≤
        (zeroBound (m+1) I.card : ℕ∞))
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    ∑ x ∈ s, analyticOrderAt (fun t => d + reciprocalSum I a c m t) x ≤
      (zeroBound m (I.card + 1) : ℕ∞) := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · have z (x : ℝ) : analyticOrderAt (fun _ => d) x = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hd)
    simp [reciprocalSum, z]
  by_cases special : I.card = 1 ∧ Even m
  · obtain ⟨i, rfl⟩ := card_eq_one.mp special.1
    have e : zeroBound m 2 = 1 := by
      have p : Even (m + 2) := special.2.add (by decide)
      simp [zeroBound, p]
    simpa [reciprocalSum, e] using one_kernel hm special.2 (hc i (mem_singleton_self i)) d s
      (fun x hx => away x hx i (mem_singleton_self i))
  let P := I.image a
  let f (x) := d + reciprocalSum I a c m x
  let g := reciprocalSum I a (fun i => c i * -(m : ℝ)) (m+1)
  have off (x) (hx : x ∉ P) : ∀ i ∈ I, x ≠ a i :=
    fun i hi e => hx (mem_image.mpr ⟨i, hi, e.symm⟩)
  have an (x) (hx : x ∉ P) : AnalyticAt ℝ f x :=
    analyticAt_const.add (analytic_sum (off x hx) c m)
  have der (x) (hx : x ∉ P) : deriv f =ᶠ[𝓝 x] g := by
    filter_upwards [(finite_toSet P).isClosed.isOpen_compl.eventually_mem hx] with y hy
    exact ((deriv_sum hm (off y hy) c).const_add d).deriv
  have bd (t : Finset ℝ) (ht : ∀ x ∈ t, x ∉ P) :
      ∑ x ∈ t, analyticOrderAt (deriv f) x ≤ (zeroBound (m+1) I.card : ℕ∞) := by
    rw [sum_congr rfl (fun x hx => analyticOrderAt_congr (der x (ht x hx)))]
    exact bound ne t fun x hx => off x (ht x hx)
  have avoid (x) (hx : x ∈ s) : x ∉ P := by
    intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact away _ hx i hi rfl
  refine (sum_order_rolle an bd s avoid).trans (ENat.coe_le_coe.mpr ?_)
  rw [zeroBound_step (card_pos.mpr ne) special]
  exact Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _

/-- Count any finite sample of ordinary zeros with multiplicity, together
with the point at infinity. Nonzeros may be included and contribute zero. -/
theorem projective_order_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    analyticOrderAt (atInfinity I a c m) 0 +
        ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ (zeroBound m I.card : ℕ∞) := by
  classical
  induction I using Finset.induction_on generalizing a c m s with
  | empty => simp at ne
  | @insert i I hi ih =>
    have sep (j) (hj : j ∈ I) : a i ≠ a j := fun e =>
      hi (ha (mem_insert_self i I) (mem_insert_of_mem hj) e ▸ hj)
    let J := chart (a i)
    let b := J ∘ a
    let w := rescale a c m (a i)
    have hb : Set.InjOn b I :=
      (chart_injective _).comp_injOn (ha.mono (coe_subset.mpr (subset_insert _ _)))
    have hw (j) (hj : j ∈ I) : w j ≠ 0 :=
      mul_ne_zero (hc j (mem_insert_of_mem hj)) (kernel_ne_zero m (sub_ne_zero.mpr (sep j hj)))
    have hwm (j) (hj : j ∈ I) : w j * -(m : ℝ) ≠ 0 :=
      mul_ne_zero (hw j hj) (neg_ne_zero.mpr (by exact_mod_cast hm.ne'))
    have off (t) (ht : t ∈ insert 0 (s.image J)) (j) (hj : j ∈ I) : t ≠ b j := by
      rcases mem_insert.mp ht with rfl | h
      · exact (inv_ne_zero (sub_ne_zero.mpr (sep j hj).symm)).symm
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact (chart_injective _).ne (away x hx j (mem_insert_of_mem hj))
    have nz : 0 ∉ s.image J := by
      intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp h
      exact inv_ne_zero (sub_ne_zero.mpr (away x hx i (mem_insert_self _ _))) e
    -- Adjoin the image of the old point at infinity to the finite sample.
    have out := constant_sum_bound hm hw (hc i (mem_insert_self _ _))
      (fun hn t ht => le_trans le_add_self (ih hn hb hwm (Nat.succ_pos m) t ht))
      (insert 0 (s.image J)) off
    rw [sum_insert nz, sum_image (chart_injective _).injOn] at out
    rw [card_insert_of_notMem hi, order_at_infinity hi sep,
      sum_congr rfl (fun x hx => order_in_chart hi sep (away x hx) c m)]
    exact out

theorem sum_order_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ (zeroBound m I.card : ℕ∞) :=
  le_add_self.trans (projective_order_bound ne ha hc hm s away)

/-- The bound on distinct zeros holds without a prior finiteness hypothesis. -/
theorem card_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i)
    (zero : ∀ x ∈ s, reciprocalSum I a c m x = 0) :
    s.card ≤ zeroBound m I.card := by
  refine ENat.coe_le_coe.mp (le_trans ?_ (sum_order_bound ne ha hc hm s away))
  exact card_le_sum_order fun x hx => ⟨analytic_sum (away x hx) c m, zero x hx⟩

end
end Max.Hypotheses.PolyMax.Axial
