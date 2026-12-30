import Max.Hypotheses.PolyMax.Axial.Chart

/-! # The one-gap case of the sharp reciprocal sum bound

Inverting about one pole turns its summand into a constant. When all
samples lie in one gap, ordinary Rolle interlacing loses at most one unit
of multiplicity at each induction step. The gap may pass through infinity.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Axial Finset Filter Topology
open scoped ENat

set_option autoImplicit false
noncomputable section

/-- A derivative order bound on an interval costs one extra order for the function. -/
theorem interval_rolle {D : Set ℝ} (hd : D.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ x ∈ D, AnalyticAt ℝ f x) {N : ℕ}
    (bound : ∀ t : Finset ℝ, (∀ x ∈ t, x ∈ D) →
      ∑ x ∈ t, analyticOrderAt (deriv f) x ≤ (N : ℕ∞))
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ D) :
    ∑ x ∈ s, analyticOrderAt f x ≤ ((N + 1 : ℕ) : ℕ∞) := by
  have Z : {x | x ∈ D ∧ deriv f x = 0}.Finite := by
    refine finite_of_card_bound (N := N) fun t ht => ENat.coe_le_coe.mp ?_
    exact (card_le_sum_order (fun x hx => ⟨(hf x (ht hx).1).deriv, (ht hx).2⟩)).trans
      (bound t fun _ hx => (ht hx).1)
  let r := s.filter fun x => f x = 0
  let t := Z.toFinset \ r
  have inside (x) (hx : x ∈ r) := hs x (mem_filter.mp hx).1
  have hz (x) (hx : x ∈ r) := (mem_filter.mp hx).2
  have extra (x) (hx : x ∈ t) : x ∈ D ∧ deriv f x = 0 :=
    Z.mem_toFinset.mp (mem_sdiff.mp hx).1
  have inter : r.card ≤ t.card + 1 := by
    refine card_le_of_interleaved (t := t) ?_
    intro x hx y hy lt gap
    have good := hd.out (inside x hx) (inside y hy)
    obtain ⟨z, h, d⟩ := exists_deriv_eq_zero lt
      (fun u hu => (hf u (good hu)).continuousAt.continuousWithinAt)
      ((hz x hx).trans (hz y hy).symm)
    exact ⟨z, mem_sdiff.mpr ⟨Z.mem_toFinset.mpr ⟨good (Set.Ioo_subset_Icc_self h), d⟩,
      fun h' => gap z h' h⟩, h⟩
  have more : (t.card : ℕ∞) ≤ ∑ x ∈ t, analyticOrderAt (deriv f) x :=
    card_le_sum_order fun x hx => ⟨(hf x (extra x hx).1).deriv, (extra x hx).2⟩
  have both := bound (r ∪ t) (fun x hx =>
    (mem_union.mp hx).elim (inside x) (fun h => (extra x h).1))
  rw [sum_union (show Disjoint r t from disjoint_sdiff)] at both
  calc
    _ = ∑ x ∈ r, analyticOrderAt f x :=
      (sum_filter_of_ne (fun _ _ h => apply_eq_zero_of_analyticOrderAt_ne_zero h)).symm
    _ = ∑ x ∈ r, (analyticOrderAt (deriv f) x + 1) := by
      refine sum_congr rfl fun x hx => ?_
      simpa [hz x hx] using (hf x (inside x hx)).analyticOrderAt_deriv_add_one.symm
    _ = (∑ x ∈ r, analyticOrderAt (deriv f) x) + r.card := by simp [sum_add_distrib]
    _ ≤ (∑ x ∈ r, analyticOrderAt (deriv f) x) + ((t.card + 1 : ℕ) : ℕ∞) :=
      add_le_add_right (ENat.coe_le_coe.mpr inter) _
    _ ≤ _ := by
      rw [Nat.cast_add, ← add_assoc, Nat.cast_add]
      exact add_le_add_left ((add_le_add_right more _).trans both) _

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ} {s : Finset ℝ}

/-- No pole separates two of the samples on the affine line. -/
def Gap (I : Finset ι) (a : ι → ℝ) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ I, x < a i ↔ y < a i

private theorem constant_bound (hm : 0 < m) {d : ℝ} (hd : d ≠ 0)
    (bound : I.Nonempty → ∀ t : Finset ℝ, (∀ x ∈ t, ∀ i ∈ I, x ≠ a i) → Gap I a t →
      ∑ x ∈ t, analyticOrderAt (reciprocalSum I a (fun i => c i * -(m : ℝ)) (m+1)) x ≤
        ((I.card - 1 : ℕ) : ℕ∞))
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) (gap : Gap I a s) :
    ∑ x ∈ s, analyticOrderAt (fun t => d + reciprocalSum I a c m t) x ≤
      (I.card : ℕ∞) := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · have z (x : ℝ) : analyticOrderAt (fun _ => d) x = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr hd)
    simp [reciprocalSum, z]
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  let D := {x | ∀ i ∈ I, x ≠ a i ∧ (x < a i ↔ r < a i)}
  have hd' : D.OrdConnected := by
    refine ⟨fun x hx y hy z hz i hi => ?_⟩
    have h := hx i hi
    have k := hy i hi
    have ⟨_, _⟩ := hz
    grind
  let f (x) := d + reciprocalSum I a c m x
  have off (x) (hx : x ∈ D) := fun i hi => (hx i hi).1
  have an (x) (hx : x ∈ D) : AnalyticAt ℝ f x :=
    analyticAt_const.add (analytic_sum (off x hx) c m)
  have bd (t : Finset ℝ) (ht : ∀ x ∈ t, x ∈ D) :
      ∑ x ∈ t, analyticOrderAt (deriv f) x ≤ ((I.card - 1 : ℕ) : ℕ∞) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (bound ne t (fun x hx => off x (ht x hx))
        (fun x hx y hy i hi => ((ht x hx i hi).2.trans (ht y hy i hi).2.symm)))
    intro x hx
    apply analyticOrderAt_congr
    have good : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, y ≠ a i :=
      (eventually_all_finset I).mpr fun i hi => isOpen_ne.mem_nhds (off x (ht x hx) i hi)
    exact good.mono fun _ h => ((deriv_sum hm h c).const_add d).deriv
  have out := interval_rolle hd' an bd s fun x hx i hi =>
    ⟨away x hx i hi, gap x hx r hr i hi⟩
  rwa [Nat.sub_add_cancel (card_pos.mpr ne)] at out

/-- All poles cut the sample set in the same way, allowing a gap through infinity. -/
def ProjectiveGap (I : Finset ι) (a : ι → ℝ) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ I, ∀ j ∈ I, (x < a i ↔ y < a i) ↔ (x < a j ↔ y < a j)

private theorem chart_side {x a b : ℝ} (hx : x ≠ b) (ha : a ≠ b) :
    chart b x < chart b a ↔
      (x < b ∧ b < a) ∨ ((x < b ↔ a < b) ∧ a < x) := by
  unfold chart
  rcases hx.lt_or_gt with h | h <;> rcases ha.lt_or_gt with k | k
  · rw [inv_lt_inv_of_neg (sub_neg.mpr h) (sub_neg.mpr k)]
    grind
  · have h' := (inv_lt_zero.mpr (sub_neg.mpr h)).trans (inv_pos.mpr (sub_pos.mpr k))
    grind
  · have h' := (inv_lt_zero.mpr (sub_neg.mpr k)).trans (inv_pos.mpr (sub_pos.mpr h))
    grind
  · rw [inv_lt_inv₀ (sub_pos.mpr h) (sub_pos.mpr k)]
    grind

theorem gap_order_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m)
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) (gap : ProjectiveGap I a s) :
    ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ ((I.card - 1 : ℕ) : ℕ∞) := by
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
    have hwm (j) (hj : j ∈ I) : w j * -(m : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc j (mem_insert_of_mem hj))
        (kernel_ne_zero m (sub_ne_zero.mpr (sep j hj)))) (neg_ne_zero.mpr (by exact_mod_cast hm.ne'))
    have off (t) (ht : t ∈ s.image J) (j) (hj : j ∈ I) : t ≠ b j := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact (chart_injective _).ne (away x hx j (mem_insert_of_mem hj))
    have inside : Gap I b (s.image J) := by
      intro u hu v hv j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      have e := gap x hx y hy i (mem_insert_self _ _) j (mem_insert_of_mem hj)
      have u := away x hx j (mem_insert_of_mem hj)
      have v := away y hy j (mem_insert_of_mem hj)
      have p := away x hx i (mem_insert_self _ _)
      have q := away y hy i (mem_insert_self _ _)
      have h := (sep j hj).symm
      change chart (a i) x < chart (a i) (a j) ↔ chart (a i) y < chart (a i) (a j)
      rw [chart_side p h, chart_side q h]
      grind
    have out := constant_bound hm (hc i (mem_insert_self _ _))
      (fun hn t ht g => ih hn hb hwm (Nat.succ_pos m) ht
        (fun x hx y hy j hj k hk => iff_of_true (g x hx y hy j hj) (g x hx y hy k hk))) off inside
    rw [sum_image (chart_injective _).injOn] at out
    rw [card_insert_of_notMem hi, Nat.add_sub_cancel,
      sum_congr rfl (fun x hx => order_in_chart hi sep (away x hx) c m)]
    exact out

end
end Max.Hypotheses.PolyMax.Cauchy
