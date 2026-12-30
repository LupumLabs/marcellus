import Max.Hypotheses.PolyMax.Cauchy.Sample
import Max.Hypotheses.PolyMax.Cauchy.Sign

/-! # A sharp multiplicity bound for signed reciprocal powers

Induct on the number of poles. The one-gap case follows from Rolle's
theorem. Otherwise split the sum by interpolation at two fewer conditions
and compare the signs across an interval between consecutive samples.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Axial Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ}

private theorem bounded (ha : Set.InjOn a I) (hm : 0 < m) (even : Even m) :
    Bounded I a m := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have smaller (J) (hJ : J ⊂ I) := ih J hJ (ha.mono (coe_subset.mpr hJ.1))
    intro ne c hc s away
    by_contra! bad
    have enough := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr bad
    rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel (card_pos.mpr ne)] at enough
    obtain ⟨u, k, sub, size, pos, fit⟩ := select_orders enough
    have off (x) (hx : x ∈ u) := away x (sub hx)
    by_cases gap : ProjectiveGap I a u
    · have le := gap_order_bound ne ha hc hm off gap
      have h : I.card ≤ I.card - 1 := by
        refine ENat.coe_le_coe.mp (le_trans ?_ le)
        rw [← size, Nat.cast_sum]
        exact sum_le_sum fit
      have := card_pos.mpr ne
      omega
    obtain ⟨i, hi, j, hj, r, hr, t, ht, p, q, outside, adj⟩ := adjacent_pair off gap
    have diff : i ≠ j := by
      rintro rfl
      exact outside.elim p.not_gt q.not_gt
    obtain ⟨l, total, le, lr, lt⟩ := reduce_orders hr ht (p.trans q) pos
    have fit' (x) (hx : x ∈ u) := (ENat.coe_le_coe.mpr (le x hx)).trans (fit x hx)
    obtain ⟨g, h, fg, fh, sum⟩ := split_interpolants smaller hi hj diff hc hm off
      (total.trans size) fit'
    exact impossible_split hi hj hm even ha fg fh sum off hr ht p q outside adj
      (lr.symm ▸ fit r hr) (lt.symm ▸ fit t ht)

/-- For an even positive exponent the signed kernel changes sign at each
pole. Every nontrivial sum over `n` distinct poles has at most `n - 1`
zeros off those poles, counted with multiplicities. -/
theorem sum_order_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m) (even : Even m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ ((I.card - 1 : ℕ) : ℕ∞) :=
  bounded ha hm even ne c hc s away

/-- The point at infinity consumes the same budget as any finite sample.
Choose a chart centered off every sample and pole, using a zero coefficient
there to apply the ordinary change-of-chart formulas. -/
theorem projective_order_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m) (even : Even m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    analyticOrderAt (atInfinity I a c m) 0 +
      ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ ((I.card - 1 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (s ∪ I.image a)
  have sep (i) (hi : i ∈ I) : b ≠ a i :=
    fun h => hb (mem_union_right _ (mem_image.mpr ⟨i, hi, h.symm⟩))
  have safe (x) (hx : x ∈ s) : x ≠ b := fun h => hb (mem_union_left _ (h ▸ hx))
  let J := chart b
  let w := rescale a c m b
  have inj := (chart_injective b).comp_injOn ha
  have hw (i) (hi : i ∈ I) : w i ≠ 0 :=
    mul_ne_zero (hc i hi) (kernel_ne_zero m (sub_ne_zero.mpr (sep i hi)))
  have off (t) (ht : t ∈ insert 0 (s.image J)) (i) (hi : i ∈ I) : t ≠ J (a i) := by
    rcases mem_insert.mp ht with rfl | h
    · exact (inv_ne_zero (sub_ne_zero.mpr (sep i hi).symm)).symm
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (chart_injective _).ne (away x hx i hi)
  have nz : 0 ∉ s.image J := by
    intro h
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    exact inv_ne_zero (sub_ne_zero.mpr (safe x hx)) e
  have out := sum_order_bound ne inj hw hm even (insert 0 (s.image J)) off
  rw [sum_insert nz, sum_image (chart_injective b).injOn] at out
  let K := I.image some
  let a' : Option ι → ℝ := fun i => i.elim b a
  let c' : Option ι → ℝ := fun i => i.elim 0 c
  have new : none ∉ K := by simp [K]
  have sep' (i) (hi : i ∈ K) : a' none ≠ a' i := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact sep j hj
  have off' (x) (hx : x ∈ s) (i) (hi : i ∈ insert none K) : x ≠ a' i := by
    rcases mem_insert.mp hi with rfl | h
    · exact safe x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact away x hx j hj
  have aux : (fun t => c' none + reciprocalSum K (chart (a' none) ∘ a')
      (rescale a' c' m (a' none)) m t) = reciprocalSum I (J ∘ a) w m := by
    funext t
    simp [K, a', c', J, w, reciprocalSum, rescale]
  have inf : atInfinity (insert none K) a' c' m = atInfinity I a c m := by
    funext t
    rw [atInfinity, sum_insert new]
    simp [K, a', c', atInfinity]
  have fin : reciprocalSum (insert none K) a' c' m = reciprocalSum I a c m := by
    funext t
    rw [reciprocalSum, sum_insert new]
    simp [K, a', c', reciprocalSum]
  rw [← inf, ← fin, order_at_infinity new sep',
    sum_congr rfl (fun x hx => order_in_chart new sep' (off' x hx) c' m), aux]
  exact out

theorem card_bound (ne : I.Nonempty) (ha : Set.InjOn a I)
    (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m) (even : Even m)
    (s : Finset ℝ) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i)
    (zero : ∀ x ∈ s, reciprocalSum I a c m x = 0) :
    s.card ≤ I.card - 1 := by
  refine ENat.coe_le_coe.mp (le_trans ?_ (sum_order_bound ne ha hc hm even s away))
  exact card_le_sum_order fun x hx => ⟨analytic_sum (away x hx) c m, zero x hx⟩

end
end Max.Hypotheses.PolyMax.Cauchy
