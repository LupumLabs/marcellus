import Max.Hypotheses.PolyMax.Axial.Jets

/-! # Interpolation after removing two conditions

At total order `n - 2`, the induction hypothesis makes evaluation of the
specified jets together with two chosen coefficients an isomorphism. The
two complementary interpolants therefore use every allowed pole and have
exactly the prescribed zeros, with their prescribed multiplicities.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Axial Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {I : Finset ι} {a c : ι → ℝ} {m : ℕ} {s : Finset ℝ}
  {l : ℝ → ℕ} {i j : ι}

/-- The induction statement, with arbitrary nonzero weights. -/
def Bounded (I : Finset ι) (a : ι → ℝ) (m : ℕ) : Prop :=
  I.Nonempty → ∀ c : ι → ℝ, (∀ i ∈ I, c i ≠ 0) →
    ∀ s : Finset ℝ, (∀ x ∈ s, ∀ i ∈ I, x ≠ a i) →
      ∑ x ∈ s, analyticOrderAt (reciprocalSum I a c m) x ≤ ((I.card - 1 : ℕ) : ℕ∞)

/-- An extremal interpolant uses all its poles and has no further zeros. -/
structure Full (I : Finset ι) (a c : ι → ℝ) (m : ℕ) (s : Finset ℝ) (l : ℝ → ℕ) : Prop where
  coeff : ∀ i ∈ I, c i ≠ 0
  order : ∀ x, (∀ i ∈ I, x ≠ a i) →
    analyticOrderAt (reciprocalSum I a c m) x = ↑(if x ∈ s then l x else 0)

theorem exact_orders {f : ℝ → ℝ} {D : Set ℝ}
    (inside : ∀ x ∈ s, x ∈ D)
    (fit : ∀ x ∈ s, ↑(l x) ≤ analyticOrderAt f x)
    (bound : ∀ t : Finset ℝ, (∀ x ∈ t, x ∈ D) →
      ∑ x ∈ t, analyticOrderAt f x ≤ (↑(∑ x ∈ s, l x) : ℕ∞))
    (x : ℝ) (hx : x ∈ D) :
    analyticOrderAt f x = ↑(if x ∈ s then l x else 0) := by
  let k (y) := if y ∈ s then l y else 0
  have small (y : ℝ) : ↑(k y) ≤ analyticOrderAt f y := by
    by_cases h : y ∈ s
    · simpa [k, h] using fit y h
    · simp [k, h]
  let t := insert x s
  have eq : ∑ y ∈ t, k y = ∑ y ∈ s, l y := by
    rw [← sum_subset (s₁ := s) (subset_insert x s) (fun y _ hy => by simp [k, hy])]
    exact sum_congr rfl fun y hy => if_pos hy
  have upper := bound t (fun y hy => (mem_insert.mp hy).elim (fun e => e.symm ▸ hx) (inside y))
  have mem : x ∈ t := mem_insert_self _ _
  rw [← eq, ← sum_erase_add t k mem, Nat.cast_add, ← sum_erase_add t _ mem] at upper
  refine le_antisymm ((ENat.add_le_add_iff_left (ENat.coe_ne_top (∑ y ∈ t.erase x, k y))).mp
    (le_trans (add_le_add_left ?_ _) upper)) (small x)
  rw [Nat.cast_sum]
  exact sum_le_sum fun y _ => small y

private theorem saturated [DecidableEq ι] (ih : ∀ J ⊂ I, Bounded J a m)
    (hi : i ∈ I) (zero : c i = 0) (nz : ∃ j ∈ I, c j ≠ 0)
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) (size : (∑ x ∈ s, l x) + 2 = I.card)
    (fit : ∀ x ∈ s, ↑(l x) ≤ analyticOrderAt (reciprocalSum I a c m) x) :
    Full (I.erase i) a c m s l := by
  let J := I.filter (fun j => c j ≠ 0)
  have sub : J ⊆ I.erase i := subset_erase.mpr ⟨filter_subset _ _, by simp [J, zero]⟩
  have ne : J.Nonempty := by
    obtain ⟨j, hj, h⟩ := nz
    exact ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
  have nz' (j) (hj : j ∈ J) := (mem_filter.mp hj).2
  have upper := ih J (Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset hi)) ne c nz'
  have inside (x) (hx : x ∈ s) (j) (hj : j ∈ J) := away x hx j (mem_filter.mp hj).1
  have eq : reciprocalSum J a c m = reciprocalSum I a c m := by
    funext x
    exact sum_filter_of_ne fun j _ h => left_ne_zero_of_mul h
  rw [← eq] at fit
  have le : ∑ x ∈ s, l x ≤ J.card - 1 := by
    refine ENat.coe_le_coe.mp (le_trans ?_ (upper s inside))
    rw [Nat.cast_sum]
    exact sum_le_sum fit
  have card := card_erase_of_mem hi
  have pos := card_pos.mpr ne
  have full : J = I.erase i := eq_of_subset_of_card_le sub (by omega)
  rw [← full]
  refine ⟨nz', exact_orders (D := {x | ∀ j ∈ J, x ≠ a j}) inside fit ?_⟩
  intro t ht
  exact (upper t ht).trans (ENat.coe_le_coe.mpr (by rw [full, card]; omega))

private theorem fit_iff (hm : 0 < m) (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) :
    (∀ x ∈ s, ↑(l x) ≤ analyticOrderAt (reciprocalSum I a c m) x) ↔
      ∀ x ∈ s, ∀ j < l x, reciprocalSum I a c (m+j) x = 0 := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_sum (away x hx) _ _)]
  exact forall_congr' fun j => forall_congr' fun _ => iterated_sum_eq_zero_iff hm (away x hx) _ j

private def extend [DecidableEq ι] (I : Finset ι) : (I → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w i := if h : i ∈ I then w ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ I <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i ∈ I <;> simp [h]

private abbrev Row (s : Finset ℝ) (l : ℝ → ℕ) := (Σ x : s, Fin (l x)) ⊕ Bool

private def evaluate (I : Finset ι) (a : ι → ℝ) (m : ℕ) (s : Finset ℝ)
    (l : ℝ → ℕ) (i j : ι) : (ι → ℝ) →ₗ[ℝ] (Row s l → ℝ) where
  toFun c := Sum.elim (fun r => reciprocalSum I a c (m + r.2.val) r.1) (fun b => cond b (c i) (c j))
  map_add' c d := by
    ext (r | b)
    · simp [reciprocalSum, add_mul, sum_add_distrib]
    · cases b <;> rfl
  map_smul' t c := by
    ext (r | b)
    · simp [reciprocalSum, mul_sum, mul_assoc]
    · cases b <;> rfl

private theorem interpolate [DecidableEq ι] (ih : ∀ J ⊂ I, Bounded J a m)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (hm : 0 < m)
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) (size : (∑ x ∈ s, l x) + 2 = I.card)
    (b : ℝ) :
    ∃ g : ι → ℝ, g i = 0 ∧ g j = b ∧
      ∀ x ∈ s, ∀ k < l x, reciprocalSum I a g (m+k) x = 0 := by
  let L := (evaluate I a m s l i j).comp (extend I)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    let g := extend I w
    have zi : g i = 0 := congrFun hw (.inr true)
    have zj : g j = 0 := congrFun hw (.inr false)
    have fit : ∀ x ∈ s, ∀ k < l x, reciprocalSum I a g (m+k) x = 0 :=
      fun x hx k hk => congrFun hw (.inl ⟨⟨x, hx⟩, ⟨k, hk⟩⟩)
    ext u
    by_contra h
    have h' : g u ≠ 0 := by simpa [g, extend] using h
    have full := saturated ih hi zi ⟨u, u.2, h'⟩ away size ((fit_iff hm away).mpr fit)
    exact full.coeff j (mem_erase.mpr ⟨ne.symm, hj⟩) zj
  have dims : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (Row s l → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_bool]
    simp only [Fintype.card_fin]
    rw [← sum_subtype s (fun _ => Iff.rfl) l]
    exact size.symm
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  obtain ⟨w, hw⟩ := onto (Sum.elim (fun _ => 0) (fun t => cond t 0 b))
  exact ⟨extend I w, congrFun hw (.inr true), congrFun hw (.inr false),
    fun x hx k hk => congrFun hw (.inl ⟨⟨x, hx⟩, ⟨k, hk⟩⟩)⟩

private theorem erase_zero [DecidableEq ι] (hi : i ∈ I) (zero : c i = 0) :
    reciprocalSum (I.erase i) a c m = reciprocalSum I a c m := by
  funext x
  simpa [zero, reciprocalSum] using sum_erase_add I (fun j => c j * kernel m (x - a j)) hi

/-- Split the original sum, retaining all but two units of prescribed order.
The first summand omits pole `i`, the second omits pole `j`. -/
theorem split_interpolants [DecidableEq ι] (ih : ∀ J ⊂ I, Bounded J a m)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (hc : ∀ i ∈ I, c i ≠ 0) (hm : 0 < m)
    (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i) (size : (∑ x ∈ s, l x) + 2 = I.card)
    (fit : ∀ x ∈ s, ↑(l x) ≤ analyticOrderAt (reciprocalSum I a c m) x) :
    ∃ g h : ι → ℝ, Full (I.erase i) a g m s l ∧ Full (I.erase j) a h m s l ∧
      reciprocalSum I a c m =
        reciprocalSum (I.erase i) a g m + reciprocalSum (I.erase j) a h m := by
  obtain ⟨g, zi, gj, gf⟩ := interpolate ih hi hj ne hm away size (c j)
  let h := c - g
  have zj : h j = 0 := sub_eq_zero.mpr gj.symm
  have nz : h i ≠ 0 := by simpa [h, zi] using hc i hi
  have diff (m : ℕ) : reciprocalSum I a h m = reciprocalSum I a c m - reciprocalSum I a g m := by
    funext x
    simp [h, reciprocalSum, sub_mul, sum_sub_distrib]
  have hf : ∀ x ∈ s, ∀ k < l x, reciprocalSum I a h (m+k) x = 0 := by
    intro x hx k hk
    rw [diff, Pi.sub_apply, (fit_iff hm away).mp fit x hx k hk, gf x hx k hk, sub_zero]
  refine ⟨g, h, saturated ih hi zi ⟨j, hj, gj.trans_ne (hc j hj)⟩ away size
    ((fit_iff hm away).mpr gf), saturated ih hj zj ⟨i, hi, nz⟩ away size
      ((fit_iff hm away).mpr hf), ?_⟩
  rw [erase_zero hi zi, erase_zero hj zj, diff, add_sub_cancel]

end
end Max.Hypotheses.PolyMax.Cauchy
