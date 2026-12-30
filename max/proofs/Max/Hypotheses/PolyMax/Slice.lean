import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Oscillation of polynomial slices

Eliminate one column at a time. A fresh polynomial differential operator
at each order avoids the degree growth of repeated quotient expansion.
-/

namespace Max.Hypotheses.PolyMax.Slice

open Finset Polynomial Filter Set
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

private lemma inSpace {n : ℕ} {p : ℝ[X]} :
    p ∈ degreeLT ℝ (n+1) ↔ p.natDegree ≤ n := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- Clearing the first k derivatives gives k polynomial equations in k+1 unknowns. -/
private theorem dependence (S : Finset ι) (k m : ℕ) (size : S.card = k)
    (M : ι → ℕ → ℝ[X]) (deg : ∀ i j, j ≤ k → (M i j).natDegree ≤ m) :
    ∃ a : ℕ → ℝ[X], (∀ j, (a j).natDegree ≤ k*m) ∧
      (∃ j ≤ k, a j ≠ 0) ∧ ∀ i ∈ S, ∑ j ∈ range (k+1), a j * M i j = 0 := by
  let T : (Fin (k+1) → degreeLT ℝ (k*m + 1)) →ₗ[ℝ]
      (S → degreeLT ℝ (k*m + m + 1)) :=
    { toFun := fun b i => ⟨∑ j, (b j).val * M i j, inSpace.mpr <|
        natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans <|
          Nat.add_le_add (inSpace.mp (b j).property) (deg i j (Nat.le_of_lt_succ j.isLt))⟩
      map_add' := by
        intro a b
        ext i : 1
        apply Subtype.ext
        simp [add_mul, sum_add_distrib]
      map_smul' := by
        intro r a
        ext i : 1
        apply Subtype.ext
        simp [smul_sum] }
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := T) (by
    simp only [Module.finrank_pi_fintype, Module.finrank_eq_card_basis (degreeLT.basis ℝ _),
      sum_const, card_univ, Fintype.card_coe, size, Fintype.card_fin, smul_eq_mul]
    nlinarith)
  obtain ⟨b, hb, nb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let a := fun j : ℕ => if hj : j < k+1 then (b ⟨j,hj⟩).val else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j
    dsimp [a]
    split
    · exact inSpace.mp (b _).property
    · simp
  · by_contra! hn
    apply nb
    funext j
    apply Subtype.ext
    change (b j).val = 0
    simpa only [a, dif_pos j.isLt] using hn j (Nat.le_of_lt_succ j.isLt)
  · intro i hi
    have he := congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hb) ⟨i, hi⟩)
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [a, dif_pos (Fin.isLt _)]
    exact he

private def num (b : ℝ) (P D : ℝ[X]) : ℕ → ℝ[X]
  | 0 => P
  | j+1 => derivative (num b P D j) * D + C (b-j) * num b P D j * derivative D

private def jet (b : ℝ) (P D : ℝ[X]) (j : ℕ) (x : ℝ) : ℝ :=
  (num b P D j).eval x * D.eval x ^ (b-j)

private lemma jet_deriv (b : ℝ) (P D : ℝ[X]) (j : ℕ) (x : ℝ) (pos : 0 < D.eval x) :
    HasDerivAt (jet b P D j) (jet b P D (j+1) x) x := by
  have h := ((num b P D j).hasDerivAt x).mul
    ((D.hasDerivAt x).rpow_const (p := b-j) (.inl pos.ne'))
  convert! h using 1
  simp only [jet, num, eval_add, eval_mul, eval_C, Nat.cast_add, Nat.cast_one,
    ← sub_sub, Real.rpow_sub_one pos.ne']
  field_simp

private lemma jet_analytic (b : ℝ) (P D : ℝ[X]) (j : ℕ) (pos : ∀ x, 0 < D.eval x) :
    AnalyticOnNhd ℝ (jet b P D j) Set.univ := by
  intro x _
  have an := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) D x (mem_univ _)
  have hn := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (num b P D j) x (mem_univ _)
  unfold jet
  simp only [Real.rpow_def_of_pos (pos _)]
  exact hn.mul (analyticAt_rexp.comp ((an.log (pos x)).mul analyticAt_const))

private lemma num_deg {d : ℕ} {P D : ℝ[X]} (hp : P.natDegree ≤ d)
    (hd : D.natDegree ≤ d) (b : ℝ) (j : ℕ) : (num b P D j).natDegree ≤ (j+1)*d := by
  induction j with
  | zero => simpa [num] using hp
  | succ j ih =>
    rw [num, Nat.succ_mul (j+1)]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)) hd)
    · refine natDegree_mul_le.trans (Nat.add_le_add ?_
        ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hd)))
      exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact ih)

private def row (k : ℕ) (a v : ℕ → ℝ) := ∑ j ∈ range k, a j * v j

private def act (k : ℕ) (a : ℕ → ℝ[X]) (v : ℕ → ℝ → ℝ) (x : ℝ) :=
  row (k+1) (fun j => (a j).eval x) (fun j => v j x)

private def clear (b : ℝ) (P D : ℝ[X]) (k j : ℕ) := num b P D j * D^(k-j)

private lemma clear_deg {d : ℕ} {P D : ℝ[X]} (hp : P.natDegree ≤ d)
    (hd : D.natDegree ≤ d) (b : ℝ) (k j : ℕ) (hj : j ≤ k) :
    (clear b P D k j).natDegree ≤ (k+1)*d := by
  refine natDegree_mul_le.trans ((Nat.add_le_add (num_deg hp hd b j)
    (natDegree_pow_le.trans (Nat.mul_le_mul_left (k-j) hd))).trans ?_)
  rw [← add_mul, show j+1+(k-j) = k+1 by omega]

private lemma act_eq (b : ℝ) (P D : ℝ[X]) (k : ℕ) (a : ℕ → ℝ[X]) (x : ℝ)
    (pos : 0 < D.eval x) :
    act k a (jet b P D) x = (∑ j ∈ range (k+1), a j * clear b P D k j).eval x *
      D.eval x ^ (b-k) := by
  unfold act row
  rw [eval_finsetSum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [jet, clear, eval_mul, eval_pow]
  rw [show b-(j : ℝ) = ((k-j : ℕ) : ℝ) + (b-k) by rw [Nat.cast_sub le]; ring,
    Real.rpow_add pos, Real.rpow_natCast]
  ring

/-- The first k jet rows are independent on the selected columns. -/
private def Full (k : ℕ) (S : Finset ι) (V : ι → ℕ → ℝ) :=
  ∀ a : ℕ → ℝ, (∀ i ∈ S, row k a (V i) = 0) → ∀ j < k, a j = 0

private lemma compare_rows {k : ℕ} {S : Finset ι} {V : ι → ℕ → ℝ} (h : Full k S V)
    {a c : ℕ → ℝ} (ha : ∀ i ∈ S, row (k+1) a (V i) = 0)
    (hc : ∀ i ∈ S, row (k+1) c (V i) = 0) (v : ℕ → ℝ) :
    a k * row (k+1) c v = c k * row (k+1) a v := by
  let b := fun j => a k * c j - c k * a j
  have e (w) : row k b w = a k * row (k+1) c w - c k * row (k+1) a w := by
    unfold row b
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add, mul_sum, mul_sum]
    simp only [sub_mul, sum_sub_distrib, mul_assoc]
    ring
  have eq := h b fun i hi => by rw [e, ha i hi, hc i hi]; ring
  rw [← sub_eq_zero, ← e]
  exact sum_eq_zero fun j hj => by rw [eq j (mem_range.mp hj), zero_mul]

private lemma full_step [DecidableEq ι] {k : ℕ} {S : Finset ι} {V : ι → ℕ → ℝ}
    (h : Full k S V) {a : ℕ → ℝ} (ha : ∀ i ∈ S, row (k+1) a (V i) = 0)
    {i : ι} (hi : row (k+1) a (V i) ≠ 0) : Full (k+1) (insert i S) V := by
  intro c hc
  have eq := compare_rows h ha (fun j hj => hc j (mem_insert_of_mem hj)) (V i)
  rw [hc i (mem_insert_self ..), mul_zero] at eq
  have z := (mul_eq_zero.mp eq.symm).resolve_right hi
  intro j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
  · exact z
  · exact h c (fun t ht => by
      have e := hc t (mem_insert_of_mem ht)
      simpa [row, sum_range_succ, z] using e) j lt

private def coeff (a : ℕ → ℝ[X]) (x : ℝ) := fun j => (a j).eval x

private def diffRow (k : ℕ) (a : ℕ → ℝ[X]) (x : ℝ) (j : ℕ) : ℝ :=
  (if j ≤ k then (derivative (a j)).eval x else 0) +
  (if j = 0 then 0 else coeff a x (j-1))

private lemma act_deriv {v : ℕ → ℝ → ℝ} (k : ℕ) (a : ℕ → ℝ[X]) (x : ℝ)
    (h : ∀ j, HasDerivAt (v j) (v (j+1) x) x) :
    HasDerivAt (act k a v) (row (k+2) (diffRow k a x) (fun j => v j x)) x := by
  have d := HasDerivAt.fun_sum (u := range (k+1))
    (fun j _ => ((a j).hasDerivAt x).mul (h j))
  convert! d using 1
  unfold row diffRow
  simp only [add_mul, sum_add_distrib]
  congr 1
  · rw [sum_range_succ]
    simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
    exact sum_congr rfl fun j hj => by rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  · rw [sum_range_succ']
    simp [coeff]

private lemma act_an {v : ℕ → ℝ → ℝ} (k : ℕ) (a : ℕ → ℝ[X])
    (h : ∀ j, AnalyticOnNhd ℝ (v j) Set.univ) :
    AnalyticOnNhd ℝ (act k a v) Set.univ := by
  intro x hx
  have e := Finset.analyticAt_sum (range (k+1)) (fun j _ =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (a j) x hx).mul (h j x hx))
  convert! e using 1
  funext y
  rw [Finset.sum_apply]
  rfl

private lemma extend {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ x in cofinite, f x = g x) (x : ℝ) : f x = g x :=
  tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s := {x}ᶜ)) (hg.continuousWithinAt (s := {x}ᶜ))
    (h.filter_mono (nhdsNE_le_cofinite x))

private def cross (k : ℕ) (a : ℕ → ℝ[X]) (x u v : ℝ) (j : ℕ) :=
  diffRow k a x j * u - (if j ≤ k then coeff a x j else 0) * v

private lemma cross_eq {v : ℕ → ℝ → ℝ} (k : ℕ) (a : ℕ → ℝ[X]) (x u w : ℝ)
    (h : ∀ j, HasDerivAt (v j) (v (j+1) x) x) :
    row (k+2) (cross k a x u w) (fun j => v j x) =
      deriv (act k a v) x * u - act k a v x * w := by
  rw [(act_deriv k a x h).deriv]
  unfold row cross act
  simp only [sub_mul, sum_sub_distrib, row, sum_mul]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · rw [sum_range_succ]
    simp only [Nat.not_succ_le_self, ↓reduceIte, zero_mul, add_zero]
    exact sum_congr rfl fun j hj => by
      rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
      unfold coeff
      ring

private lemma an_cont {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f Set.univ) : Continuous f :=
  continuousOn_univ.mp h.continuousOn

private lemma pol_cont (P : ℝ[X]) : Continuous (fun x => P.eval x) :=
  an_cont (AnalyticOnNhd.eval_polynomial P)

private lemma lead_ne {k : ℕ} {S : Finset ι} {V : ι → ℕ → ℝ → ℝ}
    {a : ℕ → ℝ[X]} (h : ∀ᶠ x in cofinite, Full k S (fun i j => V i j x))
    (nonzero : ∃ j ≤ k, a j ≠ 0)
    (kills : ∀ i ∈ S, ∀ x, act k a (V i) x = 0) : a k ≠ 0 := by
  intro hk
  obtain ⟨j,hj,nj⟩ := nonzero
  apply nj
  apply Polynomial.funext
  refine extend (pol_cont (a j)) (pol_cont 0) ?_
  filter_upwards [h] with x hx
  rw [eval_zero]
  exact hx (coeff a x) (fun i hi => by
    simpa [act, row, sum_range_succ, hk, coeff] using kills i hi x) j
    (hj.lt_of_ne (by rintro rfl; contradiction))

private lemma off_roots {P : ℝ[X]} (h : P ≠ 0) :
    ∀ᶠ x in cofinite, P.eval x ≠ 0 := by
  apply eventually_cofinite.mpr
  exact P.roots.toFinset.finite_toSet.subset fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots h).mpr (not_not.mp hx))

/-- The quotient numerator and the next row agree up to explicit factors. -/
private lemma transfer {k : ℕ} {T : Finset ι} {V : ι → ℕ → ℝ → ℝ}
    {a c : ℕ → ℝ[X]} {i : ι}
    (dv : ∀ i j x, HasDerivAt (V i j) (V i (j+1) x) x)
    (av : ∀ i j, AnalyticOnNhd ℝ (V i j) Set.univ)
    (h : ∀ᶠ x in cofinite, Full (k+1) T (fun i j => V i j x))
    (kills : ∀ r ∈ T, r ≠ i → ∀ x, act k a (V r) x = 0)
    (next : ∀ r ∈ T, ∀ x, act (k+1) c (V r) x = 0)
    (v : ℕ → ℝ → ℝ) (vd : ∀ j x, HasDerivAt (v j) (v (j+1) x) x)
    (va : ∀ j, AnalyticOnNhd ℝ (v j) Set.univ) (x : ℝ) :
    let g := act k a (V i)
    let f := act k a v
    (c (k+1)).eval x * (deriv f x * g x - f x * deriv g x) =
      ((a k).eval x * g x) * act (k+1) c v x := by
  let g := act k a (V i)
  have ga := act_an k a (av i)
  have fa := act_an k a va
  have gc := an_cont ga
  have fc := an_cont fa
  refine extend ((pol_cont (c (k+1))).mul
    (((an_cont fa.deriv).mul gc).sub
      (fc.mul (an_cont ga.deriv))))
    (((pol_cont (a k)).mul gc).mul (an_cont (act_an (k+1) c va)))
    ?_ x
  filter_upwards [h] with y hy
  let b := cross k a y (g y) (deriv g y)
  have hz (t) (ht : t ∈ T) : row (k+2) b (fun j => V t j y) = 0 := by
    unfold b
    rw [cross_eq k a y _ _ (fun j => dv t j y)]
    by_cases e : t = i
    · subst t
      unfold g
      ring
    · rw [show act k a (V t) = 0 from funext (kills t ht e)]
      simp
  have e := compare_rows hy (a := coeff c y) (fun t ht => next t ht y) hz
    (fun j => v j y)
  rw [show row (k+2) b (fun j => v j y) = _ from
      cross_eq k a y (g y) (deriv g y) (fun j => vd j y),
    show b (k+1) = (a k).eval y * g y by simp [b, cross, diffRow, coeff]] at e
  exact e

private lemma adjacent {B Z : Finset ℝ} {H : ℝ → Prop}
    (step : ∀ x ∈ Z, ∀ y ∈ Z, x < y → ∃ t ∈ Ioo x y, t ∈ B ∨ H t)
    {m : ℕ} (limit : ∀ U : Finset ℝ, (∀ x ∈ U, H x) → U.card ≤ m) :
    Z.card ≤ m + B.card + 1 := by
  classical
  cases size : Z.card with
  | zero => omega
  | succ n =>
    let z := Z.orderEmbOfFin size
    have get (j : Fin n) := step (z j.castSucc) (Z.orderEmbOfFin_mem size _)
      (z j.succ) (Z.orderEmbOfFin_mem size _) (z.strictMono Fin.castSucc_lt_succ)
    choose u hu ok using get
    have inc : StrictMono u := fun i j ij =>
      (hu i).2.trans_le ((z.monotone (Fin.succ_le_castSucc_iff.mpr ij)).trans (hu j).1.le)
    let U := Finset.univ.image u
    have bound := limit (U \ B) (by
      intro t ht
      obtain ⟨hu', hn⟩ := mem_sdiff.mp ht
      obtain ⟨j, _, rfl⟩ := mem_image.mp hu'
      exact (ok j).resolve_left hn)
    have eq : U.card = n := by simp [U, card_image_of_injective _ inc.injective]
    have := card_sdiff_add_card_inter U B
    have := Finset.card_le_card (inter_subset_right (s₁ := U) (s₂ := B))
    omega

/-- Charge a bad point once as a sample and once as a gap obstruction. -/
private theorem count_step {f g h : ℝ → ℝ} {B Z : Finset ℝ} {m : ℕ}
    (af : AnalyticOnNhd ℝ f Set.univ) (ag : AnalyticOnNhd ℝ g Set.univ)
    (nf : ∃ x, f x ≠ 0)
    (off : ∀ x ∉ B, g x ≠ 0 ∧ (deriv (f / g) x = 0 ↔ h x = 0))
    (lim : (∃ x, h x ≠ 0) → ∀ U : Finset ℝ, (∀ x ∈ U, h x = 0) → U.card ≤ m)
    (zero : ∀ x ∈ Z, f x = 0) : Z.card ≤ m + 2 * B.card + 1 := by
  classical
  have diff (x) (hx : x ∉ B) : DifferentiableAt ℝ (f / g) x :=
    (af x (mem_univ _)).differentiableAt.div (ag x (mem_univ _)).differentiableAt (off x hx).1
  have card := card_sdiff_add_card_inter Z B
  have sub : (Z ∩ B).card ≤ B.card := card_le_card inter_subset_right
  by_cases hit : (Z \ B).Nonempty
  · obtain ⟨x,hx⟩ := hit
    obtain ⟨zx,bx⟩ := mem_sdiff.mp hx
    have nh : ∃ y, h y ≠ 0 := by
      by_contra! vanish
      have near := B.finite_toSet.isClosed.isOpen_compl.mem_nhds (show x ∈ (B : Set ℝ)ᶜ from bx)
      obtain ⟨r,hr,subr⟩ := Metric.mem_nhds_iff.mp near
      have eq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        have hv := Metric.isOpen_ball.is_const_of_deriv_eq_zero
          (convex_ball x r).isPreconnected (f := f / g)
          (fun z hz => (diff z (subr hz)).differentiableWithinAt)
          (fun z hz => (off z (subr hz)).2.mpr (vanish z)) hy (Metric.mem_ball_self hr)
        rw [Pi.div_apply, Pi.div_apply, zero x zx, zero_div] at hv
        exact (div_eq_zero_iff.mp hv).resolve_right (off y (subr hy)).1
      obtain ⟨t, ht⟩ := nf
      exact ht (congrFun (af.eq_of_eventuallyEq analyticOnNhd_const eq) t)
    have step (u) (hu : u ∈ Z \ B) (v) (hv : v ∈ Z \ B) (lt : u < v) :
        ∃ t ∈ Ioo u v, t ∈ B ∨ h t = 0 := by
      by_cases bad : ∃ t ∈ Ioo u v, t ∈ B
      · obtain ⟨t, ht, hB⟩ := bad
        exact ⟨t, ht, .inl hB⟩
      have good (t) (ht : t ∈ Icc u v) : t ∉ B := by
        rcases ht.1.eq_or_lt with rfl | l
        · exact (mem_sdiff.mp hu).2
        rcases ht.2.eq_or_lt with rfl | r
        · exact (mem_sdiff.mp hv).2
        exact fun e => bad ⟨t, ⟨l,r⟩, e⟩
      obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero (f := f / g) (f' := deriv (f / g)) lt
        (fun t ht => (diff t (good t ht)).continuousAt.continuousWithinAt)
        (by simp [zero u (mem_sdiff.mp hu).1, zero v (mem_sdiff.mp hv).1])
        (fun t ht => (diff t (good t (Ioo_subset_Icc_self ht))).hasDerivAt)
      exact ⟨t,ht,.inr ((off t (good t (Ioo_subset_Icc_self ht))).2.mp he)⟩
    have := adjacent step (lim nh)
    omega
  · have := Finset.not_nonempty_iff_eq_empty.mp hit
    rw [this, Finset.card_empty] at card
    omega

private lemma quotient {f g h : ℝ → ℝ} (x : ℝ) (u v : ℝ)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (hu : u ≠ 0) (hv : v ≠ 0) (hg : g x ≠ 0)
    (e : u * (deriv f x * g x - f x * deriv g x) = v * g x * h x) :
    deriv (f / g) x = 0 ↔ h x = 0 := by
  rw [(df.hasDerivAt.div dg.hasDerivAt hg).deriv, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hg), ← mul_eq_zero_iff_left hu, e,
    mul_eq_zero_iff_left (mul_ne_zero hv hg)]

private lemma pick {k d : ℕ} (P D : ι → ℝ[X]) (b : ι → ℝ) (S : Finset ι)
    (size : S.card = k)
    (dp : ∀ i, (P i).natDegree ≤ d) (dd : ∀ i, (D i).natDegree ≤ d)
    (pos : ∀ i x, 0 < (D i).eval x)
    (rank : ∀ᶠ x in cofinite, Full k S (fun i j => jet (b i) (P i) (D i) j x)) :
    ∃ a : ℕ → ℝ[X], (∀ j, (a j).natDegree ≤ k*((k+1)*d)) ∧ a k ≠ 0 ∧
      ∀ i ∈ S, ∀ x, act k a (jet (b i) (P i) (D i)) x = 0 := by
  obtain ⟨a, ha, hn, hz⟩ := dependence S k ((k+1)*d) size
    (fun i => clear (b i) (P i) (D i) k) (fun i => clear_deg (dp i) (dd i) (b i) k)
  have kills (i) (hi : i ∈ S) (x) : act k a (jet (b i) (P i) (D i)) x = 0 := by
    rw [act_eq _ _ _ _ _ _ (pos i x), hz i hi, eval_zero, zero_mul]
  exact ⟨a, ha, lead_ne rank hn kills, kills⟩

private lemma size_bound {k d n : ℕ} (hk : k+1 ≤ n)
    {p q r : ℝ[X]} (hp : p.natDegree ≤ k*((k+1)*d))
    (hq : q.natDegree ≤ (k+1)*((k+2)*d))
    (hr : r.natDegree ≤ k*((k+1)*d) + (k+1)*d) :
    (p*q*r).roots.toFinset.card ≤ 3*n^2*d := by
  refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add hp hq)) hr).trans ?_)))
  rw [show k * ((k+1)*d) + (k+1)*((k+2)*d) + (k * ((k+1)*d) + (k+1)*d)
    = 3*(k+1)^2*d by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))

variable [Fintype ι]

private theorem eliminate {d : ℕ} (P D : ι → ℝ[X]) (b : ι → ℝ)
    (dp : ∀ i, (P i).natDegree ≤ d) (dd : ∀ i, (D i).natDegree ≤ d)
    (pos : ∀ i x, 0 < (D i).eval x) :
    let V := fun i => jet (b i) (P i) (D i)
    let v := fun j x => ∑ i, V i j x
    ∀ m k : ℕ, k+m = Fintype.card ι → ∀ S : Finset ι, S.card = k →
      (∀ᶠ x in cofinite, Full k S (fun i j => V i j x)) →
      ∀ a : ℕ → ℝ[X], (∀ j, (a j).natDegree ≤ k*((k+1)*d)) → a k ≠ 0 →
      (∀ i ∈ S, ∀ x, act k a (V i) x = 0) → (∃ x, act k a v x ≠ 0) →
      ∀ Z : Finset ℝ, (∀ x ∈ Z, act k a v x = 0) →
      Z.card ≤ m * (6 * (Fintype.card ι)^2*d + 1) := by
  classical
  intro V v
  have da (i j x) := jet_deriv (b i) (P i) (D i) j x (pos i x)
  have aa (i j) := jet_analytic (b i) (P i) (D i) j (pos i)
  have dv (j x) : HasDerivAt (v j) (v (j+1) x) x :=
    HasDerivAt.fun_sum fun i _ => da i j x
  have av (j) : AnalyticOnNhd ℝ (v j) Set.univ := by
    intro x hx
    have h := Finset.analyticAt_sum Finset.univ (fun i _ => aa i j x hx)
    convert! h using 1
    funext y
    rw [Finset.sum_apply]
  intro m
  induction m
  all_goals
    intro k size S hs rank a deg lead kills nz Z zeros
    obtain ⟨i, y, hy⟩ : ∃ i y, act k a (V i) y ≠ 0 := by
      by_contra! no
      obtain ⟨x,hx⟩ := nz
      apply hx
      unfold act row v
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_eq_zero fun t _ => no t x
    have hi : i ∉ S := fun e => hy (kills i e y)
    have ht : (insert i S).card = k+1 := by rw [card_insert_of_notMem hi, hs]
    have hk : k+1 ≤ Fintype.card ι := ht ▸ card_le_univ (insert i S)
  · omega
  · rename_i m ih
    let r := ∑ j ∈ range (k+1), a j * clear (b i) (P i) (D i) k j
    let g := act k a (V i)
    have ge (x) : g x = r.eval x * (D i).eval x ^ (b i - k) :=
      act_eq _ _ _ _ _ _ (pos i x)
    have rn : r ≠ 0 := by
      intro e
      apply hy
      change g y = 0
      rw [ge, e, eval_zero, zero_mul]
    have gn (x) (hx : r.eval x ≠ 0) : g x ≠ 0 := by
      rw [ge]
      exact mul_ne_zero hx (Real.rpow_pos_of_pos (pos i x) _).ne'
    have full : ∀ᶠ x in cofinite, Full (k+1) (insert i S) (fun t j => V t j x) := by
      filter_upwards [rank, off_roots rn] with x h1 h2
      exact full_step h1 (a := coeff a x) (fun t ht => kills t ht x) (gn x h2)
    obtain ⟨c,dc,lc,kc⟩ := pick P D b (insert i S) ht dp dd pos full
    let B := (a k * c (k+1) * r).roots.toFinset
    have bound : B.card ≤ 3*(Fintype.card ι)^2*d := by
      refine size_bound hk (deg _) (dc _) (natDegree_sum_le_of_forall_le _ _ ?_)
      intro j hj
      exact natDegree_mul_le.trans (Nat.add_le_add (deg _)
        (clear_deg (dp i) (dd i) (b i) k j (Nat.le_of_lt_succ (mem_range.mp hj))))
    have tr := transfer (i := i) (a := a) da aa full
      (fun t ht ne => kills t ((mem_insert.mp ht).resolve_left ne)) kc v dv av
    have lim := ih (k+1) (by omega) (insert i S) ht full c dc lc kc
    have af := act_an k a av
    have ag := act_an k a (aa i)
    have key (x) (hx : x ∉ B) :
        g x ≠ 0 ∧ (deriv (act k a v / g) x = 0 ↔ act (k+1) c v x = 0) := by
      have bad : (a k * c (k+1) * r).eval x ≠ 0 := fun e =>
        hx (Multiset.mem_toFinset.mpr ((mem_roots (mul_ne_zero (mul_ne_zero lead lc) rn)).mpr e))
      simp only [eval_mul, ne_eq, mul_eq_zero, not_or] at bad
      exact ⟨gn x bad.2, quotient x _ _ (af x (mem_univ _)).differentiableAt
        (ag x (mem_univ _)).differentiableAt bad.1.2 bad.1.1 (gn x bad.2) (tr x)⟩
    have res := count_step af ag nz key lim zeros
    rw [Nat.succ_mul]
    have : 2 * B.card ≤ 6 * (Fintype.card ι)^2*d := by
      rw [show 6 * (Fintype.card ι)^2*d = 2*(3*(Fintype.card ι)^2*d) by ring]
      exact Nat.mul_le_mul_left _ bound
    omega

/-- Independent real exponents are allowed, with no independence assumption
on the resulting functions. Count distinct parameters on the whole line. -/
theorem oscillation {d : ℕ} (P D : ι → ℝ[X]) (b : ι → ℝ)
    (dp : ∀ i, (P i).natDegree ≤ d) (dd : ∀ i, (D i).natDegree ≤ d)
    (pos : ∀ i x, 0 < (D i).eval x)
    (nz : ∃ x : ℝ, ∑ i, (P i).eval x * (D i).eval x ^ b i ≠ 0)
    (Z : Finset ℝ) (zeros : ∀ x ∈ Z, ∑ i, (P i).eval x * (D i).eval x ^ b i = 0) :
    Z.card ≤ Fintype.card ι * (6 * (Fintype.card ι)^2 * d + 1) := by
  have rank : ∀ᶠ x in cofinite, Full 0 (∅ : Finset ι)
      (fun i j => jet (b i) (P i) (D i) j x) := Eventually.of_forall
    (fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim)
  apply eliminate P D b dp dd pos (Fintype.card ι) 0 (zero_add _) ∅ rfl rank
    (fun _ => 1) (by simp) one_ne_zero (by simp) _ Z
  · simpa [act, row, jet, num] using zeros
  · simpa [act, row, jet, num] using nz

end
end Max.Hypotheses.PolyMax.Slice
