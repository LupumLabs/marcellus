import Max.Hypotheses.Electrostatics.PositiveLocalization
import Max.Hypotheses.PolyMax.Slice
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Set.Card

/-! # Coulomb zeros along polynomial paths

Regularize squared distances to pass poles and compare two nearby
levels. One projection detects the finitely many nonzero witnesses.
-/

namespace Max.Hypotheses.PolyMax.Slice

open Max.Hypotheses.Electrostatics
open Finset Polynomial Filter Set
open scoped Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma direction (Z : Finset ℝ) (W : ℝ → V) (nz : ∀ x ∈ Z, W x ≠ 0) :
    ∃ u : V, ∀ x ∈ Z, inner ℝ (W x) u ≠ 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨u, hu⟩ := ih fun x hx => nz x (mem_insert_of_mem hx)
    by_cases ok : inner ℝ (W a) u ≠ 0
    · exact ⟨u, (Finset.forall_mem_insert _ _ _).mpr ⟨ok, hu⟩⟩
    have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ S, inner ℝ (W x) (u + t • W a) ≠ 0 := by
      refine (eventually_all_finset S).mpr ?_
      intro x hx
      simp only [inner_add_right, real_inner_smul_right]
      have h : Continuous (fun t : ℝ => inner ℝ (W x) u + t * inner ℝ (W x) (W a)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (h.tendsto 0).eventually_ne (by simpa using hu x hx)
    obtain ⟨t,h1,h2⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    refine ⟨u + t • W a, (Finset.forall_mem_insert _ _ _).mpr ⟨?_,h1⟩⟩
    rw [inner_add_right, real_inner_smul_right, not_ne_iff.mp ok, zero_add]
    exact mul_ne_zero (show 0 < t from h2).ne' (inner_self_ne_zero.mpr (nz a (mem_insert_self ..)))

private def regular (P D : ι → ℝ[X]) (b e x : ℝ) :=
  ∑ i, (P i).eval x * ((D i).eval x + e)^b

private lemma level {d : ℕ} {P D : ι → ℝ[X]} {b e t : ℝ}
    (dp : ∀ i, (P i).natDegree ≤ d) (dd : ∀ i, (D i).natDegree ≤ d)
    (pos : ∀ i x, 0 < (D i).eval x + e) (nz : ∃ x, regular P D b e x ≠ t)
    (U : Finset ℝ) (eq : ∀ x ∈ U, regular P D b e x = t) :
    U.card ≤ (Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*d + 1) := by
  let A : Option ι → ℝ[X] := fun j => j.elim (C (-t)) P
  let B : Option ι → ℝ[X] := fun j => j.elim 1 (fun i => D i + C e)
  have da : ∀ i, (A i).natDegree ≤ d := by
    rintro (_|i)
    · simp [A]
    · exact dp i
  have db : ∀ i, (B i).natDegree ≤ d := by
    rintro (_|i)
    · simp [B]
    · exact (natDegree_add_le (D i) (C e)).trans (max_le (dd i) (by simp))
  have good : ∀ i x, 0 < (B i).eval x := by
    rintro (_|i) x
    · simp [B]
    · simpa [B] using pos i x
  have sum (x : ℝ) :
      ∑ i, (A i).eval x * (B i).eval x ^ b = regular P D b e x - t := by
    rw [Fintype.sum_option]
    simp [A, B, regular, sub_eq_neg_add]
  rw [← Fintype.card_option]
  apply oscillation A B (fun _ => b) da db good _ U
  · exact fun x hx => (sum x).trans (sub_eq_zero.mpr (eq x hx))
  · obtain ⟨x,hx⟩ := nz
    exact ⟨x, by rw [sum]; exact sub_ne_zero.mpr hx⟩

private lemma regular_at {P D : ι → ℝ[X]} (b x : ℝ)
    (pos : ∀ i, 0 < (D i).eval x) :
    Tendsto (fun e => regular P D b e x) (𝓝 0) (𝓝 (regular P D b 0 x)) := by
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  exact (continuousAt_const.mul
    ((continuousAt_const.add continuousAt_id).rpow_const (.inl (by simpa using (pos i).ne'))))

private lemma regular_cont {P D : ι → ℝ[X]} (b e : ℝ)
    (pos : ∀ i x, 0 < (D i).eval x + e) : Continuous (regular P D b e) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have pa (A : ℝ[X]) := continuousOn_univ.mp
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) A).continuousOn
  exact (pa _).mul (((pa _).add continuous_const).rpow_const fun x => .inl (pos i x).ne')

private lemma bracket {Z : Finset ℝ} {y : ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ} {m : ℕ}
    (dis : ∀ x ∈ Z, x < y x ∧ ∀ z ∈ Z, x < z → y x < z)
    (cont : Continuous f) (ht : 0 < t)
    (gap : ∀ x ∈ Z, |f x| < t ∧ t < |f (y x)|)
    (bound : ∀ s : ℝ, (∃ x, f x ≠ s) → ∀ U : Finset ℝ, (∀ x ∈ U, f x = s) → U.card ≤ m) :
    Z.card ≤ 2*m := by
  classical
  by_cases h : Z.Nonempty
  · obtain ⟨r,hr⟩ := h
    have get (x) (hx : x ∈ Z) : ∃ w ∈ Icc x (y x), |f w| = t :=
      intermediate_value_Icc (dis x hx).1.le cont.abs.continuousOn
        ⟨(gap x hx).1.le,(gap x hx).2.le⟩
    choose! w hw eq using get
    have inc : StrictMonoOn w Z := fun x hx z hz lt =>
      (hw x hx).2.trans_lt (((dis x hx).2 z hz lt).trans_le (hw z hz).1)
    let U := Z.image w
    have n := abs_lt.mp (gap r hr).1
    have l := bound t ⟨r,n.2.ne⟩ (U.filter fun x => f x = t)
      (fun _ hx => (mem_filter.mp hx).2)
    have u := bound (-t) ⟨r,n.1.ne'⟩ (U.filter fun x => ¬ f x = t) (by
      intro x hx
      obtain ⟨mem,hne⟩ := mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
      exact ((abs_eq ht.le).mp (eq z hz)).resolve_left hne)
    have c := card_filter_add_card_filter_not (s := U) (fun x => f x = t)
    have : U.card = Z.card := card_image_iff.mpr inc.injOn
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Pick the level before shrinking the regularization parameter. -/
private theorem regular_bound {P D : ι → ℝ[X]} {b : ℝ} {d : ℕ}
    (dp : ∀ i, (P i).natDegree ≤ d) (dd : ∀ i, (D i).natDegree ≤ d)
    (nn : ∀ i x, 0 ≤ (D i).eval x) {Z : Finset ℝ} {y : ℝ → ℝ}
    (dis : ∀ x ∈ Z, x < y x ∧ ∀ z ∈ Z, x < z → y x < z)
    (pos : ∀ x ∈ Z, ∀ i, 0 < (D i).eval x ∧ 0 < (D i).eval (y x))
    (zero : ∀ x ∈ Z, regular P D b 0 x = 0)
    (nz : ∀ x ∈ Z, regular P D b 0 (y x) ≠ 0) :
    Z.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*d + 1)) := by
  classical
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Z, t < |regular P D b 0 (y x)| :=
    (eventually_all_finset Z).mpr fun x hx => gt_mem_nhds (abs_pos.mpr (nz x hx))
  obtain ⟨t,hs,ht⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have near : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x ∈ Z,
      |regular P D b e x| < t ∧ t < |regular P D b e (y x)| := by
    refine (eventually_all_finset Z).mpr fun x hx => ?_
    exact ((regular_at b x (fun i => (pos x hx i).1)).abs.eventually_lt_const
        (by rw [zero x hx, abs_zero]; exact ht)).and
      ((regular_at b (y x) (fun i => (pos x hx i).2)).abs.eventually_const_lt (hs x hx))
  obtain ⟨e,he,pe⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have good (i x) := add_pos_of_nonneg_of_pos (nn i x) (show 0 < e from pe)
  exact bracket dis (regular_cont b e good) ht he fun _ => level dp dd good

private lemma witnesses {Z : Finset ℝ} {p : ι → V} {q : ι → ℝ} {γ : ℝ → V}
    (h : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, γ t ≠ p i) ∧ field p q (γ t) ≠ 0) :
    ∃ y : ℝ → ℝ, (∀ x ∈ Z, x < y x ∧ ∀ z ∈ Z, x < z → y x < z) ∧
      ∀ x ∈ Z, (∀ i, γ (y x) ≠ p i) ∧ field p q (γ (y x)) ≠ 0 := by
  have get (x) (hx : x ∈ Z) : ∃ t, ((∀ i, γ t ≠ p i) ∧ field p q (γ t) ≠ 0) ∧
      x < t ∧ ∀ z ∈ Z, x < z → t < z := by
    have fit : ∀ᶠ t in 𝓝 x, ∀ z ∈ Z, x < z → t < z := by
      refine (eventually_all_finset Z).mpr fun z _ => ?_
      by_cases lt : x < z
      · exact (gt_mem_nhds lt : ∀ᶠ t in 𝓝 x, t < z).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => (lt h').elim
    exact ((h x hx).and_eventually ((show ∀ᶠ t in 𝓝[>] x, x < t from
      self_mem_nhdsWithin).and (fit.filter_mono nhdsWithin_le_nhds))).exists
  choose! y hy dis using get
  exact ⟨y,dis,hy⟩

private lemma regular_field {P D : ι → ℝ[X]} {p : ι → V} {q : ι → ℝ}
    {γ : ℝ → V} {u : V} {B : ℝ → ℝ} (x : ℝ)
    (proj : ∀ i, (P i).eval x = q i * (B x * inner ℝ (γ x - p i) u))
    (distSq : ∀ i, (D i).eval x = B x ^ 2 * dist (γ x) (p i) ^ 2) :
    regular P D (-(1 / 2 * (3 : ℕ))) 0 x =
      (B x * (B x ^ 2)^(-(1 / 2 * (3 : ℕ)) : ℝ)) * inner ℝ (field p q (γ x)) u := by
  unfold regular field
  rw [sum_inner, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, proj, distSq, add_zero, Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
    Real.rpow_neg (sq_nonneg (dist _ _)),
    Real.rpow_mul_natCast (sq_nonneg (dist _ _)), ← Real.sqrt_eq_rpow, Real.sqrt_sq dist_nonneg,
    weight, div_eq_mul_inv]
  ring

/-- On a path, sites with the same distance function share one denominator.
Their projected numerators are summed before applying the oscillation bound. -/
theorem profile_bound {κ : Type*} [Fintype κ] {d : ℕ} (p : ι → V) (q : ι → ℝ) (γ : ℝ → V)
    (B : ℝ → ℝ) (bn : ∀ x, B x ≠ 0)
    (distSq : ∀ i, ∃ D : ℝ[X], D.natDegree ≤ d ∧
      ∀ x, D.eval x = B x ^ 2 * dist (γ x) (p i) ^ 2)
    (proj : ∀ u : V, ∀ i, ∃ A : ℝ[X], A.natDegree ≤ d ∧
      ∀ x, A.eval x = B x * inner ℝ (γ x - p i) u)
    (l : ι → κ) (onto : Function.Surjective l)
    (same : ∀ i j, l i = l j → ∀ t, dist (γ t) (p i) = dist (γ t) (p j))
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (γ x))
    (sep : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, γ t ≠ p i) ∧ field p q (γ t) ≠ 0) :
    Z.card ≤ 2*((Fintype.card κ+1) * (6*(Fintype.card κ+1)^2*d + 1)) := by
  classical
  obtain ⟨y,dis,hy⟩ := witnesses sep
  obtain ⟨u, hu⟩ := direction Z (fun x => field p q (γ (y x))) (fun x hx => (hy x hx).2)
  choose D dd hd using distSq
  choose A da ha using proj u
  let P := fun i => C (q i) * A i
  have dp (i) : (P i).natDegree ≤ d := natDegree_mul_le.trans (by
    rw [natDegree_C, zero_add]
    exact da i)
  have nn (i x) : 0 ≤ (D i).eval x := by rw [hd]; positivity
  have pos (x) (hx : ∀ i, γ x ≠ p i) (i) : 0 < (D i).eval x := by
    rw [hd]
    exact mul_pos (sq_pos_of_ne_zero (bn x)) (sq_pos_of_pos (dist_pos.mpr (hx i)))
  have rel (x) := regular_field (P := P) (q := q) (u := u) (B := B) (γ := γ) (p := p)
    (D := D) x (fun i => by simp only [P, eval_mul, eval_C, ha]) (fun i => hd i x)
  choose rep hit using onto
  let A' (j : κ) := ∑ i : ι with l i = j, P i
  have deg (j) : (A' j).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => dp i
  have group (x b : ℝ) : regular A' (D ∘ rep) b 0 x = regular P D b 0 x := by
    unfold regular
    conv_rhs => rw [← sum_fiberwise univ l]
    refine sum_congr rfl fun j _ => ?_
    unfold A'
    rw [eval_finsetSum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Function.comp_apply, hd, hd, same (rep j) i ((hit j).trans (mem_filter.mp hi).2.symm)]
  refine regular_bound (D := D ∘ rep) (b := -(1 / 2 * (3 : ℕ))) deg (fun j => dd (rep j))
    (fun j => nn (rep j)) dis
    (fun x hx j => ⟨pos _ (eq x hx).1 (rep j), pos _ (hy x hx).1 (rep j)⟩) ?_ ?_
  · intro x hx
    rw [group, rel, (eq x hx).2, inner_zero_left, mul_zero]
  · intro x hx
    rw [group, rel]
    exact mul_ne_zero (mul_ne_zero (bn _)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (bn _)) _).ne') (hu x hx)

/-- A common denominator accommodates rational paths. The path may pass
through sites between samples. The separation condition asks only for
ordinary nonzeros arbitrarily close on the right. -/
theorem field_bound {d : ℕ} (p : ι → V) (q : ι → ℝ) (γ : ℝ → V)
    (B : ℝ → ℝ) (bn : ∀ x, B x ≠ 0)
    (distSq : ∀ i, ∃ D : ℝ[X], D.natDegree ≤ d ∧
      ∀ x, D.eval x = B x ^ 2 * dist (γ x) (p i) ^ 2)
    (proj : ∀ u : V, ∀ i, ∃ A : ℝ[X], A.natDegree ≤ d ∧
      ∀ x, A.eval x = B x * inner ℝ (γ x - p i) u)
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (γ x))
    (sep : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, γ t ≠ p i) ∧ field p q (γ t) ≠ 0) :
    Z.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*d + 1)) := by
  exact profile_bound p q γ B bn distSq proj id Function.surjective_id
    (fun i j h _ => by rw [show i = j from h]) Z eq sep

/-- Count distinct distance profiles on an affine line. -/
theorem line_profile_bound {κ : Type*} [Fintype κ] (p : ι → V) (q : ι → ℝ) (a e : V)
    (l : ι → κ) (onto : Function.Surjective l)
    (same : ∀ i j, l i = l j → ∀ t : ℝ, dist (a + t • e) (p i) = dist (a + t • e) (p j))
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (a + x • e))
    (sep : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, a + t • e ≠ p i) ∧
      field p q (a + t • e) ≠ 0) :
    Z.card ≤ 2*((Fintype.card κ+1) * (6*(Fintype.card κ+1)^2*2 + 1)) := by
  apply profile_bound p q (fun x => a + x • e) (fun _ => 1) (fun _ => one_ne_zero) _ _ l onto same Z eq sep
  · intro i
    let v := a - p i
    refine ⟨C (‖v‖^2) + X * C (2 * inner ℝ v e) + X^2 * C (‖e‖^2), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (by rw [natDegree_X, natDegree_C]; norm_num)))) ?_)
      exact natDegree_mul_le.trans (by simp)
    · intro x
      rw [dist_eq_norm, add_sub_right_comm, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      simp only [v, eval_add, eval_C, eval_mul, eval_pow, eval_X]
      ring
  · intro u i
    refine ⟨C (inner ℝ (a - p i) u) + X * C (inner ℝ e u), ?_, ?_⟩
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    · intro x
      rw [add_sub_right_comm, inner_add_left, real_inner_smul_left]
      simp
      ring

/-- Affine lines require no restrictions on charge signs or site positions. -/
theorem line_bound (p : ι → V) (q : ι → ℝ) (a e : V)
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (a + x • e))
    (sep : ∀ x ∈ Z, ∃ᶠ t in 𝓝[>] x, (∀ i, a + t • e ≠ p i) ∧
      field p q (a + t • e) ≠ 0) :
    Z.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*2 + 1)) := by
  exact line_profile_bound p q a e id Function.surjective_id
    (fun i j h _ => by rw [show i = j from h]) Z eq sep

private lemma propagate {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {B : ℝ → ℝ}
    {D : ι → ℝ[X]} (bn : ∀ x, B x ≠ 0)
    (hd : ∀ i x, (D i).eval x = B x ^ 2 * dist (γ x) (p i) ^ 2)
    (proj : ∀ u : V, ∀ i, ∃ A : ℝ[X], ∀ x, A.eval x = B x * inner ℝ (γ x - p i) u)
    {U : Set ℝ} (hu : IsPreconnected U) (away : ∀ x ∈ U, ∀ i, γ x ≠ p i)
    {t : ℝ} (ht : t ∈ U) (near : ∀ᶠ x in 𝓝 t, Equilibrium p q (γ x)) :
    ∀ x ∈ U, Equilibrium p q (γ x) := by
  intro x hx
  refine ⟨away x hx, (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  let u := field p q (γ x)
  choose A ha using proj u
  let P := fun i => C (q i) * A i
  let b := -(1 / 2 * (3 : ℕ) : ℝ)
  let f (y : ℝ) := ∑ i, (P i).eval y * Real.exp (Real.log ((D i).eval y) * b)
  have rel (y) (hy : ∀ i, γ y ≠ p i) :
      f y = (B y * (B y ^ 2)^b) * inner ℝ (field p q (γ y)) u := by
    have h := regular_field (P := P) (q := q) (u := u) (B := B) (γ := γ) (p := p)
      (D := D) y (fun i => by simp only [P, eval_mul, eval_C, ha]) (fun i => hd i y)
    refine Eq.trans ?_ h
    exact sum_congr rfl fun i _ => by
      have dp : 0 < (D i).eval y := by
        rw [hd]
        exact mul_pos (sq_pos_of_ne_zero (bn y)) (sq_pos_of_pos (dist_pos.mpr (hy i)))
      rw [add_zero, Real.rpow_def_of_pos dp]
  have an : AnalyticOnNhd ℝ f U := by
    intro y hy
    let term (i : ι) (z : ℝ) := (P i).eval z * Real.exp (Real.log ((D i).eval z) * b)
    have each (i) : AnalyticAt ℝ (term i) y := by
      have dp : 0 < (D i).eval y := by
        rw [hd]
        exact mul_pos (sq_pos_of_ne_zero (bn y)) (sq_pos_of_pos (dist_pos.mpr (away y hy i)))
      have pa (Q : ℝ[X]) := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) Q y (mem_univ _)
      exact (pa _).mul (analyticAt_rexp.comp (((pa _).log dp).mul analyticAt_const))
    have a := Finset.analyticAt_sum Finset.univ (fun i _ => each i)
    convert! a using 1
    funext z
    rw [Finset.sum_apply]
  have zero : f =ᶠ[𝓝 t] 0 := by
    filter_upwards [near] with y he
    rw [rel y he.1, he.2, inner_zero_left, mul_zero]
    rfl
  have value := an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu ht zero hx
  rw [rel x (away x hx)] at value
  exact (mul_eq_zero.mp value).resolve_left (mul_ne_zero (bn _)
    (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (bn _)) _).ne')

/-- For distinct sites of nonzero charge, a continuous rational path
is entirely equilibria or has only polynomially many such parameters. -/
theorem rational_bound {d : ℕ} {p : ι → V} {q : ι → ℝ} {γ : ℝ → V}
    (distinct : Function.Injective p) (nonzero : ∀ i, q i ≠ 0) (cont : Continuous γ)
    (B : ℝ → ℝ) (bn : ∀ x, B x ≠ 0)
    (distSq : ∀ i, ∃ D : ℝ[X], D.natDegree ≤ d ∧
      ∀ x, D.eval x = B x ^ 2 * dist (γ x) (p i) ^ 2)
    (proj : ∀ u : V, ∀ i, ∃ A : ℝ[X], A.natDegree ≤ d ∧
      ∀ x, A.eval x = B x * inner ℝ (γ x - p i) u)
    (miss : ∃ t, ¬ Equilibrium p q (γ t))
    (Z : Finset ℝ) (eq : ∀ x ∈ Z, Equilibrium p q (γ x)) :
    Z.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*d + 1)) := by
  let E := {x | Equilibrium p q (γ x)}
  have clear (x) (h : ∀ i, γ x ≠ p i) : ∀ᶠ t in 𝓝 x, ∀ i, γ t ≠ p i :=
    eventually_all.mpr fun i => (cont.tendsto x).eventually_ne (h i)
  have cl : IsClopen (interior E) := by
    refine ⟨?_, isOpen_interior⟩
    suffices closure (interior E) ⊆ interior E from
      (show closure (interior E) = interior E from Subset.antisymm this subset_closure) ▸
        isClosed_closure
    intro x hx
    have away (i) : γ x ≠ p i := by
      intro hit
      have bad := eventually_not_equilibrium_near_site distinct i (nonzero i)
      rw [← hit] at bad
      have h : ∀ᶠ t in 𝓝 x, ¬ Equilibrium p q (γ t) :=
        ((continuous_const.prodMk cont).tendsto x).eventually bad
      obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_frequently.mp hx).and_eventually h |>.exists
      exact hy' (show y ∈ E from interior_subset hy)
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (clear x away)
    obtain ⟨t,ht,he⟩ := mem_closure_iff.mp hx _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    choose D _ hd using distSq
    have pr (u : V) (i) : ∃ A : ℝ[X], ∀ z, A.eval z = B z * inner ℝ (γ z - p i) u := by
      obtain ⟨A, _, ha⟩ := proj u i
      exact ⟨A,ha⟩
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds x hr)
      (fun y hy => propagate bn hd pr (convex_ball x r).isPreconnected
        (fun _ hz => sub hz) ht (mem_interior_iff_mem_nhds.mp he) y hy))
  apply field_bound p q γ B bn distSq proj Z eq
  intro x hx
  by_contra hf
  have ev : ∀ᶠ t in 𝓝[>] x, t ∈ E := by
    filter_upwards [not_frequently.mp hf, (clear x (eq x hx).1).filter_mono
      nhdsWithin_le_nhds] with y h hy
    exact ⟨hy, not_ne_iff.mp (fun e => h ⟨hy,e⟩)⟩
  obtain ⟨r,hr,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr (show x < r from hr)
  have all := cl.eq_univ ⟨t, interior_maximal sub isOpen_Ioo ht⟩
  obtain ⟨y,hy⟩ := miss
  apply hy
  change y ∈ E
  exact interior_subset (show y ∈ interior E by rw [all]; exact mem_univ _)

private lemma outside {m : ℕ} {p : ι → V} {γ : ℝ → V}
    (coord : ∀ u : V, ∃ A : ℝ[X], A.natDegree ≤ m ∧ ∀ x, A.eval x = inner ℝ (γ x) u)
    (nonconst : ∃ x y, γ x ≠ γ y) : ∃ t, γ t ∉ convexHull ℝ (Set.range p) := by
  obtain ⟨x,y,h⟩ := nonconst
  let u := γ x - γ y
  obtain ⟨P,_,hp⟩ := coord u
  have deg : 0 < P.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    by_contra! no
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero no)
    apply (inner_self_ne_zero (𝕜 := ℝ)).mpr (sub_ne_zero.mpr h)
    rw [inner_sub_left]
    change inner ℝ (γ x) u - inner ℝ (γ y) u = 0
    rw [← hp, ← hp, e, eval_C, eval_C, sub_self]
  obtain ⟨M,hM⟩ := ((Set.finite_range p).isCompact_convexHull ℝ).bddAbove_image
    (f := fun v => |inner ℝ v u|) (continuous_id.inner continuous_const).abs.continuousOn
  obtain ⟨t,ht⟩ := ((P.abs_tendsto_atTop deg).eventually (eventually_gt_atTop M)).exists
  rw [hp] at ht
  exact ⟨t, fun e => ht.not_ge (hM ⟨γ t,e,rfl⟩)⟩

/-- Every nonconstant polynomial path of degree at most m, including
paths through sites. No regularity of the equilibria is needed. -/
theorem polynomial_bound [Nonempty ι] {m : ℕ} {p : ι → V} {q : ι → ℝ}
    (distinct : Function.Injective p) (positive : ∀ i, 0 < q i)
    (v : Fin (m+1) → V) :
    let γ := fun x : ℝ => ∑ j : Fin (m+1), x ^ j.val • v j
    (∃ x y, γ x ≠ γ y) → ∀ Z : Finset ℝ, (∀ x ∈ Z, Equilibrium p q (γ x)) →
      Z.card ≤ 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*(2*m) + 1)) := by
  intro γ nonconst Z eq
  let P (u : V) : ℝ[X] := ∑ j, X ^ (j : Fin (m+1)).val * C (inner ℝ (v j) u)
  have dp (u : V) : (P u).natDegree ≤ m := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
    rw [natDegree_X_pow, natDegree_C, add_zero]
    exact Nat.le_of_lt_succ j.isLt
  have proj (u : V) (x : ℝ) : (P u).eval x = inner ℝ (γ x) u := by
    simp only [P, γ, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
      sum_inner, real_inner_smul_left]
  let R : ℝ[X] := ∑ j, X ^ (j : Fin (m+1)).val * P (v j)
  have dr : R.natDegree ≤ 2*m := by
    rw [two_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans
      (Nat.add_le_add ?_ (dp _))
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ j.isLt
  have sq (x : ℝ) : R.eval x = ‖γ x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold R
    rw [eval_finsetSum]
    conv_rhs => arg 3; unfold γ
    simp only [inner_sum, real_inner_smul_right, eval_mul, eval_pow, eval_X, proj]
  have cont : Continuous γ := continuous_finsetSum _ fun j _ =>
    (continuous_id.pow _).smul continuous_const
  obtain ⟨t,ht⟩ := outside (p := p) (m := m) (γ := γ) (fun u => ⟨P u,dp u,proj u⟩) nonconst
  apply rational_bound (d := 2*m) distinct (fun i => (positive i).ne') cont
    (fun _ => 1) (fun _ => one_ne_zero) _ _ ⟨t, fun he => ht (he.mem_convexHull positive)⟩ Z eq
  · intro i
    refine ⟨R - C 2 * P (p i) + C (‖p i‖^2), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le dr (natDegree_mul_le.trans ?_))) (by simp))
      rw [natDegree_C, zero_add]
      exact (dp _).trans (by omega)
    · intro x
      rw [dist_eq_norm, norm_sub_sq_real]
      simp only [eval_add, eval_sub, eval_C, eval_mul, sq, proj]
      ring
  · intro u i
    refine ⟨P u - C (inner ℝ (p i) u), (natDegree_sub_le _ _).trans
      (max_le ((dp _).trans (by omega)) (by simp)), ?_⟩
    intro x
    simp [proj, inner_sub_left]


/-- Count spatial equilibria under a finite polynomial cover. Intersections
and multiple parametrizations require no disjointness assumptions. -/
theorem cover_bound [Nonempty ι] {p : ι → V} {q : ι → ℝ}
    (distinct : Function.Injective p) (positive : ∀ i, 0 < q i)
    {κ : Type*} [Fintype κ] (m : κ → ℕ) (v : ∀ a, Fin (m a+1) → V)
    (S : Set V) (eq : ∀ x ∈ S, Equilibrium p q x)
    (cover : ∀ x ∈ S, ∃ a, ∃ t : ℝ, ∑ j : Fin (m a+1), t ^ j.val • v a j = x) :
    S.encard ≤ ↑(∑ a, 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*(2*m a) + 1)) : ℕ) := by
  classical
  let γ (a : κ) (t : ℝ) := ∑ j : Fin (m a+1), t ^ j.val • v a j
  let N (a : κ) := 2*((Fintype.card ι+1) * (6*(Fintype.card ι+1)^2*(2*m a) + 1))
  let T (a : κ) := {t | Equilibrium p q (γ a t)}
  let R (a : κ) := γ a '' T a
  have each (a) : (R a).encard ≤ ↑(N a) := by
    by_cases h : ∃ x y, γ a x ≠ γ a y
    · refine (Set.encard_image_le _ _).trans ?_
      by_contra! lt
      have big : ((N a + 1 : ℕ) : ℕ∞) ≤ (T a).encard := by
        rw [Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]
        exact lt
      obtain ⟨U,sub,card⟩ := Set.exists_subset_encard_eq big
      have fin := Set.finite_of_encard_eq_coe card
      rw [fin.encard_eq_coe_toFinset_card] at card
      have bound := polynomial_bound distinct positive (v a) h fin.toFinset
        (fun _ hx => sub (fin.mem_toFinset.mp hx))
      exact (Nat.not_succ_le_self (N a)) ((ENat.coe_inj.mp card).symm.le.trans bound)
    · push Not at h
      have sub : R a ⊆ {γ a 0} := by
        rintro _ ⟨t,_,rfl⟩
        exact h t 0
      refine (Set.encard_mono sub).trans ?_
      rw [Set.encard_singleton, ← Nat.cast_one (R := ℕ∞)]
      exact ENat.coe_le_coe.mpr (show 0 < N a by unfold N; positivity)
  have union (s : Finset κ) : (⋃ a ∈ (s : Set κ), R a).encard ≤ ↑(∑ a ∈ s, N a) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha, Nat.cast_add]
      exact (Set.encard_union_le _ _).trans (add_le_add (each _) ih)
  refine (Set.encard_mono ?_).trans (union Finset.univ)
  intro x hx
  obtain ⟨a,t,ht⟩ := cover x hx
  exact Set.mem_biUnion (Finset.mem_univ a) ⟨t, show Equilibrium p q (γ a t) from
    (show γ a t = x from ht).symm ▸ eq x hx, ht⟩

end
end Max.Hypotheses.PolyMax.Slice
