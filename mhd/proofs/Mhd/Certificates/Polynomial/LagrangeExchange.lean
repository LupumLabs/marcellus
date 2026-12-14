import Mhd.Certificates.Polynomial.SignedMoments
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Weighted one-node exchanges for signed moment certificates

Fix distinct real samples avoiding the target 1. On a support of size d+1,
interpolate the signed sample tolerances using the signs of the Lagrange
weights at 1. A violation at any sample gives a strictly cheaper support
by one exchange. Consequently one-exchange optimality suffices, even with
different nonnegative tolerances at the samples.

This is a finite interpolation argument. No separation or duality theorem
is needed. The real-valued construction is noncomputable in Lean.
-/

namespace Mhd.Certificates.Polynomial.SignedMoments.Exchange
noncomputable section

open Finset _root_.Polynomial

variable {ι : Type*} [DecidableEq ι] {x c : ι → ℝ} {s : Finset ι} {i j : ι}

/-- Signed evaluation weight at 1 on the support. -/
def weight (x : ι → ℝ) (s : Finset ι) (i : ι) : ℝ :=
  (Lagrange.basis s x i).eval 1

/-- Weighted variation of the evaluation rule. -/
def cost (x c : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ i ∈ s, |weight x s i| * c i

/-- Orient even a zero value, using the positive sign for ties. -/
def orient (u : ℝ) : ℝ := if u < 0 then -1 else 1

theorem abs_orient (u : ℝ) : |orient u| = 1 := by
  unfold orient
  split <;> simp

theorem orient_mul (u : ℝ) : orient u * u = |u| := by
  unfold orient
  split
  · next h => rw [abs_of_neg h, neg_one_mul]
  · next h => rw [abs_of_nonneg (le_of_not_gt h), one_mul]

/-- The unique degree below the support size interpolant of the signed tolerances. -/
def profile (x c : ι → ℝ) (s : Finset ι) : ℝ[X] :=
  Lagrange.interpolate s x fun i => orient (weight x s i) * c i

theorem weight_ne_zero (hx : Function.Injective x) (h1 : ∀ j, x j ≠ 1) :
    weight x s i ≠ 0 := by
  rw [weight, Lagrange.basis, eval_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  have hij := (mem_erase.mp hj).1
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hx.ne hij.symm)))
    (sub_ne_zero.mpr (h1 j).symm)

theorem eval_rule (hx : Function.Injective x) {p : ℝ[X]} (hp : p.degree < s.card)
    (z : ℝ) :
    p.eval z = ∑ i ∈ s, (Lagrange.basis s x i).eval z * p.eval (x i) := by
  calc
    p.eval z = (Lagrange.interpolate s x (fun i => p.eval (x i))).eval z :=
      congrArg (eval z) (Lagrange.eq_interpolate hx.injOn hp)
    _ = _ := by
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_mul, eval_C, mul_comm]

theorem profile_degree (hx : Function.Injective x) :
    (profile x c s).degree < s.card :=
  Lagrange.degree_interpolate_lt _ hx.injOn

theorem profile_node (hx : Function.Injective x) (hi : i ∈ s) :
    (profile x c s).eval (x i) = orient (weight x s i) * c i :=
  Lagrange.eval_interpolate_at_node _ hx.injOn hi

theorem profile_contact (hx : Function.Injective x) (hc : ∀ i, 0 ≤ c i)
    (hi : i ∈ s) : |(profile x c s).eval (x i)| = c i := by
  rw [profile_node hx hi, abs_mul, abs_orient, one_mul, abs_of_nonneg (hc i)]

theorem profile_target : (profile x c s).eval 1 = cost x c s := by
  rw [profile, Lagrange.interpolate_apply, eval_finsetSum, cost]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  change orient _ * _ * weight x s i = _
  rw [mul_right_comm, orient_mul]

theorem weighted_bound (hx : Function.Injective x) {p : ℝ[X]} (hp : p.degree < s.card)
    (hb : ∀ i ∈ s, |p.eval (x i)| ≤ c i) : p.eval 1 ≤ cost x c s := by
  rw [eval_rule hx hp 1, cost]
  refine sum_le_sum fun i hi => ?_
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _))

/-- Pivot score for bringing j into the support. -/
def score (x c : ι → ℝ) (s : Finset ι) (j i : ι) : ℝ :=
  orient ((profile x c s).eval (x j)) * (Lagrange.basis s x i).eval (x j) / weight x s i

theorem score_identity (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    {p : ℝ[X]} (hp : p.degree < s.card) :
    ∑ i ∈ s, score x c s j i * (weight x s i * p.eval (x i)) =
      orient ((profile x c s).eval (x j)) * p.eval (x j) := by
  conv_rhs => rhs; rw [eval_rule hx hp (x j)]
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [score, ← mul_assoc, div_mul_cancel₀ _ (weight_ne_zero hx h1), mul_assoc]

theorem score_pos (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) (hbad : c j < |(profile x c s).eval (x j)|)
    (hmax : ∀ k ∈ s, score x c s j k ≤ score x c s j i) :
    0 < score x c s j i := by
  by_contra! h
  have hle : |(profile x c s).eval (x j)| ≤ 0 := by
    rw [← orient_mul, ← score_identity (c := c) hx h1 (profile_degree hx)]
    refine sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg ((hmax k hk).trans h) ?_
    rw [profile_node hx hk, ← mul_assoc, mul_comm (weight x s k), orient_mul]
    exact mul_nonneg (abs_nonneg _) (hc k)
  exact (hc j).not_gt (hbad.trans_le hle)

/-- Replace the selected old node with the proposed new node. -/
def swapNode (s : Finset ι) (i j : ι) : Finset ι := insert j (s.erase i)

theorem card_swapNode (hi : i ∈ s) (hj : j ∉ s) :
    (swapNode s i j).card = s.card := by
  rw [swapNode, card_insert_of_notMem (fun h => hj (mem_erase.mp h).2),
    card_erase_add_one hi]

/-- The ratio test rewrites evaluation in terms of the incoming node and
the old nodes with one zero multiplier. -/
theorem pivot_identity (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    {p : ℝ[X]} (hp : p.degree < s.card) :
    score x c s j i * p.eval 1 - orient ((profile x c s).eval (x j)) * p.eval (x j) =
      ∑ k ∈ s, (score x c s j i - score x c s j k) * (weight x s k * p.eval (x k)) := by
  simp_rw [sub_mul, sum_sub_distrib]
  rw [← mul_sum, score_identity hx h1 hp]
  exact congrArg (fun u => score x c s j i * u -
    orient ((profile x c s).eval (x j)) * p.eval (x j)) (eval_rule hx hp 1)

/-- Quantitative exchange. The cost drop times the pivot score is exactly
the excess at the incoming node. The identity also works when the excess is zero. -/
theorem pivot_cost (hx : Function.Injective x) (h1 : ∀ k, x k ≠ 1)
    (hc : ∀ k, 0 ≤ c k) (hi : i ∈ s) (hj : j ∉ s)
    (hmax : ∀ k ∈ s, score x c s j k ≤ score x c s j i)
    (hpos : 0 < score x c s j i) :
    score x c s j i * (cost x c s - cost x c (swapNode s i j)) =
      |(profile x c s).eval (x j)| - c j := by
  let t := swapNode s i j
  let σ := orient ((profile x c s).eval (x j))
  let q := score x c s j
  have ht : t.card = s.card := card_swapNode hi hj
  have hjt : j ∈ t := mem_insert_self _ _
  have hkt : ∀ k ∈ s, k ≠ i → k ∈ t :=
    fun k hk hki => mem_insert_of_mem (mem_erase.mpr ⟨hki, hk⟩)
  have hp : (profile x c t).degree < s.card := ht ▸ profile_degree hx
  have hold := pivot_identity (c := c) (j := j) (i := i) hx h1
    (profile_degree (c := c) (s := s) hx)
  rw [profile_target, orient_mul] at hold
  have node : ∀ k ∈ s, weight x s k * (profile x c s).eval (x k) =
      |weight x s k| * c k := by
    intro k hk
    rw [profile_node hx hk, ← mul_assoc, mul_comm (weight x s k), orient_mul]
  have upper : q i * cost x c t - c j ≤ q i * cost x c s - |(profile x c s).eval (x j)| := by
    have hnew := pivot_identity (c := c) (j := j) (i := i) hx h1 hp
    rw [profile_target] at hnew
    have hσ : σ * (profile x c t).eval (x j) ≤ c j := by
      apply (le_abs_self _).trans
      rw [abs_mul, profile_contact hx hc hjt, abs_orient, one_mul]
    refine (sub_le_sub_left hσ _).trans ?_
    rw [show q i = score x c s j i from rfl, show σ = orient _ from rfl, hnew, hold]
    refine sum_le_sum fun k hk => ?_
    by_cases hki : k = i
    · simp [hki]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hmax k hk))
    rw [node k hk]
    apply (le_abs_self _).trans
    rw [abs_mul, profile_contact hx hc (hkt k hk hki)]
  let g := fun k => if k = j then σ * c j else (profile x c s).eval (x k)
  let p := Lagrange.interpolate t x g
  have hd : p.degree < t.card := Lagrange.degree_interpolate_lt _ hx.injOn
  have he : ∀ k ∈ t, p.eval (x k) = g k :=
    fun _ hk => Lagrange.eval_interpolate_at_node _ hx.injOn hk
  have hb : p.eval 1 ≤ cost x c t := by
    apply weighted_bound hx hd
    intro k hk
    rw [he k hk]
    rcases mem_insert.mp hk with rfl | hk'
    · simp [g, σ, abs_mul, abs_orient, abs_of_nonneg (hc _)]
    have hks := (mem_erase.mp hk').2
    have hkj : k ≠ j := by rintro rfl; contradiction
    simp only [g, if_neg hkj, profile_contact hx hc hks, le_refl]
  have hnew := pivot_identity (c := c) (j := j) (i := i) hx h1
    (show p.degree < s.card by rw [← ht]; exact hd)
  have hpj : σ * p.eval (x j) = c j := by
    rw [he j hjt, show g j = σ * c j from if_pos rfl, ← mul_assoc]
    have : σ * σ = 1 := by rw [← abs_mul_abs_self, abs_orient, one_mul]
    rw [this, one_mul]
  have lower : q i * cost x c s - |(profile x c s).eval (x j)| ≤ q i * cost x c t - c j := by
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hb hpos.le) (le_refl (c j)))
    exact (show q i * cost x c s - |(profile x c s).eval (x j)| = q i * p.eval 1 - c j by
      rw [hold, ← hpj, hnew]
      refine sum_congr rfl fun k hk => ?_
      by_cases hki : k = i
      · simp [hki]
      have hkj : k ≠ j := by rintro rfl; contradiction
      rw [he k (hkt k hk hki), show g k = _ from if_neg hkj]).le
  change q i * (cost x c s - cost x c t) = _
  rw [mul_sub]
  linarith only [upper, lower]

/-- A legal pivot brings in any violating sample and removes any maximizer
of the ratio test. -/
def Pivot (x c : ι → ℝ) (s t : Finset ι) : Prop :=
  ∃ j i, c j < |(profile x c s).eval (x j)| ∧ i ∈ s ∧
    (∀ k ∈ s, score x c s j k ≤ score x c s j i) ∧ t = swapNode s i j

theorem Pivot.descent (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) {t : Finset ι} (h : Pivot x c s t) :
    t.card = s.card ∧ cost x c t < cost x c s := by
  obtain ⟨j, i, hbad, hi, hmax, rfl⟩ := h
  have hj : j ∉ s := fun hj => hbad.ne (profile_contact hx hc hj).symm
  have hpos := score_pos hx h1 hc hbad hmax
  refine ⟨card_swapNode hi hj, ?_⟩
  have he := pivot_cost hx h1 hc hi hj hmax hpos
  exact sub_pos.mp (pos_of_mul_pos_right (he.symm ▸ sub_pos.mpr hbad) hpos.le)

/-- No cheaper support can be obtained by a single exchange. -/
def LocallyMinimal (x c : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, cost x c s ≤ cost x c (swapNode s i j)

/-- A local minimum already solves the full grid test. -/
theorem LocallyMinimal.feasible (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) (hs : s.Nonempty) (h : LocallyMinimal x c s) :
    ∀ j, |(profile x c s).eval (x j)| ≤ c j := by
  intro j
  by_contra! hbad
  have hj : j ∉ s := fun hj => hbad.ne (profile_contact hx hc hj).symm
  obtain ⟨i, hi, hm⟩ := exists_max_image s (score x c s j) hs
  have hp : Pivot x c s (swapNode s i j) := ⟨j, i, hbad, hi, hm, rfl⟩
  exact (h i hi j hj).not_gt (hp.descent hx h1 hc).2

theorem feasible_minimum (hx : Function.Injective x)
    (hf : ∀ j, |(profile x c s).eval (x j)| ≤ c j) :
    ∀ t : Finset ι, t.card = s.card → cost x c s ≤ cost x c t := by
  intro t ht
  rw [← profile_target]
  exact weighted_bound hx (by rw [ht]; exact profile_degree hx) (fun j _ => hf j)

/-- Weighted local optimality is equivalent to global optimality. This
statement uses only a finite support, even on an infinite ambient grid. -/
theorem local_iff_global (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) (hs : s.Nonempty) :
    LocallyMinimal x c s ↔ ∀ t : Finset ι, t.card = s.card → cost x c s ≤ cost x c t :=
  ⟨fun h => feasible_minimum hx (h.feasible hx h1 hc hs),
    fun h _ hi _ hj => h _ (card_swapNode hi hj)⟩

variable [Fintype ι]

/-- Every nonempty initial support reaches a feasible signed interpolant
through finitely many legal pivots. The choice of starting support is free. -/
theorem reach_optimum (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) (hs : s.Nonempty) :
    ∃ t : Finset ι, Relation.ReflTransGen (Pivot x c) s t ∧ t.card = s.card ∧
      (∀ j, |(profile x c t).eval (x j)| ≤ c j) ∧
      ∀ u : Finset ι, u.card = s.card → cost x c t ≤ cost x c u := by
  classical
  let A := (univ.powersetCard s.card).filter (Relation.ReflTransGen (Pivot x c) s)
  have hm : ∀ t : Finset ι, t ∈ A ↔ t.card = s.card ∧ Relation.ReflTransGen (Pivot x c) s t :=
    fun t => by simp [A, mem_powersetCard]
  obtain ⟨t, ht, hmin⟩ := exists_min_image A (cost x c) ⟨s, (hm s).mpr ⟨rfl, .refl⟩⟩
  obtain ⟨hcard, hreach⟩ := (hm t).mp ht
  have htne : t.Nonempty := card_pos.mp (hcard.symm ▸ hs.card_pos)
  have hf : ∀ j, |(profile x c t).eval (x j)| ≤ c j := by
    intro j
    by_contra! hbad
    obtain ⟨i, hi, hmax⟩ := exists_max_image t (score x c t j) htne
    have hp : Pivot x c t (swapNode t i j) := ⟨j, i, hbad, hi, hmax, rfl⟩
    obtain ⟨he, hlt⟩ := hp.descent hx h1 hc
    exact (hmin _ ((hm _).mpr ⟨he.trans hcard, hreach.tail hp⟩)).not_gt hlt
  exact ⟨t, hreach, hcard, hf, fun u hu => feasible_minimum hx hf u (hu.trans hcard.symm)⟩

/-- Count strict improvements among all same-size supports. -/
def rank (x c : ι → ℝ) (s : Finset ι) : ℕ :=
  ((univ.powersetCard s.card).filter (fun t => cost x c t < cost x c s)).card

/-- Every tie-breaking choice terminates. The rank gives a finite bound
on the number of subsequent pivots, independently of real gap sizes. -/
theorem Pivot.rank_lt (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) {t : Finset ι} (h : Pivot x c s t) :
    rank x c t < rank x c s := by
  obtain ⟨he, hlt⟩ := h.descent hx h1 hc
  unfold rank
  rw [he]
  apply card_lt_card
  constructor
  · intro u hu
    obtain ⟨hmem, hcost⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hmem, hcost.trans hlt⟩
  · intro hsub
    have hmem : t ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _, he⟩
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨hmem, hlt⟩))).2

/-- Extension by zero to the entire ambient index type. -/
def rule (x : ι → ℝ) (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then weight x s i else 0

theorem rule_support (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1) :
    univ.filter (fun i => rule x s i ≠ 0) = s := by
  ext i
  simp [rule, weight_ne_zero (s := s) (i := i) hx h1]

theorem rule_cost : ∑ i, |rule x s i| * c i = cost x c s := by
  unfold rule cost
  simp only [apply_ite abs, abs_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter]

variable {d : ℕ}

theorem rule_moments (hx : Function.Injective x) (hs : s.card = d + 1) :
    Moments d x (rule x s) := by
  intro k
  have hd : (X ^ k.val : ℝ[X]).degree < s.card := by
    rw [degree_X_pow, hs]
    exact_mod_cast k.isLt
  have h := eval_rule hx hd 1
  simp only [eval_pow, eval_X, one_pow] at h
  simp only [rule, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  exact h.symm

/-- The actual coefficient vector in the repository's `SignedMoments` format. -/
def normalized (x c : ι → ℝ) (s : Finset ι) (d : ℕ) : Coeff d :=
  fun k => (profile x c s).coeff k.val / cost x c s

omit [Fintype ι] in
theorem profile_natDegree (hx : Function.Injective x) (hs : s.card = d + 1) :
    (profile x c s).natDegree < d + 1 := by
  by_cases hp : profile x c s = 0
  · simp [hp]
  rw [natDegree_lt_iff_degree_lt hp, ← hs]
  exact profile_degree hx

omit [Fintype ι] in
theorem value_normalized (hx : Function.Injective x) (hs : s.card = d + 1) (z : ℝ) :
    value (normalized x c s d) z = (profile x c s).eval z / cost x c s := by
  have hd := profile_natDegree (c := c) hx hs
  rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, div_eq_mul_inv, sum_mul, value]
  refine sum_congr rfl fun i _ => ?_
  simp only [normalized, div_eq_mul_inv]
  ring

/-- Weighted sample test. Zero tolerances impose exact vanishing. -/
def Fits (x c : ι → ℝ) (a : Coeff d) (η : ℝ) : Prop :=
  value a 1 = 1 ∧ ∀ j, |value a (x j)| ≤ c j * η

omit [DecidableEq ι] in
theorem fits_bound {w : ι → ℝ} {a : Coeff d} {η : ℝ} (hw : Moments d x w)
    (ha : Fits x c a η) : 1 ≤ (∑ i, |w i| * c i) * η := by
  calc
    (1 : ℝ) = |∑ i, w i * value a (x i)| := by rw [hw.reproduce, ha.1, abs_one]
    _ ≤ ∑ i, |w i * value a (x i)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha.2 i) (abs_nonneg _)

/-- A support of d+1 nodes passing the profile test solves every
normalized feasibility query, including the singular zero-cost case. -/
theorem fits_iff (hx : Function.Injective x) (hc : ∀ i, 0 ≤ c i) (hs : s.card = d + 1)
    (hf : ∀ j, |(profile x c s).eval (x j)| ≤ c j) (η : ℝ) :
    (∃ a : Coeff d, Fits x c a η) ↔ 1 ≤ cost x c s * η := by
  constructor
  · rintro ⟨a, ha⟩
    simpa only [rule_cost] using fits_bound (rule_moments hx hs) ha
  · intro hm
    have h0 : 0 ≤ cost x c s := sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hc i)
    have hpos : 0 < cost x c s := h0.lt_of_ne fun h => by
      rw [← h, zero_mul] at hm
      exact one_pos.not_ge hm
    refine ⟨normalized x c s d, ?_, ?_⟩
    · rw [value_normalized hx hs, profile_target, div_self hpos.ne']
    intro i
    rw [value_normalized hx hs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      _ ≤ c i := hf i
      _ = c i * 1 := (mul_one _).symm
      _ ≤ c i * (cost x c s * η) := mul_le_mul_of_nonneg_left hm (hc i)
      _ = _ := by ring

omit [DecidableEq ι] in
theorem reproduce_polynomial {w : ι → ℝ} (hw : Moments d x w) {p : ℝ[X]}
    (hp : p.natDegree < d + 1) : ∑ i, w i * p.eval (x i) = p.eval 1 := by
  let a : Coeff d := fun k => p.coeff k.val
  have heval : ∀ z, p.eval z = value a z := by
    intro z
    rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
    rfl
  simp_rw [heval]
  exact hw.reproduce a

omit [DecidableEq ι] in
/-- The support lower bound does not require distinctness of the sampled nodes. -/
theorem support_lower_bound (h1 : ∀ i, x i ≠ 1) {w : ι → ℝ} (hw : Moments d x w) :
    d + 1 ≤ (univ.filter (fun i => w i ≠ 0)).card := by
  let u := univ.filter (fun i => w i ≠ 0)
  by_contra! hlt
  let p := Lagrange.nodal u x
  have hd : p.natDegree < d + 1 := by rw [Lagrange.natDegree_nodal]; exact hlt
  have hzero : ∑ i, w i * p.eval (x i) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    have hiu : i ∈ u := mem_filter.mpr ⟨mem_univ _, hi⟩
    rw [Lagrange.eval_nodal_at_node hiu, mul_zero]
  have hne : p.eval 1 ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => (h1 i).symm)
  exact hne ((reproduce_polynomial hw hd).symm.trans hzero)

omit [Fintype ι] in
theorem minimum_on_subset (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) {u : Finset ι} (hu : d + 1 ≤ u.card) :
    ∃ t : Finset ι, t ⊆ u ∧ t.card = d + 1 ∧
      ∀ j ∈ u, |(profile x c t).eval (x j)| ≤ c j := by
  obtain ⟨t, ht, hm⟩ := exists_min_image _ (cost x c) (powersetCard_nonempty.mpr hu)
  obtain ⟨htu, hcard⟩ := mem_powersetCard.mp ht
  refine ⟨t, htu, hcard, fun j hj => ?_⟩
  by_contra! hbad
  obtain ⟨i, hi, hmax⟩ := exists_max_image t (score x c t j)
    (card_pos.mp (hcard.symm ▸ Nat.succ_pos d))
  have hp : Pivot x c t (swapNode t i j) := ⟨j, i, hbad, hi, hmax, rfl⟩
  obtain ⟨he, hlt⟩ := hp.descent hx h1 hc
  have hsub : swapNode t i j ⊆ u := insert_subset hj ((erase_subset _ _).trans htu)
  exact (hm _ (mem_powersetCard.mpr ⟨hsub, he.trans hcard⟩)).not_gt hlt

/-- Compress an arbitrary signed certificate inside its original support,
without increasing weighted variation. In fact the result minimizes that
variation over every certificate confined to the original support. -/
theorem sparsify (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hc : ∀ i, 0 ≤ c i) {w : ι → ℝ} (hw : Moments d x w) :
    ∃ t : Finset ι, t.card = d + 1 ∧ t ⊆ univ.filter (fun i => w i ≠ 0) ∧
      Moments d x (rule x t) ∧ univ.filter (fun i => rule x t i ≠ 0) = t ∧
      ∀ v : ι → ℝ, Moments d x v → (∀ i, w i = 0 → v i = 0) →
        ∑ i, |rule x t i| * c i ≤ ∑ i, |v i| * c i := by
  obtain ⟨t, hsub, ht, hf⟩ := minimum_on_subset hx h1 hc (support_lower_bound h1 hw)
  refine ⟨t, ht, hsub, rule_moments hx ht, rule_support hx h1, fun v hv hvw => ?_⟩
  have hd := profile_natDegree (c := c) hx ht
  rw [rule_cost, ← profile_target, ← reproduce_polynomial hv hd]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hvw i hi]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i (mem_filter.mpr ⟨mem_univ _, hi⟩)) (abs_nonneg _)

/-- Synthesize a matching primal and dual pair for every admissible
degree on a finite injective grid avoiding 1. The coefficient vector and
weights are given by explicit formulae from the selected support. -/
theorem synthesize (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    (hd : d < Fintype.card ι) :
    ∃ s : Finset ι, s.card = d + 1 ∧
      Moments d x (rule x s) ∧ univ.filter (fun i => rule x s i ≠ 0) = s ∧
      Primal x (normalized x (fun _ => 1) s d) (mass (rule x s))⁻¹ ∧
      (∀ w, Moments d x w → mass (rule x s) ≤ mass w) ∧
      ∀ η, (∃ a : Coeff d, Primal x a η) ↔ (mass (rule x s))⁻¹ ≤ η := by
  let c : ι → ℝ := fun _ => 1
  have hc : ∀ i, 0 ≤ c i := fun _ => zero_le_one
  obtain ⟨s, _, hs, hf⟩ := minimum_on_subset hx h1 hc
    (show d + 1 ≤ (univ : Finset ι).card by simpa using hd)
  have hm := rule_moments hx hs
  have he : mass (rule x s) = cost x c s := by
    simpa [mass, c] using (rule_cost (x := x) (s := s) (c := c))
  have hpos : 0 < mass (rule x s) := by
    have hle := abs_sum_le_sum_abs (rule x s) univ
    rw [hm.total, abs_one] at hle
    exact zero_lt_one.trans_le hle
  have hmatch := mul_inv_cancel₀ hpos.ne'
  have ha : Primal x (normalized x c s d) (mass (rule x s))⁻¹ := by
    constructor
    · rw [value_normalized hx hs, profile_target, ← he, div_self hpos.ne']
    intro i
    rw [value_normalized hx hs, abs_div, ← he, abs_of_pos hpos, ← one_div]
    exact div_le_div_of_nonneg_right (hf i (mem_univ _)) hpos.le
  refine ⟨s, hs, hm, rule_support hx h1, ha, ?_, hm.optimum ha hmatch⟩
  exact fun _ hw => le_of_mul_le_mul_right (hmatch.le.trans (hw.bound ha)) (inv_pos.mpr hpos)

omit [DecidableEq ι] in
/-- Once the degree reaches the sample count, the normalized nodal
polynomial makes every sampled residual exactly zero. -/
theorem vanishing_primal (h1 : ∀ i, x i ≠ 1) (hd : Fintype.card ι ≤ d) :
    ∃ a : Coeff d, Primal x a 0 := by
  let p := Lagrange.nodal univ x
  have hp : p.eval 1 ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => (h1 i).symm)
  have hn : p.natDegree < d + 1 := by
    rw [Lagrange.natDegree_nodal, card_univ]
    exact Nat.lt_succ_of_le hd
  let a : Coeff d := fun k => p.coeff k.val / p.eval 1
  have he : ∀ z, value a z = p.eval z / p.eval 1 := by
    intro z
    conv_rhs => lhs; rw [eval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range]
    rw [div_eq_mul_inv, sum_mul, value]
    refine sum_congr rfl fun i _ => ?_
    simp only [a, div_eq_mul_inv]
    ring
  refine ⟨a, ?_, fun i => ?_⟩
  · rw [he, div_self hp]
  rw [he, Lagrange.eval_nodal_at_node (mem_univ i), zero_div, abs_zero]

theorem mass_rule_product :
    mass (rule x s) = ∑ i ∈ s, |∏ j ∈ s.erase i, (1 - x j) / (x i - x j)| := by
  have h : mass (rule x s) = cost x (fun _ => 1) s := by
    simpa [mass] using (rule_cost (x := x) (s := s) (c := fun _ => 1))
  rw [h, cost]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_one, weight, Lagrange.basis, eval_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    div_eq_mul_inv, mul_comm]

/-- Exact strict feasibility test at every degree. When no d+1 node
subset exists the right side is vacuous and the nodal polynomial works. -/
theorem strict_iff (hx : Function.Injective x) (h1 : ∀ i, x i ≠ 1)
    {η : ℝ} (hη : 0 < η) :
    (∃ a : Coeff d, value a 1 = 1 ∧ ∀ i, |value a (x i)| < η) ↔
      ∀ s : Finset ι, s.card = d + 1 → 1 < mass (rule x s) * η := by
  constructor
  · rintro ⟨a, ha, hb⟩ s hs
    exact (rule_moments hx hs).strict_bound ha hb
  intro h
  by_cases hd : d < Fintype.card ι
  · obtain ⟨s, hs, _, _, hp, _, _⟩ := synthesize hx h1 hd
    have hinv : (mass (rule x s))⁻¹ < η := by
      rw [← one_div, div_lt_iff₀ (show 0 < mass (rule x s) from
        pos_of_mul_pos_left (zero_lt_one.trans (h s hs)) hη.le), mul_comm]
      exact h s hs
    exact ⟨_, hp.1, fun i => (hp.2 i).trans_lt hinv⟩
  obtain ⟨a, ha⟩ := vanishing_primal h1 (le_of_not_gt hd)
  exact ⟨a, ha.1, fun i => (ha.2 i).trans_lt hη⟩


end
end Mhd.Certificates.Polynomial.SignedMoments.Exchange

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.pivot_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.pivot_cost

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.local_iff_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.local_iff_global

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.reach_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.reach_optimum

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.Pivot.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.Pivot.rank_lt

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.fits_iff

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.sparsify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.sparsify

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.synthesize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.synthesize

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.vanishing_primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.vanishing_primal

/-- info: 'Mhd.Certificates.Polynomial.SignedMoments.Exchange.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mhd.Certificates.Polynomial.SignedMoments.Exchange.strict_iff
