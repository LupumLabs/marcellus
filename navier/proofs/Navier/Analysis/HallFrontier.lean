import Navier.Analysis.HallRule
import Mathlib.Data.Finset.Powerset

/-!
# Finite Hall duality by exchanging one node

For sample bands [Lᵢ,Uᵢ] sharing a point, maximize p(0) subject to the bands
and a polynomial degree cap d. A candidate set S of d+1 knots determines
the extrapolation weights and an interpolant through the band endpoints
selected by their signs. Either the interpolant is feasible and optimal,
or one knot exchange strictly lowers the signed upper bound.

This proves finite dual attainment by enumeration. It also gives a local
test for a proposed optimum, without enumeration or auxiliary split masses.
-/

namespace Navier.Analysis.Hall.Frontier

open Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Extrapolation weights on a proposed support. Only entries on S are used. -/
def knots (S : Finset ι) (h : ι → ℝ) (i : ι) : ℝ :=
  (Lagrange.basis S h i).eval 0

/-- Endpoint which maximizes the signed contribution of a node. -/
def contact (L U w : ι → ℝ) (i : ι) : ℝ := if 0 < w i then U i else L i

def charge (S : Finset ι) (L U w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * contact L U w i

def envelope (S : Finset ι) (h L U : ι → ℝ) : ℝ[X] :=
  Lagrange.interpolate S h (contact L U (knots S h))

def InBands (I : Finset ι) (h L U : ι → ℝ) (p : ℝ[X]) : Prop :=
  ∀ i ∈ I, L i ≤ p.eval (h i) ∧ p.eval (h i) ≤ U i

variable {I S : Finset ι} {h L U w : ι → ℝ} {d : ℕ} {m : ℝ}

private theorem basis_sum (inj : Set.InjOn h S) (size : S.card = d + 1)
    {p : ℝ[X]} (deg : p.natDegree ≤ d) (x : ℝ) :
    ∑ i ∈ S, (Lagrange.basis S h i).eval x * p.eval (h i) = p.eval x := by
  have lt : p.degree < ↑S.card :=
    p.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < S.card by omega))
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, mul_comm] using
    congrArg (Polynomial.eval x) (Lagrange.eq_interpolate inj lt).symm

theorem knots_reproduce (inj : Set.InjOn h S) (size : S.card = d + 1) :
    Reproduces S h (knots S h) d := fun _ deg => basis_sum inj size deg 0

private theorem knots_ne_zero (inj : Set.InjOn h S) (live : ∀ i ∈ S, h i ≠ 0)
    {i : ι} (hi : i ∈ S) : knots S h i ≠ 0 := by
  rw [knots, Lagrange.basis, eval_prod, prod_ne_zero_iff]
  intro j hj
  obtain ⟨ne, mem⟩ := mem_erase.mp hj
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (fun eq => ne (inj mem hi eq.symm))))
    (neg_ne_zero.mpr (live j mem))

private theorem knots_unique (inj : Set.InjOn h S) (size : S.card = d + 1)
    (rule : Reproduces S h w d) {i : ι} (hi : i ∈ S) :
    w i = knots S h i := by
  have eq := rule (Lagrange.basis S h i) (by rw [Lagrange.natDegree_basis inj hi, size]; simp)
  rw [sum_eq_single_of_mem i hi, Lagrange.eval_basis_self inj hi, mul_one] at eq
  · exact eq
  intro j hj ne
  rw [Lagrange.eval_basis_of_ne ne.symm hj, mul_zero]

theorem envelope_degree (inj : Set.InjOn h S) (size : S.card = d + 1)
    (L U : ι → ℝ) : (envelope S h L U).natDegree ≤ d := by
  apply natDegree_le_of_degree_le
  simpa only [envelope, size, Nat.add_sub_cancel] using
    Lagrange.degree_interpolate_le (contact L U (knots S h)) inj

theorem envelope_origin (S : Finset ι) (h L U : ι → ℝ) :
    (envelope S h L U).eval 0 = charge S L U (knots S h) := by
  simp only [envelope, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
    charge, knots, mul_comm]

omit [DecidableEq ι] in
theorem eval_le_charge (rule : Reproduces S h w d) {p : ℝ[X]} (deg : p.natDegree ≤ d)
    (box : InBands S h L U p) : p.eval 0 ≤ charge S L U w := by
  rw [← rule p deg]
  apply sum_le_sum
  intro i hi
  unfold contact
  split
  · exact mul_le_mul_of_nonneg_left (box i hi).2 (by positivity)
  exact mul_le_mul_of_nonpos_left (box i hi).1 (by linarith)

omit [DecidableEq ι] in
private theorem contact_above {i : ι} (common : L i ≤ m ∧ m ≤ U i) :
    0 ≤ w i * (contact L U w i - m) := by
  unfold contact
  split
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr common.2)
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr common.1)

omit [DecidableEq ι] in
private theorem same_contact {v : ι → ℝ} {i : ι} {r : ℝ}
    (scale : v i = w i * r) (hr : 0 ≤ r) (L U : ι → ℝ) :
    v i * contact L U v i = v i * contact L U w i := by
  rcases hr.eq_or_lt with eq | pos
  · simp [scale, ← eq]
  simp only [contact, scale, mul_pos_iff_of_pos_right pos]

/-- The normalized corrections to the old weights when inserting a new node
with sign e. The largest correction determines which old knot leaves. -/
private def ratio (S : Finset ι) (h : ι → ℝ) (j : ι) (e : ℝ) (i : ι) : ℝ :=
  e * (Lagrange.basis S h i).eval (h j) / knots S h i

private theorem departing_knot (inj : Set.InjOn h S) (size : S.card = d + 1)
    (live : ∀ i ∈ S, h i ≠ 0) (common : ∀ i ∈ S, L i ≤ m ∧ m ≤ U i)
    {j : ι} {e : ℝ} (violation : 0 < e * ((envelope S h L U).eval (h j) - m)) :
    ∃ k ∈ S, 0 < ratio S h j e k ∧ ∀ i ∈ S, ratio S h j e i ≤ ratio S h j e k := by
  obtain ⟨k, hk, max⟩ := S.exists_max_image (ratio S h j e)
    (card_pos.mp (by omega))
  refine ⟨k, hk, ?_, max⟩
  by_contra! bad
  have estimate : ∑ i ∈ S, e * (Lagrange.basis S h i).eval (h j) *
      (contact L U (knots S h) i - m) ≤ 0 := by
    refine sum_nonpos fun i hi => ?_
    have le := mul_nonpos_of_nonpos_of_nonneg ((max i hi).trans bad)
      (contact_above (w := knots S h) (common i hi))
    rwa [← mul_assoc, ratio, div_mul_cancel₀ _ (knots_ne_zero inj live hi)] at le
  have mass := basis_sum inj size (p := 1) (by simp) (h j)
  simp only [eval_one, mul_one] at mass
  simp_rw [mul_sub, mul_assoc] at estimate
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, mass] at estimate
  rw [envelope, Lagrange.interpolate_apply, eval_finsetSum] at violation
  simp only [eval_mul, eval_C] at violation
  simp_rw [mul_comm (contact _ _ _ _)] at violation
  linarith only [estimate, violation]

private theorem exchange_rule (inj : Set.InjOn h S) (size : S.card = d + 1)
    {j k : ι} (hj : j ∉ S) (hk : k ∈ S) {v : ι → ℝ} (zero : v k = 0)
    (shift : ∀ i ∈ S, v i = knots S h i - v j * (Lagrange.basis S h i).eval (h j)) :
    Reproduces ((insert j S).erase k) h v d := by
  intro p deg
  rw [sum_erase_eq_sub (mem_insert_of_mem hk), zero, zero_mul, sub_zero, sum_insert hj]
  have each : ∀ i ∈ S, v i * p.eval (h i) =
      knots S h i * p.eval (h i) -
        v j * ((Lagrange.basis S h i).eval (h j) * p.eval (h i)) := by
    intro i hi
    rw [shift i hi, sub_mul, mul_assoc]
  rw [sum_congr rfl each, sum_sub_distrib, ← Finset.mul_sum, basis_sum inj size deg,
    knots_reproduce inj size p deg, add_sub_cancel]

private theorem exchange_gain (inj : Set.InjOn h S) (size : S.card = d + 1)
    {j k : ι} (hj : j ∉ S) (hk : k ∈ S) {v : ι → ℝ} (zero : v k = 0)
    (rule : Reproduces ((insert j S).erase k) h v d)
    (preserves : ∀ i ∈ S, v i * contact L U v i = v i * contact L U (knots S h) i)
    (violates : v j * contact L U v j < v j * (envelope S h L U).eval (h j)) :
    charge ((insert j S).erase k) L U v < charge S L U (knots S h) := by
  rw [← envelope_origin, ← rule _ (envelope_degree inj size L U)]
  unfold charge
  rw [sum_erase_eq_sub (mem_insert_of_mem hk), zero, zero_mul, sub_zero,
    sum_erase_eq_sub (mem_insert_of_mem hk), zero, zero_mul, sub_zero,
    sum_insert hj, sum_insert hj]
  apply add_lt_add_of_lt_of_le violates
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  rw [envelope, Lagrange.eval_interpolate_at_node _ inj hi, preserves i hi]

/-- An off-support violation produces a strictly better support by replacing
a single old knot. No comparison to all other supports is required. -/
theorem exchange (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) (sub : S ⊆ I) (size : S.card = d + 1)
    {j : ι} (hj : j ∈ I)
    (bad : (envelope S h L U).eval (h j) < L j ∨ U j < (envelope S h L U).eval (h j)) :
    j ∉ S ∧ ∃ k ∈ S,
      let T := (insert j S).erase k
      charge T L U (knots T h) < charge S L U (knots S h) := by
  have injS := inj.mono (coe_subset.mpr sub)
  have outside : j ∉ S := by
    intro mem
    rw [envelope, Lagrange.eval_interpolate_at_node _ injS mem, contact] at bad
    have le := (common j hj).1.trans (common j hj).2
    split at bad <;> rcases bad with lt | lt <;> linarith
  obtain ⟨e, pos, strict⟩ : ∃ e : ℝ, 0 < e * ((envelope S h L U).eval (h j) - m) ∧
      ∀ v : ι → ℝ, 0 < e * v j →
        v j * contact L U v j < v j * (envelope S h L U).eval (h j) := by
    rcases bad with low | high
    · refine ⟨-1, by linarith [(common j hj).1], fun v neg => ?_⟩
      have lt : v j < 0 := by linarith
      rw [contact, if_neg (not_lt.mpr lt.le)]
      exact mul_lt_mul_of_neg_left low lt
    refine ⟨1, by linarith [(common j hj).2], fun v pos => ?_⟩
    rw [one_mul] at pos
    rw [contact, if_pos pos]
    exact mul_lt_mul_of_pos_left high pos
  obtain ⟨k, hk, top, bound⟩ := departing_knot injS size (fun i hi => live i (sub hi))
    (fun i hi => common i (sub hi)) pos
  refine ⟨outside, k, hk, ?_⟩
  let M := ratio S h j e k
  have hM : 0 < M := top
  let T := (insert j S).erase k
  let v := fun i => if i = j then e / M else knots S h i * (1 - ratio S h j e i / M)
  have atj : v j = e / M := if_pos rfl
  have atS (i : ι) (hi : i ∈ S) : v i = knots S h i * (1 - ratio S h j e i / M) :=
    if_neg (fun eq : i = j => outside (eq ▸ hi))
  have zero : v k = 0 := by rw [atS k hk, show ratio S h j e k = M from rfl,
    div_self hM.ne', sub_self, mul_zero]
  have rule : Reproduces T h v d := by
    apply exchange_rule injS size outside hk zero
    intro i hi
    rw [atS i hi, atj, ratio]
    have ne := knots_ne_zero injS (fun q hq => live q (sub hq)) hi
    field_simp
  have gain : charge T L U v < charge S L U (knots S h) := by
    apply exchange_gain injS size outside hk zero rule
    · intro i hi
      exact same_contact (atS i hi) (sub_nonneg.mpr ((div_le_one hM).mpr (bound i hi))) L U
    apply strict
    rw [atj, ← mul_div_assoc]
    exact div_pos (mul_self_pos.mpr (left_ne_zero_of_mul pos.ne')) hM
  have subT : T ⊆ I := (erase_subset _ _).trans (insert_subset hj sub)
  have sizeT : T.card = d + 1 := by
    unfold T
    rw [card_erase_of_mem (mem_insert_of_mem hk),
      card_insert_of_notMem outside, size, Nat.add_sub_cancel]
  change charge T L U (knots T h) < _
  have eq : charge T L U (knots T h) = charge T L U v := by
    refine sum_congr rfl fun i hi => ?_
    simp only [contact, knots_unique (inj.mono (coe_subset.mpr subT)) sizeT rule hi]
  exact eq.trans_lt gain

private theorem inBands_of_best_knots (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) (sub : S ⊆ I) (size : S.card = d + 1)
    (best : ∀ T ⊆ I, T.card = d + 1 → charge S L U (knots S h) ≤ charge T L U (knots T h)) :
    InBands I h L U (envelope S h L U) := by
  intro j hj
  by_contra! bad
  have fail : (envelope S h L U).eval (h j) < L j ∨ U j < (envelope S h L U).eval (h j) :=
    or_iff_not_imp_left.mpr (fun hle => bad (not_lt.mp hle))
  obtain ⟨out, k, hk, less⟩ := exchange inj live common sub size hj fail
  have subT : (insert j S).erase k ⊆ I := (erase_subset _ _).trans (insert_subset hj sub)
  have sizeT : ((insert j S).erase k).card = d + 1 := by
    rw [card_erase_of_mem (mem_insert_of_mem hk), card_insert_of_notMem out, size,
      Nat.add_sub_cancel]
  exact (best _ subT sizeT).not_gt less

/-- Global optimality is equivalent to feasibility of the signed contact
interpolant. The competitors may use arbitrary supports and arbitrary
reproducing rules, with no cardinality or sign restrictions. -/
theorem optimal_iff (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) (sub : S ⊆ I) (size : S.card = d + 1) :
    (∀ T ⊆ I, ∀ v, Reproduces T h v d → charge S L U (knots S h) ≤ charge T L U v) ↔
      InBands I h L U (envelope S h L U) := by
  constructor
  · intro best
    exact inBands_of_best_knots inj live common sub size fun T subT sizeT =>
      best T subT _ (knots_reproduce (inj.mono (coe_subset.mpr subT)) sizeT)
  intro box T subT v rule
  rw [← envelope_origin]
  exact eval_le_charge rule (envelope_degree (inj.mono (coe_subset.mpr sub)) size L U)
    (fun i hi => box i (subT hi))

/-- Finite strong duality. A minimizing rule has d+1 knots, and the
corresponding contact interpolant attains its value at zero. -/
theorem exists_optimal (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) (enough : d < I.card) :
    ∃ S ⊆ I, S.card = d + 1 ∧ InBands I h L U (envelope S h L U) := by
  obtain ⟨S, mem, best⟩ := (I.powersetCard (d + 1)).exists_min_image
    (fun T => charge T L U (knots T h)) (powersetCard_nonempty.mpr enough)
  obtain ⟨sub, size⟩ := mem_powersetCard.mp mem
  refine ⟨S, sub, size, inBands_of_best_knots inj live common sub size ?_⟩
  exact fun T subT sizeT => best T (mem_powersetCard.mpr ⟨subT, sizeT⟩)

/-- The interpolation slack controls the mass that a competing rule
puts outside S. This holds even when S has no prescribed cardinality. -/
theorem charge_gap {p : ℝ[X]} {δ : ℝ} (rule : Reproduces I h w d)
    (deg : p.natDegree ≤ d) (box : InBands I h L U p)
    (slack : ∀ i ∈ I \ S, L i + δ ≤ p.eval (h i) ∧ p.eval (h i) + δ ≤ U i) :
    δ * variation (I \ S) w ≤ charge I L U w - p.eval 0 := by
  rw [variation, Finset.mul_sum, charge, ← rule p deg, ← sum_sub_distrib]
  refine le_trans (b := ∑ i ∈ I \ S, (w i * contact L U w i - w i * p.eval (h i)))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
  · intro i hi
    rw [contact]
    split
    next pos =>
      rw [abs_of_pos pos]
      linarith only [mul_le_mul_of_nonneg_left (slack i hi).2 pos.le]
    next neg =>
      rw [abs_of_nonpos (not_lt.mp neg)]
      linarith only [mul_le_mul_of_nonpos_left (slack i hi).1 (not_lt.mp neg)]
  intro i hi _
  rw [← mul_sub]
  exact contact_above (box i hi)

/-- A strict off-support gap identifies the unique optimal rule on I. -/
theorem unique_of_gap {p : ℝ[X]} {δ : ℝ} (sub : S ⊆ I) (size : S.card = d + 1)
    (inj : Set.InjOn h S) (rule : Reproduces I h w d) (deg : p.natDegree ≤ d)
    (box : InBands I h L U p) (positive : 0 < δ)
    (slack : ∀ i ∈ I \ S, L i + δ ≤ p.eval (h i) ∧ p.eval (h i) + δ ≤ U i)
    (tight : charge I L U w = p.eval 0) :
    ∀ i ∈ I, w i = if i ∈ S then knots S h i else 0 := by
  have gap := charge_gap rule deg box slack
  rw [tight, sub_self] at gap
  have outside (i : ι) (hi : i ∈ I) (out : i ∉ S) : w i = 0 := by
    have small : |w i| ≤ variation (I \ S) w :=
      single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _) (mem_sdiff.mpr ⟨hi, out⟩)
    exact abs_nonpos_iff.mp (small.trans (nonpos_of_mul_nonpos_right gap positive))
  have reduced : Reproduces S h w d := by
    intro q hq
    rw [← rule q hq]
    exact sum_subset sub fun i hi out => by rw [outside i hi out, zero_mul]
  intro i hi
  split
  · exact knots_unique inj size reduced ‹i ∈ S›
  exact outside i hi ‹i ∉ S›

end
end Navier.Analysis.Hall.Frontier

/-- info: 'Navier.Analysis.Hall.Frontier.knots_reproduce' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.knots_reproduce

/-- info: 'Navier.Analysis.Hall.Frontier.envelope_degree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.envelope_degree

/-- info: 'Navier.Analysis.Hall.Frontier.envelope_origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.envelope_origin

/-- info: 'Navier.Analysis.Hall.Frontier.eval_le_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.eval_le_charge

/-- info: 'Navier.Analysis.Hall.Frontier.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.exchange

/-- info: 'Navier.Analysis.Hall.Frontier.optimal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.optimal_iff

/-- info: 'Navier.Analysis.Hall.Frontier.exists_optimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.exists_optimal

/-- info: 'Navier.Analysis.Hall.Frontier.charge_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.charge_gap

/-- info: 'Navier.Analysis.Hall.Frontier.unique_of_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.unique_of_gap
