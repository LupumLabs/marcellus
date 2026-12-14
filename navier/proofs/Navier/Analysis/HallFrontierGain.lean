import Navier.Analysis.HallFrontier
import Navier.Analysis.HallTrial

/-!
# Closed gain bands and the strict Hall threshold

The extrapolation exchange theorem proves the gain test (7.13). Only
d+1-node Lagrange rules need to be checked. If the degree reaches the
sample count, interpolation at the missing point is always possible.

For the strict open band (1,7/5), this yields a criterion in terms of
variation alone and a single positive trial rate on the whole sample.
-/

namespace Navier.Analysis.Hall.Frontier

open Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

/-- The signed lower bound in (7.13). -/
def lowerCharge (S : Finset ι) (L U w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (max (w i) 0 * L i - max (-w i) 0 * U i)

def HasGain (I : Finset ι) (h L U : ι → ℝ) (d : ℕ) : Prop :=
  ∃ g : ℝ[X], g.natDegree ≤ d ∧ g.eval 0 = 0 ∧ InBands I h L U g

variable {I S : Finset ι} {h L U w : ι → ℝ} {d : ℕ} {m : ℝ}

private theorem lower_eq (S : Finset ι) (L U w : ι → ℝ) :
    lowerCharge S L U w = -charge S (fun i => -U i) (fun i => -L i) w := by
  rw [charge, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases pos : 0 < w i
  · rw [contact, if_pos pos, max_eq_left pos.le, max_eq_right (neg_nonpos.mpr pos.le)]
    ring
  rw [contact, if_neg pos, max_eq_right (not_lt.mp pos),
    max_eq_left (neg_nonneg.mpr (not_lt.mp pos))]
  ring

theorem gain_necessary (gain : HasGain I h L U d) (sub : S ⊆ I)
    (rule : Reproduces S h w d) : lowerCharge S L U w ≤ 0 := by
  obtain ⟨g, deg, zero, box⟩ := gain
  have neg : InBands S h (fun i => -U i) (fun i => -L i) (-g) := by
    intro i hi
    rw [eval_neg]
    exact ⟨neg_le_neg (box i (sub hi)).2, neg_le_neg (box i (sub hi)).1⟩
  have le := eval_le_charge rule (by rwa [natDegree_neg]) neg
  rw [eval_neg, zero, neg_zero] at le
  rw [lower_eq]
  exact neg_nonpos.mpr le

private theorem gain_of_envelope (positive : 0 < m) (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i)
    {p : ℝ[X]} (deg : p.natDegree ≤ d)
    (box : InBands I h (fun i => -U i) (fun i => -L i) p) (origin : 0 ≤ p.eval 0) :
    HasGain I h L U d := by
  let r := m / (p.eval 0 + m)
  have pos : 0 < r := by unfold r; positivity
  have le : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨C m - C r * (p + C m), ?_, ?_, ?_⟩
  · apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans
      ((natDegree_add_le _ _).trans (max_le deg (by simp))))
  · simp only [eval_sub, eval_C, eval_mul, eval_add, r]
    rw [div_mul_cancel₀ _ (by positivity), sub_self]
  intro i hi
  simp only [eval_sub, eval_C, eval_mul, eval_add]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (box i hi).2 pos.le,
      mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (common i hi).1)]
  linarith only [mul_le_mul_of_nonneg_left (box i hi).1 pos.le,
    mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (common i hi).2)]

variable [DecidableEq ι]

/-- Once d reaches the sample count, the missing value is unconstrained
even if every live band is a singleton at the common value. -/
theorem arbitrary_origin (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) (large : I.card ≤ d) (a : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = a ∧ InBands I h L U p := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · exact ⟨C a, by simp, by simp, fun _ hi => False.elim (notMem_empty _ hi)⟩
  let q := Lagrange.interpolate I h (fun i => (m - a) / h i)
  refine ⟨q * X + C a, ?_, by simp, fun i hi => ?_⟩
  · have deg : q.natDegree ≤ I.card - 1 :=
      natDegree_le_of_degree_le (Lagrange.degree_interpolate_le _ inj)
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_mul_le_of_le deg natDegree_X_le).trans
      ((Nat.sub_add_cancel (card_pos.mpr ne)).le.trans large)
  rw [eval_add, eval_C, eval_mul, eval_X, show q = Lagrange.interpolate I h _ from rfl,
    Lagrange.eval_interpolate_at_node _ inj hi, div_mul_cancel₀ _ (live i hi), sub_add_cancel]
  exact common i hi

/-- Exact separation by the finitely many d+1-node Lagrange rules.
The right side is empty of tests once d reaches the sample count. -/
theorem gain_iff_knots (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (positive : 0 < m) (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) :
    HasGain I h L U d ↔
    ∀ S ⊆ I, S.card = d + 1 → lowerCharge S L U (knots S h) ≤ 0 := by
  constructor
  · exact fun gain S sub size =>
      gain_necessary gain sub (knots_reproduce (inj.mono (coe_subset.mpr sub)) size)
  intro tests
  rcases le_or_gt I.card d with large | enough
  · exact arbitrary_origin inj live common large 0
  have neg : ∀ i ∈ I, -U i ≤ -m ∧ -m ≤ -L i :=
    fun i hi => ⟨neg_le_neg (common i hi).2, neg_le_neg (common i hi).1⟩
  obtain ⟨S, sub, size, box⟩ := exists_optimal inj live neg enough
  apply gain_of_envelope positive common
    (envelope_degree (inj.mono (coe_subset.mpr sub)) size _ _) box
  rw [envelope_origin]
  have le := tests S sub size
  rwa [lower_eq, neg_nonpos] at le

/-- The full signed-rule formulation of (7.13), including equality. -/
theorem gain_iff_rules (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (positive : 0 < m) (common : ∀ i ∈ I, L i ≤ m ∧ m ≤ U i) :
    HasGain I h L U d ↔
    ∀ S ⊆ I, ∀ w, Reproduces S h w d → lowerCharge S L U w ≤ 0 := by
  refine ⟨fun gain _ sub _ rule => gain_necessary gain sub rule, fun tests => ?_⟩
  exact (gain_iff_knots inj live positive common).mpr fun S sub size =>
    tests S sub _ (knots_reproduce (inj.mono (coe_subset.mpr sub)) size)

/-- The strict gain threshold on the finite sample. -/
def StrictGain (I : Finset ι) (h : ι → ℝ) (d : ℕ) : Prop :=
  ∃ g : ℝ[X], g.natDegree ≤ d ∧ g.eval 0 = 0 ∧
    ∀ i ∈ I, 1 < g.eval (h i) ∧ g.eval (h i) < 7 / 5

omit [DecidableEq ι] in
private theorem strict_surplus (gain : StrictGain I h d) (sub : S ⊆ I)
    (rule : Reproduces S h w d) : 6 < variation S w := by
  obtain ⟨g, deg, zero, box⟩ := gain
  have some : ∃ i ∈ S, 0 < w i := by
    by_contra! bad
    exact one_pos.not_ge (rule.mass ▸ sum_nonpos bad)
  obtain ⟨i, hi, pos⟩ := some
  have margin := rule.gain_margin deg zero fun j hj => (box j (sub hj)).2.le
  refine sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) ?_) margin)
  exact sum_pos' (fun j hj => mul_nonneg (le_max_right _ _)
    (sub_nonneg.mpr (box j (sub hj)).1.le))
      ⟨i, hi, mul_pos (pos.trans_le (le_max_left _ _)) (sub_pos.mpr (box i (sub hi)).1)⟩

omit [DecidableEq ι] in
private theorem symmetric_charge (S : Finset ι) (w : ι → ℝ) :
    charge S (fun _ => -1) (fun _ => 1) w = variation S w := by
  refine sum_congr rfl fun i _ => ?_
  rw [contact]
  split
  next pos => rw [abs_of_pos pos, mul_one]
  next neg => rw [abs_of_nonpos (not_lt.mp neg), mul_neg_one]

/-- Strict scalar feasibility iff every d+1-knot rule has variation above six.
The interpolant through signed unit contacts supplies a gain in the reverse
direction, even when the precision required to exhibit its margin is high. -/
theorem strict_gain_iff (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0) :
    StrictGain I h d ↔ ∀ S ⊆ I, S.card = d + 1 → 6 < variation S (knots S h) := by
  constructor
  · exact fun gain S sub size =>
      strict_surplus gain sub (knots_reproduce (inj.mono (coe_subset.mpr sub)) size)
  intro tests
  rcases le_or_gt I.card d with large | enough
  · obtain ⟨g, deg, zero, box⟩ := arbitrary_origin inj live
      (L := fun _ => 6 / 5) (U := fun _ => 6 / 5) (m := 6 / 5)
      (fun _ _ => ⟨le_rfl, le_rfl⟩) large 0
    exact ⟨g, deg, zero, fun i hi => by constructor <;> linarith [(box i hi).1, (box i hi).2]⟩
  obtain ⟨S, sub, size, box⟩ := exists_optimal inj live
    (L := fun _ => -1) (U := fun _ => 1) (m := 0) (fun _ _ => by norm_num) enough
  let p := envelope S h (fun _ => -1) (fun _ => 1)
  have deg : p.natDegree ≤ d := envelope_degree (inj.mono (coe_subset.mpr sub)) size _ _
  have big : 6 < p.eval 0 := by
    unfold p
    rw [envelope_origin, symmetric_charge]
    exact tests S sub size
  have pos : 0 < p.eval 0 := by linarith
  let r := 6 / 5 / p.eval 0
  have small : r < 1 / 5 := (div_lt_iff₀ pos).mpr (by linarith)
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨C (6 / 5) - C r * p, ?_, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans deg))
  · rw [eval_sub, eval_C, eval_mul, eval_C, show r = 6 / 5 / p.eval 0 from rfl,
      div_mul_cancel₀ _ pos.ne', sub_self]
  intro i hi
  have range : -1 ≤ p.eval (h i) ∧ p.eval (h i) ≤ 1 := box i hi
  simp only [eval_sub, eval_mul, eval_C]
  constructor <;> linarith only [small, mul_le_mul_of_nonneg_left range.1 hr,
    mul_le_mul_of_nonneg_left range.2 hr]

omit [DecidableEq ι] in
private theorem finite_rate (I : Finset ι) (c : ι → ℝ) :
    ∃ l : ℝ, 0 < l ∧ ∀ i ∈ I, c i < l ^ 2 := by
  rcases I.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, fun _ hi => False.elim (notMem_empty _ hi)⟩
  obtain ⟨k, _, best⟩ := I.exists_max_image c ne
  refine ⟨|c k| + 1, by positivity, fun i hi => ?_⟩
  exact (best i hi).trans_lt ((le_abs_self _).trans_lt (by nlinarith [abs_nonneg (c k)]))

/-- The threshold is exact for existence of a *single* positive rate and a
divided trial on all modes. The degree cap on the velocity entry is included.
This is a modal statement, prior to a physical support or Fourier reduction. -/
theorem strict_trial_iff {s : ι → ℝ} (hd : 0 < d)
    (inj : Set.InjOn (fun i => s i ^ 2) I) (hs : ∀ i ∈ I, 0 < s i) (hu : ∀ i ∈ I, s i ≤ 1) :
    (∃ l : ℝ, 0 < l ∧ ∃ p : ℝ[X], p.natDegree ≤ d - 1 ∧ (velocityPoly p).natDegree ≤ d ∧
      ∀ i ∈ I, StrictMode l (s i) (p.eval (s i ^ 2))) ↔
    ∀ S ⊆ I, S.card = d + 1 → 6 < variation S (knots S (fun i => s i ^ 2)) := by
  rw [← strict_gain_iff inj (fun i hi => (sq_pos_of_pos (hs i hi)).ne')]
  constructor
  · rintro ⟨l, hl, p, deg, _, strict⟩
    let g := C (2 * l) * p * X
    refine ⟨g, ?_, by simp [g], fun i hi => ?_⟩
    · exact (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans deg) natDegree_X_le).trans
        (Nat.sub_add_cancel hd).le
    have test := (trial_positive_iff (g := g.eval (s i ^ 2)) hl (hs i hi) (hu i hi)
      (by simp [g])).mp (strict i hi).1
    exact ⟨test.1, test.2.1⟩
  rintro ⟨g, deg, zero, box⟩
  obtain ⟨l, hl, budget⟩ := finite_rate I (fun i => cost (s i ^ 2) (g.eval (s i ^ 2)))
  obtain ⟨p, _, hp, hz, strict⟩ := polynomial_trial hl hd deg zero hs hu
    fun i hi => ⟨(box i hi).1, (box i hi).2, budget i hi⟩
  exact ⟨l, hl, p, hp, hz, strict⟩

end
end Navier.Analysis.Hall.Frontier

/-- info: 'Navier.Analysis.Hall.Frontier.gain_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.gain_necessary

/-- info: 'Navier.Analysis.Hall.Frontier.gain_iff_knots' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.gain_iff_knots

/-- info: 'Navier.Analysis.Hall.Frontier.gain_iff_rules' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.gain_iff_rules

/-- info: 'Navier.Analysis.Hall.Frontier.strict_gain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.strict_gain_iff

/-- info: 'Navier.Analysis.Hall.Frontier.strict_trial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.strict_trial_iff

/-- info: 'Navier.Analysis.Hall.Frontier.arbitrary_origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.arbitrary_origin
