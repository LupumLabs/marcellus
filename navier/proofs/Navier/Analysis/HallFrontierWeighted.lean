import Navier.Analysis.HallFrontier

/-!
# A global optimality test for the weighted Hall quotient

For positive costs aᵢ let t be the candidate positive moment divided by
variation minus six. Its contact polynomial takes the values t - aᵢ at
positive knots and -t at negative knots. If 2t ≥ aᵢ everywhere, fitting
these same closed bands on the entire sample is equivalent to global
optimality among signed rules. The certificate forces every denominator
to be strictly positive. A strict off-support gap gives uniqueness.

The inequalities include equality at the cancellation ceiling. No split
linear program, strict recession bound or solver certificate is needed.
-/

namespace Navier.Analysis.Hall.Frontier

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type*}

def moment (S : Finset ι) (a w : ι → ℝ) : ℝ := ∑ i ∈ S, max (w i) 0 * a i

/-- Use only with a strictly positive denominator. -/
def quotient (S : Finset ι) (a w : ι → ℝ) : ℝ := moment S a w / (variation S w - 6)

/-- The numerator in (7.9) is the cost specialization of (6.1). -/
theorem hall_quotient (S : Finset ι) (s w : ι → ℝ) :
    quotient S (fun i => weight (s i)) w = positiveMoment S s w / (variation S w - 6) :=
  rfl

variable {I S : Finset ι} {h a w : ι → ℝ} {d : ℕ} {t : ℝ}

private theorem moment_pos (cost : ∀ i ∈ S, 0 < a i) (rule : Reproduces S h w d) :
    0 < moment S a w := by
  have some : ∃ i ∈ S, 0 < w i := by
    by_contra! bad
    exact one_pos.not_ge (rule.mass ▸ sum_nonpos bad)
  obtain ⟨i, hi, pos⟩ := some
  exact sum_pos' (fun j hj => mul_nonneg (le_max_right _ _) (cost j hj).le)
    ⟨i, hi, mul_pos (pos.trans_le (le_max_left _ _)) (cost i hi)⟩

theorem weighted_charge (S : Finset ι) (a w : ι → ℝ) (t : ℝ) :
    charge S (fun _ => -t) (fun i => t - a i) w = t * variation S w - moment S a w := by
  rw [variation, Finset.mul_sum, moment, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases pos : 0 < w i
  · rw [contact, if_pos pos, abs_of_pos pos, max_eq_left pos.le]
    ring
  rw [contact, if_neg pos, abs_of_nonpos (not_lt.mp pos), max_eq_right (not_lt.mp pos)]
  ring

private theorem at_threshold (surplus : 6 < variation S w) (value : t = quotient S a w) :
    charge S (fun _ => -t) (fun i => t - a i) w = 6 * t := by
  have eq := (eq_div_iff (sub_pos.mpr surplus).ne').mp value
  rw [weighted_charge]
  linarith only [eq]

private theorem bound_iff (cost : ∀ i ∈ S, 0 < a i) (rule : Reproduces S h w d)
    (ht : 0 < t) :
    6 * t ≤ charge S (fun _ => -t) (fun i => t - a i) w ↔
    6 < variation S w ∧ quotient S a w ≤ t := by
  rw [weighted_charge, quotient]
  constructor
  · intro le
    have pos : 0 < variation S w - 6 :=
      pos_of_mul_pos_right (a := t) (by linarith only [le, moment_pos cost rule]) ht.le
    exact ⟨sub_pos.mp pos, (div_le_iff₀ pos).mpr (by linarith only [le])⟩
  rintro ⟨surplus, le⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr surplus)).mp le]

/-- An upper bound at every support, including the positivity needed for division. -/
def BoundsQuotient (I : Finset ι) (h a : ι → ℝ) (d : ℕ) (t : ℝ) : Prop :=
  ∀ T ⊆ I, ∀ v, Reproduces T h v d → 6 < variation T v ∧ quotient T a v ≤ t

variable [DecidableEq ι]

def certificate (S : Finset ι) (h a : ι → ℝ) (t : ℝ) : ℝ[X] :=
  envelope S h (fun _ => -t) (fun i => t - a i)

/-- The d+1 contact values certify the quotient globally if and only if
all nodes pass the two polynomial inequalities. -/
theorem quotient_optimal_iff (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (cost : ∀ i ∈ I, 0 < a i) (sub : S ⊆ I) (size : S.card = d + 1)
    (surplus : 6 < variation S (knots S h)) (value : t = quotient S a (knots S h))
    (ceiling : ∀ i ∈ I, a i ≤ 2 * t) :
    BoundsQuotient I h a d t ↔
      InBands I h (fun _ => -t) (fun i => t - a i) (certificate S h a t) := by
  have common : ∀ i ∈ I, -t ≤ -t ∧ -t ≤ t - a i :=
    fun i hi => ⟨le_rfl, by linarith only [ceiling i hi]⟩
  have rule := knots_reproduce (inj.mono (coe_subset.mpr sub)) size
  have ht : 0 < t := value.symm ▸ div_pos
    (moment_pos (fun i hi => cost i (sub hi)) rule) (sub_pos.mpr surplus)
  rw [certificate, ← optimal_iff inj live common sub size, at_threshold surplus value]
  exact forall_congr' fun T => forall_congr' fun subT => forall_congr' fun v =>
    forall_congr' fun r => (bound_iff (fun i hi => cost i (subT hi)) r ht).symm

/-- A single d+1-knot rule at or above the cancellation ceiling suffices
for existence of a global maximizing support. Strict surplus need only be
checked on d+1-knot rules. -/
theorem exists_quotient_optimizer (inj : Set.InjOn h I) (live : ∀ i ∈ I, h i ≠ 0)
    (cost : ∀ i ∈ I, 0 < a i)
    (surplus : ∀ T ⊆ I, T.card = d + 1 → 6 < variation T (knots T h))
    (sub : S ⊆ I) (size : S.card = d + 1)
    (ceiling : ∀ i ∈ I, a i ≤ 2 * quotient S a (knots S h)) :
    ∃ B ⊆ I, B.card = d + 1 ∧ BoundsQuotient I h a d (quotient B a (knots B h)) := by
  have enough : d + 1 ≤ I.card := size ▸ card_le_card sub
  obtain ⟨B, mem, best⟩ := (I.powersetCard (d + 1)).exists_max_image
    (fun T => quotient T a (knots T h)) (powersetCard_nonempty.mpr enough)
  obtain ⟨subB, sizeB⟩ := mem_powersetCard.mp mem
  let t := quotient B a (knots B h)
  have ht : 0 < t := div_pos (moment_pos (fun i hi => cost i (subB hi))
    (knots_reproduce (inj.mono (coe_subset.mpr subB)) sizeB)) (sub_pos.mpr (surplus B subB sizeB))
  have common : ∀ i ∈ I, -t ≤ -t ∧ -t ≤ t - a i := by
    intro i hi
    have cmp : quotient S a (knots S h) ≤ t := best S (mem_powersetCard.mpr ⟨sub, size⟩)
    exact ⟨le_rfl, by linarith only [ceiling i hi, cmp]⟩
  obtain ⟨A, subA, sizeA, box⟩ := exists_optimal inj live common (d := d) enough
  have low := (bound_iff (fun i hi => cost i (subA hi))
    (knots_reproduce (inj.mono (coe_subset.mpr subA)) sizeA) ht).mpr
      ⟨surplus A subA sizeA, best A (mem_powersetCard.mpr ⟨subA, sizeA⟩)⟩
  refine ⟨B, subB, sizeB, fun T subT v rule => ?_⟩
  exact (bound_iff (fun i hi => cost i (subT hi)) rule ht).mp
    (low.trans ((optimal_iff inj live common subA sizeA).mpr box T subT v rule))

/-- Quantitative loss in the cross-multiplied quotient. -/
theorem quotient_gap {δ : ℝ} (inj : Set.InjOn h S) (size : S.card = d + 1)
    (surplus : 6 < variation S (knots S h)) (value : t = quotient S a (knots S h))
    (box : InBands I h (fun _ => -t) (fun i => t - a i) (certificate S h a t))
    (slack : ∀ i ∈ I \ S, -t + δ ≤ (certificate S h a t).eval (h i) ∧
      (certificate S h a t).eval (h i) + δ ≤ t - a i)
    (rule : Reproduces I h w d) :
    δ * variation (I \ S) w ≤ t * (variation I w - 6) - moment I a w := by
  have gap := charge_gap rule (envelope_degree inj size _ _) box slack
  rw [weighted_charge, envelope_origin, at_threshold surplus value] at gap
  linarith only [gap]

/-- With strictly positive slack off S, equality identifies every entry. -/
theorem quotient_unique {δ : ℝ} (inj : Set.InjOn h S) (sub : S ⊆ I) (size : S.card = d + 1)
    (surplus : 6 < variation S (knots S h)) (value : t = quotient S a (knots S h))
    (box : InBands I h (fun _ => -t) (fun i => t - a i) (certificate S h a t))
    (positive : 0 < δ) (slack : ∀ i ∈ I \ S, -t + δ ≤ (certificate S h a t).eval (h i) ∧
      (certificate S h a t).eval (h i) + δ ≤ t - a i)
    (rule : Reproduces I h w d) (den : 6 < variation I w) (tight : t = quotient I a w) :
    ∀ i ∈ I, w i = if i ∈ S then knots S h i else 0 := by
  apply unique_of_gap sub size inj rule (envelope_degree inj size _ _) box positive slack
  rw [envelope_origin, at_threshold surplus value, at_threshold den tight]

end
end Navier.Analysis.Hall.Frontier

/-- info: 'Navier.Analysis.Hall.Frontier.hall_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.hall_quotient

/-- info: 'Navier.Analysis.Hall.Frontier.weighted_charge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.weighted_charge

/-- info: 'Navier.Analysis.Hall.Frontier.quotient_optimal_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.quotient_optimal_iff

/-- info: 'Navier.Analysis.Hall.Frontier.exists_quotient_optimizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.exists_quotient_optimizer

/-- info: 'Navier.Analysis.Hall.Frontier.quotient_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.quotient_gap

/-- info: 'Navier.Analysis.Hall.Frontier.quotient_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Frontier.quotient_unique
