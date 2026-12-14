import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reference occupation and signed rows

The list gives the stages in the order a row encounters them while traveling backward
from the query. Path laws keep the initial node as part of the history and start from
the same unnormalized absolute row. The relative entropy is therefore weighted by the
reference occupation and the squared row bound uses the original absolute row mass.
-/

open scoped BigOperators

namespace Navier.PathOccupation.PathInformation

universe u v

variable {α : Type u} [Fintype α]

/-- The ℓ¹ distance over all coordinates. -/
noncomputable def rowDistance (q p : α → ℝ) : ℝ := ∑ i, |q i - p i|

/-- The initial mass of the unsigned path laws. -/
noncomputable def rowMass (ℓ : α → ℝ) : ℝ := ∑ i, |ℓ i|

/-- A row-stochastic transition, with its first index at the stage entrance. -/
structure Kernel (α : Type u) [Fintype α] where
  entry : α → α → ℝ
  nonneg : ∀ i j, 0 ≤ entry i j
  row_sum : ∀ i, ∑ j, entry i j = 1

instance : CoeFun (Kernel α) (fun _ => α → α → ℝ) := ⟨Kernel.entry⟩

/-- The two transitions at the same stage. Every reference edge is supported by the
actual transition. This allows zero entries and permits identical remaps. -/
structure Stage (α : Type u) [Fintype α] where
  actual : Kernel α
  reference : Kernel α
  support : ∀ i j, actual i j = 0 → reference i j = 0

/-- Use a common kernel for a remap or a zero-duration stage. -/
def Stage.shared (K : Kernel α) : Stage α := ⟨K, K, fun _ _ h => h⟩

/-- Right multiplication of a row by a transition. The row may be signed. -/
noncomputable def carry (row : α → ℝ) (K : Kernel α) : α → ℝ :=
  fun j => ∑ i, row i * K i j

theorem carry_nonneg {row : α → ℝ} (hrow : ∀ i, 0 ≤ row i) (K : Kernel α) :
    ∀ j, 0 ≤ carry row K j :=
  fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hrow i) (K.nonneg i j)

/-- Carry the signed row using the actual transitions. -/
noncomputable def transportActual (ℓ : α → ℝ) (stages : List (Stage α)) : α → ℝ :=
  stages.foldl (fun row stage => carry row stage.actual) ℓ

/-- Carry the signed row using the reference transitions. -/
noncomputable def transportReference (ℓ : α → ℝ) (stages : List (Stage α)) : α → ℝ :=
  stages.foldl (fun row stage => carry row stage.reference) ℓ

/-- Internal entropy formula for compatible nonnegative rows of the same mass.
Terms with zero reference mass are zero. -/
private noncomputable def relativeEntropy (q p : α → ℝ) : ℝ :=
  ∑ i, q i * Real.log (q i / p i)

/-- Relative entropy of a stage's reference row with respect to its actual row.
The stage guarantees that positive reference entries have positive actual denominators. -/
noncomputable def Stage.entropy (stage : Stage α) (i : α) : ℝ :=
  relativeEntropy (stage.reference i) (stage.actual i)

/-- Pearson's χ² with the actual row in the denominator. Each zero denominator
requires a zero reference entry, and their shared term contributes zero. -/
def chiSquare {K : Type v} [Field K] (q p : α → K) (_support : ∀ i, p i = 0 → q i = 0) : K :=
  ∑ i, (q i - p i) ^ 2 / p i

@[simp] theorem chiSquare_self {K : Type v} [Field K] (p : α → K)
    (hsupport : ∀ i, p i = 0 → p i = 0) : chiSquare p p hsupport = 0 := by
  simp [chiSquare]

theorem chiSquare_cast_rat (q p : α → ℚ) (hsupport : ∀ i, p i = 0 → q i = 0) :
    (↑(chiSquare q p hsupport) : ℝ) = chiSquare (fun i => (q i : ℝ)) (fun i => (p i : ℝ))
      (fun i hi => Rat.cast_eq_zero.2 (hsupport i (Rat.cast_eq_zero.1 hi))) := by
  unfold chiSquare
  push_cast
  rfl

/-- Compute the rational χ² charge after checking that both rows are nonnegative
and that every nonzero reference entry has a nonzero actual denominator. -/
def chiSquareChecked (q p : α → ℚ) : Option ℚ :=
  if h : ∀ i, 0 ≤ q i ∧ 0 ≤ p i ∧ (p i = 0 → q i = 0) then
    some (chiSquare q p (fun i => (h i).2.2))
  else none

theorem chiSquareChecked_eq_some (q p : α → ℚ)
    (h : ∀ i, 0 ≤ q i ∧ 0 ≤ p i ∧ (p i = 0 → q i = 0)) :
    chiSquareChecked q p = some (chiSquare q p (fun i => (h i).2.2)) := by
  exact dif_pos h

theorem chiSquareChecked_eq_none_iff (q p : α → ℚ) :
    chiSquareChecked q p = none ↔ ¬ ∀ i, 0 ≤ q i ∧ 0 ≤ p i ∧ (p i = 0 → q i = 0) := by
  by_cases h : ∀ i, 0 ≤ q i ∧ 0 ≤ p i ∧ (p i = 0 → q i = 0) <;>
    simp [chiSquareChecked, h]

/-- Disjoint positive unit masses have no finite Pearson charge. -/
theorem chiSquareChecked_rejects_disjoint_support :
    chiSquareChecked (fun i : Bool => if i then 0 else 1)
      (fun i => if i then 1 else 0) = none := by decide

theorem chiSquareChecked_rejects_negative :
    chiSquareChecked (fun _ : Unit => -1) (fun _ => -1) = none := by decide

theorem chiSquareChecked_accepts_shared_zero :
    chiSquareChecked (fun i : Bool => if i then 0 else 1)
      (fun i => if i then 0 else 1) = some 0 := by
  let p : Bool → ℚ := fun i => if i then 0 else 1
  have h : ∀ i, 0 ≤ p i ∧ 0 ≤ p i ∧ (p i = 0 → p i = 0) := by
    intro i
    cases i <;> norm_num [p]
  change chiSquareChecked p p = some 0
  rw [chiSquareChecked_eq_some p p h, chiSquare_self]

theorem chiSquare_nonneg (q p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsupport : ∀ i, p i = 0 → q i = 0) : 0 ≤ chiSquare q p hsupport :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i)

/-- A stage row supplies support compatibility from the paired kernels. -/
noncomputable def Stage.chiSquareRow (stage : Stage α) (i : α) : ℝ :=
  chiSquare (stage.reference i) (stage.actual i) (stage.support i)

theorem Stage.chiSquareRow_nonneg (stage : Stage α) (i : α) : 0 ≤ stage.chiSquareRow i :=
  chiSquare_nonneg _ _ (stage.actual.nonneg i) (stage.support i)

private theorem relativeEntropy_eq_sum (q p : α → ℝ) (hmass : ∑ i, q i = ∑ i, p i) :
    relativeEntropy q p = ∑ i, (q i * Real.log (q i / p i) + p i - q i) := by
  simp only [relativeEntropy, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmass,
    add_sub_cancel_right]

private theorem log_term_le_chiSquare {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hsupport : p = 0 → q = 0) :
    q * Real.log (q / p) + p - q ≤ (q - p) ^ 2 / p := by
  rcases hp.eq_or_lt with hp0 | hp0
  · simp [hp0.symm, hsupport hp0.symm]
  rcases hq.eq_or_lt with hq0 | hq0
  · rw [hq0.symm]
    apply (le_div_iff₀ hp0).2
    ring_nf
    simp
  calc
    q * Real.log (q / p) + p - q ≤ q * (q / p - 1) + p - q := by
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)) hq
      linarith
    _ = (q - p) ^ 2 / p := by field_simp; ring

private theorem relativeEntropy_le_chiSquare {q p : α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, q i = ∑ i, p i)
    (hsupport : ∀ i, p i = 0 → q i = 0) :
    relativeEntropy q p ≤ chiSquare q p hsupport := by
  rw [relativeEntropy_eq_sum q p hmass]
  exact Finset.sum_le_sum fun i _ => log_term_le_chiSquare (hq i) (hp i) (hsupport i)

theorem Stage.entropy_le_chiSquareRow (stage : Stage α) (i : α) :
    stage.entropy i ≤ stage.chiSquareRow i :=
  relativeEntropy_le_chiSquare (stage.reference.nonneg i) (stage.actual.nonneg i)
    ((stage.reference.row_sum i).trans (stage.actual.row_sum i).symm) (stage.support i)

/-- The rational lower bound on `klFun` used to prove the finite Pinsker constant.
The difference is convex because `(x + 2)^3 - 27*x = (x - 1)^2 * (x + 8)`. -/
private theorem rational_le_klFun {x : ℝ} (hx : 0 ≤ x) :
    (3 / 2 : ℝ) * (x - 1) ^ 2 / (x + 2) ≤ InformationTheory.klFun x := by
  let f : ℝ → ℝ := fun y => InformationTheory.klFun y - (3 / 2 : ℝ) * (y - 4 + 9 / (y + 2))
  let f' : ℝ → ℝ := fun y => Real.log y - (3 / 2 : ℝ) * (1 - 9 * (y + 2)⁻¹ ^ 2)
  have hcont : ContinuousOn f (Set.Ici 0) := by
    unfold f
    refine InformationTheory.continuous_klFun.continuousOn.sub ?_
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).add
      (continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_))
    intro y hy
    have hy' : 0 ≤ y := hy
    linarith
  have hfirst (y : ℝ) (hy : 0 < y) : HasDerivAt f (f' y) y := by
    have hne : y + 2 ≠ 0 := by positivity
    have hshift := (hasDerivAt_id y).add_const (2 : ℝ)
    have hrat := ((hshift.inv hne).const_mul (9 : ℝ))
    have h := (InformationTheory.hasDerivAt_klFun hy.ne').sub
      ((((hasDerivAt_id y).sub_const (4 : ℝ)).add hrat).const_mul (3 / 2 : ℝ))
    simp only [f, f', div_eq_mul_inv] at *
    convert h using 1 <;> try rfl
    simp only [id_eq, inv_pow]
    ring
  have hsecond (y : ℝ) (hy : 0 < y) :
      HasDerivAt f' (1 / y - 27 / (y + 2) ^ 3) y := by
    have hne : y + 2 ≠ 0 := by positivity
    have hshift := (hasDerivAt_id y).add_const (2 : ℝ)
    have hrat := (((hshift.inv hne).pow 2).const_mul (9 : ℝ))
    have h := (Real.hasDerivAt_log hy.ne').sub
      (((hasDerivAt_const y (1 : ℝ)).sub hrat).const_mul (3 / 2 : ℝ))
    convert h using 1 <;> try rfl
    simp only [id_eq, Pi.inv_apply, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hconv : ConvexOn ℝ (Set.Ici 0) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _) (f' := f')
      (f'' := fun y => 1 / y - 27 / (y + 2) ^ 3) hcont ?_ ?_ ?_
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      exact (hfirst y hy).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      exact (hsecond y hy).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      apply sub_nonneg.2
      apply (div_le_div_iff₀ (by positivity : 0 < (y + 2) ^ 3) hy).2
      have h := mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ y + 8 by positivity)
      nlinarith only [h]
  have hzero : HasDerivAt f 0 1 := by
    convert hfirst 1 (by norm_num) using 1
    norm_num [f']
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero (x := 1)
    (by simp) (hzero.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  have hfx : 0 ≤ f x := by
    have h := hmin (show x ∈ Set.Ici (0 : ℝ) from hx)
    norm_num [f, InformationTheory.klFun_one] at h ⊢
    exact h
  have hrat : (x - 1) ^ 2 / (x + 2) = x - 4 + 9 / (x + 2) := by
    have : x + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [mul_div_assoc, hrat]
  exact sub_nonneg.1 hfx

private theorem rational_le_log_term {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hsupport : p = 0 → q = 0) :
    (3 / 2 : ℝ) * ((q - p) ^ 2 / (q + 2 * p)) ≤ q * Real.log (q / p) + p - q := by
  rcases hp.eq_or_lt with hp0 | hp0
  · simp [hp0.symm, hsupport hp0.symm]
  have hne : q + 2 * p ≠ 0 := by positivity
  have hratio := rational_le_klFun (div_nonneg hq hp0.le)
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hratio hp).trans_eq ?_)
  · field_simp
  · unfold InformationTheory.klFun
    field_simp

/-- Finite Pinsker in squared ℓ¹ form for two nonnegative rows of the same mass.
The result also covers zero mass, without normalization or strict-positivity hypotheses. -/
private theorem rowDistance_sq_le_relativeEntropy {q p : α → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, q i = ∑ i, p i)
    (hsupport : ∀ i, p i = 0 → q i = 0) :
    rowDistance q p ^ 2 ≤ 2 * (∑ i, q i) * relativeEntropy q p := by
  let denom (i : α) : ℝ := q i + 2 * p i
  let quotient (i : α) : ℝ := (q i - p i) ^ 2 / denom i
  have hdenom (i : α) : 0 ≤ denom i := by
    dsimp [denom]
    exact add_nonneg (hq i) (mul_nonneg (by norm_num) (hp i))
  have hquot (i : α) : 0 ≤ quotient i := div_nonneg (sq_nonneg _) (hdenom i)
  have hcs : rowDistance q p ^ 2 ≤ (∑ i, quotient i) * ∑ i, denom i := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => hquot i) (fun i _ => hdenom i)
    intro i _
    rw [sq_abs]
    by_cases h0 : denom i = 0
    · have hzero : q i = 0 ∧ p i = 0 := by
        dsimp [denom] at h0
        constructor <;> linarith [hq i, hp i]
      simp [hzero, h0]
    · exact (div_mul_cancel₀ _ h0).ge
  have hsum : ∑ i, denom i = 3 * ∑ i, q i := by
    simp only [denom, Finset.sum_add_distrib, ← Finset.mul_sum, ← hmass]
    ring
  have hlocal : (3 / 2 : ℝ) * ∑ i, quotient i ≤ relativeEntropy q p := by
    rw [Finset.mul_sum, relativeEntropy_eq_sum q p hmass]
    exact Finset.sum_le_sum fun i _ => rational_le_log_term (hq i) (hp i) (hsupport i)
  have hqsum : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq i
  calc
    _ ≤ (2 * ∑ i, q i) * ((3 / 2 : ℝ) * ∑ i, quotient i) := by
      convert hcs using 1
      rw [hsum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlocal (by positivity)

/-- Sum a local charge against the reference occupation at each stage entrance.
The occupation is carried through every reference stage, including those with zero charge. -/
noncomputable def occupationSum (charge : Stage α → α → ℝ) :
    (α → ℝ) → List (Stage α) → ℝ
  | _, [] => 0
  | μ, stage :: stages =>
      (∑ i, μ i * charge stage i) + occupationSum charge (carry μ stage.reference) stages

theorem occupationSum_mono {a b : Stage α → α → ℝ} {μ : α → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (stages : List (Stage α)) (h : ∀ stage ∈ stages, ∀ i, a stage i ≤ b stage i) :
    occupationSum a μ stages ≤ occupationSum b μ stages := by
  induction stages generalizing μ with
  | nil => simp [occupationSum]
  | cons stage stages ih =>
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (ih (carry_nonneg hμ _) fun s hs => ?_)
    · exact mul_le_mul_of_nonneg_left (h stage (List.mem_cons_self ..) i) (hμ i)
    · exact h s (List.mem_cons_of_mem _ hs)

/-- The unnormalized information upper bound. Each local charge is χ²(Q‖P). -/
noncomputable def chiSquareBudget (ℓ : α → ℝ) (stages : List (Stage α)) : ℝ :=
  occupationSum Stage.chiSquareRow (fun i => |ℓ i|) stages

/-- Any agreeing row, including a common absorbing endpoint, contributes zero. -/
theorem chiSquare_eq_zero_of_row_agrees (stage : Stage α) (i : α)
    (h : ∀ j, stage.reference i j = stage.actual i j) :
    stage.chiSquareRow i = 0 := by
  simp [Stage.chiSquareRow, chiSquare, h]

/-- A shared remap advances the reference occupation but pays no local charge. -/
theorem occupationSum_chiSquare_cons_shared (μ : α → ℝ) (K : Kernel α)
    (stages : List (Stage α)) :
    occupationSum Stage.chiSquareRow μ (Stage.shared K :: stages) =
    occupationSum Stage.chiSquareRow (carry μ K) stages := by
  simp [occupationSum, Stage.shared, Stage.chiSquareRow]

private noncomputable def marginal {β : Type u} [Fintype β]
    (node : β → α) (μ : β → ℝ) (j : α) : ℝ := by
  classical
  exact ∑ x, if node x = j then μ x else 0

private theorem marginal_id (μ : α → ℝ) : marginal id μ = μ := by
  classical
  funext j
  exact Fintype.sum_ite_eq' j μ

private theorem sum_marginal_mul {β : Type u} [Fintype β] (node : β → α)
    (μ : β → ℝ) (f : α → ℝ) :
    (∑ j, marginal node μ j * f j) = ∑ x, μ x * f (node x) := by
  classical
  simp only [marginal, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem marginal_joint {β : Type u} [Fintype β] (node : β → α)
    (μ : β → ℝ) (K : Kernel α) :
    (marginal Prod.snd fun x : β × α => μ x.1 * K (node x.1) x.2) =
    carry (marginal node μ) K := by
  classical
  funext j
  change _ = ∑ i, marginal node μ i * K i j
  rw [sum_marginal_mul]
  simp [marginal, Fintype.sum_prod_type]

private theorem sum_joint {β : Type u} [Fintype β] (node : β → α)
    (μ : β → ℝ) (K : Kernel α) :
    (∑ x : β × α, μ x.1 * K (node x.1) x.2) = ∑ x, μ x := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, K.row_sum, mul_one]

private theorem signedMarginal_rowDistance_le {β : Type u} [Fintype β] (node : β → α)
    (sign q p : β → ℝ) (hsign : ∀ x, |sign x| ≤ 1) :
    rowDistance (marginal node fun x => sign x * q x) (marginal node fun x => sign x * p x) ≤
    rowDistance q p := by
  classical
  calc
    _ = ∑ j, |∑ x, if node x = j then sign x * (q x - p x) else 0| := by
      unfold rowDistance marginal
      refine Finset.sum_congr rfl fun j _ => congrArg abs ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : node x = j <;> simp [h, mul_sub]
    _ ≤ ∑ j, marginal node (fun x => |q x - p x|) j := by
      refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : node x = j
      · simp only [if_pos h, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hsign x)
      · simp [h]
    _ = _ := by
      simpa only [mul_one, rowDistance] using
        (sum_marginal_mul node (fun x => |q x - p x|) fun _ => 1)

/-- At each extension the old history remains as the first coordinate of the new path. -/
private structure PathLaws (α : Type u) where
  Space : Type u
  [finite : Fintype Space]
  node : Space → α
  sign : Space → ℝ
  actual : Space → ℝ
  reference : Space → ℝ

attribute [instance] PathLaws.finite

private structure PathLaws.Valid (paths : PathLaws α) : Prop where
  actual_nonneg : ∀ x, 0 ≤ paths.actual x
  reference_nonneg : ∀ x, 0 ≤ paths.reference x
  mass_eq : ∑ x, paths.reference x = ∑ x, paths.actual x
  support : ∀ x, paths.actual x = 0 → paths.reference x = 0
  sign_abs_le_one : ∀ x, |paths.sign x| ≤ 1

private noncomputable def PathLaws.initial (ℓ : α → ℝ) : PathLaws α where
  Space := α
  node := id
  sign := fun i => if 0 ≤ ℓ i then 1 else -1
  actual := fun i => |ℓ i|
  reference := fun i => |ℓ i|

private theorem PathLaws.initial_valid (ℓ : α → ℝ) : (initial ℓ).Valid where
  actual_nonneg := fun i => abs_nonneg (ℓ i)
  reference_nonneg := fun i => abs_nonneg (ℓ i)
  mass_eq := rfl
  support := fun _ h => h
  sign_abs_le_one := by
    intro i
    change |if 0 ≤ ℓ i then (1 : ℝ) else -1| ≤ 1
    split <;> simp

private def PathLaws.step (paths : PathLaws α) (stage : Stage α) : PathLaws α where
  Space := paths.Space × α
  node := Prod.snd
  sign := paths.sign ∘ Prod.fst
  actual := fun x => paths.actual x.1 * stage.actual (paths.node x.1) x.2
  reference := fun x => paths.reference x.1 * stage.reference (paths.node x.1) x.2

private theorem PathLaws.step_valid {paths : PathLaws α} (h : paths.Valid) (stage : Stage α) :
    (paths.step stage).Valid where
  actual_nonneg := fun x => mul_nonneg (h.actual_nonneg x.1) (stage.actual.nonneg _ _)
  reference_nonneg := fun x => mul_nonneg (h.reference_nonneg x.1) (stage.reference.nonneg _ _)
  mass_eq := by
    exact (sum_joint paths.node paths.reference stage.reference).trans
      (h.mass_eq.trans (sum_joint paths.node paths.actual stage.actual).symm)
  support := by
    intro x hzero
    change paths.actual x.1 * stage.actual (paths.node x.1) x.2 = 0 at hzero
    change paths.reference x.1 * stage.reference (paths.node x.1) x.2 = 0
    rcases mul_eq_zero.mp hzero with hμ | hstage
    · simp [h.support _ hμ]
    · simp [stage.support _ _ hstage]
  sign_abs_le_one := fun x => h.sign_abs_le_one x.1

private noncomputable def PathLaws.run (paths : PathLaws α) (stages : List (Stage α)) : PathLaws α :=
  stages.foldl PathLaws.step paths

private theorem PathLaws.run_valid {paths : PathLaws α} (h : paths.Valid)
    (stages : List (Stage α)) : (paths.run stages).Valid := by
  induction stages generalizing paths with
  | nil => exact h
  | cons stage stages ih => exact ih (step_valid h stage)

private theorem PathLaws.run_mass (paths : PathLaws α) (stages : List (Stage α)) :
    ∑ x, (paths.run stages).reference x = ∑ x, paths.reference x := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    exact (ih (paths.step stage)).trans (sum_joint paths.node paths.reference stage.reference)

private noncomputable def PathLaws.signedMarginal (paths : PathLaws α)
    (μ : paths.Space → ℝ) : α → ℝ := marginal paths.node fun x => paths.sign x * μ x

private theorem PathLaws.initial_signed (ℓ : α → ℝ) :
    (initial ℓ).signedMarginal (initial ℓ).reference = ℓ := by
  simp only [signedMarginal, initial, marginal_id]
  funext i
  by_cases h : 0 ≤ ℓ i
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

private theorem PathLaws.step_signedActual (paths : PathLaws α) (stage : Stage α) :
    (paths.step stage).signedMarginal (paths.step stage).actual =
    carry (paths.signedMarginal paths.actual) stage.actual := by
  simp only [signedMarginal, step, Function.comp_apply, ← mul_assoc]
  exact marginal_joint paths.node (fun x => paths.sign x * paths.actual x) stage.actual

private theorem PathLaws.step_signedReference (paths : PathLaws α) (stage : Stage α) :
    (paths.step stage).signedMarginal (paths.step stage).reference =
    carry (paths.signedMarginal paths.reference) stage.reference := by
  simp only [signedMarginal, step, Function.comp_apply, ← mul_assoc]
  exact marginal_joint paths.node (fun x => paths.sign x * paths.reference x) stage.reference

private theorem PathLaws.run_signedActual (paths : PathLaws α) (stages : List (Stage α)) :
    (paths.run stages).signedMarginal (paths.run stages).actual =
    transportActual (paths.signedMarginal paths.actual) stages := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    change ((paths.step stage).run stages).signedMarginal ((paths.step stage).run stages).actual =
      transportActual (carry (paths.signedMarginal paths.actual) stage.actual) stages
    rw [ih, step_signedActual]

private theorem PathLaws.run_signedReference (paths : PathLaws α) (stages : List (Stage α)) :
    (paths.run stages).signedMarginal (paths.run stages).reference =
    transportReference (paths.signedMarginal paths.reference) stages := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    change ((paths.step stage).run stages).signedMarginal ((paths.step stage).run stages).reference =
      transportReference (carry (paths.signedMarginal paths.reference) stage.reference) stages
    rw [ih, step_signedReference]

private theorem joint_log_split (q p Q P : ℝ) (hrow : p = 0 → q = 0) (hstage : P = 0 → Q = 0) :
    q * Q * Real.log ((q * Q) / (p * P)) =
    (q * Real.log (q / p)) * Q + q * (Q * Real.log (Q / P)) := by
  by_cases hq : q = 0
  · simp [hq]
  by_cases hQ : Q = 0
  · simp [hQ]
  have hp : p ≠ 0 := fun h => hq (hrow h)
  have hP : P ≠ 0 := fun h => hQ (hstage h)
  rw [← div_mul_div_comm, Real.log_mul (div_ne_zero hq hp) (div_ne_zero hQ hP)]
  ring

private theorem PathLaws.step_entropy {paths : PathLaws α} (hpaths : paths.Valid) (stage : Stage α) :
    relativeEntropy (paths.step stage).reference (paths.step stage).actual =
    relativeEntropy paths.reference paths.actual +
      ∑ j, marginal paths.node paths.reference j * stage.entropy j := by
  rw [sum_marginal_mul]
  change (∑ x : paths.Space × α, (paths.reference x.1 * stage.reference (paths.node x.1) x.2) *
      Real.log ((paths.reference x.1 * stage.reference (paths.node x.1) x.2) /
        (paths.actual x.1 * stage.actual (paths.node x.1) x.2))) =
    (∑ x : paths.Space, paths.reference x * Real.log (paths.reference x / paths.actual x)) +
      ∑ x : paths.Space, paths.reference x * stage.entropy (paths.node x)
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ j, ((paths.reference x * Real.log (paths.reference x / paths.actual x)) *
              stage.reference (paths.node x) j + paths.reference x *
              (stage.reference (paths.node x) j *
                Real.log (stage.reference (paths.node x) j / stage.actual (paths.node x) j))) :=
      Finset.sum_congr rfl fun j _ => joint_log_split _ _ _ _ (hpaths.support x) (stage.support _ j)
    _ = _ := by
      simp only [Stage.entropy, relativeEntropy, Finset.sum_add_distrib, ← Finset.mul_sum,
        stage.reference.row_sum, mul_one]

private theorem PathLaws.run_entropy {paths : PathLaws α} (hpaths : paths.Valid) (stages : List (Stage α)) :
    relativeEntropy (paths.run stages).reference (paths.run stages).actual =
    relativeEntropy paths.reference paths.actual +
      occupationSum Stage.entropy (marginal paths.node paths.reference) stages := by
  induction stages generalizing paths with
  | nil => exact (add_zero _).symm
  | cons stage stages ih =>
    change relativeEntropy ((paths.step stage).run stages).reference ((paths.step stage).run stages).actual = _
    rw [ih (step_valid hpaths stage), step_entropy hpaths stage, occupationSum]
    rw [show marginal (paths.step stage).node (paths.step stage).reference =
      carry (marginal paths.node paths.reference) stage.reference from
      marginal_joint paths.node paths.reference stage.reference]
    ring

/-- Relative entropy of the two full path laws, both started from `|ℓ|`. -/
noncomputable def pathEntropy (ℓ : α → ℝ) (stages : List (Stage α)) : ℝ :=
  let paths := (PathLaws.initial ℓ).run stages
  relativeEntropy paths.reference paths.actual

/-- Finite path chain rule with the reference occupation from the absolute terminal row. -/
theorem pathEntropy_eq_occupationSum (ℓ : α → ℝ) (stages : List (Stage α)) :
    pathEntropy ℓ stages = occupationSum Stage.entropy (fun i => |ℓ i|) stages := by
  rw [pathEntropy, PathLaws.run_entropy (PathLaws.initial_valid ℓ)]
  simp [PathLaws.initial, relativeEntropy, marginal_id]

theorem pathEntropy_le_chiSquareBudget (ℓ : α → ℝ) (stages : List (Stage α)) :
    pathEntropy ℓ stages ≤ chiSquareBudget ℓ stages := by
  rw [pathEntropy_eq_occupationSum, chiSquareBudget]
  exact occupationSum_mono (fun i => abs_nonneg (ℓ i)) stages fun stage _ i =>
    stage.entropy_le_chiSquareRow i

theorem rowDistance_comm (q p : α → ℝ) : rowDistance q p = rowDistance p q :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm ..

/-- The full signed row gap, bounded by the relative entropy of the absolute path laws.
The path marginal uses the sign of its original query node. -/
theorem signedRow_sq_le_pathEntropy (ℓ : α → ℝ) (stages : List (Stage α)) :
    rowDistance (transportActual ℓ stages) (transportReference ℓ stages) ^ 2 ≤
      2 * rowMass ℓ * pathEntropy ℓ stages := by
  let initial := PathLaws.initial ℓ
  let paths := initial.run stages
  have hvalid := PathLaws.run_valid (PathLaws.initial_valid ℓ) stages
  have hactual : paths.signedMarginal paths.actual = transportActual ℓ stages := by
    rw [PathLaws.run_signedActual]
    exact congrArg (transportActual · stages) (PathLaws.initial_signed ℓ)
  have href : paths.signedMarginal paths.reference = transportReference ℓ stages := by
    rw [PathLaws.run_signedReference, PathLaws.initial_signed]
  have hmargin := signedMarginal_rowDistance_le paths.node paths.sign paths.reference paths.actual
    hvalid.sign_abs_le_one
  change rowDistance (paths.signedMarginal paths.reference) (paths.signedMarginal paths.actual) ≤
    rowDistance paths.reference paths.actual at hmargin
  rw [href, hactual, rowDistance_comm (transportReference ℓ stages)] at hmargin
  have hmass : ∑ x, paths.reference x = rowMass ℓ := initial.run_mass stages
  have hnonneg : 0 ≤ rowDistance (transportActual ℓ stages) (transportReference ℓ stages) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ rowDistance paths.reference paths.actual ^ 2 := pow_le_pow_left₀ hnonneg hmargin _
    _ ≤ 2 * (∑ x, paths.reference x) * relativeEntropy paths.reference paths.actual :=
      rowDistance_sq_le_relativeEntropy hvalid.reference_nonneg hvalid.actual_nonneg
        hvalid.mass_eq hvalid.support
    _ = _ := by rw [hmass]; rfl

/-- Reference-occupied χ² controls the squared full signed row gap. -/
theorem signedRow_sq_le_chiSquare (ℓ : α → ℝ) (stages : List (Stage α)) :
    rowDistance (transportActual ℓ stages) (transportReference ℓ stages) ^ 2 ≤
      2 * rowMass ℓ * chiSquareBudget ℓ stages :=
  (signedRow_sq_le_pathEntropy ℓ stages).trans <|
    mul_le_mul_of_nonneg_left (pathEntropy_le_chiSquareBudget ℓ stages) <|
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem chiSquareBudget_nonneg (ℓ : α → ℝ) (stages : List (Stage α)) :
    0 ≤ chiSquareBudget ℓ stages := by
  have h (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) : 0 ≤ occupationSum Stage.chiSquareRow μ stages := by
    induction stages generalizing μ with
    | nil => exact le_rfl
    | cons stage rest ih =>
      exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) <|
        stage.chiSquareRow_nonneg i) (ih _ (carry_nonneg hμ _))
  exact h _ fun i => abs_nonneg (ℓ i)

/-- The benchmark terminal mass yields the factor `3/8` in the squared bound. -/
theorem signedRow_sq_le_three_eighths_mul_chiSquare (ℓ : α → ℝ) (stages : List (Stage α))
    (hmass : rowMass ℓ ≤ 3 / 16) :
    rowDistance (transportActual ℓ stages) (transportReference ℓ stages) ^ 2 ≤
      3 / 8 * chiSquareBudget ℓ stages := by
  refine (signedRow_sq_le_chiSquare ℓ stages).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (chiSquareBudget_nonneg ℓ stages)

/-- The full cube probe bound also applies to any probe pinned to zero at the endpoints. -/
theorem signedProbe_sq_le_chiSquare (ℓ : α → ℝ) (stages : List (Stage α))
    (probe : α → ℝ) (hprobe : ∀ i, |probe i| ≤ 1) :
    (∑ i, (transportActual ℓ stages i - transportReference ℓ stages i) * probe i) ^ 2 ≤
      2 * rowMass ℓ * chiSquareBudget ℓ stages := by
  let diff (i : α) := transportActual ℓ stages i - transportReference ℓ stages i
  have h : |∑ i, diff i * probe i| ≤ rowDistance (transportActual ℓ stages) (transportReference ℓ stages) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hprobe i)
  calc
    _ = |∑ i, diff i * probe i| ^ 2 := (sq_abs _).symm
    _ ≤ _ := (pow_le_pow_left₀ (abs_nonneg _) h _).trans (signedRow_sq_le_chiSquare ℓ stages)

private noncomputable def binaryMix (stay : ℝ) (h0 : 0 ≤ stay) (h1 : stay ≤ 1) : Kernel Bool where
  entry i j := if i = j then stay else 1 - stay
  nonneg i j := by split <;> linarith
  row_sum i := by cases i <;> simp

private noncomputable def signControl : Stage Bool where
  actual := binaryMix (3 / 4) (by norm_num) (by norm_num)
  reference := binaryMix (1 / 4) (by norm_num) (by norm_num)
  support i j := by cases i <;> cases j <;> norm_num [binaryMix, Kernel.entry]

/-- Dropping the terminal sign can erase the measured gap even at one stage
with strictly positive, rational transitions. -/
theorem absoluteStartWithoutSignLosesGap :
    ∃ (stage : Stage Bool) (ℓ : Bool → ℝ),
      transportActual (fun i => |ℓ i|) [stage] = transportReference (fun i => |ℓ i|) [stage] ∧
      rowDistance (transportActual ℓ [stage]) (transportReference ℓ [stage]) = 2 := by
  let ℓ : Bool → ℝ := fun i => if i then -1 else 1
  refine ⟨signControl, ℓ, ?_, ?_⟩
  · funext j
    cases j <;> norm_num [transportActual, transportReference, carry, Fintype.sum_bool, ℓ,
      signControl, binaryMix]
  · norm_num [rowDistance, transportActual, transportReference, carry, Fintype.sum_bool, ℓ,
      signControl, binaryMix]

end Navier.PathOccupation.PathInformation
