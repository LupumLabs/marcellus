import Max.Contact.LocalResidualTarget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact adverse controls for the original-residual passive boundary return bounds. -/

namespace Max.BoundaryReturnRegressions

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (Contractive IsMetric Preserves feedbackDefect productForm productForm_apply)
open LocalResidualTarget (HasTail)

abbrev Plane := ℚ × ℚ

def first : Plane →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
private def second : Plane →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def embedFirst : ℚ →ₗ[ℚ] Plane := LinearMap.inl ℚ ℚ ℚ

def unitForm : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
def planeForm : BilinForm ℚ Plane := productForm unitForm unitForm

@[simp] theorem unitForm_apply (x y : ℚ) : unitForm x y = x * y := rfl
@[simp] theorem planeForm_apply (x y : Plane) : planeForm x y = x.1 * y.1 + x.2 * y.2 := rfl

private theorem unitForm_metric : IsMetric unitForm :=
  ⟨⟨mul_comm⟩, fun _ hx => mul_self_pos.mpr hx⟩

def nonnormalReturn : Plane →ₗ[ℚ] Plane := embedFirst.comp second
def nonnormalDefect : Plane →ₗ[ℚ] Plane := LinearMap.id - nonnormalReturn

/-- The exterior input column is zero and the interior output is routed by the identity. -/
def nonnormalScattering : ℚ × Plane →ₗ[ℚ] ℚ × Plane :=
  (first.comp (LinearMap.snd ℚ ℚ Plane)).prod
    (nonnormalReturn.comp (LinearMap.snd ℚ ℚ Plane))

theorem nonnormal_passive_return :
    Contractive unitForm planeForm nonnormalScattering ∧
      Preserves planeForm (LinearMap.id : Plane →ₗ[ℚ] Plane) ∧
      feedbackDefect nonnormalScattering LinearMap.id = nonnormalDefect ∧
      (LinearMap.id : Plane →ₗ[ℚ] Plane) = nonnormalReturn + nonnormalDefect := by
  refine ⟨?_, fun _ _ => rfl, rfl, ?_⟩
  · rintro ⟨a, u, v⟩
    change u * u + (v * v + 0 * 0) ≤ a * a + (u * u + v * v)
    nlinarith [mul_self_nonneg a]
  · simp [nonnormalDefect]

/-- The nilpotent return has squared induced gain exactly one. The target and the identity
injection into the return trace both have squared gain one as well. -/
theorem nonnormal_exact_gains :
    nonnormalReturn.comp nonnormalReturn = 0 ∧
      (∀ g : ℚ, (∀ x, planeForm (nonnormalReturn x) (nonnormalReturn x) ≤
        g * planeForm x x) ↔ 1 ≤ g) ∧
      (∀ g : ℚ, (∀ x, unitForm (first x) (first x) ≤ g * planeForm x x) ↔ 1 ≤ g) ∧
      (∀ g : ℚ, (∀ x, planeForm x x ≤ g * planeForm x x) ↔ 1 ≤ g) := by
  refine ⟨LinearMap.ext fun _ => rfl, ?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h
      have axis := h (0, 1)
      change (1 : ℚ) * 1 + 0 * 0 ≤ g * (0 * 0 + 1 * 1) at axis
      norm_num at axis
      exact axis
    · rintro hg ⟨u, v⟩
      change v * v + 0 * 0 ≤ g * (u * u + v * v)
      calc
        _ ≤ u * u + v * v := by linarith [mul_self_nonneg u]
        _ ≤ _ := le_mul_of_one_le_left (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hg
  · intro g
    constructor
    · intro h
      have axis := h (1, 0)
      change (1 : ℚ) * 1 ≤ g * (1 * 1 + 0 * 0) at axis
      norm_num at axis
      exact axis
    · rintro hg ⟨u, v⟩
      change u * u ≤ g * (u * u + v * v)
      calc
        _ ≤ u * u + v * v := by linarith [mul_self_nonneg v]
        _ ≤ _ := le_mul_of_one_le_left (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hg
  · intro g
    constructor
    · intro h
      have axis := h (1, 0)
      norm_num at axis
      exact axis
    · rintro hg ⟨u, v⟩
      change u * u + v * v ≤ g * (u * u + v * v)
      exact le_mul_of_one_le_left (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hg

/-- The unit original residual `(3/5, 4/5)` exceeds the gain one that the spectral radius
would predict. The second coordinate also enters the observed trace on the next return. -/
theorem nonnormal_unit_residual :
    nonnormalDefect (7 / 5, 4 / 5) = (3 / 5, 4 / 5) ∧
      planeForm (nonnormalDefect (7 / 5, 4 / 5)) (nonnormalDefect (7 / 5, 4 / 5)) = 1 ∧
      first (7 / 5, 4 / 5) = 7 / 5 ∧
      ¬ (∃ W, HasTail planeForm unitForm nonnormalDefect first 0 W 1) := by
  have defect : nonnormalDefect (7 / 5, 4 / 5) = (3 / 5, 4 / 5) := by
    apply Prod.ext
    · change (7 / 5 : ℚ) - 4 / 5 = 3 / 5
      norm_num
    · change (4 / 5 : ℚ) - 0 = 4 / 5
      norm_num
  have energy : planeForm (nonnormalDefect (7 / 5, 4 / 5))
      (nonnormalDefect (7 / 5, 4 / 5)) = 1 := by
    rw [defect, planeForm_apply]
    norm_num
  refine ⟨defect, energy, rfl, LocalResidualTarget.obstructed_by_invisible
    (x := ((7 / 5, 4 / 5) : Plane)) rfl ?_⟩
  rw [energy]
  change (1 : ℚ) * 1 < (7 / 5) * (7 / 5)
  norm_num

theorem nonnormal_rejects_instantaneous_quotient :
    first (0, 1) = 0 ∧ first (nonnormalReturn (0, 1)) = 1 ∧
      ∀ Q : ℚ →ₗ[ℚ] ℚ, first.comp nonnormalReturn ≠ Q.comp first := by
  refine ⟨rfl, rfl, fun Q intertwines => ?_⟩
  have axis := LinearMap.congr_fun intertwines ((0, 1) : Plane)
  change (1 : ℚ) = Q 0 at axis
  simp at axis

/-- The same return admits two-step induced gain zero and original-residual gain at most two. -/
theorem nonnormal_two_step_certificate :
    (∀ x, planeForm (nonnormalReturn (nonnormalReturn x)) (nonnormalReturn (nonnormalReturn x)) = 0) ∧
      ∀ x, planeForm x x ≤ 4 * planeForm (nonnormalDefect x) (nonnormalDefect x) := by
  refine ⟨?_, ?_⟩
  · intro x
    have zero : nonnormalReturn (nonnormalReturn x) = 0 :=
      LinearMap.congr_fun nonnormal_exact_gains.1 x
    rw [zero, BilinForm.zero_left]
  · rintro ⟨u, v⟩
    change u * u + v * v ≤ 4 * ((u - v) * (u - v) + (v - 0) * (v - 0))
    nlinarith [sq_nonneg (u - 2 * v), sq_nonneg (u - v), sq_nonneg v]

def invisibleTraceDefect : Plane →ₗ[ℚ] Plane := embedFirst.comp first

/-- The target equals the first coordinate of the full trace. Its squared gain is exactly
one, although the full trace has nonzero energy on the defect kernel. -/
theorem invisible_full_trace :
    (∀ x, unitForm (first x) (first x) = planeForm (invisibleTraceDefect x)
        (invisibleTraceDefect x)) ∧
      HasTail planeForm unitForm invisibleTraceDefect first 0 0 1 ∧
      (∀ g : ℚ, ¬ (∀ x, planeForm x x ≤ g * planeForm (invisibleTraceDefect x)
        (invisibleTraceDefect x))) := by
  have agrees (x : Plane) : unitForm (first x) (first x) = planeForm (invisibleTraceDefect x)
      (invisibleTraceDefect x) := by
    change x.1 * x.1 = x.1 * x.1 + 0 * 0
    ring
  have metric : IsMetric planeForm := by
    refine ⟨⟨fun x y => by simp only [planeForm_apply, mul_comm]⟩, ?_⟩
    rintro ⟨u, v⟩ hn
    change 0 < u * u + v * v
    by_cases h : u = 0
    · have hv : v ≠ 0 := fun hv => hn (Prod.ext h hv)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hv)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  refine ⟨agrees, ⟨metric, unitForm_metric, by simp, zero_le_one, ?_⟩, ?_⟩
  · intro x
    simpa [LocalResidualTarget.remainder_apply] using (agrees x).le
  · intro g h
    have hidden := h (0, 1)
    change (0 : ℚ) * 0 + 1 * 1 ≤ g * (0 * 0 + 0 * 0) at hidden
    norm_num at hidden

private def metricCoordinates : Plane →ₗ[ℚ] Plane :=
  ((4 / 5 : ℚ) • first).prod ((3 / 5 : ℚ) • first + second)

/-- Original metric with diagonal entries one and off-diagonal entries `3/5`. -/
def selectorMetric : BilinForm ℚ Plane := planeForm.compl₁₂ metricCoordinates metricCoordinates

theorem selectorMetric_apply (x y : Plane) : selectorMetric x y = x.1 * y.1 + x.2 * y.2 +
    (3 / 5 : ℚ) * (x.1 * y.2 + x.2 * y.1) := by
  change ((4 / 5 : ℚ) * x.1) * ((4 / 5 : ℚ) * y.1) +
    ((3 / 5 : ℚ) * x.1 + x.2) * ((3 / 5 : ℚ) * y.1 + y.2) = _
  ring

theorem selectorMetric_isMetric : IsMetric selectorMetric := by
  refine ⟨⟨fun x y => by rw [selectorMetric_apply, selectorMetric_apply]; ring⟩, ?_⟩
  rintro ⟨u, v⟩ hn
  change 0 < ((4 / 5 : ℚ) * u) * ((4 / 5 : ℚ) * u) +
    ((3 / 5 : ℚ) * u + v) * ((3 / 5 : ℚ) * u + v)
  by_cases h : u = 0
  · subst u
    have hv : v ≠ 0 := fun hv => hn (Prod.ext rfl hv)
    simpa using mul_self_pos.mpr hv
  · exact add_pos_of_pos_of_nonneg
      (mul_self_pos.mpr (mul_ne_zero (by norm_num) h)) (mul_self_nonneg _)

/-- The squared gain slack equals the Gram form of `(3,5)`, scaled by `1/16`. -/
theorem weighted_selector_slack (x y : Plane) :
    (25 / 16 : ℚ) * selectorMetric x y - unitForm (first x) (first y) =
      (1 / 16 : ℚ) * (3 * x.1 + 5 * x.2) * (3 * y.1 + 5 * y.2) := by
  rw [selectorMetric_apply]
  change _ - x.1 * y.1 = _
  ring

/-- The attaining vector `(1,-3/5)` gives the sharp norm `5/4` for coordinate selection. -/
theorem weighted_selector_sharp (g : ℚ) :
    (∀ x, unitForm (first x) (first x) ≤ g * selectorMetric x x) ↔ (25 / 16 : ℚ) ≤ g := by
  constructor
  · intro bound
    have witness := bound (1, -3 / 5)
    rw [selectorMetric_apply] at witness
    change (1 : ℚ) * 1 ≤ g * (1 * 1 + (-3 / 5) * (-3 / 5) +
      (3 / 5) * (1 * (-3 / 5) + (-3 / 5) * 1)) at witness
    norm_num at witness
    linarith
  · intro gain x
    have h := weighted_selector_slack x x
    have slack : 0 ≤ (1 / 16 : ℚ) * (3 * x.1 + 5 * x.2) * (3 * x.1 + 5 * x.2) := by
      rw [mul_assoc]
      exact mul_nonneg (by norm_num) (mul_self_nonneg _)
    have energy : 0 ≤ selectorMetric x x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (selectorMetric_isMetric.pos x hx).le
    exact (sub_nonneg.mp (h.trans_ge slack)).trans (mul_le_mul_of_nonneg_right gain energy)

namespace ClosingMargin

open scoped BigOperators Fin.NatCast
open Finset

abbrev Cycle (N : ℕ) := Fin N → ℚ
abbrev Channels (N : ℕ) := Cycle N × Cycle N

/-- The two runs in cycle order are the forward ports, then the reversed backward ports. -/
abbrev length (k : ℕ) := 2 * (k + 2) ^ 2
abbrev vertices (k : ℕ) := (k + 2) ^ 2
abbrev firstRemote (k : ℕ) := 2 * k + 3

def eta (k : ℕ) : ℚ := 1 / ((k : ℚ) + 2)
def observed (k : ℕ) : ℚ := 1 - eta k ^ 2 / 2
def weak (k : ℕ) : ℚ := 1 - eta k ^ 2 / 4
def coupling (k : ℕ) : ℚ := eta k / 2

def cycleForm (N : ℕ) : BilinForm ℚ (Cycle N) :=
  ∑ i : Fin N, BilinForm.linMulLin (LinearMap.proj i) (LinearMap.proj i)

@[simp] theorem cycleForm_apply {N : ℕ} (x y : Cycle N) :
    cycleForm N x y = ∑ i : Fin N, x i * y i := by
  simp [cycleForm, LinearMap.sum_apply]

def channelForm (N : ℕ) : BilinForm ℚ (Channels N) := productForm (cycleForm N) (cycleForm N)

private theorem cycleForm_nonneg {N : ℕ} (x : Cycle N) : 0 ≤ cycleForm N x x := by
  rw [cycleForm_apply]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

private theorem cycleForm_metric (N : ℕ) : IsMetric (cycleForm N) := by
  refine ⟨⟨fun x y => by simp only [cycleForm_apply, mul_comm]⟩, ?_⟩
  intro x hx
  have existsNonzero : ∃ i : Fin N, x i ≠ 0 := by
    by_contra! vanishes
    exact hx (funext vanishes)
  obtain ⟨i, hi⟩ := existsNonzero
  rw [cycleForm_apply]
  exact (mul_self_pos.mpr hi).trans_le (single_le_sum (fun _ _ => mul_self_nonneg _) (mem_univ i))

theorem channelForm_metric (N : ℕ) : IsMetric (channelForm N) := by
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · rw [channelForm, productForm_apply, productForm_apply,
      (cycleForm_metric N).symm.eq x.1 y.1, (cycleForm_metric N).symm.eq x.2 y.2]
  · rintro ⟨u, v⟩ hn
    change 0 < cycleForm N u u + cycleForm N v v
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => hn (Prod.ext hu hv)
      exact add_pos_of_nonneg_of_pos (cycleForm_nonneg u) ((cycleForm_metric N).pos v hv)
    · exact add_pos_of_pos_of_nonneg ((cycleForm_metric N).pos u hu) (cycleForm_nonneg v)

def permutationMap {N : ℕ} (p : Equiv.Perm (Fin N)) : Cycle N →ₗ[ℚ] Cycle N :=
  LinearMap.pi fun i => LinearMap.proj (p i)

@[simp] theorem permutationMap_apply {N : ℕ} (p : Equiv.Perm (Fin N)) (x : Cycle N) (i : Fin N) :
    permutationMap p x i = x (p i) := rfl

theorem permutation_preserves {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Preserves (cycleForm N) (permutationMap p) := by
  intro x y
  simp only [cycleForm_apply, permutationMap_apply]
  exact Equiv.sum_comp p fun i => x i * y i

def cycleReturn (N : ℕ) (a : ℚ) : Cycle N →ₗ[ℚ] Cycle N := a • permutationMap (finRotate N)

def cycleDefect (N : ℕ) (a : ℚ) : Cycle N →ₗ[ℚ] Cycle N := LinearMap.id - cycleReturn N a

@[simp] theorem cycleDefect_apply {N : ℕ} (a : ℚ) (x : Cycle N) (i : Fin N) :
    cycleDefect N a x i = x i - a * x (finRotate N i) := rfl

theorem cycle_return_energy {N : ℕ} (a : ℚ) (x : Cycle N) :
    cycleForm N (cycleReturn N a x) (cycleReturn N a x) = a ^ 2 * cycleForm N x x := by
  simp only [cycleForm_apply, mul_sum]
  calc
    _ = ∑ i : Fin N, a ^ 2 * (x (finRotate N i) * x (finRotate N i)) := by
      apply sum_congr rfl
      intro i _
      change (a * x (finRotate N i)) * (a * x (finRotate N i)) = _
      ring
    _ = _ := Equiv.sum_comp (finRotate N) fun i => a ^ 2 * (x i * x i)

private theorem cycle_telescope {N : ℕ} [NeZero N] (a : ℚ) (x : Cycle N) (i : Fin N) (s : ℕ) :
    x i = (∑ j ∈ range s, a ^ j * cycleDefect N a x (i + (Nat.cast j : Fin N))) +
      a ^ s * x (i + (Nat.cast s : Fin N)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, pow_succ, cycleDefect_apply, finRotate_apply, Nat.cast_succ, add_assoc i]
    linear_combination ih

/-- The original cyclic defect has an exact finite geometric response at every row. -/
theorem cycle_response {N : ℕ} [NeZero N] (a : ℚ) (x : Cycle N) (i : Fin N) :
    (1 - a ^ N) * x i = ∑ j ∈ range N, a ^ j * cycleDefect N a x (i + (Nat.cast j : Fin N)) := by
  have eq := cycle_telescope a x i N
  rw [Fin.natCast_self, add_zero] at eq
  linear_combination eq

theorem cycle_response_zero {N : ℕ} [NeZero N] (a : ℚ) (x : Cycle N) :
    (1 - a ^ N) * x 0 = ∑ i : Fin N, a ^ i.val * cycleDefect N a x i := by
  rw [cycle_response]
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun j => a ^ j * cycleDefect N a x (Nat.cast j))]
  apply sum_congr rfl
  intro i _
  rw [Fin.natCast_eq_mk i.isLt]

theorem cycle_defect_bijective {N : ℕ} [NeZero N] {a : ℚ} (ha : 0 ≤ a) (h₁ : a < 1) :
    Function.Bijective (cycleDefect N a) := by
  have margin : 0 < 1 - a ^ N := sub_pos.mpr (pow_lt_one₀ ha h₁ (NeZero.ne N))
  have injective : Function.Injective (cycleDefect N a) := by
    intro x y equal
    funext i
    apply mul_left_cancel₀ margin.ne'
    rw [cycle_response, cycle_response, equal]
  exact ⟨injective, LinearMap.surjective_of_injective injective⟩

private theorem eta_pos (k : ℕ) : 0 < eta k := by unfold eta; positivity
private theorem eta_le_one (k : ℕ) : eta k ≤ 1 := by
  unfold eta
  rw [div_le_iff₀ (by positivity)]
  linarith [(show (0 : ℚ) ≤ k by positivity)]

private theorem observed_range (k : ℕ) : 0 < observed k ∧ observed k < 1 := by
  have hs := mul_nonneg (eta_pos k).le (sub_nonneg.mpr (eta_le_one k))
  unfold observed
  constructor <;> nlinarith [eta_le_one k, sq_pos_of_ne_zero (eta_pos k).ne']

private theorem weak_range (k : ℕ) : 0 < weak k ∧ weak k < 1 := by
  have hs := mul_nonneg (eta_pos k).le (sub_nonneg.mpr (eta_le_one k))
  unfold weak
  constructor <;> nlinarith [eta_le_one k, sq_pos_of_ne_zero (eta_pos k).ne']

private theorem observed_length (k : ℕ) : 1 - observed k = 1 / (length k : ℚ) := by
  push_cast [Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  unfold observed eta
  field_simp [show ((k : ℚ) + 2) ≠ 0 by positivity]
  ring

private theorem coupling_pos (k : ℕ) : 0 < coupling k := by
  unfold coupling
  exact div_pos (eta_pos k) (by norm_num)

private def remoteAmplitude (k : ℕ) : ℚ := 1 / ((k : ℚ) + 1)

/-- The observed forcing is supported on the last `(k+1)^2` vertices of the forward run. -/
def remoteResidual (k : ℕ) : Cycle (length k) := fun i =>
  if i.val ∈ Ico (firstRemote k) (vertices k) then remoteAmplitude k else 0

private theorem remote_count (k : ℕ) : (Ico (firstRemote k) (vertices k)).card = (k + 1) ^ 2 := by
  rw [Nat.card_Ico]
  have split : vertices k = firstRemote k + (k + 1) ^ 2 := by ring
  omega

private theorem remote_filter (k : ℕ) :
    (range (length k)).filter (fun j => j ∈ Ico (firstRemote k) (vertices k)) =
      Ico (firstRemote k) (vertices k) := by
  ext j
  simp only [mem_filter, mem_Ico, mem_range]
  have : length k = 2 * vertices k := rfl
  omega

theorem remote_residual_unit (k : ℕ) :
    cycleForm (length k) (remoteResidual k) (remoteResidual k) = 1 := by
  simp only [cycleForm_apply, remoteResidual, apply_ite₂ (· * ·), mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    if j ∈ Ico (firstRemote k) (vertices k) then remoteAmplitude k * remoteAmplitude k else 0)]
  rw [← sum_filter, remote_filter, sum_const, remote_count, nsmul_eq_mul]
  push_cast
  unfold remoteAmplitude
  field_simp

private theorem remote_response_sum (k : ℕ) :
    (∑ j : Fin (length k), observed k ^ j.val * remoteResidual k j) =
      remoteAmplitude k * ∑ j ∈ Ico (firstRemote k) (vertices k), observed k ^ j := by
  simp only [remoteResidual, mul_ite, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j ∈ Ico (firstRemote k) (vertices k)
    then observed k ^ j * remoteAmplitude k else 0), ← sum_filter, remote_filter, mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem observed_power_lower (k j : ℕ) (hj : j < vertices k) : 1 / 2 < observed k ^ j := by
  have hL : 0 < (length k : ℚ) := by positivity
  have hj' : (2 : ℚ) * j < length k := by
    exact_mod_cast (show 2 * j < 2 * vertices k by omega)
  have hdiv : (j : ℚ) / length k < 1 / 2 := by
    rw [div_lt_iff₀ hL]
    linarith
  have h := one_add_mul_sub_le_pow (show (-1 : ℚ) ≤ observed k by linarith [(observed_range k).1]) j
  have eq : observed k - 1 = -(1 / (length k : ℚ)) := by linarith [observed_length k]
  rw [eq, mul_neg, mul_one_div] at h
  linarith

private theorem response_lower (k : ℕ) (x : Cycle (length k))
    (solves : cycleDefect (length k) (observed k) x = remoteResidual k) :
    1 / 8 < coupling k * x 0 := by
  have close := cycle_response_zero (observed k) x
  rw [solves, remote_response_sum] at close
  have lower : ((k + 1 : ℕ) : ℚ) ^ 2 * (1 / 2 : ℚ) <
      ∑ j ∈ Ico (firstRemote k) (vertices k), observed k ^ j := by
    have nonempty : (Ico (firstRemote k) (vertices k)).Nonempty := by
      refine ⟨firstRemote k, mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
      have split : vertices k = firstRemote k + (k + 1) ^ 2 := by ring
      have hp : 0 < (k + 1) ^ 2 := by positivity
      omega
    have strict := sum_lt_sum_of_nonempty nonempty
      (fun j hj => observed_power_lower k j (mem_Ico.mp hj).2)
    rwa [sum_const, remote_count, nsmul_eq_mul, Nat.cast_pow] at strict
  have margin : 0 < 1 - observed k ^ length k :=
    sub_pos.mpr (pow_lt_one₀ (observed_range k).1.le (observed_range k).2 (NeZero.ne _))
  have damped : 1 - observed k ^ length k ≤ 1 := by
    linarith [pow_nonneg (observed_range k).1.le (length k)]
  have amplitudePos : 0 < remoteAmplitude k := by unfold remoteAmplitude; positivity
  have scaled := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left lower amplitudePos) (coupling_pos k)
  rw [← close, ← mul_left_comm (1 - observed k ^ length k)] at scaled
  have step : 1 / 8 ≤ coupling k * (remoteAmplitude k * (((k + 1 : ℕ) : ℚ) ^ 2 * (1 / 2))) := by
    push_cast
    unfold coupling eta remoteAmplitude
    have k1 : (0 : ℚ) < k + 1 := by positivity
    have k2 : (0 : ℚ) < k + 2 := by positivity
    field_simp
    nlinarith [(show (0 : ℚ) ≤ k by positivity)]
  have strict := step.trans_lt scaled
  have targetPos : 0 < coupling k * x 0 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos margin.le h]
  exact strict.trans_le (mul_le_of_le_one_left targetPos.le damped)

private def rotationMap (N : ℕ) (a b : ℚ) : Channels N →ₗ[ℚ] Channels N :=
  let u := LinearMap.fst ℚ (Cycle N) (Cycle N)
  let v := LinearMap.snd ℚ (Cycle N) (Cycle N)
  (a • u + b • v).prod ((-b) • u + a • v)

/-- Each physical pair is rotated by the rational orthogonal three-four-five matrix. -/
def toModal (N : ℕ) : Channels N ≃ₗ[ℚ] Channels N :=
  LinearEquiv.ofLinear (rotationMap N (3 / 5) (4 / 5)) (rotationMap N (3 / 5) (-4 / 5))
    (by
      ext x <;>
        simp [rotationMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring)
    (by
      ext x <;>
        simp [rotationMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring)

@[simp] theorem toModal_apply {N : ℕ} (x : Channels N) (i : Fin N) :
    (toModal N x).1 i = (3 / 5 : ℚ) * x.1 i + (4 / 5 : ℚ) * x.2 i ∧
      (toModal N x).2 i = -(4 / 5 : ℚ) * x.1 i + (3 / 5 : ℚ) * x.2 i :=
  ⟨rfl, rfl⟩

theorem toModal_preserves {N : ℕ} (x y : Channels N) :
    channelForm N (toModal N x) (toModal N y) = channelForm N x y := by
  simp only [channelForm, productForm_apply, cycleForm_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [(toModal_apply x i).1, (toModal_apply x i).2, (toModal_apply y i).1, (toModal_apply y i).2]
  ring

private def modalDefect (N : ℕ) (e : ℚ) : Channels N →ₗ[ℚ] Channels N :=
  (cycleDefect N (1 - e ^ 2 / 2)).prodMap (cycleDefect N (1 - e ^ 2 / 4))

/-- The exact defect in the original physical coordinates with parameter `e`. -/
def defectAt (N : ℕ) (e : ℚ) : Channels N →ₗ[ℚ] Channels N :=
  (toModal N).symm.toLinearMap.comp ((modalDefect N e).comp (toModal N).toLinearMap)

def targetAt (N : ℕ) [NeZero N] (e : ℚ) : Channels N →ₗ[ℚ] ℚ :=
  (e / 2) • ((LinearMap.proj (0 : Fin N)).comp
    ((LinearMap.fst ℚ (Cycle N) (Cycle N)).comp (toModal N).toLinearMap))

abbrev defect (k : ℕ) := defectAt (length k) (eta k)
abbrev target (k : ℕ) := targetAt (length k) (eta k)

theorem defect_intertwines (N : ℕ) (e : ℚ) (x : Channels N) :
    toModal N (defectAt N e x) = modalDefect N e (toModal N x) := by
  simp [defectAt]

theorem observed_defect_intertwines (k : ℕ) (x : Channels (length k)) :
    (toModal (length k) (defect k x)).1 = cycleDefect (length k) (observed k) (toModal (length k) x).1 := by
  rw [defect_intertwines]
  rfl

theorem defect_bijective (k : ℕ) : Function.Bijective (defect k) := by
  have hq := cycle_defect_bijective (N := length k) (observed_range k).1.le (observed_range k).2
  have ht := cycle_defect_bijective (N := length k) (weak_range k).1.le (weak_range k).2
  exact (toModal (length k)).symm.bijective.comp
    ((hq.prodMap ht).comp (toModal (length k)).bijective)

/-- The finite-model endpoint is singular and has exactly zero target. -/
theorem singular_endpoint (k : ℕ) :
    (∃ x : Channels (length k), x ≠ 0 ∧ defectAt (length k) 0 x = 0) ∧
      ∀ x : Channels (length k), targetAt (length k) 0 x = 0 := by
  let y : Channels (length k) := (0, fun _ => 1)
  refine ⟨⟨(toModal (length k)).symm y, ?_, ?_⟩, ?_⟩
  · intro h
    have vanished := congrArg (fun x => (toModal (length k) x).2 0) h
    simp [y] at vanished
  · apply (toModal (length k)).injective
    rw [defect_intertwines, LinearEquiv.apply_symm_apply, map_zero]
    apply Prod.ext <;> funext i <;> simp [modalDefect, y]
  · simp [targetAt]

def owner {N : ℕ} (i : Fin N) : ℕ := min i.val i.rev.val

private def retainPrefix (N r : ℕ) : Cycle N →ₗ[ℚ] Cycle N :=
  LinearMap.pi fun i => if owner i < r then LinearMap.proj i else 0

/-- Retain both physical coordinates of both traveling ports on the first `r` vertices. -/
def prefixProjection (N r : ℕ) : Channels N →ₗ[ℚ] Channels N :=
  (retainPrefix N r).prodMap (retainPrefix N r)

def physicalResidual (k : ℕ) : Channels (length k) :=
  (toModal (length k)).symm (remoteResidual k, 0)

theorem physical_residual_pair (k : ℕ) (i : Fin (length k)) :
    (physicalResidual k).1 i = (3 / 5 : ℚ) * remoteResidual k i ∧
      (physicalResidual k).2 i = (4 / 5 : ℚ) * remoteResidual k i := by
  simp [physicalResidual, toModal, rotationMap, Pi.smul_apply, smul_eq_mul]
  ring

theorem physical_residual_unit (k : ℕ) :
    channelForm (length k) (physicalResidual k) (physicalResidual k) = 1 := by
  rw [← toModal_preserves]
  simp [physicalResidual, channelForm, -cycleForm_apply, remote_residual_unit]

private theorem physical_residual_outside (k r : ℕ) (hr : r ≤ firstRemote k) :
    prefixProjection (length k) r (physicalResidual k) = 0 := by
  have outside (i : Fin (length k)) (hi : owner i < r) : remoteResidual k i = 0 := by
    unfold remoteResidual
    rw [if_neg]
    intro inside
    obtain ⟨lower, upper⟩ := mem_Ico.mp inside
    have total : length k = 2 * vertices k := rfl
    simp only [owner, Fin.val_rev] at hi
    have hv := i.isLt
    omega
  apply Prod.ext <;> funext i <;>
    simp only [prefixProjection, retainPrefix, LinearMap.prodMap_apply, LinearMap.pi_apply, Prod.fst_zero,
      Prod.snd_zero, Pi.zero_apply] <;>
    split <;> rename_i hi
  · rw [LinearMap.proj_apply, (physical_residual_pair k i).1, outside i hi, mul_zero]
  · rfl
  · rw [LinearMap.proj_apply, (physical_residual_pair k i).2, outside i hi, mul_zero]
  · rfl

/-- For every prefix, a compatible unit original residual outside it refutes gain `1/8`
for every factor supported on the prefix. -/
theorem no_uniform_prefix (r : ℕ) :
    ∃ (k : ℕ) (x : Channels (length k)),
      defect k x = physicalResidual k ∧
        channelForm (length k) (defect k x) (defect k x) = 1 ∧
        prefixProjection (length k) r (defect k x) = 0 ∧
        1 / 8 < target k x ∧
        ¬ ∃ W, HasTail (channelForm (length k)) unitForm (defect k) (target k)
          (prefixProjection (length k) r) W ((1 / 8 : ℚ) ^ 2) := by
  obtain ⟨x, hx⟩ := (defect_bijective r).2 (physicalResidual r)
  have outside := physical_residual_outside r r (by unfold firstRemote; omega)
  have energy := physical_residual_unit r
  have solves : cycleDefect (length r) (observed r) (toModal (length r) x).1 = remoteResidual r := by
    rw [← observed_defect_intertwines, hx]
    simp [physicalResidual]
  have targetLower : 1 / 8 < target r x := response_lower r _ solves
  have invisible : prefixProjection (length r) r (defect r x) = 0 := by rw [hx]; exact outside
  refine ⟨r, x, hx, by rw [hx]; exact energy, invisible, targetLower, ?_⟩
  apply LocalResidualTarget.obstructed_by_invisible (x := x) invisible
  rw [hx, energy, mul_one, unitForm_apply, ← pow_two]
  exact pow_lt_pow_left₀ targetLower (by norm_num) (by decide)

private theorem observed_cycle_upper (k : ℕ) : observed k ^ length k ≤ 1 / 2 := by
  have hq := observed_range k
  have hL : 0 < (length k : ℚ) := by positivity
  have hinv : (observed k)⁻¹ - 1 = (1 - observed k) / observed k := by
    field_simp [hq.1.ne']
  have small : 1 / (length k : ℚ) ≤ (observed k)⁻¹ - 1 := by
    rw [← observed_length, hinv, le_div_iff₀ hq.1]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hq.2.le) hq.2.le
  have product := mul_le_mul_of_nonneg_left small hL.le
  have one : (length k : ℚ) * (1 / (length k : ℚ)) = 1 := by field_simp
  rw [one] at product
  have hInvNonneg : 0 ≤ (observed k)⁻¹ := inv_nonneg.mpr hq.1.le
  have bern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hInvNonneg) (length k)
  rw [inv_pow] at bern
  have reciprocal : 2 ≤ (observed k ^ length k)⁻¹ := by linarith
  calc
    observed k ^ length k = 1 / (observed k ^ length k)⁻¹ := by simp
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) reciprocal

private theorem coupling_bound (k : ℕ) : coupling k ^ 2 ≤ (1 - observed k ^ 2) / 3 := by
  have e2 : eta k ^ 2 ≤ 1 := pow_le_one₀ (eta_pos k).le (eta_le_one k)
  have slack := mul_nonneg (sq_nonneg (eta k)) (sub_nonneg.mpr e2)
  unfold coupling observed
  nlinarith

/-- Exact row on the modal residual, including the full-cycle feedback denominator. -/
def targetRow (k : ℕ) (i : Fin (length k)) : ℚ :=
  coupling k * observed k ^ i.val / (1 - observed k ^ length k)

private theorem target_row (k : ℕ) (x : Channels (length k)) :
    target k x = ∑ i : Fin (length k), targetRow k i * (toModal (length k) (defect k x)).1 i := by
  have margin : 0 < 1 - observed k ^ length k := by linarith [observed_cycle_upper k]
  have close := cycle_response_zero (observed k) (toModal (length k) x).1
  rw [← observed_defect_intertwines] at close
  apply mul_left_cancel₀ margin.ne'
  change _ * (coupling k * (toModal (length k) x).1 0) = _
  rw [mul_sum, ← mul_left_comm (coupling k), close, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold targetRow
  field_simp [margin.ne']

private theorem square_power_sum (q : ℚ) (N : ℕ) :
    (∑ i : Fin N, (q ^ i.val) ^ 2) * (1 - q ^ 2) = (1 - q ^ N) * (1 + q ^ N) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (q ^ j) ^ 2)]
  have congruent : (∑ i ∈ range N, (q ^ i) ^ 2) = ∑ i ∈ range N, (q ^ 2) ^ i := by
    apply sum_congr rfl
    intro i _
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [congruent, geom_sum_mul_neg, ← pow_mul, Nat.mul_comm, pow_mul]
  ring

/-- The row's squared norm is the report's exact rational gain formula. -/
theorem target_row_energy (k : ℕ) :
    (∑ i : Fin (length k), (targetRow k i) ^ 2) * ((1 - observed k ^ 2) * (1 - observed k ^ length k)) =
      coupling k ^ 2 * (1 + observed k ^ length k) := by
  have margin : 0 < 1 - observed k ^ length k := by linarith [observed_cycle_upper k]
  have rowSum : (∑ i : Fin (length k), (targetRow k i) ^ 2) =
      (coupling k ^ 2 / (1 - observed k ^ length k) ^ 2) * ∑ i : Fin (length k), (observed k ^ i.val) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold targetRow
    rw [div_pow, mul_pow]
    ring
  rw [rowSum]
  calc
    _ = (coupling k ^ 2 / (1 - observed k ^ length k)) *
        ((∑ i : Fin (length k), (observed k ^ i.val) ^ 2) * (1 - observed k ^ 2)) := by
      field_simp [margin.ne']
    _ = _ := by
      rw [square_power_sum]
      field_simp [margin.ne']

private theorem target_row_energy_le (k : ℕ) : (∑ i : Fin (length k), (targetRow k i) ^ 2) ≤ 1 := by
  have observedMargin : 0 < 1 - observed k ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (observed_range k).1.le (observed_range k).2 (by decide))
  have roundTripMargin : 0 < 1 - observed k ^ length k := by linarith [observed_cycle_upper k]
  have hR : 0 ≤ 1 + observed k ^ length k := by
    exact add_nonneg zero_le_one (pow_nonneg (observed_range k).1.le _)
  apply (mul_le_mul_iff_of_pos_right (mul_pos observedMargin roundTripMargin)).mp
  rw [target_row_energy, one_mul]
  calc
    _ ≤ ((1 - observed k ^ 2) / 3) * (1 + observed k ^ length k) :=
      mul_le_mul_of_nonneg_right (coupling_bound k) hR
    _ = (1 - observed k ^ 2) * ((1 + observed k ^ length k) / 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [observed_cycle_upper k]) observedMargin.le

/-- Every original residual has target gain at most one in the physical metric. -/
theorem full_target_gain (k : ℕ) (x : Channels (length k)) :
    unitForm (target k x) (target k x) ≤ channelForm (length k) (defect k x) (defect k x) := by
  let y := toModal (length k) (defect k x)
  have h := sum_mul_sq_le_sq_mul_sq univ (targetRow k) y.1
  have h1 := mul_le_mul_of_nonneg_right (target_row_energy_le k)
    (show 0 ≤ ∑ i : Fin (length k), y.1 i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
  rw [← toModal_preserves, unitForm_apply, ← pow_two, target_row]
  change (∑ i : Fin (length k), targetRow k i * y.1 i) ^ 2 ≤ channelForm (length k) y y
  refine h.trans (h1.trans ?_)
  simp only [channelForm, productForm_apply, cycleForm_apply, pow_two, one_mul]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_self_nonneg _)

/-- The row norm is attained on an original residual with zero weak component. -/
theorem target_row_attains (k : ℕ) :
    ∃ x : Channels (length k),
      target k x = (∑ i : Fin (length k), (targetRow k i) ^ 2) ∧
        channelForm (length k) (defect k x) (defect k x) =
          ∑ i : Fin (length k), (targetRow k i) ^ 2 := by
  obtain ⟨x, hx⟩ := (defect_bijective k).2 ((toModal (length k)).symm (targetRow k, 0))
  have hModal : toModal (length k) (defect k x) = (targetRow k, 0) := by rw [hx, LinearEquiv.apply_symm_apply]
  refine ⟨x, ?_, ?_⟩
  · rw [target_row, hModal]
    simp only [pow_two]
  · rw [← toModal_preserves, hModal]
    simp [channelForm, pow_two]

private theorem observed_margin_below (ε : ℚ) (positive : 0 < ε) : ∃ k, 1 - observed k < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt positive
  have hL : (k : ℚ) + 1 ≤ (length k : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (k : ℚ)]
  have h1 : 0 < (k : ℚ) + 1 := by positivity
  have sc := (one_div_le_one_div_of_le h1 hL).trans_lt hk
  exact ⟨k, by rwa [observed_length]⟩

/-- The observed induced contraction constants approach one along the same family. -/
theorem no_uniform_visible_margin (a : ℚ) (ha : 0 ≤ a) (h₁ : a < 1) :
    ∃ (k : ℕ) (x : Cycle (length k)),
      a ^ 2 * cycleForm (length k) x x <
        cycleForm (length k) (cycleReturn (length k) (observed k) x) (cycleReturn (length k) (observed k) x) := by
  obtain ⟨k, hk⟩ := observed_margin_below (1 - a) (sub_pos.mpr h₁)
  have below : a < observed k := by linarith
  let x : Cycle (length k) := fun _ => 1
  have energy : 0 < cycleForm (length k) x x := by
    simp only [cycleForm_apply, x, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    positivity
  exact ⟨k, x, by
    rw [cycle_return_energy]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ below ha (by decide)) energy⟩

/-- The defect also has arbitrarily small positive singular gap in the original metric. -/
theorem no_uniform_defect_gap (ε : ℚ) (positive : 0 < ε) :
    ∃ (k : ℕ) (x : Channels (length k)), 0 < channelForm (length k) x x ∧
      channelForm (length k) (defect k x) (defect k x) < ε ^ 2 * channelForm (length k) x x := by
  obtain ⟨k, hk⟩ := observed_margin_below ε positive
  have weakMargin : 1 - weak k = (1 - observed k) / 2 := by unfold weak observed; ring
  have weakSmall : 1 - weak k < ε := by linarith
  let y : Channels (length k) := (0, fun _ => 1)
  let x := (toModal (length k)).symm y
  have mode : toModal (length k) x = y := LinearEquiv.apply_symm_apply _ _
  have defectMode : toModal (length k) (defect k x) = (0, fun _ => 1 - weak k) := by
    rw [defect_intertwines, mode]
    apply Prod.ext <;> funext i <;> simp [modalDefect, y, weak]
  have stateEnergy : channelForm (length k) x x = (length k : ℚ) := by
    rw [← toModal_preserves, mode]
    simp [channelForm, y]
  have defectEnergy : channelForm (length k) (defect k x) (defect k x) =
      (1 - weak k) ^ 2 * (length k : ℚ) := by
    rw [← toModal_preserves, defectMode]
    simp [channelForm, pow_two]
    ring
  refine ⟨k, x, by rw [stateEnergy]; positivity, ?_⟩
  rw [defectEnergy, stateEnergy]
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ weakSmall (sub_nonneg.mpr (weak_range k).2.le) (by decide)) (by positivity)

/-- Gram-complement determinant of the full two-input root scattering block. -/
theorem root_gram_determinant (e : ℚ) :
    (1 - (e / 2) ^ 2) * (1 - (e / 2) ^ 2 - (1 - e ^ 2 / 2) ^ 2) -
        ((e / 2) * (1 - e ^ 2 / 2)) ^ 2 = e ^ 2 * (8 - 3 * e ^ 2) / 16 := by
  ring

private theorem root_pair_contractive (e a z : ℚ) (he : 0 ≤ e) (he₁ : e ≤ 1) :
    ((e / 2) * z) ^ 2 + ((1 - e ^ 2 / 2) * z + (e / 2) * a) ^ 2 ≤ a ^ 2 + z ^ 2 := by
  let c := e / 2
  let q := 1 - e ^ 2 / 2
  let d := 1 - c ^ 2
  have square : e ^ 2 ≤ 1 := pow_le_one₀ he he₁
  have rootDiag : 0 < d := by dsimp [d, c]; nlinarith
  have rootDet : 0 ≤ e ^ 2 * (8 - 3 * e ^ 2) / 16 :=
    div_nonneg (mul_nonneg (sq_nonneg e) (by linarith)) (by norm_num)
  have slack : d * (a ^ 2 + z ^ 2 - ((c * z) ^ 2 + (q * z + c * a) ^ 2)) =
      (d * a - c * q * z) ^ 2 + (e ^ 2 * (8 - 3 * e ^ 2) / 16) * z ^ 2 := by
    dsimp [d, c, q]
    ring
  have h := add_nonneg (sq_nonneg (d * a - c * q * z)) (mul_nonneg rootDet (sq_nonneg z))
  rw [← slack] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h rootDiag)

def channelPermutation {N : ℕ} (p : Equiv.Perm (Fin N)) : Channels N →ₗ[ℚ] Channels N :=
  (permutationMap p).prodMap (permutationMap p)

theorem channelPermutation_preserves {N : ℕ} (p : Equiv.Perm (Fin N)) :
    Preserves (channelForm N) (channelPermutation p) := by
  intro u v
  simp only [channelForm, productForm_apply, channelPermutation, LinearMap.prodMap_apply]
  rw [permutation_preserves p u.1 v.1, permutation_preserves p u.2 v.2]

/-- The seam takes an incoming port to the corresponding emitted port. The two endpoints
self-return and the interior seams exchange the adjacent columns. -/
def seamPermutation (N : ℕ) : Equiv.Perm (Fin N) := (finRotate N).trans Fin.revPerm

private theorem cycle_step_value {N : ℕ} (i : Fin N) : (finRotate N i).val = (i.val + 1) % N := by
  letI := i.neZero
  rw [finRotate_apply, Fin.val_add]
  change (i.val + (Nat.cast 1 : Fin N).val) % N = _
  rw [Fin.val_natCast, Nat.add_mod_mod]

theorem seam_is_path_local (n : ℕ) (i : Fin (2 * n)) :
    owner (seamPermutation (2 * n) i) ≤ owner i + 1 ∧
      owner i ≤ owner (seamPermutation (2 * n) i) + 1 := by
  have h := i.isLt
  simp only [owner, seamPermutation, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, cycle_step_value]
  by_cases next : i.val + 1 < 2 * n
  · rw [Nat.mod_eq_of_lt next]
    omega
  · have last : i.val + 1 = 2 * n := by omega
    rw [last, Nat.mod_self]
    omega

/-- Each forward seam of the path is present in the registered return. -/
theorem seam_connects_next_vertex (n j : ℕ) (hj : j + 1 < n) :
    let i : Fin (2 * n) := ⟨j, by omega⟩
    owner i = j ∧ owner (seamPermutation (2 * n) i) = j + 1 := by
  dsimp only
  simp only [owner, seamPermutation, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, cycle_step_value]
  rw [Nat.mod_eq_of_lt (show j + 1 < 2 * n by omega)]
  omega

private theorem channelPermutation_commutes {N : ℕ} (p : Equiv.Perm (Fin N)) (x : Channels N) :
    toModal N (channelPermutation p x) = channelPermutation p (toModal N x) := by
  apply Prod.ext <;> funext i <;> rfl

private def rootModal (N : ℕ) [NeZero N] (e : ℚ) : ℚ × Channels N →ₗ[ℚ] ℚ × Channels N :=
  let a := LinearMap.fst ℚ ℚ (Channels N)
  let x := LinearMap.snd ℚ ℚ (Channels N)
  let z := (LinearMap.fst ℚ (Cycle N) (Cycle N)).comp x
  let h := (LinearMap.snd ℚ (Cycle N) (Cycle N)).comp x
  let zAt (i : Fin N) := (LinearMap.proj i).comp z
  ((e / 2) • zAt 0).prod
    ((LinearMap.pi fun i => (1 - e ^ 2 / 2) • zAt i + (if i = 0 then (e / 2) • a else 0)).prod
      ((1 - e ^ 2 / 4) • h))

private theorem rootModal_observed {N : ℕ} [NeZero N] (e : ℚ) (x : ℚ × Channels N) (i : Fin N) :
    (rootModal N e x).2.1 i = (1 - e ^ 2 / 2) * x.2.1 i + (if i = 0 then (e / 2) * x.1 else 0) := by
  unfold rootModal
  simp only [LinearMap.prod_apply]
  split <;> simp_all

private theorem rootModal_contractive {N : ℕ} [NeZero N] (e : ℚ) (he : 0 ≤ e) (he₁ : e ≤ 1) :
    Contractive unitForm (channelForm N) (rootModal N e) := by
  intro x
  let q := 1 - e ^ 2 / 2
  let t := 1 - e ^ 2 / 4
  let c := e / 2
  let out := rootModal N e x
  have esq := pow_le_one₀ he he₁ (n := 2)
  have hq : 0 ≤ q ∧ q ≤ 1 := by dsimp [q]; constructor <;> linarith [sq_nonneg e]
  have ht : 0 ≤ t ∧ t ≤ 1 := by dsimp [t]; constructor <;> linarith [sq_nonneg e]
  have observedOutside : (∑ i ∈ (univ : Finset (Fin N)).erase 0, (out.2.1 i) ^ 2) ≤
      ∑ i ∈ (univ : Finset (Fin N)).erase 0, (x.2.1 i) ^ 2 := by
    apply sum_le_sum
    intro i hi
    have nonroot := (mem_erase.mp hi).1
    change ((rootModal N e x).2.1 i) ^ 2 ≤ _
    rw [rootModal_observed, if_neg nonroot, add_zero, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hq.1 hq.2)
  have weakEverywhere : (∑ i : Fin N, (out.2.2 i) ^ 2) ≤ ∑ i : Fin N, (x.2.2 i) ^ 2 := by
    apply sum_le_sum
    intro i _
    change (t * x.2.2 i) ^ 2 ≤ (x.2.2 i) ^ 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have rootObserved : out.2.1 0 = q * x.2.1 0 + c * x.1 := by
    simp [out, rootModal_observed, q, c]
  have rootTarget : out.1 = c * x.2.1 0 := rfl
  have root := root_pair_contractive e x.1 (x.2.1 0) he he₁
  change (c * x.2.1 0) ^ 2 + (q * x.2.1 0 + c * x.1) ^ 2 ≤ x.1 ^ 2 + x.2.1 0 ^ 2 at root
  change productForm unitForm (channelForm N) out out ≤ _
  simp only [productForm_apply, channelForm, unitForm_apply, cycleForm_apply, ← pow_two]
  rw [← sum_erase_add univ (fun i : Fin N => (out.2.1 i) ^ 2) (mem_univ 0),
    ← sum_erase_add univ (fun i : Fin N => (x.2.1 i) ^ 2) (mem_univ 0), rootTarget, rootObserved]
  linarith [root]

/-- The child reverses direction after applying its modal attenuations and the root block. -/
def scatteringAt (N : ℕ) [NeZero N] (e : ℚ) : ℚ × Channels N →ₗ[ℚ] ℚ × Channels N :=
  (LinearMap.id.prodMap (toModal N).symm.toLinearMap).comp
    ((LinearMap.id.prodMap (channelPermutation Fin.revPerm)).comp
      ((rootModal N e).comp (LinearMap.id.prodMap (toModal N).toLinearMap)))

theorem physical_scattering_passive (N : ℕ) [NeZero N] (e : ℚ) (he : 0 ≤ e) (he₁ : e ≤ 1) :
    Contractive unitForm (channelForm N) (scatteringAt N e) ∧
      Preserves (channelForm N) (channelPermutation (seamPermutation N)) := by
  refine ⟨?_, channelPermutation_preserves _⟩
  intro x
  have h := rootModal_contractive e he he₁ (x.1, toModal N x.2)
  simp only [productForm_apply, toModal_preserves] at h ⊢
  simp only [scatteringAt, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  rw [← toModal_preserves (N := N)]
  simp only [LinearEquiv.apply_symm_apply]
  rw [channelPermutation_preserves Fin.revPerm _ _]
  exact h

theorem physical_feedback_defect (N : ℕ) [NeZero N] (e : ℚ) :
    feedbackDefect (scatteringAt N e) (channelPermutation (seamPermutation N)) = defectAt N e := by
  apply LinearMap.ext
  intro x
  apply (toModal N).injective
  rw [defect_intertwines, PassiveFeedback.feedbackDefect_apply, map_sub, channelPermutation_commutes]
  simp only [scatteringAt, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  apply Prod.ext <;> funext i
  · change _ - (rootModal N e (0, toModal N x)).2.1 ((finRotate N i).rev.rev) = _
    rw [Fin.rev_rev, rootModal_observed]
    simp only [mul_zero, ite_self, add_zero]
    rfl
  · change _ - (1 - e ^ 2 / 4) * (toModal N x).2 ((finRotate N i).rev.rev) = _
    rw [Fin.rev_rev]
    rfl

theorem physical_feedback_target (N : ℕ) [NeZero N] (e : ℚ) (x : Channels N) :
    (scatteringAt N e (0, x)).1 = targetAt N e x := rfl

end ClosingMargin

end Max.BoundaryReturnRegressions

/-- info: 'Max.BoundaryReturnRegressions.nonnormal_passive_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.nonnormal_passive_return

/-- info: 'Max.BoundaryReturnRegressions.nonnormal_exact_gains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.nonnormal_exact_gains

/-- info: 'Max.BoundaryReturnRegressions.nonnormal_unit_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.nonnormal_unit_residual

/-- info: 'Max.BoundaryReturnRegressions.nonnormal_rejects_instantaneous_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.nonnormal_rejects_instantaneous_quotient

/-- info: 'Max.BoundaryReturnRegressions.nonnormal_two_step_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.nonnormal_two_step_certificate

/-- info: 'Max.BoundaryReturnRegressions.invisible_full_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.invisible_full_trace

/-- info: 'Max.BoundaryReturnRegressions.weighted_selector_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.weighted_selector_sharp

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.cycle_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.cycle_response

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_prefix

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_visible_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_visible_margin

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_defect_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.no_uniform_defect_gap

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.singular_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.singular_endpoint

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.full_target_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.full_target_gain

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.target_row_attains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.target_row_attains

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.seam_connects_next_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.seam_connects_next_vertex

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.physical_scattering_passive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.physical_scattering_passive

/-- info: 'Max.BoundaryReturnRegressions.ClosingMargin.physical_feedback_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoundaryReturnRegressions.ClosingMargin.physical_feedback_defect
