import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# and discrete enclosures of infinite quadratic shear arms

A uniform positive lower bound on the diagonal suffices for a unique decaying
response and its weighted energy. For a quadratic diagonal, a discrete sum of
squares gives a bound at every site, including the shifted mixed boundary.

The original scalar reduction uses `h = 1/n`, unit core value and the sign-adjusted
positive arm. Decay selects the continuation. A finite zero terminal does
not satisfy this contract. Identifying the Fourier stencil with the PDE remains separate.
-/

namespace Navier.QuadraticShearReturn

open Filter Topology Set

noncomputable section

/-- Edge `i` uses the diagonal at site `i + 1` relative to the boundary. -/
def RecurrenceFor (d v : ℕ → ℝ) : Prop :=
  ∀ i, v i = d i * v (i + 1) + v (i + 2)

def ResponseFor (d v : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ RecurrenceFor d v ∧ Tendsto v atTop (𝓝 0)

section

variable {a : ℝ} {d v : ℕ → ℝ}

def flux (v : ℕ → ℝ) (i : ℕ) := v i * v (i + 1)

private theorem drop (hv : RecurrenceFor d v) (i : ℕ) :
    flux v i - flux v (i + 1) = d i * v (i + 1) ^ 2 := by
  unfold flux
  rw [hv i]
  ring

private theorem decreasing (ha : 0 < a) (hd : ∀ i, a ≤ d i) (hv : RecurrenceFor d v) :
    Antitone (flux v) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [← sub_nonneg, drop hv]
  exact mul_nonneg (ha.le.trans (hd i)) (sq_nonneg _)

private theorem flux_nonneg (ha : 0 < a) (hd : ∀ i, a ≤ d i) (hv : RecurrenceFor d v)
    (hl : Tendsto v atTop (𝓝 0)) (i : ℕ) : 0 ≤ flux v i := by
  have ht := hl.mul (hl.comp (tendsto_add_atTop_nat 1))
  rw [zero_mul] at ht
  exact (decreasing ha hd hv).le_of_tendsto ht i

private theorem finite_ratios (a : ℝ) (ha : 0 < a) (d : ℕ → ℝ) (hd : ∀ i, a ≤ d i)
    (m : ℕ) : ∃ r : ℕ → ℝ, (∀ i, r i ∈ Icc 0 a⁻¹) ∧
      ∀ i < m, (d i + r (i + 1)) * r i = 1 := by
  induction m generalizing d with
  | zero => exact ⟨fun _ => 0, fun _ => ⟨le_rfl, by positivity⟩, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, he⟩ := ih (fun i => d (i + 1)) (fun i => hd (i + 1))
    have hb := (hd 0).trans (le_add_of_nonneg_right (hr 0).1)
    have hp := ha.trans_le hb
    refine ⟨fun | 0 => (d 0 + r 0)⁻¹ | i + 1 => r i, ?_, ?_⟩
    · rintro (_ | i)
      · exact ⟨inv_nonneg.mpr hp.le, by simpa only [one_div] using one_div_le_one_div_of_le ha hb⟩
      · exact hr i
    · rintro (_ | i) hi
      · exact mul_inv_cancel₀ hp.ne'
      · exact he i (Nat.lt_of_succ_lt_succ hi)

/-- Compactness selects compatible ratios at every depth, without a truncation limit premise. -/
private theorem ratios (ha : 0 < a) (hd : ∀ i, a ≤ d i) :
    ∃ r : ℕ → ℝ, (∀ i, 0 ≤ r i) ∧ ∀ i, (d i + r (i + 1)) * r i = 1 := by
  let box := {r : ℕ → ℝ | ∀ i, r i ∈ Icc 0 a⁻¹}
  let cuts := fun m : ℕ => box ∩ {r : ℕ → ℝ | ∀ i < m, (d i + r (i + 1)) * r i = 1}
  have hc : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have closed (m : ℕ) : IsClosed (cuts m) := by
    apply hc.isClosed.inter
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed cuts
    (fun _ _ hr => ⟨hr.1, fun i hi => hr.2 i (Nat.lt_succ_of_lt hi)⟩)
    (fun m => finite_ratios a ha d hd m)
    (hc.of_isClosed_subset (closed 0) inter_subset_left) closed
  have hr' := mem_iInter.mp hr
  exact ⟨r, fun i => ((hr' 0).1 i).1, fun i => (hr' (i + 1)).2 i (Nat.lt_succ_self i)⟩

private theorem exists_positive_response (ha : 0 < a) (hd : ∀ i, a ≤ d i) :
    ∃ v, ResponseFor d v ∧ ∀ i, 0 < v i := by
  obtain ⟨r, hr, he⟩ := ratios ha hd
  let v : ℕ → ℝ := Nat.rec 1 (fun i x => r i * x)
  have step (i : ℕ) : v (i + 1) = r i * v i := rfl
  have hv : RecurrenceFor d v := by
    intro i
    rw [step (i + 1), ← add_mul, step i, ← mul_assoc, he i, one_mul]
  have hpos (i : ℕ) : 0 < v i := by
    induction i with
    | zero => exact zero_lt_one
    | succ i ih =>
      have hne : r i ≠ 0 := right_ne_zero_of_mul (by rw [he i]; exact one_ne_zero)
      exact mul_pos (lt_of_le_of_ne (hr i) hne.symm) ih
  have hp := tendsto_atTop_ciInf (decreasing ha hd hv)
    ⟨0, forall_mem_range.mpr fun i => (mul_pos (hpos i) (hpos (i + 1))).le⟩
  have hdiff := (hp.sub (hp.comp (tendsto_add_atTop_nat 1))).div_const a
  rw [sub_self, zero_div] at hdiff
  have hs : Tendsto (fun i => v (i + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun i => sq_nonneg _) ?_
    intro i
    change _ ≤ (flux v i - flux v (i + 1)) / a
    rw [drop hv, le_div_iff₀ ha, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  refine ⟨v, ⟨rfl, hv, (tendsto_add_atTop_iff_nat 1).mp ?_⟩, hpos⟩
  simpa only [Real.sqrt_sq (hpos _).le, Real.sqrt_zero] using hs.sqrt

/-- The flux of a difference vanishes both at the unit boundary and at infinity. -/
theorem unique_response_of_lower_bound (ha : 0 < a) (hd : ∀ i, a ≤ d i) :
    ∃! v, ResponseFor d v := by
  obtain ⟨v, hv, _⟩ := exists_positive_response ha hd
  refine ⟨v, hv, ?_⟩
  intro w hw
  let u := w - v
  have hu : RecurrenceFor d u := by
    intro i
    simp only [u, Pi.sub_apply]
    rw [hw.2.1 i, hv.2.1 i]
    ring
  have hz : u 0 = 0 := by simp [u, hw.1, hv.1]
  have hl : Tendsto u atTop (𝓝 0) := by
    change Tendsto (fun i => w i - v i) _ _
    simpa only [sub_zero] using hw.2.2.sub hv.2.2
  have hp (i : ℕ) : flux u i = 0 := le_antisymm
    ((decreasing ha hd hu (Nat.zero_le i)).trans (by simp [flux, hz])) (flux_nonneg ha hd hu hl i)
  funext i
  apply sub_eq_zero.mp
  change u i = 0
  cases i with
  | zero => exact hz
  | succ i =>
    have he := drop hu i
    rw [hp, hp, sub_self] at he
    have hpos := ha.trans_le (hd i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he.symm).resolve_left hpos.ne')

theorem positive_of_lower_bound (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (hv : ResponseFor d v) (i : ℕ) : 0 < v i := by
  obtain ⟨w, hw, hp⟩ := exists_positive_response ha hd
  rw [(unique_response_of_lower_bound ha hd).unique hv hw]
  exact hp i

/-- The telescoping flux accounts for all the weighted energy. -/
theorem weighted_energy_of_lower_bound (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (hv : ResponseFor d v) :
    HasSum (fun i => d i * v (i + 1) ^ 2) (v 1) := by
  have hn (i : ℕ) : 0 ≤ d i * v (i + 1) ^ 2 :=
    mul_nonneg (ha.le.trans (hd i)) (sq_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp_rw [← drop hv.2.1, Finset.sum_range_sub']
  have hl : Tendsto (flux v) atTop (𝓝 0) := by
    have ht := hv.2.2.mul (hv.2.2.comp (tendsto_add_atTop_nat 1))
    rw [zero_mul] at ht
    exact ht
  have h0 : flux v 0 = v 1 := by simp [flux, hv.1]
  rw [h0]
  simpa only [sub_zero] using (tendsto_const_nhds (x := v 1)).sub hl

theorem summable_sq_of_lower_bound (ha : 0 < a) (hd : ∀ i, a ≤ d i)
    (hv : ResponseFor d v) : Summable (fun i => v i ^ 2) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    ((weighted_energy_of_lower_bound ha hd hv).summable.div_const a)
  rw [le_div_iff₀ ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-! ## Quadratic diagonals at an arbitrary boundary -/

/-- The relative site `0` is physical site `k`. Its first diagonal is at `k + 1`. -/
def shiftedDiagonal (α β : ℝ) (k i : ℕ) : ℝ :=
  2 * α + 2 * β * (k + i + 1 : ℝ) ^ 2

variable {α β : ℝ} {k : ℕ}

theorem shiftedDiagonal_lower (α : ℝ) (hβ : 0 < β) (k i : ℕ) :
    2 * α ≤ shiftedDiagonal α β k i :=
  le_add_of_nonneg_right (by positivity)

theorem unique_shifted_response (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∃! v, ResponseFor (shiftedDiagonal α β k) v :=
  unique_response_of_lower_bound (by positivity) (shiftedDiagonal_lower α hβ k)

/-- Midpoint weighting of adjacent amplitudes makes consecutive errors cancel. -/
def defect (α β : ℝ) (k : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  v i ^ 2 - v (i + 1) ^ 2 - 2 * (α + β * (k + i : ℝ) * (k + i + 1 : ℝ)) * flux v i

def reserve (α β : ℝ) (k : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  β * v i ^ 2 + (2 * β * (k + i : ℝ) + β / α) * flux v i

theorem cancellation (hv : RecurrenceFor (shiftedDiagonal α β k) v) (i : ℕ) :
    defect α β k v i + defect α β k v (i + 1) =
      2 * β * (k + i + 1 : ℝ) * (flux v i - flux v (i + 1)) := by
  unfold defect flux
  push_cast
  have he := hv i
  unfold shiftedDiagonal at he
  linear_combination (v i + v (i + 2)) * he

/-- The reserve pays for the uncancelled term with a sum of squares to spare. -/
theorem reserve_drop (hα : 0 < α) (hv : RecurrenceFor (shiftedDiagonal α β k) v) (i : ℕ) :
    reserve α β k v i - reserve α β k v (i + 1) =
      2 * β * (k + i + 1 : ℝ) * (flux v i - flux v (i + 1)) +
      β * (v i - v (i + 1)) ^ 2 +
      (2 * β ^ 2 / α) * (k + i + 1 : ℝ) ^ 2 * v (i + 1) ^ 2 := by
  have he := drop hv i
  unfold reserve flux
  unfold flux shiftedDiagonal at he
  push_cast
  field_simp
  linear_combination β * he

private theorem increasing_excess (hα : 0 < α) (hβ : 0 < β)
    (hv : RecurrenceFor (shiftedDiagonal α β k) v) :
    Monotone (fun i => |defect α β k v i| - reserve α β k v i) := by
  apply monotone_nat_of_le_succ
  intro i
  have hp : 0 ≤ flux v i - flux v (i + 1) := by
    rw [drop hv]
    unfold shiftedDiagonal
    positivity
  have hsum : 0 ≤ defect α β k v i + defect α β k v (i + 1) := by
    rw [cancellation hv]
    positivity
  have pay : defect α β k v i + defect α β k v (i + 1) ≤
      reserve α β k v i - reserve α β k v (i + 1) := by
    rw [cancellation hv, reserve_drop hα hv]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have ht := abs_sub (defect α β k v i + defect α β k v (i + 1)) (defect α β k v (i + 1))
  rw [add_sub_cancel_right, abs_of_nonneg hsum] at ht
  linarith only [ht, pay]

/-- Bound the excess by a decaying sequence using the recurrence again at infinity.
No normalization or polynomially weighted decay hypothesis is needed here. -/
theorem quadratic_enclosure (hα : 0 < α) (hβ : 0 < β)
    (hv : RecurrenceFor (shiftedDiagonal α β k) v) (hl : Tendsto v atTop (𝓝 0)) (j : ℕ) :
    |defect α β k v j| ≤ reserve α β k v j := by
  have h₁ := hl.comp (tendsto_add_atTop_nat 1)
  have h₂ := hl.comp (tendsto_add_atTop_nat 2)
  have lim : Tendsto (fun i => |v i * v (i + 2) - v (i + 1) ^ 2| + 2 * β * flux v i)
      atTop (𝓝 0) := by
    simpa only [flux, Function.comp_apply, zero_mul, zero_pow (by decide : 2 ≠ 0), sub_zero,
      abs_zero, mul_zero, add_zero] using
      ((hl.mul h₂).sub (h₁.pow 2)).abs.add ((hl.mul h₁).const_mul (2 * β))
  apply sub_nonpos.mp
  apply ge_of_tendsto lim
  refine (eventually_ge_atTop j).mono fun i hi => (increasing_excess hα hβ hv hi).trans ?_
  have heq : defect α β k v i = v i * v (i + 2) - v (i + 1) ^ 2 +
      2 * β * (k + i + 1 : ℝ) * flux v i := by
    have he := hv i
    unfold shiftedDiagonal at he
    unfold defect flux
    linear_combination v i * he
  have hp := flux_nonneg (by positivity) (shiftedDiagonal_lower α hβ k) hv hl i
  have ht := abs_add_le (v i * v (i + 2) - v (i + 1) ^ 2)
    (2 * β * (k + i + 1 : ℝ) * flux v i)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * β * (k + i + 1 : ℝ) * flux v i)] at ht
  dsimp only
  rw [heq]
  unfold reserve
  linarith only [ht, show 0 ≤ β * v i ^ 2 by positivity,
    show 0 ≤ β / α * flux v i by positivity]

/-- The first ratio at a unit boundary placed at physical site `k`. -/
theorem shifted_enclosure (hα : 0 < α) (hβ : 0 < β)
    (hv : ResponseFor (shiftedDiagonal α β k) v) :
    |1 - v 1 ^ 2 - 2 * (α + β * k * (k + 1 : ℝ)) * v 1| ≤
      β + (2 * β * k + β / α) * v 1 := by
  simpa [defect, reserve, flux, hv.1] using quadratic_enclosure hα hβ hv.2.1 hv.2.2 0

/-! ## The first mixed channel with boundary at site one -/

variable {s c : ℝ}

private theorem site_one_diagonal (s c : ℝ) :
    shiftedDiagonal (s / (2 * c)) (1 / (2 * c)) 1 =
      fun i : ℕ => (s + (i + 2 : ℝ) ^ 2) / c := by
  funext i
  unfold shiftedDiagonal
  push_cast
  ring

theorem unique_site_one_response (hs : 0 < s) (hc : 0 < c) :
    ∃! V : ℕ → ℝ, V 0 = 1 ∧
      (∀ i : ℕ, V i = ((s + (i + 2 : ℝ) ^ 2) / c) * V (i + 1) + V (i + 2)) ∧
      Tendsto V atTop (𝓝 0) := by
  have hu := unique_shifted_response (by positivity : 0 < s / (2 * c))
    (by positivity : 0 < 1 / (2 * c)) 1
  rw [site_one_diagonal] at hu
  exact hu

theorem site_one_enclosure (hs : 0 < s) (hc : 0 < c)
    (hv : ResponseFor (fun i : ℕ => (s + (i + 2 : ℝ) ^ 2) / c) v) :
    |1 - v 1 ^ 2 - ((s + 2) / c) * v 1| ≤ 1 / (2 * c) + (1 / c + 1 / s) * v 1 := by
  rw [← site_one_diagonal] at hv
  have h := shifted_enclosure (by positivity) (by positivity) hv
  push_cast at h
  convert h using 2 <;> field_simp
  ring

end

/-! ## The original scalar response -/

/-- Edge `i` starts at site `i` and uses the diagonal at site `i + 1`. -/
def diagonal (h : ℝ) (i : ℕ) : ℝ := 2 * h + 2 * h ^ 3 * (i + 1 : ℝ) ^ 2

def Recurrence (h : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ i, v i = diagonal h i * v (i + 1) + v (i + 2)

def Response (h : ℝ) (v : ℕ → ℝ) : Prop :=
  v 0 = 1 ∧ Recurrence h v ∧ Tendsto v atTop (𝓝 0)

variable {h : ℝ} {v : ℕ → ℝ}

private theorem floor_le (hh : 0 < h) (i : ℕ) : 2 * h ≤ diagonal h i :=
  le_add_of_nonneg_right (by positivity)

theorem unique_response (hh : 0 < h) : ∃! v, Response h v :=
  unique_response_of_lower_bound (by positivity) (floor_le hh)

/-- This is the weak Fourier weight up to a constant factor. -/
theorem weighted_energy (hh : 0 < h) (hv : Response h v) :
    HasSum (fun i => diagonal h i * v (i + 1) ^ 2) (v 1) :=
  weighted_energy_of_lower_bound (by positivity) (floor_le hh) hv

private theorem boundary (hh : 0 < h) (hv : Response h v) :
    |1 - v 1 ^ 2 - 2 * h * v 1| ≤ h ^ 3 + h ^ 2 * v 1 := by
  have hd : diagonal h = shiftedDiagonal h (h ^ 3) 0 := by
    funext i
    simp [diagonal, shiftedDiagonal]
  have hv' : ResponseFor (diagonal h) v := hv
  rw [hd] at hv'
  have hr : h ^ 3 / h = h ^ 2 := by field_simp
  simpa [hr] using shifted_enclosure hh (by positivity) hv'

theorem first_ratio (hh : 0 < h) (hv : Response h v) :
    1 - h ≤ v 1 ∧ v 1 ≤ 1 - h + h ^ 2 := by
  have hp := positive_of_lower_bound (by positivity) (floor_le hh) hv 1
  obtain ⟨hl, hu⟩ := abs_le.mp (boundary hh hv)
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < v 1 + 1 + h + h ^ 2)
    linarith only [hu]
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < v 1 + 1 + h)
    linarith only [hl]

/-- The two-arm Schur value has a rational model of radius `1/(2n)`. -/
theorem centered_return {n : ℝ} (hn : 0 < n) (hv : Response n⁻¹ v) :
    |(1 + n * v 1) - (n + 1 / (2 * n))| ≤ 1 / (2 * n) := by
  obtain ⟨hl, hu⟩ := first_ratio (inv_pos.mpr hn) hv
  rw [abs_le]
  constructor
  · field_simp at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hl hn.le]
  · field_simp at hu ⊢
    linarith only [hu]

/-- The scalar Schur value, including both arms but only one copy of the real pair. -/
def schur (n : ℝ) (hn : 0 < n) : ℝ :=
  1 + n * (unique_response (inv_pos.mpr hn)).exists.choose 1

theorem schur_eq {n : ℝ} (hn : 0 < n) (hv : Response n⁻¹ v) :
    schur n hn = 1 + n * v 1 := by
  have hu := unique_response (inv_pos.mpr hn)
  unfold schur
  rw [hu.unique hu.exists.choose_spec hv]

private theorem normalized_recurrence {n : ℝ} (hn : 0 < n)
    (he : ∀ i : ℕ, (n ^ 2 + (i + 1 : ℝ) ^ 2) * v (i + 1) =
      n ^ 3 / 2 * (v i - v (i + 2))) : Recurrence n⁻¹ v := by
  intro i
  unfold diagonal
  field_simp
  linarith only [he i]

/-- The two signed Fourier equations with unit core value. Reflection reverses
the transport sign. Only the positive arm is demodulated by alternating signs. -/
theorem signed_arms {n : ℝ} (hn : 0 < n) (pos neg : ℕ → ℝ)
    (hp : pos 0 = 1) (hm : neg 0 = 1)
    (hpDecay : Tendsto pos atTop (𝓝 0)) (hmDecay : Tendsto neg atTop (𝓝 0))
    (hpEq : ∀ i : ℕ, (n ^ 2 + (i + 1 : ℝ) ^ 2) * pos (i + 1) +
      n ^ 3 / 2 * (pos i - pos (i + 2)) = 0)
    (hmEq : ∀ i : ℕ, (n ^ 2 + (i + 1 : ℝ) ^ 2) * neg (i + 1) +
      n ^ 3 / 2 * (neg (i + 2) - neg i) = 0) :
    1 + n / 2 * (neg 1 - pos 1) = schur n hn := by
  let u := fun i => (-1 : ℝ) ^ i * pos i
  have hp' : Response n⁻¹ u := by
    refine ⟨by simp [u, hp], normalized_recurrence hn ?_, ?_⟩
    · intro i
      simp only [u, pow_succ]
      linear_combination -(-1 : ℝ) ^ i * hpEq i
    · rw [tendsto_zero_iff_abs_tendsto_zero]
      simpa [u, Function.comp_def, abs_mul, abs_pow] using hpDecay.abs
  have hm' : Response n⁻¹ neg := by
    refine ⟨hm, normalized_recurrence hn ?_, hmDecay⟩
    intro i
    linarith only [hmEq i]
  have h1 := congrFun ((unique_response (inv_pos.mpr hn)).unique hp' hm') 1
  simp [u] at h1
  rw [schur_eq hn hm', ← h1]
  ring

theorem schur_radius {n : ℝ} (hn : 0 < n) :
    |schur n hn - (n + 1 / (2 * n))| ≤ 1 / (2 * n) :=
  centered_return hn (unique_response (inv_pos.mpr hn)).exists.choose_spec

/-- Opposite parity, opposite errors. One and two Dirichlet sites both lose
at least half the leading order for every `n ≥ 8`. -/
theorem zero_terminal_errors {n : ℝ} (hn : 8 ≤ n) :
    let d := diagonal n⁻¹
    let actual := schur n (by linarith)
    let one := 1 + n * (d 0)⁻¹
    let two := 1 + n * (d 0 + (d 1)⁻¹)⁻¹
    n / 2 ≤ one - actual ∧ n / 2 ≤ actual - two := by
  intro d actual one two
  have hn' : 0 < n := by linarith
  have hh : 0 < n⁻¹ := by positivity
  have hb : n⁻¹ ≤ 1 / 8 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn
  have hd (i : ℕ) : 0 < d i := (by positivity : 0 < 2 * n⁻¹).trans_le (floor_le hh i)
  have hsmall : d 0 ≤ 1 / 2 := by
    have hc := pow_le_pow_left₀ hh.le hb 3
    norm_num [d, diagonal]
    rw [← inv_pow]
    linarith only [hb, hc]
  have hbig (i : ℕ) (hi : d i ≤ 1 / 2) : 2 ≤ (d i)⁻¹ := by
    rw [← one_div, le_div_iff₀ (hd i)]
    linarith
  have hclose : |actual - (n + 1 / (2 * n))| ≤ 1 / (2 * n) := schur_radius hn'
  obtain ⟨hl, hu⟩ := abs_le.mp hclose
  have hu' : actual ≤ n + n⁻¹ := by
    rw [show 1 / (2 * n) = n⁻¹ / 2 by ring] at hu
    linarith
  constructor
  · unfold one
    linarith only [hn, hb, hu', mul_le_mul_of_nonneg_left (hbig 0 hsmall) hn'.le]
  · unfold two
    have ht : (d 0 + (d 1)⁻¹)⁻¹ ≤ 3 * n⁻¹ := by
      have hle := one_div_le_one_div_of_le (inv_pos.mpr (hd 1))
        (le_add_of_nonneg_left (hd 0).le)
      rw [one_div, one_div, inv_inv] at hle
      apply hle.trans
      have hc := pow_le_pow_left₀ hh.le hb 2
      norm_num [d, diagonal]
      rw [← inv_pow]
      linarith only [hh, mul_le_mul_of_nonneg_left hc hh.le]
    have ht' := mul_le_mul_of_nonneg_left ht hn'.le
    rw [mul_left_comm n 3, mul_inv_cancel₀ hn'.ne'] at ht'
    linarith only [hn, hl, ht']

end

end Navier.QuadraticShearReturn

/-- info: 'Navier.QuadraticShearReturn.unique_response_of_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.unique_response_of_lower_bound

/-- info: 'Navier.QuadraticShearReturn.weighted_energy_of_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.weighted_energy_of_lower_bound

/-- info: 'Navier.QuadraticShearReturn.summable_sq_of_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.summable_sq_of_lower_bound

/-- info: 'Navier.QuadraticShearReturn.quadratic_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.quadratic_enclosure

/-- info: 'Navier.QuadraticShearReturn.unique_site_one_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.unique_site_one_response

/-- info: 'Navier.QuadraticShearReturn.site_one_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.site_one_enclosure

/-- info: 'Navier.QuadraticShearReturn.unique_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.unique_response

/-- info: 'Navier.QuadraticShearReturn.weighted_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.weighted_energy

/-- info: 'Navier.QuadraticShearReturn.schur_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.schur_radius

/-- info: 'Navier.QuadraticShearReturn.zero_terminal_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.zero_terminal_errors

/-- info: 'Navier.QuadraticShearReturn.signed_arms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.QuadraticShearReturn.signed_arms
