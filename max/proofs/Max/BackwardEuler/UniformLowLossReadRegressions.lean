import Max.BackwardEuler.UniformLowLossRead
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Controls for low-loss observability on finite-dimensional families

The first family has a uniform linear spectral envelope and unbounded sharp multiplier.
In the second, distinct, individually weak modes have unit aggregate low read weight.
Further controls restrict inputs by a selector and a norm-capped affine commitment. Each construction specifies
diagonal algebraic data directly.
-/

namespace Max.UniformLowLossReadRegressions

open Max.UniformLowLossRead
open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- The modes have eigenvalues `4⁻ⁱ` and read coefficients `2⁻ⁱ`, starting at `i = 0`. -/
def geometric (n : ℕ) : Diagonal where
  dim := n
  eigen i := (1 / 4 : ℝ) ^ i.val
  row i := (1 / 2 : ℝ) ^ i.val
  eigen_nonneg _ := by positivity
  eigen_le_one _ := pow_le_one₀ (by norm_num) (by norm_num)
  kernel i h := False.elim ((by positivity : 0 < (1 / 4 : ℝ) ^ i.val).ne' h)

private theorem geometric_mass_mode (i : ℕ) : ((1 / 2 : ℝ) ^ i) ^ 2 = (1 / 4 : ℝ) ^ i := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-- A clipped geometric series telescopes even when the threshold falls between eigenvalues. -/
theorem geometric_linear_envelope (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (geometric n).lowWeight t ≤ (4 / 3) * t := by
  let q (i : ℕ) := (1 / 4 : ℝ) ^ i
  let p (i : ℕ) := min t (q i)
  have inner (i : Fin n) :
      ((geometric n).low t (geometric n).row i) ^ 2 = if q i.val ≤ t then q i.val else 0 := by
    have pos : 0 < q i.val := by dsimp [q]; positivity
    change (if 0 < q i.val ∧ q i.val ≤ t then (1 / 2 : ℝ) ^ i.val else 0) ^ 2 = _
    simp only [pos, true_and]
    by_cases h : q i.val ≤ t
    · rw [if_pos h, if_pos h]
      exact geometric_mass_mode _
    · rw [if_neg h, if_neg h]
      norm_num
  have step (i : ℕ) : (if q i ≤ t then q i else 0) ≤ (4 / 3) * (p i - p (i + 1)) := by
    have pos : 0 ≤ q i := by dsimp [q]; positivity
    have next : q (i + 1) = q i / 4 := by simp [q, pow_succ, div_eq_mul_inv, mul_comm]
    have dec : q (i + 1) ≤ q i := by rw [next]; linarith
    by_cases h : q i ≤ t
    · simp only [if_pos h, p, min_eq_right h, min_eq_right (dec.trans h), next]
      linarith
    · simp only [if_neg h]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (min_le_min_left t dec))
  calc
    _ = ∑ i : Fin n, if q i.val ≤ t then q i.val else 0 := Finset.sum_congr rfl fun i _ => inner i
    _ = ∑ i ∈ Finset.range n, if q i ≤ t then q i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if q i ≤ t then q i else 0) n
    _ ≤ ∑ i ∈ Finset.range n, (4 / 3) * (p i - p (i + 1)) := Finset.sum_le_sum fun i _ => step i
    _ = (4 / 3) * (p 0 - p n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      have h0 : p 0 ≤ t := min_le_left _ _
      have hn : 0 ≤ p n := le_min ht (by dsimp [q]; positivity)
      linarith

theorem geometric_sharp (n : ℕ) : (geometric n).sharpSq = (n : ℝ) := by
  change (∑ i : Fin n, ((1 / 2 : ℝ) ^ i.val) ^ 2 / (1 / 4 : ℝ) ^ i.val) = n
  simp only [geometric_mass_mode, div_self (pow_ne_zero _ (by norm_num : (1 / 4 : ℝ) ≠ 0))]
  simp

private theorem geometric_row_bound (n : ℕ) : mass (geometric n).row ≤ (2 : ℝ) ^ 2 := by
  have full : (geometric n).low 1 (geometric n).row = (geometric n).row := by
    funext i
    exact if_pos ⟨by change 0 < (1 / 4 : ℝ) ^ i.val; positivity, (geometric n).eigen_le_one i⟩
  have bound := geometric_linear_envelope n (t := 1) (by norm_num)
  unfold Diagonal.lowWeight at bound
  rw [full] at bound
  linarith

/-- A common small-loss tolerance at every positive norm radius coexists with arbitrarily
large least squared multipliers. The signed read can attain each finite-dimensional optimum. -/
theorem geometric_separation {R : ℝ} (hR : 0 < R) :
    UniformRead geometric R ∧
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n v, (geometric n).read v ^ 2 ≤ C * (geometric n).loss v := by
  constructor
  · apply (uniformRead_iff_lowWeight hR (by norm_num : 0 ≤ (2 : ℝ)) geometric_row_bound).mpr
    intro ε hε
    let t := min 1 (ε / 2)
    have ht : 0 < t := lt_min (by norm_num) (half_pos hε)
    refine ⟨t, ht, min_le_left _ _, fun n => (geometric_linear_envelope n ht.le).trans_lt ?_⟩
    have : t ≤ ε / 2 := min_le_right _ _
    linarith
  · rintro ⟨C, hC, law⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have bound := ((geometric n).sharpSq_iff hC).mp (law n)
    rw [geometric_sharp] at bound
    exact hn.not_ge bound

/-- Scale the inverse-weighted read row so its mass stays below one for every dimension. -/
def geometricWitness (n : ℕ) : Fin n → ℝ := fun i => (1 / 2 : ℝ) ^ n * 2 ^ i.val

private theorem geometricWitness_sq (n : ℕ) (i : Fin n) :
    geometricWitness n i ^ 2 = (1 / 4 : ℝ) ^ n * 4 ^ i.val := by
  rw [geometricWitness, mul_pow, geometric_mass_mode]
  congr 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]

private theorem quarter_cancel (n : ℕ) : (1 / 4 : ℝ) ^ n * 4 ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- Exact norm, signed read and loss of the bounded geometric extremizers. -/
theorem geometricWitness_exact (n : ℕ) :
    mass (geometricWitness n) = (1 - (1 / 4 : ℝ) ^ n) / 3 ∧
    (geometric n).read (geometricWitness n) = (n : ℝ) * (1 / 2 : ℝ) ^ n ∧
    (geometric n).loss (geometricWitness n) = (n : ℝ) * (1 / 4 : ℝ) ^ n := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mass
    simp_rw [geometricWitness_sq]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (4 : ℝ) ^ i) n]
    have h := congrArg (fun x : ℝ => (1 / 4 : ℝ) ^ n * x) (geom_sum_mul (4 : ℝ) n)
    nlinarith only [h, quarter_cancel n]
  · calc
      _ = ∑ _i : Fin n, (1 / 2 : ℝ) ^ n := by
        unfold Diagonal.read pair
        apply Finset.sum_congr rfl
        intro i _
        change (1 / 2 : ℝ) ^ i.val * ((1 / 2 : ℝ) ^ n * 2 ^ i.val) = _
        rw [mul_left_comm, ← mul_pow]
        norm_num
      _ = _ := by simp [nsmul_eq_mul]
  · calc
      _ = ∑ _i : Fin n, (1 / 4 : ℝ) ^ n := by
        apply Finset.sum_congr rfl
        intro i _
        change (1 / 4 : ℝ) ^ i.val * geometricWitness n i ^ 2 = _
        rw [geometricWitness_sq, mul_left_comm, quarter_cancel, mul_one]
      _ = _ := by simp [nsmul_eq_mul]

theorem geometricWitness_bounded (n : ℕ) : mass (geometricWitness n) ≤ 1 := by
  rw [(geometricWitness_exact n).1]
  have h : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

theorem geometricWitness_loss_tends_zero :
    Filter.Tendsto (fun n => (geometric n).loss (geometricWitness n)) Filter.atTop (nhds 0) := by
  simpa only [fun n => (geometricWitness_exact n).2.2] using
    (tendsto_self_mul_const_pow_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num))

/-- The logarithm in the critical modulus is attained up to an absolute factor along
bounded inputs whose loss tends to zero. -/
theorem geometric_log_lower (n : ℕ) (hn : 0 < n) :
    (geometric n).loss (geometricWitness n) *
        Real.log (1 + 1 / (geometric n).loss (geometricWitness n)) ≤
      2 * Real.log 4 * (geometric n).read (geometricWitness n) ^ 2 := by
  let δ := (geometric n).loss (geometricWitness n)
  obtain ⟨_, hr, hl⟩ := geometricWitness_exact n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < δ := by dsimp [δ]; rw [hl]; positivity
  have hcancel : (4 : ℝ) ^ n * δ = n := by
    dsimp [δ]
    rw [hl]
    calc
      _ = (n : ℝ) * ((1 / 4 : ℝ) ^ n * 4 ^ n) := by ring
      _ = _ := by rw [quarter_cancel, mul_one]
  have harg : 1 + 1 / δ ≤ (4 : ℝ) ^ (n + 1) := by
    have hrec := (div_le_iff₀ hδ).mpr (hn'.trans_eq hcancel.symm)
    rw [pow_succ]
    linarith only [hrec, one_le_pow₀ (n := n) (by norm_num : (1 : ℝ) ≤ 4)]
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_pow, Nat.cast_add_one] at hlog
  have hs : (geometric n).read (geometricWitness n) ^ 2 = (n : ℝ) * δ := by
    dsimp [δ]
    rw [hr, hl, mul_pow, geometric_mass_mode]
    ring
  rw [hs]
  change δ * Real.log (1 + 1 / δ) ≤ _
  have hz := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have nc : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have hh := hlog.trans (mul_le_mul_of_nonneg_right nc hz)
  calc
    _ ≤ δ * ((2 * n) * Real.log 4) := mul_le_mul_of_nonneg_left hh hδ.le
    _ = _ := by ring

private def count (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem count_pos (n : ℕ) : 0 < count n := by dsimp [count]; positivity

private theorem inv_count_le_one (n : ℕ) : 1 / count n ≤ 1 := by
  apply div_le_one_of_le₀ _ (count_pos n).le
  dsimp [count]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Distinct loss eigenvalues between one half and one times the reciprocal dimension. -/
private def crowdEigen (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (count n + i.val + 1) / (2 * count n ^ 2)

private theorem crowd_bounds (n : ℕ) (i : Fin (n + 1)) :
    0 < crowdEigen n i ∧ 1 / count n ≤ 2 * crowdEigen n i ∧ crowdEigen n i ≤ 1 / count n := by
  have hN := count_pos n
  have hi : (i.val : ℝ) + 1 ≤ count n := by
    unfold count
    exact_mod_cast i.isLt
  have h := Nat.cast_nonneg (α := ℝ) i.val
  unfold crowdEigen
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right hi hN.le]

/-- Equal read weight on every coordinate, with a simple spectrum. -/
def crowded (n : ℕ) : Diagonal where
  dim := n + 1
  eigen := crowdEigen n
  row _ := 1 / Real.sqrt (count n)
  eigen_nonneg i := (crowd_bounds n i).1.le
  eigen_le_one i := (crowd_bounds n i).2.2.trans (inv_count_le_one n)
  kernel i h := False.elim ((crowd_bounds n i).1.ne' h)

theorem crowded_simple_spectrum (n : ℕ) : Function.Injective (crowded n).eigen := by
  intro i j hij
  change (count n + i.val + 1) / (2 * count n ^ 2) =
    (count n + j.val + 1) / (2 * count n ^ 2) at hij
  have hn := count_pos n
  field_simp at hij
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) (by linarith)

private theorem crowded_row_sq (n : ℕ) (i : Fin (n + 1)) :
    (crowded n).row i ^ 2 = 1 / count n := by
  simp [crowded, Real.sq_sqrt (count_pos n).le]

/-- Every individual normalized eigenmode satisfies a common square-root read estimate. -/
theorem crowded_modewise (n : ℕ) (i : Fin (n + 1)) :
    (crowded n).row i ^ 2 ≤ 2 * (crowded n).eigen i := by
  rw [crowded_row_sq]
  exact (crowd_bounds n i).2.1

theorem crowded_mass (n : ℕ) : mass (crowded n).row = 1 := by
  unfold mass
  simp_rw [crowded_row_sq]
  change (∑ _i : Fin (n + 1), 1 / ((n : ℝ) + 1)) = 1
  simp [nsmul_eq_mul, (show (n : ℝ) + 1 ≠ 0 from (count_pos n).ne')]

theorem crowded_weight {n : ℕ} {t : ℝ} (ht : 1 / ((n : ℝ) + 1) ≤ t) :
    (crowded n).lowWeight t = 1 := by
  have full : (crowded n).low t (crowded n).row = (crowded n).row := by
    funext i
    exact if_pos ⟨(crowd_bounds n i).1, (crowd_bounds n i).2.2.trans ht⟩
  simpa [Diagonal.lowWeight, full] using crowded_mass n

/-- The unit input equal to the read row has unit read and positive loss at most
the reciprocal dimension. -/
theorem crowded_bad_input (n : ℕ) :
    mass (crowded n).row = 1 ∧ (crowded n).read (crowded n).row = 1 ∧
      0 < (crowded n).loss (crowded n).row ∧
      (crowded n).loss (crowded n).row ≤ 1 / ((n : ℝ) + 1) := by
  have hr : (crowded n).read (crowded n).row = 1 := by
    simpa [Diagonal.read, pair, mass, pow_two] using crowded_mass n
  refine ⟨crowded_mass n, hr, lt_of_le_of_ne ((crowded n).loss_nonneg _) ?_, ?_⟩
  · intro eq
    have := (crowded n).read_eq_zero_of_loss_eq_zero _ eq.symm
    linarith
  · calc
      _ ≤ ∑ i, (1 / count n) * (crowded n).row i ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (crowd_bounds n i).2.2 (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; change _ * mass _ = _; rw [crowded_mass, mul_one]; rfl

theorem crowded_fails {R : ℝ} (hR : 0 < R) : ¬ SequentialRead crowded R := by
  intro H
  obtain ⟨t, ht, _, tail⟩ := H.uniformLowWeight hR 1 (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  have bad := crowded_weight (n := n) hn.le
  exact (tail n).ne bad

/-- One visible slow direction and a fast direction whose amplitude gates admission. -/
def gated (n : ℕ) : Diagonal where
  dim := 2
  eigen i := if i = 0 then 1 / count n else 1
  row i := if i = 0 then 1 else 0
  eigen_nonneg i := by split <;> first | exact div_nonneg (by norm_num) (count_pos n).le | norm_num
  eigen_le_one i := by split <;> first | exact inv_count_le_one n | rfl
  kernel i h := by
    split at h
    · exact False.elim ((div_pos (by norm_num) (count_pos n)).ne' h)
    · simp at h

def admitted (v : Fin 2 → ℝ) : Prop := |v 0| ≤ |v 1|

private theorem gated_read (n : ℕ) (v : Fin 2 → ℝ) : (gated n).read v = v 0 := by
  simp [Diagonal.read, pair, gated]

private theorem gated_loss (n : ℕ) (v : Fin 2 → ℝ) :
    (gated n).loss v = (1 / count n) * v 0 ^ 2 + v 1 ^ 2 := by
  change (∑ i : Fin 2, (if i = 0 then 1 / count n else 1) * v i ^ 2) = _
  rw [Fin.sum_univ_two]
  simp

/-- The selector gives one squared multiplier on every admitted input. -/
theorem gated_admitted (n : ℕ) (v : Fin 2 → ℝ) (ok : admitted v) :
    (gated n).read v ^ 2 ≤ (gated n).loss v := by
  rw [gated_read, gated_loss]
  exact (sq_le_sq.mpr ok).trans
    (le_add_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) (count_pos n).le) (sq_nonneg _)))

/-- The excluded unit witness has constant signed read at vanishing loss. -/
theorem gated_excluded (n : ℕ) :
    ¬ admitted (gated n).row ∧ mass (gated n).row = 1 ∧
      (gated n).read (gated n).row = 1 ∧
      (gated n).loss (gated n).row = 1 / ((n : ℝ) + 1) := by
  rw [gated_read, gated_loss]
  have hm : mass (gated n).row = 1 := by
    change (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) ^ 2) = _
    rw [Fin.sum_univ_two]
    norm_num
  exact ⟨by simp [admitted, gated], hm, rfl, by simp [gated, count]⟩

/-- Admitted inputs can carry nonzero read and arbitrarily small positive loss. -/
theorem gated_equal_input (n : ℕ) (a : ℝ) :
    admitted (fun _ => a) ∧ (gated n).read (fun _ => a) = a ∧
      (gated n).loss (fun _ => a) = (1 + 1 / ((n : ℝ) + 1)) * a ^ 2 := by
  simp [admitted, gated_read, gated_loss, count]
  ring

/-- This loss tolerance on admitted vectors is independent of the word and the norm cap. -/
theorem gated_uniform_selected {ε : ℝ} (hε : 0 < ε) (n : ℕ) (v : Fin 2 → ℝ)
    (ok : admitted v) (small : (gated n).loss v < ε ^ 2) : |(gated n).read v| < ε := by
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_lt' hε).mpr ((gated_admitted n v ok).trans_lt small)

/-- The unrestricted unit ball fails the very implication that the selector enforces. -/
theorem gated_unrestricted_failure : ¬ SequentialRead gated 1 := by
  intro h
  have small : Filter.Tendsto (fun n => (gated n).loss (gated n).row) Filter.atTop (nhds 0) := by
    simpa only [fun n => (gated_excluded n).2.2.2] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have lim := h (fun n => n) (fun n => (gated n).row)
    (fun n => by rw [(gated_excluded n).2.1]; norm_num) small
  have bad : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds lim
    (fun n => by rw [(gated_excluded n).2.2.1]; norm_num)
  norm_num at bad

/-- The second coordinate is a lossless anchor. The first is a visible weak direction. -/
def anchored (n : ℕ) : Diagonal where
  dim := 2
  eigen i := if i = 0 then 1 / ((n : ℝ) + 2) else 0
  row i := if i = 0 then 1 else 0
  eigen_nonneg i := by split <;> positivity
  eigen_le_one i := by
    split
    · apply div_le_one_of_le₀ _ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · norm_num
  kernel i h := by
    by_cases hi : i = 0
    · simp only [if_pos hi] at h
      exact False.elim ((by positivity : 0 < 1 / ((n : ℝ) + 2)).ne' h)
    · exact if_neg hi

def anchor (n : ℕ) : ℝ := Real.sqrt (1 - 1 / ((n : ℝ) + 2))

def committed (n : ℕ) (v : Fin 2 → ℝ) : Prop := v 1 = anchor n

private theorem anchor_sq (n : ℕ) : anchor n ^ 2 = 1 - 1 / ((n : ℝ) + 2) := by
  apply Real.sq_sqrt
  apply sub_nonneg.mpr
  apply div_le_one_of_le₀ _ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem anchored_read (n : ℕ) (v : Fin 2 → ℝ) : (anchored n).read v = v 0 := by
  simp [Diagonal.read, pair, anchored]

private theorem anchored_loss (n : ℕ) (v : Fin 2 → ℝ) :
    (anchored n).loss v = (1 / ((n : ℝ) + 2)) * v 0 ^ 2 := by
  change (∑ i : Fin 2, (if i = 0 then 1 / ((n : ℝ) + 2) else 0) * v i ^ 2) = _
  simp

/-- A strictly feasible affine commitment leaves squared amplitude at most the weak
eigenvalue. Its fourth-power read estimate is uniform on all capped inputs. -/
theorem committed_fourth_power (n : ℕ) (v : Fin 2 → ℝ) (ok : committed n v)
    (cap : mass v ≤ 1) : (anchored n).read v ^ 4 ≤ (anchored n).loss v := by
  change v 1 = anchor n at ok
  rw [mass, Fin.sum_univ_two, ok, anchor_sq] at cap
  rw [anchored_read, anchored_loss]
  have hslack : v 0 ^ 2 ≤ 1 / ((n : ℝ) + 2) := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hslack (sq_nonneg (v 0))]

theorem committed_uniform {ε : ℝ} (hε : 0 < ε) (n : ℕ) (v : Fin 2 → ℝ)
    (ok : committed n v) (cap : mass v ≤ 1) (small : (anchored n).loss v < ε ^ 4) :
    |(anchored n).read v| < ε := by
  by_contra! hbad
  have h := pow_le_pow_left₀ hε.le hbad 4
  rw [show |(anchored n).read v| ^ 4 = (anchored n).read v ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]] at h
  exact small.not_ge (h.trans (committed_fourth_power n v ok cap))

/-- With free coordinate `x`, this parametrizes the entire committed affine line. -/
def fiberInput (n : ℕ) (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then x else anchor n

private theorem fiberInput_data (n : ℕ) (x : ℝ) :
    committed n (fiberInput n x) ∧
      mass (fiberInput n x) = x ^ 2 + (1 - 1 / ((n : ℝ) + 2)) ∧
      (anchored n).read (fiberInput n x) = x ∧
      (anchored n).loss (fiberInput n x) = (1 / ((n : ℝ) + 2)) * x ^ 2 := by
  rw [mass, Fin.sum_univ_two, anchored_read, anchored_loss]
  simp [committed, fiberInput, anchor_sq]

/-- There is strict interior at every word. At the norm boundary there is a positive-loss
witness attaining the fourth-power estimate exactly. The same affine line contains a
constant-read adverse input outside the cap. -/
theorem committed_witnesses (n : ℕ) :
    let e := 1 / ((n : ℝ) + 2)
    let v := fiberInput n (Real.sqrt e)
    let u := fiberInput n 1
    committed n (fiberInput n 0) ∧ mass (fiberInput n 0) < 1 ∧
      committed n v ∧ mass v = 1 ∧ (anchored n).read v ^ 2 = e ∧
      (anchored n).loss v = e ^ 2 ∧ 0 < (anchored n).loss v ∧
      committed n u ∧ 1 < mass u ∧ (anchored n).read u = 1 ∧ (anchored n).loss u = e := by
  dsimp only
  let e := 1 / ((n : ℝ) + 2)
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨c0, m0, _, _⟩ := fiberInput_data n 0
  obtain ⟨cv, mv, rv, lv⟩ := fiberInput_data n (Real.sqrt e)
  obtain ⟨cu, mu, ru, lu⟩ := fiberInput_data n 1
  change mass (fiberInput n (Real.sqrt e)) = Real.sqrt e ^ 2 + (1 - e) at mv
  rw [Real.sq_sqrt he.le] at mv lv
  have hv : (anchored n).loss (fiberInput n (Real.sqrt e)) = e ^ 2 := by
    rw [lv]; ring
  refine ⟨c0, ?_, cv, by linarith, ?_, hv, ?_, cu, ?_, ru, ?_⟩
  · rw [m0]
    change (0 : ℝ) ^ 2 + (1 - e) < 1
    linarith
  · rw [rv, Real.sq_sqrt he.le]
  · rw [hv]
    exact sq_pos_of_pos he
  · rw [mu]
    change 1 < (1 : ℝ) ^ 2 + (1 - e)
    linarith
  · simpa using lu

end

end Max.UniformLowLossReadRegressions

/-- info: 'Max.UniformLowLossReadRegressions.geometric_linear_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.geometric_linear_envelope

/-- info: 'Max.UniformLowLossReadRegressions.geometric_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.geometric_separation

/-- info: 'Max.UniformLowLossReadRegressions.geometricWitness_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.geometricWitness_exact

/-- info: 'Max.UniformLowLossReadRegressions.geometricWitness_loss_tends_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.geometricWitness_loss_tends_zero

/-- info: 'Max.UniformLowLossReadRegressions.geometric_log_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.geometric_log_lower

/-- info: 'Max.UniformLowLossReadRegressions.crowded_simple_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.crowded_simple_spectrum

/-- info: 'Max.UniformLowLossReadRegressions.crowded_modewise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.crowded_modewise

/-- info: 'Max.UniformLowLossReadRegressions.crowded_bad_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.crowded_bad_input

/-- info: 'Max.UniformLowLossReadRegressions.crowded_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.crowded_fails

/-- info: 'Max.UniformLowLossReadRegressions.gated_uniform_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.gated_uniform_selected

/-- info: 'Max.UniformLowLossReadRegressions.gated_unrestricted_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.gated_unrestricted_failure

/-- info: 'Max.UniformLowLossReadRegressions.committed_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.committed_uniform

/-- info: 'Max.UniformLowLossReadRegressions.committed_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UniformLowLossReadRegressions.committed_witnesses
