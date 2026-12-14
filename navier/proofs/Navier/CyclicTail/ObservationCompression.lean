import Navier.CyclicTail.SignedObservation

/-!
# Compressing signed observations across quadrature times

Use the same synthesis map B at many nodes. Only its range needs a trial.
A reconstruction of the positive observations pays a squared residual.
Neither orthogonal columns nor an exact projection are needed.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false
noncomputable section

variable {H P N U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The retained coordinates carry the Gram metric of B. -/
def compressedTrial (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (X : U →L[ℝ] N) (u v : U) : ℝ :=
  a * ⟪B u, B v⟫_ℝ - ⟪Zp (B u) - Zm (X u), Zp (B v) - Zm (X v)⟫_ℝ -
    a * ⟪X u, X v⟫_ℝ

theorem compressedTrial_symm (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (X : U →L[ℝ] N) (u v : U) :
    compressedTrial a Zp Zm B X u v = compressedTrial a Zp Zm B X v u := by
  unfold compressedTrial
  rw [real_inner_comm (B u), real_inner_comm (X u), real_inner_comm (Zp (B u) - _)]

/-- A positive coordinate margin forces an injective positive synthesis.
The non-strict transfer has no such requirement. -/
theorem compressedTrial_injective {a : ℝ} {Zp : P →L[ℝ] H} {Zm : N →L[ℝ] H}
    {B : U →L[ℝ] P} {X : U →L[ℝ] N} (ha : 0 < a)
    (strict : ∀ u, u ≠ 0 → 0 < compressedTrial a Zp Zm B X u u) :
    Function.Injective B := by
  refine (injective_iff_map_eq_zero B).mpr fun u hu => ?_
  by_contra h
  have bad := strict u h
  simp only [compressedTrial, hu, real_inner_self_eq_norm_sq, norm_zero] at bad
  linarith only [bad, sq_nonneg ‖Zp 0 - Zm (X u)‖, mul_nonneg ha.le (sq_nonneg ‖X u‖)]

variable [CompleteSpace H] [CompleteSpace P] [CompleteSpace N]

/-- Completing the squares at an arbitrary reconstruction B u leaves
exactly the squared reconstruction error. -/
theorem compressed_observation_identity (a : ℝ) (Zp : P →L[ℝ] H) (Zm : N →L[ℝ] H)
    (B : U →L[ℝ] P) (X : U →L[ℝ] N) (x : H) (u : U) :
    a * (a * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 - ‖adjoint Zp x‖ ^ 2 +
      ‖adjoint Zp x - B u‖ ^ 2) =
      compressedTrial a Zp Zm B X u u + ‖a • x - (Zp (B u) - Zm (X u))‖ ^ 2 +
        a * ‖adjoint Zm x - X u‖ ^ 2 := by
  simp only [compressedTrial, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real (adjoint Zp x), norm_sub_sq_real (a • x),
    norm_sub_sq_real (adjoint Zm x), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_sub_right, adjoint_inner_left, adjoint_inner_left]
  ring

variable {a δ : ℝ} {Zp : P →L[ℝ] H} {Zm : N →L[ℝ] H}
    {B : U →L[ℝ] P} {X : U →L[ℝ] N}

/-- The reconstruction can depend on the input. The trial may itself
use any subset or linear combinations of the damping coordinates. -/
theorem compressed_observation (ha : 0 < a)
    (test : ∀ u, 0 ≤ compressedTrial a Zp Zm B X u u)
    (tail : ∀ x, ∃ u, ‖adjoint Zp x - B u‖ ^ 2 ≤ δ * ‖x‖ ^ 2) (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ (a + δ) * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 := by
  obtain ⟨u, hu⟩ := tail x
  have h := compressed_observation_identity a Zp Zm B X x u
  have slack := nonneg_of_mul_nonneg_right (h.symm ▸
    add_nonneg (add_nonneg (test u) (sq_nonneg _)) (mul_nonneg ha.le (sq_nonneg _))) ha
  linarith only [slack, hu]

variable [CompleteSpace U]

/-- Any proposed factor Y B* suffices. Only the residual columns on an
orthonormal basis of the original coefficient space are charged. -/
theorem compression_tail {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ P)
    (Y : U →L[ℝ] H)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ δ) (x : H) :
    ∃ u, ‖adjoint Zp x - B u‖ ^ 2 ≤ δ * ‖x‖ ^ 2 := by
  refine ⟨adjoint Y x, ?_⟩
  rw [← e.sum_sq_norm_inner_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right columns (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sub_right, adjoint_inner_right, ← adjoint_inner_left B, adjoint_inner_right,
    ← inner_sub_left, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

omit [CompleteSpace H] in
/-- A time basis shared by all channels. A evaluates the weighted
polynomial, V mixes the times and L reconstructs the retained columns. -/
theorem compression_factor {ι κ J M : Type*} [Fintype J] [Fintype M]
    (e : ι × κ → P) (b : M × κ → U) (Y : U →L[ℝ] H) (C : J → κ → H)
    (A : ι → J → ℝ) (V : ι → M → ℝ) (L : M → J → ℝ)
    (stack : ∀ i p, Zp (e (i, p)) = ∑ j, A i j • C j p)
    (mix : ∀ i p, adjoint B (e (i, p)) = ∑ m, V i m • b (m, p))
    (reconstruct : ∀ m p, Y (b (m, p)) = ∑ j, L m j • C j p) (i : ι) (p : κ) :
    Zp (e (i, p)) - Y (adjoint B (e (i, p))) =
      ∑ j, (A i j - ∑ m, V i m * L m j) • C j p := by
  simp only [stack, mix, map_sum, map_smul, reconstruct, Finset.smul_sum, smul_smul,
    sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun m j => (V i m * L m j) • C j p)]

omit [CompleteSpace H] in
/-- For a polynomial stack, contract the spatial coefficients once.
The trace matrix T has one row per degree, independently of the number
of observations or time nodes. Only D changes from node to node. -/
theorem compression_trace {ι κ J : Type*} [Fintype ι] [Fintype κ] [Fintype J]
    (e : OrthonormalBasis (ι × κ) ℝ P) (Y : U →L[ℝ] H)
    (C : J → κ → H) (D : ι → J → ℝ) (T : J → J → ℝ)
    (factor : ∀ i p, Zp (e (i, p)) - Y (adjoint B (e (i, p))) =
      ∑ j, D i j • C j p)
    (trace : ∀ j k, ∑ p, ⟪C j p, C k p⟫_ℝ = T j k) :
    ∑ l, ‖Zp (e l) - Y (adjoint B (e l))‖ ^ 2 =
      ∑ i, ∑ j, ∑ k, D i j * D i k * T j k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [factor, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_comm (C k p)]
  ring

private theorem product_radius {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + |b| * r + r * s := by
  rw [show x * y - a * b = a * (y - b) + b * (x - a) + (x - a) * (y - b) by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Joint enclosure of the reconstruction coefficients and the spatial trace.
The center keeps its sign. Each ordered pair pays for both uncertain factors. -/
theorem compression_trace_enclosure {ι J : Type*} [Fintype ι] [Fintype J]
    (D d r : ι → J → ℝ) (T t s : J → J → ℝ)
    (coeff : ∀ i j, |D i j - d i j| ≤ r i j) (trace : ∀ j k, |T j k - t j k| ≤ s j k) :
    (∑ i, ∑ j, ∑ k, D i j * D i k * T j k) ≤
      ∑ i, ∑ j, ∑ k, (d i j * d i k * t j k + |d i j * d i k| * s j k +
        (|d i j| * r i k + |d i k| * r i j + r i j * r i k) * (|t j k| + s j k)) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  have bound := product_radius (product_radius (coeff i j) (coeff i k)) (trace j k)
  linarith only [(le_abs_self _).trans bound]

/-- Keep cancellation in the proposed trace. Pay for uncertainty with
absolute products, including both directions of every cross term. -/
theorem compression_trace_upper {ι J : Type*} [Fintype ι] [Fintype J]
    (D : ι → J → ℝ) (T C E : J → J → ℝ)
    (err : ∀ j k, |T j k - C j k| ≤ E j k) :
    (∑ i, ∑ j, ∑ k, D i j * D i k * T j k) ≤
      ∑ i, ∑ j, ∑ k, (D i j * D i k * C j k + |D i j * D i k| * E j k) := by
  simpa using compression_trace_enclosure D D (fun _ _ => 0) T C E (by simp) err

/-- Only the retained trial needs a Gram check. The original positive
stack can be much wider than this check. -/
theorem compressed_observation_of_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ha : 0 < a) (e : OrthonormalBasis ι ℝ P) (Y : U →L[ℝ] H)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ δ)
    (b : κ → U) (span : ∀ u, ∃ c : κ → ℝ, u = ∑ i, c i • b i)
    (positive : ∀ c : κ → ℝ, 0 ≤ ∑ i, ∑ j, compressedTrial a Zp Zm B X (b i) (b j) * c i * c j)
    (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ (a + δ) * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 := by
  refine compressed_observation (X := X) ha ?_ (compression_tail e Y columns) x
  intro u
  obtain ⟨c, rfl⟩ := span u
  refine (positive c).trans_eq ?_
  simp only [compressedTrial, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem compressed_observation_of_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (ha : 0 < a) (e : OrthonormalBasis ι ℝ P) (Y : U →L[ℝ] H)
    (columns : ∑ i, ‖Zp (e i) - Y (adjoint B (e i))‖ ^ 2 ≤ δ)
    (b : κ → U) (span : ∀ u, ∃ c : κ → ℝ, u = ∑ i, c i • b i)
    {M Z : κ → κ → ℤ}
    (gram : DirectGram (fun i j => compressedTrial a Zp Zm B X (b i) (b j)) M Z)
    (x : H) :
    ‖adjoint Zp x‖ ^ 2 ≤ (a + δ) * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2 :=
  compressed_observation_of_matrix (X := X) ha e Y columns b span gram.nonneg x

/-- A rescaled coordinate can reconstruct every input exactly and
still pass a false test if the metric B*B is replaced by I. -/
theorem compression_metric_necessary :
    let I := ContinuousLinearMap.id ℝ ℝ
    let Z := I + I
    let B := (1 / 2 : ℝ) • I
    (∀ x : ℝ, adjoint Z x = B (4 * x)) ∧
      (∀ u : ℝ, 0 ≤ signedTrial 1 (Z.comp B) I 0 u u) ∧
      compressedTrial 1 Z I B 0 1 1 < 0 ∧
      ¬ (∀ x : ℝ, ‖adjoint Z x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖adjoint I x‖ ^ 2) := by
  dsimp only
  refine ⟨fun x => ?_, fun u => ?_, ?_, fun h => ?_⟩
  · simp only [map_add, adjoint_id, add_apply, smul_apply, id_apply, smul_eq_mul]
    ring
  · simp [signedTrial_diag]
    exact le_of_eq (by ring)
  · norm_num [compressedTrial, Real.inner_apply]
  · have bad := h 1
    norm_num [adjoint_id, Real.norm_eq_abs] at bad

/-- An arbitrarily small dilation of the damping basis can give exact
cancellation and strict false acceptance if the penalty uses D instead of W D. -/
theorem compression_negative_metric_necessary {t : ℝ} (ht : 0 < t) :
    let I := ContinuousLinearMap.id ℝ ℝ
    let Zp := (2 + t) • I
    let Zm := (2 : ℝ) • I
    let W := (1 + t) • I
    let D := ((1 + t / 2) / (1 + t)) • I
    (∀ u, Zp u = Zm (W (D u))) ∧
      (∀ u : ℝ, u ≠ 0 → 0 < compressedTrial t Zp (Zm.comp W) I D u u) ∧
      compressedTrial t Zp Zm I (W.comp D) 1 1 < 0 ∧
      ¬ (∀ x : ℝ, ‖adjoint Zp x‖ ^ 2 ≤ t * ‖x‖ ^ 2 + ‖adjoint Zm x‖ ^ 2) := by
  intro I Zp Zm W D
  have exactFit (u : ℝ) : W (D u) = (1 + t / 2) * u := by
    simp only [W, D, I, smul_apply, id_apply, smul_eq_mul]
    field_simp
  have cancel (u : ℝ) : Zp u = Zm (W (D u)) := by
    rw [exactFit]
    simp only [Zp, Zm, I, smul_apply, id_apply, smul_eq_mul]
    ring
  refine ⟨cancel, fun u hu => ?_, ?_, fun h => ?_⟩
  · simp only [compressedTrial, show I u = u from rfl, comp_apply, cancel, sub_self,
      inner_zero_left, sub_zero, D, I, smul_apply, smul_eq_mul, Real.inner_apply]
    have lt : (1 + t / 2) / (1 + t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have pos : 0 < (1 + t / 2) / (1 + t) := by positivity
    have h := mul_pos (mul_pos ht (sq_pos_of_ne_zero hu))
      (sub_pos.mpr (show ((1 + t / 2) / (1 + t)) ^ 2 < 1 by nlinarith))
    linarith only [h]
  · simp only [compressedTrial, show I 1 = 1 from rfl, comp_apply, cancel, sub_self,
      inner_zero_left, sub_zero, exactFit, Real.inner_apply]
    nlinarith only [sq_pos_of_pos ht, pow_pos ht 3]
  · have bad := h 1
    simp only [Zp, Zm, I, map_smul, adjoint_id, smul_apply, id_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs] at bad
    nlinarith only [ht, sq_nonneg t, bad]

/-- A rational lower sum suffices for the discounted baseline. -/
theorem sampled_budget {t loss a τ cap : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (reserve : 0 ≤ cap ^ 2 - loss - (a + τ))
    (pay : 1 ≤ (cap ^ 2 - loss - (a + τ)) *
      ∑ i ∈ Finset.range n, (3 * t / 5) ^ i / (Nat.factorial i : ℝ)) :
    Real.exp (-(3 * t / 5)) + loss + (a + τ) ≤ cap ^ 2 := by
  have h := pay.trans (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 * t / 5) n) reserve)
  rw [Real.exp_neg]
  linarith only [(inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr h]

/-- The two pilot allocations use the same prior squared-gain charge.
At the outer node use its own reconstruction bound. -/
theorem pilot_budgets :
    Real.exp (-(3 * (111 / 400) / 5)) + 0.00002325628 +
      (0.18572465038 + 0.0000072) ≤ (1.01606 : ℝ) ^ 2 ∧
    Real.exp (-(3 * (47 / 200) / 5)) + 0.00002325628 +
      (0.16313348208 + 0.000000439941) ≤ (1.0157 : ℝ) ^ 2 := by
  constructor <;> apply sampled_budget (n := 10) <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_symm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_symm

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_identity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_identity

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_tail

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_factor

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_gram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_gram

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_metric_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_metric_necessary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace_upper

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_matrix

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace_enclosure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace_enclosure

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_injective

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.compression_negative_metric_necessary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.compression_negative_metric_necessary

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.sampled_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.sampled_budget

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.pilot_budgets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.pilot_budgets
