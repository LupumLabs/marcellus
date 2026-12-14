import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Metric
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery.Scalar
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Local bubble-strip forms. In the basis `Jₙ = Lₙ - Lₙ₋₂`, the
Legendre coefficient at degree `j` is the difference of the two zero-extended
strip coefficients at `j` and `j+2`. The two strips share one corner coefficient.
The final projection theorem states the two norm identifications required of a
physical realization of these forms. -/

open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell

noncomputable section

abbrev StripIndex (p : ℕ) := {n : ℕ // 2 ≤ n ∧ n ≤ p}

/-- Coefficients of `α χχ + χf + gχ` in the local potential basis. -/
@[ext] structure Strip (p : ℕ) where
  alpha : ℝ
  f : StripIndex p → ℝ
  g : StripIndex p → ℝ

namespace Strip

instance {p : ℕ} : Zero (Strip p) := ⟨⟨0, 0, 0⟩⟩

variable {p : ℕ} (u : Strip p)

/-- Zero extension also omits the absent penultimate coefficient at order two. -/
def value (c : StripIndex p → ℝ) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n ≤ p then c ⟨n, h⟩ else 0

def pairSq (n : ℕ) : ℝ := value u.f n ^ 2 + value u.g n ^ 2

private theorem pairSq_nonneg (n : ℕ) : 0 ≤ u.pairSq n :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

def coeffNormSq : ℝ := u.alpha ^ 2 + ∑ n ∈ Finset.range (p + 1), u.pairSq n

theorem coeffNormSq_pos (hu : u ≠ 0) : 0 < u.coeffNormSq := by
  by_contra! h
  have hs := Finset.sum_nonneg (s := Finset.range (p + 1)) (fun n _ => u.pairSq_nonneg n)
  have hz : u.alpha = 0 := by unfold coeffNormSq at h; nlinarith [sq_nonneg u.alpha]
  have hc (n : StripIndex p) : u.f n = 0 ∧ u.g n = 0 := by
    have hi := Finset.single_le_sum (f := u.pairSq) (fun j _ => u.pairSq_nonneg j)
      (Finset.mem_range.mpr (by have := n.property.2; omega : n.val < p + 1))
    rw [show u.pairSq n.val = u.f n ^ 2 + u.g n ^ 2 by simp [pairSq, value, n.property]] at hi
    unfold coeffNormSq at h
    constructor <;> nlinarith [sq_nonneg (u.f n), sq_nonneg (u.g n), sq_nonneg u.alpha]
  exact hu (Strip.ext hz (funext fun n => (hc n).1) (funext fun n => (hc n).2))

/-- Legendre Gram mass of both scalar bubbles, before the vector projection. -/
def bubbleMass : ℝ := ∑ j ∈ Finset.range (p + 1),
  ((value u.f j - value u.f (j + 2)) ^ 2 + (value u.g j - value u.g (j + 2)) ^ 2) /
    (2 * (j : ℝ) + 1)

/-- Derivative Gram mass of both bubbles, using `‖Jₙ'‖² = 4(2n−1)`. -/
def derivMass : ℝ := ∑ n ∈ Finset.range (p + 1), 4 * (2 * (n : ℝ) - 1) * u.pairSq n

open Polynomial DegreeEdgeTraceRepair

/-- The sign converts `Pₙ(1-2t)` in the existing Legendre library to `Lₙ=Pₙ(2t-1)`. -/
private def samples (c : StripIndex p → ℝ) (j : ℕ) : ℝ :=
  -2 * (-1 : ℝ) ^ (j + 1) * value c (j + 1)

def scalarBubble (c : StripIndex p → ℝ) : ℝ[X] :=
  EndpointRecovery.recover 1 p (samples c)

theorem scalarBubble_degree (c : StripIndex p → ℝ) : (scalarBubble c).natDegree ≤ p :=
  EndpointRecovery.recover_degree_le 1 p (samples c)

private theorem samples_above (c : StripIndex p → ℝ) {j : ℕ} (hj : p ≤ j) : samples c j = 0 := by
  simp [samples, value, show ¬ j + 1 ≤ p by omega]

theorem scalarBubble_endpoints (c : StripIndex p → ℝ) :
    (scalarBubble c).eval 0 = 0 ∧ (scalarBubble c).eval 1 = 0 := by
  have h := (EndpointRecovery.traces_iff_terminal_zeros (by norm_num : (0 : ℝ) < 1)
    p (samples c)).mpr ⟨samples_above c le_rfl, samples_above c (by omega)⟩
  simpa [scalarBubble, samples, value] using h

private theorem samples_coefficient (c : StripIndex p → ℝ) (j : ℕ) :
    EndpointRecovery.coefficient (samples c) j =
      (-1 : ℝ) ^ j * (value c j - value c (j + 2)) := by
  cases j with
  | zero =>
    have h0 : value c 0 = 0 := by simp [value]
    have h1 : value c 1 = 0 := by simp [value]
    change (1 / 2 : ℝ) * (-2 * (-1) ^ 2 * value c 2 - -2 * (-1) ^ 1 * value c 1) =
      (-1) ^ 0 * (value c 0 - value c 2)
    rw [h0, h1]
    ring
  | succ j => simp only [EndpointRecovery.coefficient, samples, pow_succ]; ring

/-- Legendre expansion in the original increasing coordinate of the strip bubble. -/
theorem scalarBubble_expansion (c : StripIndex p → ℝ) :
    scalarBubble c = ∑ j ∈ Finset.range (p + 1),
      C ((-1 : ℝ) ^ j * (value c j - value c (j + 2))) * EndpointRecovery.mode 1 j := by
  simp only [scalarBubble, EndpointRecovery.recover, samples_coefficient]

/-- The report's mode `Pₙ(2t−1)` in the physical coordinate of the unit interval. -/
def increasingMode (n : ℕ) : ℝ[X] := C ((-1 : ℝ) ^ n) * EndpointRecovery.mode 1 n

/-- The same polynomial in the original bubble basis `Jₙ = Lₙ - Lₙ₋₂`. -/
theorem scalarBubble_basis (c : StripIndex p → ℝ) :
    scalarBubble c = ∑ n ∈ Finset.range (p + 1),
      C (value c n) * (increasingMode n - increasingMode (n - 2)) := by
  rw [scalarBubble, EndpointRecovery.recover_summation_by_parts, Finset.sum_range_succ']
  simp only [samples_above c le_rfl, samples_above c (Nat.le_succ p), mul_zero,
    show value c 0 = 0 by simp [value], map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp [samples, value]
  | succ j =>
    apply Polynomial.funext
    intro x
    simp [samples, increasingMode, EndpointRecovery.rescale, EndpointRecovery.mode,
      EndpointRecovery.primitiveMode, EndpointRecovery.previous, smul_eq_C_mul, pow_succ]
    ring

private theorem modeGram (i j : ℕ) :
    coarsePair (EndpointRecovery.mode 1 i) (EndpointRecovery.mode 1 j) =
      if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  have he (n : ℕ) : EndpointRecovery.mode 1 n = mode n := by
    simp [EndpointRecovery.mode, EndpointRecovery.rescale, mode]
  have ho {k n : ℕ} (h : k < n) : coarsePair (mode n) (mode k) = 0 :=
    mode_orthogonal n (mem_degreeLT.mpr <| (mode k).degree_le_natDegree.trans_lt <|
      by rw [mode_natDegree]; exact_mod_cast h)
  rw [he, he]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, coarsePair_comm, ho h]
  · simp [mode_mass]
  · rw [if_neg h.ne', ho h]

private theorem expansion_mass (n : ℕ) (b : ℕ → ℝ) :
    let f := ∑ j ∈ Finset.range n, C (b j) * EndpointRecovery.mode 1 j
    coarsePair f f = ∑ j ∈ Finset.range n, b j ^ 2 / (2 * (j : ℝ) + 1) := by
  dsimp only
  simp only [← smul_eq_C_mul, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, modeGram]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj
    simp [hj]
  · simp [hi]

/-- The weighted differences give the exact unit-interval masses of `f` and `g`. -/
theorem bubbleMass_eq_pairings :
    u.bubbleMass = coarsePair (scalarBubble u.f) (scalarBubble u.f) +
      coarsePair (scalarBubble u.g) (scalarBubble u.g) := by
  simp only [scalarBubble_expansion, expansion_mass, bubbleMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, pow_right_comm (-1 : ℝ) j 2]
  norm_num
  ring

/-- The derivative diagonal is also the exact interval pairing of the same polynomials. -/
theorem derivMass_eq_pairings :
    u.derivMass = coarsePair (scalarBubble u.f).derivative (scalarBubble u.f).derivative +
      coarsePair (scalarBubble u.g).derivative (scalarBubble u.g).derivative := by
  have hd (c : StripIndex p → ℝ) : (scalarBubble c).derivative = _ :=
    EndpointRecovery.recover_derivative 1 p (samples c) (samples_above c le_rfl)
      (samples_above c (by omega))
  simp only [hd, expansion_mass, ← Finset.sum_add_distrib, derivMass]
  have hz : u.pairSq 0 = 0 := by simp [pairSq, value]
  rw [Finset.sum_range_succ', hz, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [samples, EndpointRecovery.weight, div_one, pairSq, Nat.cast_add,
    Nat.cast_one, mul_pow, pow_right_comm (-1 : ℝ) (j + 1) 2]
  norm_num
  field_simp
  ring

def a (p : ℕ) : ℝ := 2 * (p : ℝ) - 1
def d (p : ℕ) : ℝ := 4 * (a p + 2)

def energy : ℝ :=
  let m := 1 / a p + 1 / (a p + 4)
  2 * d p * m * u.alpha ^ 2 + d p * u.bubbleMass + m * u.derivMass -
    2 * d p / a p * u.alpha * (value u.f (p - 1) + value u.g (p - 1))

def projectedMass : ℝ :=
  2 * d p / a p * u.alpha ^ 2 + d p * u.bubbleMass + 1 / a p * u.derivMass -
    4 * u.pairSq p - 2 * d p / a p * u.alpha * (value u.f (p - 1) + value u.g (p - 1))

private theorem split_sum (hp : 2 ≤ p) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range (p + 1), F n =
      (∑ n ∈ Finset.range (p - 1), F n) + F (p - 1) + F p := by
  have he : p - 1 + 1 = p := by omega
  conv_lhs => rw [← he, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [he]

/-- All lower parity-chain rows survive. At orders two and three a low endpoint
and a high endpoint contain the same coefficient and occur in separate rows. -/
theorem bubbleMass_endpoints (hp : 2 ≤ p) :
    u.bubbleMass =
      (∑ j ∈ Finset.range (p - 1),
        ((value u.f j - value u.f (j + 2)) ^ 2 + (value u.g j - value u.g (j + 2)) ^ 2) /
          (2 * (j : ℝ) + 1)) + u.pairSq (p - 1) / a p + u.pairSq p / (a p + 2) := by
  have hv (c : StripIndex p → ℝ) (n : ℕ) (hn : p < n) : value c n = 0 := by
    simp [value, Nat.not_le.mpr hn]
  unfold bubbleMass
  rw [split_sum hp]
  simp only [hv _ _ (show p < p - 1 + 2 by omega), hv _ _ (show p < p + 2 by omega),
    sub_zero, pairSq, a, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
  ring

private def lowSq : ℝ := ∑ n ∈ Finset.range (p - 1), u.pairSq n

private theorem lowSq_nonneg : 0 ≤ u.lowSq :=
  Finset.sum_nonneg fun n _ => u.pairSq_nonneg n

private theorem mass_lower (hp : 2 ≤ p) :
    u.pairSq (p - 1) / a p + u.pairSq p / (a p + 2) ≤ u.bubbleMass := by
  rw [u.bubbleMass_endpoints hp]
  have hs : 0 ≤ ∑ j ∈ Finset.range (p - 1),
      ((value u.f j - value u.f (j + 2)) ^ 2 + (value u.g j - value u.g (j + 2)) ^ 2) /
        (2 * (j : ℝ) + 1) := Finset.sum_nonneg fun _ _ => by positivity
  linarith

private theorem deriv_lower (hp : 2 ≤ p) :
    12 * u.lowSq + 4 * (a p - 2) * u.pairSq (p - 1) + 4 * a p * u.pairSq p ≤
      u.derivMass := by
  unfold derivMass lowSq
  rw [split_sum hp, Finset.mul_sum]
  have hs : ∀ n : ℕ, 12 * u.pairSq n ≤ 4 * (2 * (n : ℝ) - 1) * u.pairSq n := by
    intro n
    by_cases hn : 2 ≤ n
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 12 ≤ 4 * (2 * (n : ℤ) - 1)))
        (u.pairSq_nonneg n)
    · simp [pairSq, value, hn]
  have hprev : 2 * ((p - 1 : ℕ) : ℝ) - 1 = a p - 2 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega)]
    simp [a]
    ring
  rw [hprev]
  exact add_le_add_left (add_le_add_left (Finset.sum_le_sum fun n _ => hs n) _) _

/-- The low endpoint and the top endpoint both charge the order-two bubble. -/
theorem orderTwo_forms (w : Strip 2) :
    w.energy = 400 / 21 * w.alpha ^ 2 + 208 / 7 * w.pairSq 2 ∧
    w.projectedMass = 40 / 3 * w.alpha ^ 2 + 24 * w.pairSq 2 ∧
    w.coeffNormSq = w.alpha ^ 2 + w.pairSq 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [energy, projectedMass, coeffNormSq, bubbleMass, derivMass, pairSq,
    Finset.sum_range_succ, a, d, value] <;> ring

/-- Both coincident endpoints of each order-three chain are counted. -/
theorem orderThree_bubbleMass (w : Strip 3) :
    w.bubbleMass = (1 + 1 / 5) * w.pairSq 2 + (1 / 3 + 1 / 7) * w.pairSq 3 := by
  simp [bubbleMass, pairSq, Finset.sum_range_succ, value]
  ring

private abbrev tau : ℝ := 29 / 11
private def kappa (s : ℝ) : ℝ := tau / s - 1 / (s + 4)
private def q (s : ℝ) : ℝ := tau * (4 * (s + 2)) / s
private def r (s : ℝ) : ℝ := q s + 4 * (s - 2) * kappa s

private theorem kappa_pos {s : ℝ} (hs : 0 < s) : 0 < kappa s := by
  unfold kappa
  apply sub_pos.mpr ((div_lt_div_iff₀ (by linarith) hs).2 ?_)
  dsimp [tau]
  linarith

private theorem top_pos {s : ℝ} (hs : 0 < s) : 0 < 4 * s * kappa s - 4 := by
  have hi : 4 * s * kappa s - 4 = 4 * tau - 4 - 4 * s / (s + 4) := by
    unfold kappa
    field_simp [hs.ne', show s + 4 ≠ 0 by linarith]
    ring
  rw [hi, sub_pos, div_lt_iff₀ (by linarith)]
  dsimp [tau]
  linarith

private theorem gap_det {s : ℝ} (hs : 5 ≤ s) :
    0 < 4 * (s + 2) * kappa s * r s - q s ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hs
  have hi : 4 * (5 + z + 2) * kappa (5 + z) * r (5 + z) - q (5 + z) ^ 2 =
      16 * (5 + z + 2) * (5 * z ^ 3 + 1689 * z ^ 2 + 19067 * z + 26823) /
        (121 * (5 + z) ^ 2 * (5 + z + 4) ^ 2) := by
    unfold r q kappa tau
    field_simp [show 5 + z ≠ 0 by positivity, show 5 + z + 4 ≠ 0 by positivity]
    ring
  rw [hi]
  positivity

/-- The common corner couples to the penultimate coefficient of each strip. -/
private def coupled (A B C z x y : ℝ) : ℝ :=
  2 * A * z ^ 2 - 2 * B * z * (x + y) + C * (x ^ 2 + y ^ 2)

private theorem coupled_identity (A B C z x y : ℝ) :
    C * coupled A B C z x y = (C * x - B * z) ^ 2 + (C * y - B * z) ^ 2 +
      2 * (A * C - B ^ 2) * z ^ 2 := by
  unfold coupled
  ring

private theorem coupled_nonneg {A B C : ℝ} (hC : 0 < C) (hdet : 0 < A * C - B ^ 2)
    (z x y : ℝ) : 0 ≤ coupled A B C z x y := by
  apply (mul_nonneg_iff_of_pos_left hC).mp
  rw [coupled_identity]
  positivity

private theorem coupled_pos {A B C z x y w : ℝ} (hC : 0 < C) (hdet : 0 < A * C - B ^ 2)
    (hw : 0 ≤ w) (hn : 0 < z ^ 2 + (x ^ 2 + y ^ 2) + w) :
    0 < coupled A B C z x y + w := by
  by_cases hz : z = 0
  · subst z
    simp only [coupled, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_self, zero_add] at *
    rcases hw.eq_or_lt with he | he
    · rw [← he, add_zero] at hn ⊢
      exact mul_pos hC hn
    · positivity
  · apply add_pos_of_pos_of_nonneg _ hw
    apply (mul_pos_iff_of_pos_left hC).mp
    rw [coupled_identity]
    have : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    positivity

private theorem weighted_pos {Z T L c e : ℝ} (hZ : 0 ≤ Z) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hc : 0 < c) (he : 0 < e) (hn : 0 < Z + T + L) : 0 < Z + (c * T + e * L) := by
  rcases hT.eq_or_lt with ht | ht
  · rcases hL.eq_or_lt with hl | hl
    · simpa [← ht, ← hl] using hn
    · positivity
  · positivity

private theorem a_pos (hp : 2 ≤ p) : 0 < a p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold a
  linarith

private theorem a_five (hp : 3 ≤ p) : 5 ≤ a p := by
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold a
  linarith

private theorem norm_split (hp : 2 ≤ p) :
    u.coeffNormSq = u.alpha ^ 2 + u.pairSq (p - 1) + u.pairSq p + u.lowSq := by
  rw [coeffNormSq, split_sum hp]
  unfold lowSq
  ring

private def massRest : ℝ := u.bubbleMass - (u.pairSq (p - 1) / a p + u.pairSq p / (a p + 2))

private def derivRest : ℝ := u.derivMass -
  (12 * u.lowSq + 4 * (a p - 2) * u.pairSq (p - 1) + 4 * a p * u.pairSq p)

private theorem gap_decomp (hp : 2 ≤ p) :
    40 / 11 * u.projectedMass - u.energy =
      coupled (d p * kappa (a p)) (q (a p)) (r (a p))
        u.alpha (value u.f (p - 1)) (value u.g (p - 1)) +
      ((4 * a p * kappa (a p) - 4) * u.pairSq p + (12 * kappa (a p)) * u.lowSq) +
      tau * d p * u.massRest + kappa (a p) * u.derivRest := by
  have ha := a_pos hp
  unfold energy projectedMass coupled r q kappa massRest derivRest d tau
  simp only [pairSq]
  field_simp [ha.ne', show a p + 2 ≠ 0 by linarith, show a p + 4 ≠ 0 by linarith]
  ring

private theorem mass_decomp (hp : 2 ≤ p) :
    a p * u.projectedMass - 6 * u.coeffNormSq =
      coupled (d p - 3) (d p) (8 * a p - 6)
        u.alpha (value u.f (p - 1)) (value u.g (p - 1)) +
      (4 * a p - 6) * u.pairSq p + 6 * u.lowSq + a p * d p * u.massRest + u.derivRest := by
  have ha := a_pos hp
  rw [u.norm_split hp]
  unfold projectedMass coupled massRest derivRest d
  simp only [pairSq]
  field_simp [ha.ne', show a p + 2 ≠ 0 by linarith]
  ring

/-- Strict local energy comparison for every nonzero strip on every order `p ≥ 2`. -/
theorem energy_lt (hp : 2 ≤ p) (hu : u ≠ 0) :
    u.energy < (40 / 11 : ℝ) * u.projectedMass := by
  have hn := u.coeffNormSq_pos hu
  rcases hp.eq_or_lt with he | he
  · subst p
    obtain ⟨hE, hR, hN⟩ := orderTwo_forms u
    rw [hE, hR]
    rw [hN] at hn
    nlinarith only [hn, sq_nonneg u.alpha, u.pairSq_nonneg 2]
  have ha := a_pos hp
  have h5 := a_five he
  have hk := kappa_pos ha
  have ht := top_pos ha
  have hp2 : 0 < a p - 2 := by linarith
  have hr : 0 < r (a p) := by unfold r q; positivity
  have hd : 0 < d p := by unfold d; positivity
  have hm : 0 ≤ u.massRest := sub_nonneg.mpr (u.mass_lower hp)
  have hv : 0 ≤ u.derivRest := sub_nonneg.mpr (u.deriv_lower hp)
  have hT := u.pairSq_nonneg p
  have hL := u.lowSq_nonneg
  rw [u.norm_split hp] at hn
  have hw := weighted_pos (add_nonneg (sq_nonneg _) (u.pairSq_nonneg (p - 1)))
    hT hL ht (show 0 < 12 * kappa (a p) by positivity) hn
  have hc := coupled_pos (A := d p * kappa (a p)) hr (gap_det h5)
    (add_nonneg (mul_nonneg ht.le hT) (by positivity)) hw
  rw [← sub_pos, u.gap_decomp hp]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc (by positivity)) (by positivity)

/-- The Euclidean mass bound for the projected strip basis, including its common corner. -/
theorem coeffNormSq_le_projectedMass (hp : 2 ≤ p) :
    6 / (2 * (p : ℝ) - 1) * u.coeffNormSq ≤ u.projectedMass := by
  rcases hp.eq_or_lt with he | he
  · subst p
    obtain ⟨_, hR, hN⟩ := orderTwo_forms u
    rw [hR, hN]
    norm_num
    nlinarith only [sq_nonneg u.alpha, u.pairSq_nonneg 2]
  have ha := a_pos hp
  have h5 := a_five he
  have hC : 0 < 8 * a p - 6 := by linarith
  have hdet : 0 < (d p - 3) * (8 * a p - 6) - d p ^ 2 := by
    unfold d
    nlinarith only [sq_nonneg (a p - 5), h5]
  have hc := coupled_nonneg hC hdet u.alpha (value u.f (p - 1)) (value u.g (p - 1))
  have hm : 0 ≤ u.massRest := sub_nonneg.mpr (u.mass_lower hp)
  have hv : 0 ≤ u.derivRest := sub_nonneg.mpr (u.deriv_lower hp)
  have hd : 0 < d p := by unfold d; positivity
  have htop : 0 < 4 * a p - 6 := by linarith
  have hT := u.pairSq_nonneg p
  have hL := u.lowSq_nonneg
  have h : 0 ≤ a p * u.projectedMass - 6 * u.coeffNormSq := by
    rw [u.mass_decomp hp]
    positivity
  change 6 / a p * u.coeffNormSq ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  linarith

/-- A single admissible gradient `v` realizes the energy on both sides of the
variational estimate. The vector input is its exact orthogonal projection onto `V`. -/
theorem gradientProjection_floor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V G : Submodule ℝ H) [V.HasOrthogonalProjection] [G.HasOrthogonalProjection]
    (v : G) (hp : 2 ≤ p) (hu : u ≠ 0)
    (hR : ‖V.starProjection (v : H)‖ ^ 2 = u.projectedMass) (hE : ‖v‖ ^ 2 = u.energy) :
    (11 / 40 : ℝ) * ‖V.starProjection (v : H)‖ ^ 2 <
      ‖G.orthogonalProjectionOnto (V.starProjection (v : H))‖ ^ 2 := by
  have hmass : 0 < u.projectedMass := lt_of_lt_of_le
    (mul_pos (div_pos (by norm_num) (a_pos hp)) (u.coeffNormSq_pos hu))
    (u.coeffNormSq_le_projectedMass hp)
  have hpair : inner ℝ (V.starProjection (v : H)) (v : H) = u.projectedMass := by
    rw [← inner_projection_projection V, real_inner_self_eq_norm_sq, hR]
  have hCS := inner_sq_le_norm_sq_mul (G.orthogonalProjectionOnto (V.starProjection (v : H))) v
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hpair, hE] at hCS
  rw [hR]
  by_contra! hf
  have hopen := mul_lt_mul_of_pos_left (u.energy_lt hp hu)
    (show 0 < 11 / 40 * u.projectedMass by positivity)
  have hclosed := mul_le_mul_of_nonneg_right hf (hE ▸ sq_nonneg ‖v‖)
  nlinarith only [hopen, hclosed, hCS]

end Strip
end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
