import Max.Remeshing.RemeshingQuadraticEnvelopeObstructionSwitching
import Max.Remeshing.RemeshingProjectionConeOrder
import Max.Remeshing.RemeshingQuadraticEnvelope
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # A rational two-projector Bellman value with no finite quadratic envelope

The two letters act in Euclidean four-space. A closed word starts in the
first coordinate plane, takes any finite sequence of letters and ends with
the anchor projector. The empty return is included since the anchor fixes
its plane. The terminal read is the inner product with `(1,1,0,0)`.
-/

namespace Max.RemeshingQuadraticEnvelopeObstruction

open RemeshingProjectionCycle
open RemeshingProjectionConeOrder (matrixMap matrixMap_adjoint matrixMap_apply)
open Matrix Polynomial Filter
open scoped InnerProductSpace Polynomial Topology

set_option autoImplicit false

abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- Rational coefficients before acting on the real Euclidean space. -/
def anchorMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Projector onto the plane spanned by `(3,0,4,0)/5` and `(0,4,0,3)/5`. -/
def tiltedMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![9/25, 0, 12/25, 0; 0, 16/25, 0, 12/25;
     12/25, 0, 16/25, 0; 0, 12/25, 0, 9/25]

private noncomputable def ofRationalMatrix (M : Matrix (Fin 4) (Fin 4) ℚ)
    (symm : Mᵀ = M) (idem : M * M = M) : Projection Space where
  toLinearMap := matrixMap (M.map ((↑) : ℚ → ℝ))
  symmetric := by
    intro x y
    rw [matrixMap_adjoint, ← Matrix.transpose_map, symm]
  idempotent := by
    intro x
    simp only [matrixMap_apply, Matrix.mulVec_mulVec,
      ← Matrix.map_mul_ratCast, idem]

noncomputable def P : Projection Space := ofRationalMatrix anchorMatrix
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [anchorMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val])

noncomputable def Q : Projection Space := ofRationalMatrix tiltedMatrix
  (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [tiltedMatrix, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val])

/-- Anchor coordinates in the common physical space. -/
noncomputable def anchor (u v : ℝ) : Space := WithLp.toLp 2 ![u, v, 0, 0]

theorem P_apply (x : Space) : P x = anchor (x 0) (x 1) := by
  change matrixMap _ x = _
  rw [matrixMap_apply]
  ext i
  fin_cases i <;> simp [anchorMatrix, anchor, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp] theorem P_anchor (u v : ℝ) : P (anchor u v) = anchor u v := by
  rw [P_apply]
  rfl

theorem Q_anchor (u v : ℝ) :
    Q (anchor u v) = WithLp.toLp 2 ![a*u, b*v, (12/25)*u, (12/25)*v] := by
  change matrixMap _ (anchor u v) = _
  rw [matrixMap_apply]
  ext i
  fin_cases i <;>
    norm_num [tiltedMatrix, anchor, a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Matrix.cons_val]

theorem P_Q_anchor (u v : ℝ) : P (Q (anchor u v)) = anchor (a*u) (b*v) := by
  rw [Q_anchor, P_apply]
  rfl

private theorem anchor_inner (u v s t : ℝ) :
    ⟪anchor u v, anchor s t⟫_ℝ = u*s + v*t := by
  simp [anchor, PiLp.inner_apply, Fin.sum_univ_four]
  ring

private theorem anchor_norm_sq (u v : ℝ) : ‖anchor u v‖ ^ 2 = u^2 + v^2 := by
  rw [← real_inner_self_eq_norm_sq, anchor_inner]
  ring

/-- The two physical letters, with `false` denoting the anchor projector. -/
noncomputable def letter : Bool → Projection Space
  | false => P
  | true => Q

noncomputable def powerAnchor (n : ℕ) (u v : ℝ) : Space := anchor (a^n * u) (b^n * v)

@[simp] private theorem powerAnchor_zero (u v : ℝ) : powerAnchor 0 u v = anchor u v := by
  simp [powerAnchor]

@[simp] private theorem P_powerAnchor (n : ℕ) (u v : ℝ) :
    P (powerAnchor n u v) = powerAnchor n u v := P_anchor _ _

private theorem pair_powerAnchor (n : ℕ) (u v : ℝ) :
    P (Q (powerAnchor n u v)) = powerAnchor (n+1) u v := by
  simp [powerAnchor, P_Q_anchor, pow_succ', mul_assoc]

private theorem word_normal_form (w : List Bool) :
    ∃ n : ℕ, (∀ u v, wordMap (w.map letter) (anchor u v) = powerAnchor n u v) ∨
      (∀ u v, wordMap (w.map letter) (anchor u v) = Q (powerAnchor n u v)) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, Or.inl (by simp)⟩
  | append_singleton w l ih =>
    obtain ⟨n, direct | tilted⟩ := ih
    · cases l
      · exact ⟨n, Or.inl (by simp [wordMap_append, letter, direct])⟩
      · exact ⟨n, Or.inr (by simp [wordMap_append, letter, direct])⟩
    · cases l
      · exact ⟨n+1, Or.inl (by simp [wordMap_append, letter, tilted, pair_powerAnchor])⟩
      · exact ⟨n, Or.inr (by simp [wordMap_append, letter, tilted, Q.idempotent])⟩

/-- Arbitrary word prefix with a final physical projection to the anchor. -/
noncomputable def returnMap (w : List Bool) (u v : ℝ) : Space :=
  wordMap (w.map letter ++ [P]) (anchor u v)

/-- Normalization holds as an operator on the entire anchor plane, with a
single power for each word. -/
theorem returnMap_normal_form (w : List Bool) :
    ∃ n : ℕ, ∀ u v, returnMap w u v = powerAnchor n u v := by
  obtain ⟨n, direct | tilted⟩ := word_normal_form w
  · exact ⟨n, by simp [returnMap, wordMap_append, direct]⟩
  · exact ⟨n+1, by simp [returnMap, wordMap_append, tilted, pair_powerAnchor]⟩

/-- The alternating open-prefix syntax realizing each diagonal power. -/
def alternating : ℕ → List Bool
  | 0 => []
  | n + 1 => alternating n ++ [true, false]

private theorem alternating_apply (n : ℕ) (u v : ℝ) :
    wordMap ((alternating n).map letter) (anchor u v) = powerAnchor n u v := by
  induction n with
  | zero => simp [alternating]
  | succ n ih => simp [alternating, wordMap_append, letter, ih, pair_powerAnchor]

theorem alternating_return (n : ℕ) (u v : ℝ) :
    returnMap (alternating n) u v = powerAnchor n u v := by
  simp [returnMap, wordMap_append, alternating_apply]

/-- Raw terminal quadratic for the read vector `(1,1,0,0)`. -/
noncomputable def terminal (lam : ℝ) (y : Space) : ℝ :=
  ‖y‖ ^ 2 + 2 * lam * ⟪anchor 1 1, y⟫_ℝ

private theorem terminal_power (n : ℕ) (u v lam : ℝ) :
    terminal lam (powerAnchor n u v) = payoff n u v lam := by
  simp [terminal, powerAnchor, payoff, anchor_inner, anchor_norm_sq]

/-- The Bellman value at the anchor over all finite two-projector returns. -/
noncomputable def bellman (u v lam : ℝ) : ℝ :=
  ⨆ w : List Bool, terminal lam (returnMap w u v)

theorem bellman_eq_powerValue (u v lam : ℝ) : bellman u v lam = powerValue u v lam := by
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨n, h⟩ := returnMap_normal_form w
    exact ⟨n, ((congrArg (terminal lam) (h u v)).trans (terminal_power n u v lam)).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨alternating n, (congrArg (terminal lam) (alternating_return n u v)).trans
      (terminal_power n u v lam)⟩

/-- Every positive alternating return is exposed on a whole open interval. -/
theorem bellman_on_interval (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (threshold (n+1)) ((3/4) * threshold n)) :
    bellman (-1/100) (t/100) 1 = terminal 1 (returnMap (alternating (n+1)) (-1/100) (t/100)) := by
  rw [bellman_eq_powerValue, powerValue_on_interval n ht, alternating_return, terminal_power]

/-- On the physical line, even the graph of the unmodified raw payoff has
no nonzero real polynomial relation in the two variables. -/
theorem bellman_polynomial_relation_eq_zero (F : (ℝ[X])[X])
    (identity : ∀ t : ℝ, F.eval₂ (evalRingHom t) (bellman (-1/100) (t/100) 1) = 0) :
    F = 0 :=
  polynomial_relation_eq_zero F (by simpa only [bellman_eq_powerValue] using identity)

/-- The graph on the physical line is not semialgebraic: no Boolean
combination of finitely many strict bivariate polynomial inequalities
describes it. An arbitrary predicate on the finite truth vector is allowed. -/
theorem bellman_no_polynomial_sign_graph {I : Type*} [Fintype I]
    (p : I → (ℝ[X])[X]) (predicate : (I → Prop) → Prop) :
    ¬ ∀ t y : ℝ, y = bellman (-1/100) (t/100) 1 ↔
      predicate (fun i => 0 < (p i).eval₂ (evalRingHom t) y) := by
  classical
  intro graph
  let s := Finset.univ.filter (fun i => p i ≠ 0)
  have nonzero : (∏ i ∈ s, p i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2
  apply nonzero
  apply bellman_polynomial_relation_eq_zero
  intro t
  rw [Polynomial.eval₂_finsetProd]
  by_contra h
  let z := bellman (-1/100) (t/100) 1
  let value (i : I) (y : ℝ) := (p i).eval₂ (evalRingHom t) y
  have stable : ∀ᶠ y in 𝓝 z, ∀ i, (0 < value i y ↔ 0 < value i z) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : p i = 0
    · simp [value, hi]
    have hn : value i z ≠ 0 := Finset.prod_ne_zero_iff.mp h i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hc : ContinuousAt (value i) z := ((p i).continuous_eval₂ (evalRingHom t)).continuousAt
    rcases lt_or_gt_of_ne hn with neg | pos
    · filter_upwards [hc.eventually (gt_mem_nhds neg)] with y hy
      exact iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge neg.le)
    · filter_upwards [hc.eventually (lt_mem_nhds pos)] with y hy
      exact iff_of_true hy pos
  have inc : ∀ᶠ y in 𝓝[>] z, z < y := self_mem_nhdsWithin
  obtain ⟨y, hy, hy'⟩ := ((stable.filter_mono nhdsWithin_le_nhds).and inc).exists
  have pattern : (fun i => 0 < value i y) = (fun i => 0 < value i z) :=
    funext fun i => propext (hy i)
  apply hy'.ne'
  apply (graph t y).mpr
  change predicate (fun i => 0 < value i y)
  rw [pattern]
  exact (graph t z).mp rfl

private noncomputable def restrictToLine : MvPolynomial (Fin 4) ℝ →+* (ℝ[X])[X] :=
  MvPolynomial.eval₂Hom (C.comp C) ![C (C (-1/100)), C (X * C (1/100)), 1, X]

private theorem restrictToLine_eval (t y : ℝ) (p : MvPolynomial (Fin 4) ℝ) :
    (restrictToLine p).eval₂ (evalRingHom t) y =
      MvPolynomial.eval ![-1/100, t/100, 1, y] p := by
  have homs : (eval₂RingHom (evalRingHom t) y).comp restrictToLine =
      MvPolynomial.eval ![-1/100, t/100, 1, y] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [restrictToLine]
    · intro i
      fin_cases i <;> simp [restrictToLine]
      ring
  exact RingHom.congr_fun homs p

/-- The graph of the full anchor value in `(u,v,λ,y)` has no semialgebraic
description. Restricting any proposed polynomial tests to the physical line
would describe the graph excluded by `bellman_no_polynomial_sign_graph`. -/
theorem bellman_graph_not_semialgebraic {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 4) ℝ) (predicate : (I → Prop) → Prop) :
    ¬ ∀ u v lam y : ℝ, y = bellman u v lam ↔
      predicate (fun i => 0 < MvPolynomial.eval ![u, v, lam, y] (p i)) := by
  intro graph
  apply bellman_no_polynomial_sign_graph (fun i => restrictToLine (p i)) predicate
  intro t y
  simpa only [restrictToLine_eval] using graph (-1/100) (t/100) 1 y

/-- Squared gain for a single diagonal return, before normalization by the
squared norm of the read. -/
noncomputable def powerGain (n : ℕ) : ℝ :=
  (1 - a^n) / (1 + a^n) + (1 - b^n) / (1 + b^n)

private theorem weighted_gap {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (u v : ℝ) :
    ((1-A)/(1+A) + (1-B)/(1+B)) * (u^2 + v^2 - ((A*u)^2 + (B*v)^2)) -
        (A*u + B*v - (u+v))^2 =
      ((1-A)*(1-B))/((1+A)*(1+B)) * ((1+A)*u - (1+B)*v)^2 := by
  field_simp [show 1+A ≠ 0 by positivity, show 1+B ≠ 0 by positivity]
  ring

private theorem power_gain_bound (n : ℕ) (u v : ℝ) :
    (a^n*u + b^n*v - (u+v))^2 ≤
      powerGain n * (u^2 + v^2 - ((a^n*u)^2 + (b^n*v)^2)) := by
  have ha := pow_nonneg (by norm_num [a] : 0 ≤ a) n
  have hb := pow_nonneg (by norm_num [b] : 0 ≤ b) n
  have ha' := pow_le_one₀ (by norm_num [a] : 0 ≤ a) (by norm_num [a] : a ≤ 1) (n := n)
  have hb' := pow_le_one₀ (by norm_num [b] : 0 ≤ b) (by norm_num [b] : b ≤ 1) (n := n)
  rw [← sub_nonneg, powerGain, weighted_gap ha hb]
  exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
    (by positivity)) (sq_nonneg _)

theorem powerGain_lt_two (n : ℕ) : powerGain n < 2 := by
  have each {c : ℝ} (hc : 0 < c) : (1-c)/(1+c) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  unfold powerGain
  linarith [each (pow_pos (by norm_num [a] : 0 < a) n),
    each (pow_pos (by norm_num [b] : 0 < b) n)]

/-- Physical squared drift bound for a single closed word. -/
def WordGainBound (w : List Bool) (c : ℝ) : Prop :=
  ∀ u v, ⟪anchor 1 1, returnMap w u v - anchor u v⟫_ℝ ^ 2 ≤
    c * (2 * loss (w.map letter ++ [P]) (anchor u v))

private theorem wordGainBound_iff {w : List Bool} {n : ℕ}
    (form : ∀ u v, returnMap w u v = powerAnchor n u v) (c : ℝ) :
    WordGainBound w c ↔ ∀ u v : ℝ, (a^n*u + b^n*v - (u+v))^2 ≤
      c * (u^2 + v^2 - ((a^n*u)^2 + (b^n*v)^2)) := by
  unfold WordGainBound
  simp_rw [word_loss]
  change (∀ u v, ⟪anchor 1 1, returnMap w u v - anchor u v⟫_ℝ ^ 2 ≤
      c * (‖anchor u v‖^2 - ‖returnMap w u v‖^2)) ↔ _
  simp only [form, powerAnchor, inner_sub_right, anchor_inner, one_mul, anchor_norm_sq]

/-- For every nonempty alternating return, the exact word gain is attained
at the two reciprocal coordinates `1/(1+aⁿ)` and `1/(1+bⁿ)`. -/
theorem alternating_gain_isLeast (n : ℕ) :
    IsLeast {c : ℝ | WordGainBound (alternating (n+1)) c} (powerGain (n+1)) := by
  constructor
  · exact (wordGainBound_iff (alternating_return _) _).mpr (power_gain_bound _)
  · intro c hc
    let A := a^(n+1)
    let B := b^(n+1)
    have hA : 0 < A := pow_pos (by norm_num [a]) _
    have hB : 0 < B := pow_pos (by norm_num [b]) _
    have hA' : A < 1 := pow_lt_one₀ (by norm_num [a]) (by norm_num [a]) (by omega)
    have hB' : B < 1 := pow_lt_one₀ (by norm_num [b]) (by norm_num [b]) (by omega)
    let u := 1/(1+A)
    let v := 1/(1+B)
    have gain_pos : 0 < powerGain (n+1) :=
      add_pos (div_pos (sub_pos.mpr hA') (by positivity))
        (div_pos (sub_pos.mpr hB') (by positivity))
    have read : A*u + B*v - (u+v) = -powerGain (n+1) := by
      change A*u + B*v - (u+v) = -((1-A)/(1+A) + (1-B)/(1+B))
      dsimp only [u, v]
      ring
    have drop : u^2 + v^2 - ((A*u)^2 + (B*v)^2) = powerGain (n+1) := by
      change u^2 + v^2 - ((A*u)^2 + (B*v)^2) = (1-A)/(1+A) + (1-B)/(1+B)
      dsimp only [u, v]
      field_simp [show 1+A ≠ 0 by positivity, show 1+B ≠ 0 by positivity]
      ring
    have test := (wordGainBound_iff (alternating_return _) c).mp hc u v
    change (A*u + B*v - (u+v))^2 ≤ c * (u^2 + v^2 - ((A*u)^2 + (B*v)^2)) at test
    rw [read, drop, neg_sq, pow_two] at test
    exact (mul_le_mul_iff_left₀ gain_pos).mp test

/-- Every individual finite word has an upper bound strictly below two. -/
theorem word_gain_lt_two (w : List Bool) : ∃ c < 2, WordGainBound w c := by
  obtain ⟨n, form⟩ := returnMap_normal_form w
  exact ⟨powerGain n, powerGain_lt_two n, (wordGainBound_iff form _).mpr (power_gain_bound n)⟩

/-- The least common squared gain is two in physical units. The read has
squared norm two, so the normalized squared gain is one. -/
theorem sharp_squared_gain : IsLeast {c : ℝ | ∀ w, WordGainBound w c} 2 := by
  constructor
  · intro w
    obtain ⟨c, hc, bound⟩ := word_gain_lt_two w
    intro u v
    exact (bound u v).trans (mul_le_mul_of_nonneg_right hc.le
      (mul_nonneg (by norm_num) (loss_nonnegative _ _)))
  · intro c hc
    have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [a] : 0 ≤ a)
      (by norm_num [a] : a < 1)
    have hb := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [b] : 0 ≤ b)
      (by norm_num [b] : b < 1)
    have bounds (n : ℕ) : (a^n + b^n - 2)^2 ≤ c * (2 - ((a^n)^2 + (b^n)^2)) := by
      have test := (wordGainBound_iff (alternating_return n) c).mp (hc (alternating n)) 1 1
      norm_num at test ⊢
      exact test
    have lim := le_of_tendsto_of_tendsto' (((ha.add hb).sub_const (2:ℝ)).pow 2)
      ((((ha.pow 2).add (hb.pow 2)).const_sub (2:ℝ)).const_mul c) bounds
    norm_num at lim
    linarith

theorem read_norm_sq : ‖anchor 1 1‖^2 = 2 := by norm_num [anchor_norm_sq]

/-- The supremum is bounded for every field and multiplier. The physical
gain gives the usual anchor cap on the excess. -/
theorem bellman_bounds (u v lam : ℝ) :
    terminal lam (anchor u v) ≤ bellman u v lam ∧
      bellman u v lam ≤ terminal lam (anchor u v) + 2 * lam^2 := by
  have upper (w : List Bool) :
      terminal lam (returnMap w u v) ≤ terminal lam (anchor u v) + 2 * lam^2 := by
    have gain := sharp_squared_gain.1 w u v
    rw [word_loss] at gain
    change ⟪anchor 1 1, returnMap w u v - anchor u v⟫_ℝ ^ 2 ≤
      2 * (‖anchor u v‖ ^ 2 - ‖returnMap w u v‖ ^ 2) at gain
    rw [inner_sub_right] at gain
    unfold terminal
    nlinarith only [gain, sq_nonneg
      (⟪anchor 1 1, returnMap w u v⟫_ℝ - ⟪anchor 1 1, anchor u v⟫_ℝ - 2*lam)]
  refine ⟨?_, ciSup_le upper⟩
  have bdd : BddAbove (Set.range (fun w => terminal lam (returnMap w u v))) :=
    ⟨_, by rintro _ ⟨w, rfl⟩; exact upper w⟩
  have lower := le_ciSup (f := fun w => terminal lam (returnMap w u v)) bdd []
  calc
    terminal lam (anchor u v) = terminal lam (returnMap [] u v) := by simp [returnMap]
    _ ≤ _ := lower

private noncomputable def linePolynomial {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : QuadraticForm ℝ E) (x d : E) : ℝ[X] :=
  C (q x) + C (QuadraticMap.polar q x d) * X + C (q d) * X^2

private theorem linePolynomial_eval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : QuadraticForm ℝ E) (x d : E) (t : ℝ) :
    (linePolynomial q x d).eval t = q (x + t • d) := by
  rw [QuadraticMap.map_add q, q.map_smul, q.polar_smul_right]
  simp [linePolynomial]
  ring

private theorem augmented_line (t : ℝ) :
    (anchor (-1/100) (t/100), (1:ℝ)) =
      (anchor (-1/100) 0, (1:ℝ)) + t • (anchor 0 (1/100), (0:ℝ)) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [anchor]
    ring
  · simp

/-- A fixed start node cannot represent the exact value by any finite
maximum of real quadratic forms in the physical field and multiplier. -/
theorem no_finite_quadratic_max {I : Type*} [Fintype I] [Nonempty I]
    (pieces : I → QuadraticForm ℝ (Space × ℝ)) :
    ¬ ∀ u v lam, bellman u v lam = RemeshingQuadraticEnvelope.maxValue
      (fun i x => pieces i x) (anchor u v, lam) := by
  intro represent
  let x : Space × ℝ := (anchor (-1/100) 0, 1)
  let d : Space × ℝ := (anchor 0 (1/100), 0)
  apply no_finite_polynomial_cover (fun i => linePolynomial (pieces i) x d)
  intro t
  obtain ⟨i, _, eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => pieces i (anchor (-1/100) (t/100), (1:ℝ)))
  refine ⟨i, ?_⟩
  rw [← bellman_eq_powerValue, represent, linePolynomial_eval]
  exact eq.trans (congrArg (pieces i) (augmented_line t))

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.returnMap_normal_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms returnMap_normal_form

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.sharp_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sharp_squared_gain

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.bellman_no_polynomial_sign_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bellman_no_polynomial_sign_graph

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.bellman_graph_not_semialgebraic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bellman_graph_not_semialgebraic

/-- info: 'Max.RemeshingQuadraticEnvelopeObstruction.no_finite_quadratic_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_finite_quadratic_max

end Max.RemeshingQuadraticEnvelopeObstruction
