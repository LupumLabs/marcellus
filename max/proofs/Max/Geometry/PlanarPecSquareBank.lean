import Max.Whitney.EllipsoidCurlVerifiedChecks
import Max.Generated.PlanarPecSquareBankSource
import Max.Geometry.PlanarPecSquareBankReference
import Max.Remeshing.RemeshingObservationResidualWord
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Exact covariance checks in the energy coordinates of the PEC square

The extracted leaves supply the arithmetic semantics. `ProductTrace`, `GramSlackTrace`
and `Square.MassTrace` describe the successful iterations of the native matrix loops.
`Square.checked_word_error` uses these traces, the physical reference identities, and
the declared durations. The native capture and replay drivers are exercised by the Rust tests.
-/

namespace Max.PlanarPecSquareBank

open Matrix
open scoped Matrix InnerProductSpace
open RemeshingObservationResidualWord

set_option autoImplicit false

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

private theorem pair_nonneg (b x y : ℝ) :
    0 ≤ |b| * (x ^ 2 + y ^ 2) + 2 * b * x * y := by
  by_cases h : 0 ≤ b
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (x + y))]
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sq_nonneg (x - y))]

/-- The two row checks cover every vector, including cross terms. -/
theorem psd_two (S : Mat 2 2) (symm : Sᵀ = S)
    (first : |S 0 1| ≤ S 0 0) (second : |S 1 0| ≤ S 1 1) : S.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symm)
  intro x
  have flip : S 1 0 = S 0 1 := congrFun (congrFun symm 0) 1
  rw [flip] at second
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, flip]
  nlinarith only [mul_nonneg (sub_nonneg.mpr first) (sq_nonneg (x 0)),
    mul_nonneg (sub_nonneg.mpr second) (sq_nonneg (x 1)), pair_nonneg (S 0 1) (x 0) (x 1)]

/-- Three simultaneous margins imply the joint signed-output inequality. -/
theorem psd_three (S : Mat 3 3) (symm : Sᵀ = S)
    (first : |S 0 1| + |S 0 2| ≤ S 0 0) (second : |S 1 0| + |S 1 2| ≤ S 1 1)
    (third : |S 2 0| + |S 2 1| ≤ S 2 2) : S.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symm)
  intro x
  have h10 : S 1 0 = S 0 1 := congrFun (congrFun symm 0) 1
  have h20 : S 2 0 = S 0 2 := congrFun (congrFun symm 0) 2
  have h21 : S 2 1 = S 1 2 := congrFun (congrFun symm 1) 2
  rw [h10] at second
  rw [h20, h21] at third
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  nlinarith only [mul_nonneg (sub_nonneg.mpr first) (sq_nonneg (x 0)),
    mul_nonneg (sub_nonneg.mpr second) (sq_nonneg (x 1)),
    mul_nonneg (sub_nonneg.mpr third) (sq_nonneg (x 2)),
    pair_nonneg (S 0 1) (x 0) (x 1), pair_nonneg (S 0 2) (x 0) (x 2),
    pair_nonneg (S 1 2) (x 1) (x 2)]

def rotation (rate : ℝ) : Mat 2 2 := !![0, rate; -rate, 0]

def covariance (first cross second : ℝ) : Mat 2 2 := !![first, cross; cross, second]

theorem covariance_commutes {rate first cross second : ℝ}
    (test : rate = 0 ∨ cross = 0 ∧ first = second) :
    covariance first cross second * rotation rate = rotation rate * covariance first cross second := by
  rcases test with rfl | ⟨rfl, rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [covariance, rotation, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem rotation_skew (rate : ℝ) : (rotation rate)ᵀ = -rotation rate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

section Replay

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open MaxPlanarPecSquareBankSource.planar_pec_bank.kernel
open EllipsoidCurlWordReplay (Valid value)
open EllipsoidCurlArithmetic (add_sound sub_sound mul_sound compare_sound)
open EllipsoidCurlVerifiedChecks (same_sound at_most_sound)
open EllipsoidCurlVerifiedChecks.Exact (from_word_sound)

/-- The represented rational, embedded exactly into the real energy calculation. -/
def realValue (word : Rational) : ℝ := (value word : ℝ)

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, run⟩
  | fail e => simp at run
  | div => simp at run

private theorem zero_valid : Valid Rational.ZERO := by norm_num [Valid, Rational.ZERO]
private theorem zero_real : realValue Rational.ZERO = 0 := by
  norm_num [realValue, value, Rational.ZERO]

private theorem same_real {x y : Rational} (run : x.same y = ok true) :
    realValue x = realValue y := congrArg (fun q : ℚ => (q : ℝ)) (same_sound run)

theorem dot_step_sound {s l r o : Rational} (valid : Valid s)
    (run : dot_step s l r = ok (some o)) :
    Valid o ∧ realValue o = realValue s + realValue l * realValue r := by
  unfold dot_step at run
  obtain ⟨_ | term, prod, add⟩ := bind_success run
  · cases add
  obtain ⟨vt, ht⟩ := mul_sound prod
  obtain ⟨vo, ho⟩ := add_sound valid vt add
  refine ⟨vo, ?_⟩
  simp only [realValue, ho, ht, Rat.cast_add, Rat.cast_mul]

theorem identity_entry_sound {x : Rational} {diagonal : Bool}
    (run : identity_entry x diagonal = ok true) : realValue x = if diagonal then 1 else 0 := by
  cases diagonal with
  | false => exact (same_real (by simpa only [identity_entry, Bool.false_eq_true, if_false] using run)).trans zero_real
  | true =>
    simp only [identity_entry, if_true] at run
    obtain ⟨one, create, eq⟩ := bind_success run
    have oneVal := (from_word_sound (by decide) create).2
    calc
      realValue x = realValue one := same_real eq
      _ = 1 := by norm_num [realValue, oneVal]

theorem commutes_sound {r a b d : Rational} (run : commutes r a b d = ok true) :
    covariance (realValue a) (realValue b) (realValue d) * rotation (realValue r) =
      rotation (realValue r) * covariance (realValue a) (realValue b) (realValue d) := by
  apply covariance_commutes
  unfold commutes at run
  obtain ⟨zero, rz, rest⟩ := bind_success run
  cases zero with
  | true => exact Or.inl ((same_real rz).trans zero_real)
  | false =>
    obtain ⟨cross, bz, tail⟩ := bind_success rest
    cases cross with
    | false => cases tail
    | true => exact Or.inr ⟨(same_real bz).trans zero_real, same_real tail⟩

private theorem at_most_false {x y : Rational} (hx : Valid x) (hy : Valid y)
    (run : x.at_most y = ok (some false)) : value y < value x := by
  unfold Rational.at_most at run
  obtain ⟨_ | ord, cmp, rest⟩ := bind_success run
  · cases rest
  cases ord with
  | lt => cases rest
  | eq => cases rest
  | gt => exact compare_sound hx hy cmp

private theorem subtract_abs_sound {d a o : Rational} (vd : Valid d) (va : Valid a)
    (run : subtract_abs d a = ok (some o)) :
    Valid o ∧ value o = value d - |value a| := by
  unfold subtract_abs at run
  obtain ⟨_ | b, sign, tail⟩ := bind_success run
  · cases tail
  have zero : value Rational.ZERO = 0 := by norm_num [value, Rational.ZERO]
  cases b with
  | true =>
    have pos := at_most_sound zero_valid va sign
    rw [zero] at pos
    simpa only [abs_of_nonneg pos] using sub_sound vd va tail
  | false =>
    have neg := at_most_false zero_valid va sign
    rw [zero] at neg
    simpa only [abs_of_neg neg, sub_neg_eq_add] using add_sound vd va tail

theorem row_has_margin_sound {d a b : Rational} (vd : Valid d) (va : Valid a) (vb : Valid b)
    (run : row_has_margin d a b = ok (some true)) :
    |realValue a| + |realValue b| ≤ realValue d := by
  unfold row_has_margin at run
  obtain ⟨_ | bal, sub1, tail⟩ := bind_success run
  · cases tail
  obtain ⟨_ | margin, sub2, test⟩ := bind_success tail
  · cases test
  obtain ⟨valid, hb⟩ := subtract_abs_sound vd va sub1
  obtain ⟨vm, hm⟩ := subtract_abs_sound valid vb sub2
  have h := at_most_sound zero_valid vm test
  rw [hm, hb, show value Rational.ZERO = 0 by norm_num [value, Rational.ZERO]] at h
  have marginQ : |value a| + |value b| ≤ value d := by linarith only [h]
  unfold realValue
  exact_mod_cast marginQ

/-- Successive native dot steps from the initial accumulator, in row/column order. -/
inductive DotTrace : Rational → List (Rational × Rational) → Rational → Prop where
  | nil (s : Rational) : DotTrace s [] s
  | cons {s l r t out : Rational} {rest : List (Rational × Rational)} :
    dot_step s l r = ok (some t) → DotTrace t rest out → DotTrace s ((l, r) :: rest) out

theorem DotTrace.sound {s out : Rational} {pairs : List (Rational × Rational)}
    (trace : DotTrace s pairs out) (valid : Valid s) :
    Valid out ∧ realValue out = realValue s +
      (pairs.map (fun p => realValue p.1 * realValue p.2)).sum := by
  induction trace with
  | nil => simp [valid]
  | cons run _ ih =>
    obtain ⟨vt, val⟩ := dot_step_sound valid run
    obtain ⟨vo, done⟩ := ih vt
    exact ⟨vo, by simpa [val, add_assoc] using done⟩

abbrev Words (m n : ℕ) := Matrix (Fin m) (Fin n) Rational

def decoded {m n : ℕ} (W : Words m n) : Mat m n := fun i j => realValue (W i j)

/-- A complete multiply covers all inner coordinates of every returned cell. -/
def ProductTrace {m k n : ℕ} (A : Words m k) (B : Words k n) (C : Words m n) : Prop :=
  ∀ i j, DotTrace Rational.ZERO (List.ofFn fun l => (A i l, B l j)) (C i j)

theorem product_sound {m k n : ℕ} {A : Words m k} {B : Words k n} {C : Words m n}
    (p : ProductTrace A B C) : decoded C = decoded A * decoded B := by
  ext i j
  simpa only [decoded, Matrix.mul_apply, zero_real, zero_add, List.map_ofFn, Function.comp_apply,
    List.sum_ofFn] using ((p i j).sound zero_valid).2

/-- In particular, successful integer identity checks bind the inverse to this matrix. -/
theorem checked_inverse {n : ℕ} {H Hi I : Words n n} (prod : ProductTrace H Hi I)
    (checks : ∀ i j, identity_entry (I i j) (decide (i = j)) = ok true) :
    decoded H * decoded Hi = 1 := by
  rw [← product_sound prod]
  ext i j
  simpa only [decoded, Matrix.one_apply, decide_eq_true_eq] using identity_entry_sound (checks i j)

def DifferenceTrace {m n : ℕ} (A B C : Words m n) : Prop :=
  ∀ i j, Valid (A i j) ∧ Valid (B i j) ∧ (A i j).sub (B i j) = ok (some (C i j))

theorem difference_sound {m n : ℕ} {A B C : Words m n} (p : DifferenceTrace A B C) :
    decoded C = decoded A - decoded B := by
  ext i j
  obtain ⟨va, vb, sub⟩ := p i j
  simp only [decoded, realValue, Matrix.sub_apply, (sub_sound va vb sub).2, Rat.cast_sub]

/-- The two multiplication traces and a final checked subtraction bind a slack to
the rows and inverse energy matrix used to compute it. -/
def GramSlackTrace {m n : ℕ} (upper : Mat m m) (rows : Mat m n) (metric : Mat n n)
    (slack : Words m m) : Prop :=
  ∃ (u : Words m m) (r : Words m n) (h : Words n n) (weighted : Words m n) (gram : Words m m),
    decoded u = upper ∧ decoded r = rows ∧ decoded h = metric ∧
    ProductTrace r h weighted ∧ ProductTrace weighted rᵀ gram ∧ DifferenceTrace u gram slack

theorem GramSlackTrace.sound {m n : ℕ} {upper : Mat m m} {rows : Mat m n} {metric : Mat n n}
    {slack : Words m m} (trace : GramSlackTrace upper rows metric slack) :
    decoded slack = upper - rows * metric * rowsᵀ := by
  obtain ⟨u, r, h, w, g, rfl, rfl, rfl, weights, gram, sub⟩ := trace
  rw [difference_sound sub, product_sound gram, product_sound weights]
  rfl

structure PairMargins (S : Words 2 2) : Prop where
  valid : ∀ i j, Valid (S i j)
  symmetry : (S 0 1).same (S 1 0) = ok true
  first : row_has_margin (S 0 0) (S 0 1) Rational.ZERO = ok (some true)
  second : row_has_margin (S 1 1) (S 1 0) Rational.ZERO = ok (some true)

theorem PairMargins.psd {S : Words 2 2} (h : PairMargins S) : (decoded S).PosSemidef := by
  apply psd_two
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [decoded, same_real h.symmetry]
  · simpa only [decoded, zero_real, abs_zero, add_zero] using
      row_has_margin_sound (h.valid _ _) (h.valid _ _) zero_valid h.first
  · simpa only [decoded, zero_real, abs_zero, add_zero] using
      row_has_margin_sound (h.valid _ _) (h.valid _ _) zero_valid h.second

structure TripleMargins (S : Words 3 3) : Prop where
  valid : ∀ i j, Valid (S i j)
  symmetry01 : (S 0 1).same (S 1 0) = ok true
  symmetry12 : (S 1 2).same (S 2 1) = ok true
  symmetry20 : (S 2 0).same (S 0 2) = ok true
  first : row_has_margin (S 0 0) (S 0 1) (S 0 2) = ok (some true)
  second : row_has_margin (S 1 1) (S 1 2) (S 1 0) = ok (some true)
  third : row_has_margin (S 2 2) (S 2 0) (S 2 1) = ok (some true)

theorem TripleMargins.psd {S : Words 3 3} (h : TripleMargins S) : (decoded S).PosSemidef := by
  apply psd_three
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [decoded, same_real h.symmetry01, same_real h.symmetry12, same_real h.symmetry20]
  · exact row_has_margin_sound (h.valid _ _) (h.valid _ _) (h.valid _ _) h.first
  · simpa only [decoded, add_comm] using row_has_margin_sound
      (h.valid _ _) (h.valid _ _) (h.valid _ _) h.second
  · exact row_has_margin_sound (h.valid _ _) (h.valid _ _) (h.valid _ _) h.third

end Replay

section Energy

variable {X Y O : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup O] [InnerProductSpace ℝ O]
  {n m k : ℕ} {H : Mat n n} {G : Mat m m} {L : Mat k k}

/-- A coordinate isomorphism and the matrix of the actual Hilbert inner product in it. -/
structure EnergyChart (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
    (H : Mat n n) where
  coords : X ≃ₗ[ℝ] (Fin n → ℝ)
  inner_eq : ∀ x y, ⟪x, y⟫_ℝ = coords x ⬝ᵥ (H *ᵥ coords y)

/-- The linear transformation represented by a matrix between the two charts. -/
def EnergyChart.map (s : EnergyChart X H) (t : EnergyChart Y G) (M : Mat m n) : X →ₗ[ℝ] Y :=
  t.coords.symm.toLinearMap.comp (M.mulVecLin.comp s.coords.toLinearMap)

@[simp] theorem coordinates_map (s : EnergyChart X H) (t : EnergyChart Y G) (M : Mat m n)
    (x : X) : t.coords (s.map t M x) = M *ᵥ s.coords x := by
  simp [EnergyChart.map]

private theorem map_comp (s : EnergyChart X H) (t : EnergyChart Y G) (u : EnergyChart O L)
    (A : Mat k m) (B : Mat m n) : (t.map u A).comp (s.map t B) = s.map u (A * B) := by
  ext x
  apply u.coords.injective
  simp [mulVec_mulVec]

private theorem map_sub (s : EnergyChart X H) (t : EnergyChart Y G) (A B : Mat m n) :
    s.map t A - s.map t B = s.map t (A - B) := by
  ext x
  apply t.coords.injective
  simp [sub_mulVec]

private theorem transpose_pair (A : Mat m n) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ O]

/-- The inverse is checked in the source metric. It enters the bank/output Gram on the
source side of the transpose. -/
theorem adjoint_coordinates (s : EnergyChart X H) (t : EnergyChart Y (1 : Mat m m))
    (A : Mat m n) {Hi : Mat n n} (inverse : H * Hi = 1) (y : Y) :
    s.coords ((s.map t A).adjoint y) = Hi *ᵥ (Aᵀ *ᵥ t.coords y) := by
  apply_fun s.coords.symm using s.coords.symm.injective
  rw [s.coords.symm_apply_apply]
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right, t.inner_eq, s.inner_eq, s.coords.apply_symm_apply,
    coordinates_map, one_mulVec, transpose_pair, mulVec_mulVec, inverse, one_mulVec]

theorem adjoint_norm_sq (s : EnergyChart X H) (t : EnergyChart Y (1 : Mat m m))
    (A : Mat m n) {Hi : Mat n n} (inverse : H * Hi = 1) (y : Y) :
    ‖(s.map t A).adjoint y‖ ^ 2 = t.coords y ⬝ᵥ ((A * Hi * Aᵀ) *ᵥ t.coords y) := by
  rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_right, t.inner_eq, one_mulVec,
    coordinates_map, adjoint_coordinates s t A inverse, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, dotProduct_comm]

/-- The original matrix equation represents skew-adjointness in the prescribed mass. -/
theorem mass_skew (s : EnergyChart X H) (K : Mat n n) (skew : Kᵀ * H = -(H * K)) :
    (s.map s K).adjoint = -s.map s K := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [LinearMap.adjoint_inner_right, s.inner_eq, coordinates_map, transpose_pair, mulVec_mulVec,
    skew, LinearMap.neg_apply, s.inner_eq, map_neg, coordinates_map, neg_mulVec, mulVec_neg,
    mulVec_mulVec]

omit [FiniteDimensional ℝ Y] in
private theorem frame_psd (t : EnergyChart Y (1 : Mat m m)) (Ξ : Mat m m)
    (psd : Ξ.PosSemidef) : LinearMap.BilinForm.IsPosSemidef ((innerₗ Y).comp (t.map t Ξ)) := by
  have symm : Ξᵀ = Ξ := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using psd.isHermitian
  constructor
  · constructor
    intro x y
    change ⟪t.map t Ξ x, y⟫_ℝ = ⟪t.map t Ξ y, x⟫_ℝ
    rw [t.inner_eq, t.inner_eq, coordinates_map, coordinates_map, one_mulVec, one_mulVec,
      transpose_pair, symm, dotProduct_comm]
  · constructor
    intro x
    change 0 ≤ ⟪t.map t Ξ x, x⟫_ℝ
    rw [t.inner_eq, one_mulVec, coordinates_map, dotProduct_comm]
    simpa only [star_trivial] using psd.dotProduct_mulVec_nonneg (t.coords x)

private theorem slack_le {S T : Mat m m} (psd : (S - T).PosSemidef) (x : Fin m → ℝ) :
    x ⬝ᵥ (T *ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using
    psd.dotProduct_mulVec_nonneg x

omit [FiniteDimensional ℝ Y] in
private theorem identity_energy (t : EnergyChart Y (1 : Mat m m)) (a : ℝ) (y : Y) :
    t.coords y ⬝ᵥ (((a • (1 : Mat m m))) *ᵥ t.coords y) = a * ‖y‖ ^ 2 := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
    t.inner_eq, one_mulVec]

/-- The finite covariance test implies the original-history output error for each vector
and each declared word. The domain chart uses the pulled-back physical mass, and the
three slacks are formed from the actual residual, generator defect and output decoder. -/
theorem word_bound_of_original_metric
    (M : Mat 16 16) (Z : Mat 16 14) (s : EnergyChart X (Zᵀ * M * Z))
    (t : EnergyChart Y (1 : Mat 2 2)) (u : EnergyChart O (1 : Mat 3 3))
    (Hi K : Mat 14 14) (B : Mat 2 14) (F : Mat 3 14) (C : Mat 3 2)
    (A Ξ : Mat 2 2) (η δ : ℝ)
    (inverse : (Zᵀ * M * Z) * Hi = 1)
    (skew : Kᵀ * (Zᵀ * M * Z) = -((Zᵀ * M * Z) * K)) (reducedSkew : Aᵀ = -A)
    (positive : Ξ.PosSemidef) (commutes : Ξ * A = A * Ξ)
    (hn : 0 ≤ η) (dn : 0 ≤ δ)
    (output : ((η ^ 2) • (1 : Mat 3 3) -
      (F - C * B) * Hi * (F - C * B)ᵀ).PosSemidef)
    (defect : (Ξ - (B * K - A * B) * Hi * (B * K - A * B)ᵀ).PosSemidef)
    (observed : ((δ ^ 2) • (1 : Mat 3 3) - C * Ξ * Cᵀ).PosSemidef)
    (word : List (MidpointPair (s.map s K) (t.map t A))) (x : X) :
    ‖s.map u F (wordMap (fun e => e.original.advance) word x) -
      t.map u C (wordMap (fun e => e.reduced.advance) word (s.map t B x))‖ ≤
      (η + (word.map (fun e => |e.duration| * δ)).sum) * ‖x‖ := by
  refine word_read_error_le_of_commuting_covariance (s.map t B) (s.map u F) (t.map u C) word
    (t.map t Ξ) (frame_psd t Ξ positive) ?_ (mass_skew s K skew) ?_ hn dn ?_ ?_ ?_ x
  · rw [map_comp, map_comp, commutes]
  · exact mass_skew t A (by simpa only [mul_one, one_mul] using reducedSkew)
  · intro y
    rw [map_comp, map_sub, adjoint_norm_sq _ _ _ inverse, ← identity_energy u (η ^ 2) y]
    exact slack_le output _
  · intro y
    rw [generatorDefect, map_comp, map_comp, map_sub, adjoint_norm_sq _ _ _ inverse,
      t.inner_eq, one_mulVec, coordinates_map, dotProduct_comm (Ξ *ᵥ t.coords y)]
    exact slack_le defect _
  · intro y
    rw [t.inner_eq, one_mulVec, coordinates_map,
      adjoint_coordinates t u C (Hi := 1) (one_mul 1) y, one_mulVec,
      ← identity_energy u (δ ^ 2) y]
    rw [← transpose_pair C, dotProduct_comm (C *ᵥ _), mulVec_mulVec, mulVec_mulVec]
    exact slack_le observed _

end Energy

/-- Coordinate states with the norm induced by their positive definite mass. -/
def MassState {n : ℕ} (H : Mat n n) (_ : H.PosDef) := Fin n → ℝ

namespace MassState

variable {n : ℕ} (H : Mat n n) (positive : H.PosDef)

noncomputable instance : NormedAddCommGroup (MassState H positive) :=
  H.toNormedAddCommGroup positive
noncomputable instance : InnerProductSpace ℝ (MassState H positive) :=
  H.toInnerProductSpace positive.posSemidef
instance : FiniteDimensional ℝ (MassState H positive) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

/-- These coordinates realize the given energy matrix as an inner product. -/
noncomputable def chart : EnergyChart (MassState H positive) H where
  coords := LinearEquiv.refl ℝ _
  inner_eq x y := by
    change (H *ᵥ y) ⬝ᵥ star x = x ⬝ᵥ (H *ᵥ y)
    rw [star_trivial, dotProduct_comm]

end MassState

/-- Real skew-adjoint generators have a midpoint solve for every duration. -/
noncomputable def skewStep {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (K : X →ₗ[ℝ] X) (skew : K.adjoint = -K) (h : ℝ) :
    CayleyStep h K := by
  have diag (x : X) : ⟪x, K x⟫_ℝ = 0 := by
    have eq := K.adjoint_inner_right x x
    rw [skew, LinearMap.neg_apply, inner_neg_right, real_inner_comm (K x) x] at eq
    rw [real_inner_comm]
    linarith only [eq]
  have kernel (z : X) (zero : denominator h K z = 0) : z = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have pair := congrArg (fun v => ⟪z, v⟫_ℝ) zero
    simpa only [denominator, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      inner_sub_right, real_inner_smul_right, diag, mul_zero, sub_zero, inner_zero_right] using pair
  have inj : Function.Injective (denominator h K) := by
    intro x y eq
    apply sub_eq_zero.mp
    exact kernel _ (by rw [_root_.map_sub, eq, sub_self])
  let e := LinearEquiv.ofInjectiveEndo (denominator h K) inj
  exact ⟨e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩

/-- This is the exact matrix used for the two retained coordinates. -/
noncomputable def rotationAdvance (q : ℝ) : Mat 2 2 :=
  (1 + q ^ 2)⁻¹ • !![1 - q ^ 2, 2 * q; -(2 * q), 1 - q ^ 2]

private theorem rotation_denominator (h r : ℝ) :
    (1 - (h / 2) • rotation r) * rotationAdvance (h * r / 2) = 1 + (h / 2) • rotation r := by
  have pos : 1 + (h * r / 2) ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotationAdvance, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> ring

theorem rotation_advance {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (t : EnergyChart Y (1 : Mat 2 2)) (h r : ℝ) (e : CayleyStep h (t.map t (rotation r)))
    (y : Y) : t.coords (e.advance y) = rotationAdvance (h * r / 2) *ᵥ t.coords y := by
  let q := h * r / 2
  let after := t.map t (rotationAdvance q) y
  have solves : denominator h (t.map t (rotation r)) after =
      ((LinearMap.id : Y →ₗ[ℝ] Y) + (h / 2) • t.map t (rotation r)) y := by
    apply t.coords.injective
    simp only [denominator, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, _root_.map_sub, map_add, map_smul, after, coordinates_map]
    have eq := congrArg (fun A : Mat 2 2 => A *ᵥ t.coords y) (rotation_denominator h r)
    simpa only [← mulVec_mulVec, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, q] using eq
  change t.coords (e.solve (((LinearMap.id : Y →ₗ[ℝ] Y) + (h / 2) • t.map t (rotation r)) y)) = _
  rw [← solves, e.right_apply]
  exact coordinates_map t t _ y

section Lift

variable {X U Y : Type*} [NormedAddCommGroup X] [Module ℝ X] [NormedAddCommGroup U] [Module ℝ U]
  [AddCommGroup Y] [Module ℝ Y] {K : X →ₗ[ℝ] X} {J : U →ₗ[ℝ] U} {A : Y →ₗ[ℝ] Y}

/-- A physical step and a chart/bank pair for the same elapsed duration. -/
structure LiftedStep (J : U →ₗ[ℝ] U) (K : X →ₗ[ℝ] X) (A : Y →ₗ[ℝ] Y) where
  pair : MidpointPair K A
  physical : CayleyStep pair.duration J

/-- Intertwining the generators lifts every chart prefix to the unconstrained physical solve. -/
theorem lifted_word (Z : X →ₗ[ℝ] U) (invariant : Z.comp K = J.comp Z)
    (word : List (LiftedStep J K A)) (x : X) :
    wordMap (fun e => e.physical.advance) word (Z x) =
      Z (wordMap (fun e => e.original.advance) (word.map LiftedStep.pair) x) := by
  induction word generalizing x with
  | nil => rfl
  | cons e rest ih =>
    have defect : generatorDefect Z K J = 0 := sub_eq_zero.mpr invariant
    have step := cayley_defect e.pair.original e.physical Z x
    rw [defect, LinearMap.zero_apply, map_zero, smul_zero, sub_eq_zero] at step
    simpa only [wordMap, List.map_cons, LinearMap.comp_apply, ← step] using
      ih (e.pair.original.advance x)

end Lift

namespace Square

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)
open MaxPlanarPecSquareBankSource.planar_pec_bank.kernel
open RemeshingWhitneyControls (realMat)
open PlanarPecSquareBankReference (originalMass originalGenerator chart mass inverseMass
  generator output selector projection constraints referenceIdentitiesReal)

noncomputable section

abbrev Original := MassState (realMat originalMass) PlanarPecSquareBankReference.original_mass_posDef
abbrev Constrained := MassState (realMat mass) PlanarPecSquareBankReference.mass_posDef
abbrev Bank := MassState (1 : Mat 2 2) Matrix.PosDef.one
abbrev Output := MassState (1 : Mat 3 3) Matrix.PosDef.one

def physical := MassState.chart (realMat originalMass) PlanarPecSquareBankReference.original_mass_posDef
def source := MassState.chart (realMat mass) PlanarPecSquareBankReference.mass_posDef
def bank := MassState.chart (1 : Mat 2 2) Matrix.PosDef.one
def outputs := MassState.chart (1 : Mat 3 3) Matrix.PosDef.one

private theorem mass_formula : realMat mass = (realMat chart)ᵀ * realMat originalMass * realMat chart :=
  referenceIdentitiesReal.1

private def pulled : EnergyChart Constrained ((realMat chart)ᵀ * realMat originalMass * realMat chart) where
  coords := source.coords
  inner_eq x y := by rw [← mass_formula]; exact source.inner_eq x y

private def lift : Constrained →ₗ[ℝ] Original := source.map physical (realMat chart)
private def originalDrift := physical.map physical (realMat originalGenerator)
private def drift := source.map source (realMat generator)

private theorem lift_invariant : lift.comp drift = originalDrift.comp lift := by
  simp only [lift, drift, originalDrift, map_comp, referenceIdentitiesReal.2.2.1]

private theorem lift_norm (x : Constrained) : ‖lift x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, physical.inner_eq,
    source.inner_eq, lift, coordinates_map, transpose_pair, mulVec_mulVec, mulVec_mulVec,
    ← mass_formula]

private def originalStep (h : ℝ) : CayleyStep h originalDrift :=
  skewStep _ (mass_skew physical _ (eq_neg_of_add_eq_zero_left
    PlanarPecSquareBankReference.original_mass_skew_real)) h

private def physicalPair (r h : ℝ) : LiftedStep originalDrift drift (bank.map bank (rotation r)) where
  pair := ⟨h, skewStep _ (mass_skew source _
    (eq_neg_of_add_eq_zero_left referenceIdentitiesReal.2.2.2.1)) h,
    skewStep _ (mass_skew bank _ (by simpa only [mul_one, one_mul] using rotation_skew r)) h⟩
  physical := originalStep h

private theorem wordMap_map {α β S : Type*} [AddCommGroup S] [Module ℝ S]
    (f : α → β) (g : β → S →ₗ[ℝ] S) (l : List α) :
    wordMap g (l.map f) = wordMap (fun a => g (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, wordMap, ih]

/-- Original constrained state recovered from the two pivot equations. -/
def initialChart (x : Original) : Constrained := physical.map source (realMat selector) x

private theorem initial_lift (x : Original) (legal : realMat constraints *ᵥ physical.coords x = 0) :
    lift (initialChart x) = x := by
  apply physical.coords.injective
  simpa only [lift, initialChart, coordinates_map] using
    PlanarPecSquareBankReference.chart_complete (physical.coords x) legal

/-- Exact full-reference reading after a list of physical midpoint steps. -/
def originalRead (times : List ℝ) (x : Original) : Output :=
  physical.map outputs (realMat projection) (wordMap (fun h => (originalStep h).advance) times x)

/-- The decoder propagates only the two coordinates supplied at capture. -/
def bankRun (rate : ℝ) : List ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | [], y => y
  | h :: rest, y => bankRun rate rest (rotationAdvance (h * rate / 2) *ᵥ y)

private theorem bank_run_eq (r : ℝ) (times : List ℝ) (y : Bank) :
    bank.coords (wordMap (fun e => e.reduced.advance)
      (times.map (fun h => (physicalPair r h).pair)) y) = bankRun r times (bank.coords y) := by
  induction times generalizing y with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.map_cons, wordMap, LinearMap.comp_apply, bankRun, ih]
    exact congrArg (bankRun r rest) (rotation_advance bank h r (physicalPair r h).pair.reduced y)

/-- The signed candidate coefficients and the two nonnegative error bounds. -/
structure Witness where
  encoder : Words 2 14
  decoder : Words 3 2
  rate : Rational
  first : Rational
  cross : Rational
  second : Rational
  eta : Rational
  delta : Rational

/-- Symmetric covariance reconstructed from the three supplied upper-triangle entries. -/
def xiWords (w : Witness) : Words 2 2 := !![w.first, w.cross; w.cross, w.second]

private theorem xi_decode (w : Witness) : decoded (xiWords w) =
    covariance (realValue w.first) (realValue w.cross) (realValue w.second) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Checked products for `M Z`, the physical pullback, and its proposed inverse.
The same inverse is used in the reconstruction and intertwining Grams. -/
def MassTrace : Prop :=
  ∃ (m : Words 16 16) (z weighted : Words 16 14) (h hi identity : Words 14 14),
    decoded m = realMat originalMass ∧ decoded z = realMat chart ∧
    decoded hi = realMat inverseMass ∧ ProductTrace m z weighted ∧ ProductTrace zᵀ weighted h ∧
    ProductTrace h hi identity ∧ ∀ i j, identity_entry (identity i j) (decide (i = j)) = ok true

theorem MassTrace.inverse (trace : MassTrace) :
    ((realMat chart)ᵀ * realMat originalMass * realMat chart) * realMat inverseMass = 1 := by
  obtain ⟨m, z, weighted, h, hi, identity, physicalMass, geometry, inverse, weight, pull, prod,
    checks⟩ := trace
  have bound := checked_inverse prod checks
  rw [product_sound pull, product_sound weight] at bound
  change ((decoded z)ᵀ * (decoded m * decoded z)) * decoded hi = 1 at bound
  rwa [geometry, physicalMass, inverse, ← Matrix.mul_assoc] at bound

/-- Successful captured row checks, with the entries tied to the complete Gram computations. -/
structure Checks (w : Witness) : Prop where
  mass : MassTrace
  eta_nonneg : 0 ≤ realValue w.eta
  delta_nonneg : 0 ≤ realValue w.delta
  commutes : commutes w.rate w.first w.cross w.second = ok true
  covariance : PairMargins (xiWords w)
  reconstruction : ∃ slack, TripleMargins slack ∧
    GramSlackTrace (realValue w.eta ^ 2 • (1 : Mat 3 3))
      (realMat output - decoded w.decoder * decoded w.encoder) (realMat inverseMass) slack
  intertwining : ∃ slack, PairMargins slack ∧
    GramSlackTrace (decoded (xiWords w))
      (decoded w.encoder * realMat generator - rotation (realValue w.rate) * decoded w.encoder)
      (realMat inverseMass) slack
  observed : ∃ slack, TripleMargins slack ∧
    GramSlackTrace (realValue w.delta ^ 2 • (1 : Mat 3 3)) (decoded w.decoder) (decoded (xiWords w)) slack

/-- Values retained from the single physical capture. -/
def capture (w : Witness) (x : Original) : Fin 2 → ℝ :=
  decoded w.encoder *ᵥ source.coords (initialChart x)

/-- Read the fixed three output components from the retained coordinates. -/
def estimate (w : Witness) (times : List ℝ) (captured : Fin 2 → ℝ) : Output :=
  outputs.coords.symm (decoded w.decoder *ᵥ bankRun (realValue w.rate) times captured)

private theorem elapsed_cost (times : List ℝ) (d : ℝ) (positive : ∀ h ∈ times, 0 ≤ h) :
    (times.map (fun h => |h| * d)).sum = times.sum * d := by
  induction times with
  | nil => simp
  | cons h rest ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, abs_of_nonneg (positive h List.mem_cons_self),
      ih (fun _ hh => positive _ (List.mem_cons_of_mem _ hh)), add_mul]

/-- Exact joint error for any physical state satisfying both constraints and any list of
nonnegative durations. Applying the theorem to a prefix gives its elapsed-time bound. -/
theorem checked_word_error (w : Witness) (checked : Checks w) (times : List ℝ)
    (positive : ∀ h ∈ times, 0 ≤ h) (x : Original)
    (fiber : realMat constraints *ᵥ physical.coords x = 0) (R : ℝ) (radius : ‖x‖ ≤ R) :
    ‖originalRead times x - estimate w times (capture w x)‖ ≤
      (realValue w.eta + times.sum * realValue w.delta) * R := by
  let r := realValue w.rate
  let B := decoded w.encoder
  let C := decoded w.decoder
  let word := times.map (fun h => (physicalPair r h).pair)
  let y := initialChart x
  have inverse := checked.mass.inverse
  have skew := eq_neg_of_add_eq_zero_left referenceIdentitiesReal.2.2.2.1
  rw [mass_formula] at skew
  obtain ⟨res, resRows, resTrace⟩ := checked.reconstruction
  obtain ⟨defect, defectRows, defectTrace⟩ := checked.intertwining
  obtain ⟨obs, obsRows, obsTrace⟩ := checked.observed
  have joint := word_bound_of_original_metric (realMat originalMass) (realMat chart) pulled bank
    outputs (realMat inverseMass) (realMat generator) B (realMat output) C (rotation r)
    (decoded (xiWords w)) (realValue w.eta) (realValue w.delta) inverse skew (rotation_skew r)
    checked.covariance.psd (by rw [xi_decode]; exact commutes_sound checked.commutes)
    checked.eta_nonneg checked.delta_nonneg (resTrace.sound ▸ resRows.psd)
    (defectTrace.sound ▸ defectRows.psd) (obsTrace.sound ▸ obsRows.psd) word y
  have transported : wordMap (fun h => (originalStep h).advance) times x =
      lift (wordMap (fun e => e.original.advance) word y) := by
    rw [← initial_lift x fiber]
    have eq := lifted_word lift lift_invariant (times.map (physicalPair r)) y
    simp only [wordMap_map] at eq
    simp only [word, wordMap_map]
    exact eq
  have truth : originalRead times x =
      pulled.map outputs (realMat output) (wordMap (fun e => e.original.advance) word y) := by
    rw [originalRead, transported]
    apply outputs.coords.injective
    rw [coordinates_map, lift, coordinates_map, coordinates_map, mulVec_mulVec,
      ← referenceIdentitiesReal.2.2.2.2]
    rfl
  have read : estimate w times (capture w x) =
      bank.map outputs C (wordMap (fun e => e.reduced.advance) word (pulled.map bank B y)) := by
    apply outputs.coords.injective
    rw [estimate, outputs.coords.apply_symm_apply, coordinates_map, bank_run_eq, coordinates_map]
    rfl
  have elapsed : (word.map (fun e => |e.duration| * realValue w.delta)).sum =
      times.sum * realValue w.delta := by
    change ((times.map (fun h => (physicalPair r h).pair)).map _).sum = _
    rw [List.map_map]
    exact elapsed_cost times _ positive
  change _ ≤ (realValue w.eta + (word.map (fun e => |e.duration| * realValue w.delta)).sum) * ‖y‖ at joint
  rw [elapsed] at joint
  rw [truth, read]
  apply joint.trans
  apply mul_le_mul_of_nonneg_left _ (add_nonneg checked.eta_nonneg
    (mul_nonneg (List.sum_nonneg positive) checked.delta_nonneg))
  rw [← lift_norm y, initial_lift x fiber]
  exact radius

end
end Square

end Max.PlanarPecSquareBank

/-- info: 'Max.PlanarPecSquareBank.checked_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarPecSquareBank.checked_inverse

/-- info: 'Max.PlanarPecSquareBank.TripleMargins.psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarPecSquareBank.TripleMargins.psd

/-- info: 'Max.PlanarPecSquareBank.Square.checked_word_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PlanarPecSquareBank.Square.checked_word_error
