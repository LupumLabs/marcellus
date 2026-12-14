import Max.Frontiers.CertificateReplayDenseData
import Max.Contact.InverseDefectMargin

/-! Rational interpretation of the cleared row products and weighted Gram identities
in a dense inverse-defect witness. -/

namespace Max.CertificateReplayDense

open Aeneas.Std Matrix
open MaxCertificateReplaySource.certificate_replay

set_option autoImplicit false

/-- Decode a row-major matrix in units of the common denominator. -/
def matrix (n : Nat) (s : Int) (xs : Slice I32) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (entry n xs i.val j.val : ℚ) / (s : ℚ)

def weights (n : Nat) (s : Int) (xs : Slice U32) : Fin n → ℚ :=
  fun i => (weight xs i.val : ℚ) / (s : ℚ)

private theorem pair_sum (n : Nat) (s : ℚ) (a b : Nat → Int) :
    (∑ k : Fin n, (a k.val : ℚ) / s * ((b k.val : ℚ) / s)) =
      ((∑ k ∈ Finset.range n, a k * b k : Int) : ℚ) / s ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (a k : ℚ) / s * ((b k : ℚ) / s)) n]
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem mul_entry (n : Nat) (s : Int) (a b : Slice I32) (i j : Fin n) :
    (matrix n s a * matrix n s b) i j = (product n a b i.val j.val : ℚ) / (s : ℚ)^2 :=
  pair_sum n s (entry n a i.val) (fun k => entry n b k j.val)

private theorem transpose_entry (n : Nat) (s : Int) (a b : Slice I32) (i j : Fin n) :
    ((matrix n s a)ᵀ * matrix n s b) i j = (pairing n a b i.val j.val : ℚ) / (s : ℚ)^2 :=
  pair_sum n s (fun k => entry n a k i.val) (fun k => entry n b k j.val)

private theorem gram_entry (n : Nat) (s : Int) (g : Gram) (i j : Fin n) :
    ((matrix n s g.factor)ᵀ * diagonal (weights n s g.weights) * matrix n s g.factor) i j =
      (gram n g i.val j.val : ℚ) / (s : ℚ)^3 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, matrix, weights, gram,
    ← Fin.sum_univ_eq_sum_range, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {n : Nat} {s : Int}

private theorem decode_product {a b c : Slice I32} (hs : 0 < s)
    (checked : entries n (productEntry n s a b c false)) :
    matrix n s a * matrix n s b = matrix n s c := by
  have nz : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  ext i j
  have h : product n a b i.val j.val = entry n c i.val j.val * s := checked i i.isLt j j.isLt
  rw [mul_entry, h, Int.cast_mul, matrix]
  field_simp

private theorem decode_defect {a b c : Slice I32} (hs : 0 < s)
    (checked : entries n (productEntry n s a b c true)) :
    matrix n s a * matrix n s b + matrix n s c = 1 := by
  have nz : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  ext i j
  have h : product n a b i.val j.val + entry n c i.val j.val * s =
      (if i.val = j.val then s * s else 0) := checked i i.isLt j j.isLt
  simp only [Matrix.add_apply, mul_entry, matrix, Matrix.one_apply]
  by_cases eq : i = j
  · subst j
    simp at h ⊢
    have q := congrArg (Int.cast : Int → ℚ) h
    push_cast at q
    field_simp
    linear_combination q
  · have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
    simp only [if_neg eq, if_neg ne] at h ⊢
    have q := congrArg (Int.cast : Int → ℚ) h
    push_cast at q
    field_simp
    linear_combination q

private theorem decode_mass {m : Slice I32} {floor : Nat} {g : Gram} (hs : 0 < s)
    (checked : entries n (massEntry n s m floor g)) :
    matrix n s m - ((floor : ℚ) / s) • 1 =
      (matrix n s g.factor)ᵀ * diagonal (weights n s g.weights) * matrix n s g.factor := by
  have nz : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  ext i j
  have h := checked i i.isLt j j.isLt
  unfold massEntry at h
  simp only [gram_entry, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, matrix]
  by_cases eq : i = j
  · subst j
    simp at h ⊢
    rw [h]
    push_cast
    field_simp
  · have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
    simp only [if_neg eq, if_neg ne, mul_zero, sub_zero] at h ⊢
    rw [h]
    push_cast
    field_simp

private theorem decode_norm {m : Slice I32} {v : Norm} (hs : 0 < s)
    (image : entries n (productEntry n s m v.map v.mass_image false))
    (checked : entries n (normEntry n s m v)) :
    ((v.limit.val : ℚ) / s)^2 • matrix n s m - (matrix n s v.map)ᵀ * (matrix n s m * matrix n s v.map) =
      (matrix n s v.slack.factor)ᵀ * diagonal (weights n s v.slack.weights) * matrix n s v.slack.factor := by
  rw [decode_product hs image]
  have nz : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  ext i j
  have h := checked i i.isLt j j.isLt
  unfold normEntry at h
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_entry, gram_entry, h]
  push_cast
  unfold matrix
  field_simp

private theorem weights_nonneg (n : Nat) {s : Int} (hs : 0 < s) (xs : Slice U32) (i : Fin n) :
    0 ≤ weights n s xs i := by
  unfold weights weight
  positivity

namespace WitnessEquations

variable {operator mass : Slice I32} {w : InverseDefect}

theorem scale_pos (hw : WitnessEquations n s operator mass w) : 0 < s :=
  lt_of_le_of_lt (Int.natCast_nonneg _) hw.defectLimit

/-- The decoded mass is positive definite from its positive floor and weighted Gram slack. -/
theorem mass_posDef (hw : WitnessEquations n s operator mass w) : (matrix n s mass).PosDef := by
  have hs : (0 : ℚ) < s := by exact_mod_cast hw.scale_pos
  have floor : (0 : ℚ) < w.mass_floor.val := by exact_mod_cast hw.massFloor
  exact InverseDefectMargin.positive_mass _ _ _ (div_pos floor hs)
    (weights_nonneg n hw.scale_pos _) (decode_mass hw.scale_pos hw.mass)

/-- Every primal field has exactly one mass representative of its operator output. -/
theorem existsUnique_representative (hw : WitnessEquations n s operator mass w) (x : Fin n → ℚ) :
    ∃! y, matrix n s mass *ᵥ y = matrix n s operator *ᵥ x := by
  have unit := hw.mass_posDef.isUnit
  obtain ⟨y, hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr unit (matrix n s operator *ᵥ x)
  exact ⟨y, hy, fun z hz => Matrix.mulVec_injective_of_isUnit unit (hz.trans hy.symm)⟩

/-- The rational margin holds in the original input mass and the mass of the represented output. -/
theorem margin_of_represents (hw : WitnessEquations n s operator mass w) {x y : Fin n → ℚ}
    (represents : matrix n s mass *ᵥ y = matrix n s operator *ᵥ x) :
    ((w.margin.val : ℚ) / s)^2 * MixedPairing.energy (matrix n s mass) x ≤
      MixedPairing.energy (matrix n s mass) y := by
  have hs : (0 : ℚ) < s := by exact_mod_cast hw.scale_pos
  have inversePos : (0 : ℚ) < w.inverse.limit.val := by exact_mod_cast hw.inverseLimit
  have marginPos : (0 : ℚ) < w.margin.val := by exact_mod_cast hw.marginPositive
  have threshold : (w.margin.val : ℚ) / s * ((w.inverse.limit.val : ℚ) / s) ≤
      1 - (w.defect.limit.val : ℚ) / s := calc
    _ = (w.margin.val * w.inverse.limit.val : ℚ) / (s * s) := div_mul_div_comm ..
    _ ≤ (((s : ℚ) - w.defect.limit.val) * s) / (s * s) := by
      apply (div_le_div_iff_of_pos_right (mul_pos hs hs)).mpr
      exact_mod_cast hw.threshold
    _ = _ := by field_simp
  exact InverseDefectMargin.matrix_lower _ _ _ _ _ _ _ _ _ hw.mass_posDef
    (div_nonneg (Nat.cast_nonneg _) hs.le) (div_pos inversePos hs) (div_pos marginPos hs) threshold
    (decode_defect hw.scale_pos hw.defect) (decode_product hw.scale_pos hw.inverse)
    (weights_nonneg n hw.scale_pos _) (weights_nonneg n hw.scale_pos _)
    (decode_norm hw.scale_pos hw.defectImage hw.defectNorm)
    (decode_norm hw.scale_pos hw.inverseImage hw.inverseNorm) represents

/-- A checked witness certifies a positive uniform mass-to-dual-mass margin for the
decoded operator. The mass solve exists and is unique for each input. -/
theorem sound (hw : WitnessEquations n s operator mass w) :
    let M := matrix n s mass
    let A := matrix n s operator
    let β := (w.margin.val : ℚ) / s
    M.PosDef ∧ 0 < β ∧ (∀ x, ∃! y, M *ᵥ y = A *ᵥ x) ∧
      ∀ x y, M *ᵥ y = A *ᵥ x → β ^ 2 * MixedPairing.energy M x ≤ MixedPairing.energy M y := by
  have marginPos : (0 : ℚ) < w.margin.val := by exact_mod_cast hw.marginPositive
  have scalePos : (0 : ℚ) < s := by exact_mod_cast hw.scale_pos
  exact ⟨hw.mass_posDef, div_pos marginPos scalePos, hw.existsUnique_representative,
    fun _ _ h => hw.margin_of_represents h⟩

end WitnessEquations

/-- info: 'Max.CertificateReplayDense.WitnessEquations.mass_posDef' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WitnessEquations.mass_posDef

/-- info: 'Max.CertificateReplayDense.WitnessEquations.existsUnique_representative' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WitnessEquations.existsUnique_representative

/-- info: 'Max.CertificateReplayDense.WitnessEquations.margin_of_represents' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WitnessEquations.margin_of_represents

/-- info: 'Max.CertificateReplayDense.WitnessEquations.sound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WitnessEquations.sound

end Max.CertificateReplayDense
