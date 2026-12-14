import Max.Arithmetic.DyadicStability
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation

/-!. Exact determinants on both sides of the thresholds.
The row permutations avoid zero elimination pivots. -/

namespace Max.Hypotheses.Diophantine.DyadicThresholdWitnesses

open Max.Arithmetic InterpolationJetRank DyadicEvaluation DyadicThreshold

set_option autoImplicit false

variable {n K L : ℕ}

abbrev Point := ℕ × ℕ × ℕ

/-- All columns use a single triple of bases. The row index stores (j, i, ℓ). -/
def evaluation (g₁ g₂ U : ℕ) (rows : Fin n → Row K L) (points : Fin n → Point) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    let (x, y, z) := points j
    DyadicTransport.entry g₁ g₂ U x y z (rows i)

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

-- Construct a candidate by fraction-free elimination, tracking the same steps on the identity.
private def eliminate (A : Square n) : ℕ → Square n × Square n
  | 0 => (A, 1)
  | k + 1 =>
    let (B, T) := eliminate A k
    if h : k < n then
      let r : Fin n := ⟨k, h⟩
      let step (M : Square n) := Matrix.of fun i j =>
        if i ≤ r ∨ B i r = 0 then M i j
        else (B r r * M i j - B i r * M r j) / (Int.gcd (B r r) (B i r) : ℤ)
      (step B, step T)
    else (B, T)

-- Only the two triangularity checks and diagonal products certify the answer.
private theorem det_of_triangular (A : Square n) (d : ℤ)
    (cert : let T := (eliminate A n).2
            (∀ i j, i < j → T i j = 0) ∧ (∀ i j, j < i → (T * A) i j = 0) ∧
            (∏ i, T i i) ≠ 0 ∧ (∏ i, (T * A) i i) = (∏ i, T i i) * d) :
    A.det = d := by
  let T := (eliminate A n).2
  obtain ⟨hl, hu, hne, he⟩ := cert
  have h := Matrix.det_mul T A
  rw [Matrix.det_of_lowerTriangular T (fun i j h => hl i j h),
      Matrix.det_of_upperTriangular (fun i j h => hu i j h)] at h
  exact mul_left_cancel₀ hne (h.symm.trans he)

/-- Principal bases and a perturbation of exact depth `v` at two. -/
def Admissible (g₁ g₂ U : ℤ) (v : ℕ) : Prop :=
  8 ∣ g₁ - 1 ∧ 8 ∣ g₂ - 1 ∧ 2 ^ v ∣ U - 1 ∧ ¬ 2 ^ (v + 1) ∣ U - 1

def rows9 : Fin 9 → Row 2 3 :=
  ![row 0 0 0, row 1 0 0, row 0 1 0, row 0 1 1, row 1 0 1, row 0 0 1,
    row 0 1 2, row 1 0 2, row 0 0 2]

def points9 : Fin 9 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 0, 0), (3, 0, 0),
    (2, 1, 0), (1, 0, 1), (0, 1, 1)]

theorem rows9_complete : Function.Bijective rows9 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor <;> decide +kernel

theorem points9_distinct : Function.Injective points9 := by decide +kernel

theorem det9 : (evaluation 9 1 1025 rows9 points9).det =
    355899568682495461294080 := by
  apply det_of_triangular
  decide +kernel

theorem depth10_fails :
    let d := (evaluation 9 1 1025 rows9 points9).det
    Admissible 9 1 1025 10 ∧ d % 2 ^ 45 = 2 ^ 44 ∧
      2 ^ 44 ∣ d ∧ ¬ 2 ^ 45 ∣ d := by
  dsimp only
  rw [det9]
  unfold Admissible
  decide

def rows18 : Fin 18 → Row 3 3 :=
  ![row 0 0 0, row 1 0 0, row 0 1 0, row 1 1 0, row 2 0 0, row 0 2 0,
    row 0 0 1, row 0 1 1, row 0 2 1, row 1 1 1, row 0 2 2, row 2 0 1,
    row 0 1 2, row 1 0 2, row 2 0 2, row 0 0 2, row 1 1 2, row 1 0 1]

def points18 : Fin 18 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 0, 0), (0, 2, 0),
    (3, 0, 0), (2, 1, 0), (1, 2, 0), (3, 1, 0), (2, 2, 0), (4, 0, 0),
    (4, 1, 0), (5, 0, 0), (1, 2, 1), (0, 1, 1), (2, 0, 1), (6, 0, 0)]

theorem rows18_complete : Function.Bijective rows18 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor <;> decide +kernel

theorem points18_distinct : Function.Injective points18 := by decide +kernel

theorem det18 : (evaluation 9 1 16385 rows18 points18).det =
    -1063542639010906955843989658519826595982703507470283573891690110738497536000 := by
  apply det_of_triangular
  decide +kernel

theorem depth14_fails :
    let d := (evaluation 9 1 16385 rows18 points18).det
    Admissible 9 1 16385 14 ∧ d % 2 ^ 125 = 2 ^ 124 ∧
      2 ^ 124 ∣ d ∧ ¬ 2 ^ 125 ∣ d ∧ ¬ 2 ^ 126 ∣ d := by
  dsimp only
  rw [det18]
  unfold Admissible
  decide

/-- Uniform guarantee for a relation of at least the specified depth. -/
def Guarantees (n K V T : ℕ) : Prop :=
  ∀ A B C r k : ℕ, A ≡ 1 [MOD 8] → B ≡ 1 [MOD 8] → A ^ r * C ≡ B ^ k [MOD 2 ^ V] →
    ∀ rows : Fin n → Row K 3, Function.Bijective rows → ∀ i j z,
      (2 : ℤ) ^ T ∣ grid A B C r k rows i j z

private lemma Guarantees.unprojected {V T U : ℕ} (h : Guarantees n K V T)
    (hu : U ≡ 1 [MOD 2 ^ V]) (rows : Fin n → Row K 3) (hr : Function.Bijective rows)
    (points : Fin n → Point) : (2 : ℤ) ^ T ∣ (evaluation 9 1 U rows points).det := by
  have hd := h 9 1 U 0 0 (by decide) (by decide) (by simpa using hu) rows hr
    (fun j => (points j).1) (fun j => (points j).2.1) (fun j => (points j).2.2)
  simpa [grid, evaluation, DyadicTransport.entry] using hd

theorem nine_iff (V : ℕ) : Guarantees 9 2 V 45 ↔ 11 ≤ V := by
  constructor
  · intro h
    by_contra! hv
    exact depth10_fails.2.2.2 (h.unprojected
      ((show 1025 ≡ 1 [MOD 2 ^ 10] by decide).of_dvd (pow_dvd_pow 2 (by omega)))
      rows9 rows9_complete points9)
  · intro hv A B C r k ha hb hc rows hr
    exact grid_dvd (V := 11) (by decide) ha hb (hc.of_dvd (pow_dvd_pow 2 hv)) rows
      (fun _ hu => DyadicTransport.nine ha hb hu rows hr)

/-- At depth fifteen even the extra bit above the inherited target is uniform. -/
theorem eighteen_iff (V T : ℕ) (lo : 125 ≤ T) (hi : T ≤ 127) :
    Guarantees 18 3 V T ↔ 15 ≤ V := by
  constructor
  · intro h
    by_contra! hv
    exact depth14_fails.2.2.2.1 ((pow_dvd_pow (2 : ℤ) lo).trans (h.unprojected
      ((show 16385 ≡ 1 [MOD 2 ^ 14] by decide).of_dvd (pow_dvd_pow 2 (by omega)))
      rows18 rows18_complete points18))
  · intro hv A B C r k ha hb hc rows hr i j z
    apply (pow_dvd_pow (2 : ℤ) hi).trans
    exact grid_dvd (V := 15) (by decide) ha hb (hc.of_dvd (pow_dvd_pow 2 hv)) rows
      (fun _ hu => DyadicTransport.eighteen ha hb hu rows hr) i j z

/-- The last column at the successful nine-row threshold uses x = 4. -/
def sharp9 : Fin 9 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 0, 0), (3, 0, 0),
    (2, 1, 0), (1, 0, 1), (4, 0, 0)]

theorem det9_at_threshold : (evaluation 9 1 2049 rows9 sharp9).det =
    63703172439662206648320000 := by
  apply det_of_triangular
  decide +kernel

theorem det18_at_threshold : (evaluation 9 1 32769 rows18 points18).det =
    -36943753889992029357734263153654992136574721424546283356352515600809984000000 := by
  apply det_of_triangular
  decide +kernel

private lemma as_grid {A B U : ℕ} (rows : Fin n → Row K L) (p : Fin n → Point) :
    (evaluation A B U rows p).det =
      grid A B U 0 0 rows (fun t => (p t).1) (fun t => (p t).2.1) (fun t => (p t).2.2) := by
  simp [evaluation, DyadicTransport.entry, grid]

/-- The leading bit is stable on an infinite family of independently moved columns. -/
theorem sharp_nine (p : Fin 9 → Point)
    (hx : ∀ t, (p t).1 ≡ (sharp9 t).1 [MOD 8])
    (hy : ∀ t, (p t).2.1 ≡ (sharp9 t).2.1 [MOD 2])
    (hz : ∀ t, (p t).2.2 ≡ (sharp9 t).2.2 [MOD 4]) :
    (evaluation 9 1 2049 rows9 p).det % 2 ^ 46 = 2 ^ 45 := by
  have h := (nine_iff 11).mpr le_rfl 9 1 2049 0 0 (by decide) (by decide) (by decide)
    rows9 rows9_complete
  have he : (evaluation 9 1 2049 rows9 p).det ≡
      (evaluation 9 1 2049 rows9 sharp9).det [ZMOD 2 ^ 46] := by
    rw [as_grid, as_grid]
    exact DyadicStability.grid_modEq (q := 0) (bx := 3) (by' := 1) (bz := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rows9 h hx hy hz
  rw [he.eq, det9_at_threshold]
  decide

/-- At the eighteen-row threshold the guaranteed 127th power is the exact minimum. -/
theorem sharp_eighteen (p : Fin 18 → Point)
    (hx : ∀ t, (p t).1 ≡ (points18 t).1 [MOD 16])
    (hy : ∀ t, (p t).2.1 ≡ (points18 t).2.1 [MOD 4])
    (hz : ∀ t, (p t).2.2 ≡ (points18 t).2.2 [MOD 4]) :
    (evaluation 9 1 32769 rows18 p).det % 2 ^ 128 = 2 ^ 127 := by
  have h := (eighteen_iff 15 127 (by decide) le_rfl).mpr le_rfl 9 1 32769 0 0
    (by decide) (by decide) (by decide) rows18 rows18_complete
  have he : (evaluation 9 1 32769 rows18 p).det ≡
      (evaluation 9 1 32769 rows18 points18).det [ZMOD 2 ^ 128] := by
    rw [as_grid, as_grid]
    exact DyadicStability.grid_modEq (q := 0) (bx := 4) (by' := 2) (bz := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rows18 h hx hy hz
  rw [he.eq, det18_at_threshold]
  decide

/-- Reducing x only modulo four would identify two columns of a sharp grid. -/
theorem four_is_too_small :
    ∃ p : Fin 9 → Point, (∀ t, (p t).1 ≡ (sharp9 t).1 [MOD 4] ∧ (p t).2 = (sharp9 t).2) ∧
      (evaluation 9 1 2049 rows9 p).det = 0 ∧ (evaluation 9 1 2049 rows9 sharp9).det ≠ 0 := by
  refine ⟨Function.update sharp9 8 (0, 0, 0), by decide +kernel, ?_, by rw [det9_at_threshold]; decide⟩
  exact Matrix.det_zero_of_column_eq (i := 0) (j := 8) (by decide) (fun _ => rfl)

/-- Columns zero and eight agree modulo eight. Counting both directions
would predict a second extra bit, contradicted by the determinant. -/
theorem cycle_overcounts :
    let p := Function.update sharp9 8 (8, 0, 0)
    (p 8).1 ≡ (p 0).1 [MOD 8] ∧ (p 8).2 = (p 0).2 ∧
      (evaluation 9 1 2049 rows9 p).det % 2 ^ 47 = 2 ^ 46 := by
  intro p
  have hd : (evaluation 9 1 2049 rows9 p).det = 7739583920064145550716352593920000 := by
    unfold p
    apply det_of_triangular
    decide +kernel
  rw [hd]
  unfold p
  decide +kernel

end Max.Hypotheses.Diophantine.DyadicThresholdWitnesses
