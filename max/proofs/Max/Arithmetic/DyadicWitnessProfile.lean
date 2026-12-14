import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicEvaluation
import Max.Arithmetic.DyadicStability
import Max.Arithmetic.DyadicThreeNodes
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree

/-! Polynomial certificates for a fixed interpolation grid with one varying unit. -/

namespace Max.Arithmetic.DyadicWitnessProfile

open InterpolationJetRank DyadicEvaluation Polynomial
open Matrix hiding row

set_option autoImplicit false

variable {n K L : ℕ}

export DyadicEvaluation (Point Square sample)
export DyadicExchange (depth_iff depth_of_modEq)
export DyadicThreeNodes (nodes triple triple_det)

-- Preserve the positional order of the exported dimensions.
example : @DyadicWitnessProfile.sample 3 1 3 9 9 nodes triple = sample 9 9 nodes triple := rfl

/-- A triangular product certificate checks the determinant without divisions. -/
theorem det_of_transform (A H : Square n) (d : ℤ)
    (h : (∀ i j, i < j → H i j = 0) ∧ (∀ i j, j < i → (H * A) i j = 0) ∧
      (∏ i, H i i) ≠ 0 ∧ (∏ i, (H * A) i i) = (∏ i, H i i) * d) : A.det = d := by
  obtain ⟨hl, hu, hn, hd⟩ := h
  have e := Matrix.det_mul H A
  rw [det_of_lowerTriangular H (fun i j h => hl i j h),
    det_of_upperTriangular (fun i j h => hu i j h)] at e
  exact mul_left_cancel₀ hn (e.symm.trans hd)

-- Track the row combinations alongside the elimination as in DyadicThresholdWitnesses.
private def reduceRows (A : Square n) : ℕ → Square n × Square n
  | 0 => (A, 1)
  | k + 1 =>
    let (B, H) := reduceRows A k
    if hk : k < n then
      let r : Fin n := ⟨k, hk⟩
      let step (M : Square n) := Matrix.of fun i j =>
        if i ≤ r ∨ B i r = 0 then M i j
        else (B r r * M i j - B i r * M r j) / (Int.gcd (B r r) (B i r) : ℤ)
      (step B, step H)
    else (B, H)

private noncomputable def symbolic (g : ℤ) (r : Fin n → Row K L) (p : Fin n → Point) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => C (entry g 1 (p j).1 (p j).2.1 (p j).2.2 (r i)) *
    X ^ ((p j).2.2 * (r i).2.2.val)

private lemma eval_det (g U : ℤ) (r : Fin n → Row K L) (p : Fin n → Point) :
    eval U (symbolic g r p).det = (sample g U r p).det := by
  change (evalRingHom U) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval U (symbolic g r p i j) = sample g U r p i j
  simp only [symbolic, sample, Matrix.of_apply, eval_mul, eval_C, eval_pow, eval_X, entry, one_pow,
    mul_one, mul_pow, pow_mul, mul_assoc]

private lemma degree_bound (g : ℤ) (r : Fin n → Row K L) (p : Fin n → Point) :
    (symbolic g r p).det.natDegree ≤ ∑ j, (p j).2.2 * (L - 1) := by
  rw [det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have h : (∏ j, symbolic g r p (σ j) j).natDegree ≤ ∑ j, (p j).2.2 * (L - 1) := by
    refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [symbolic, Matrix.of_apply]
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add, natDegree_X_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (r (σ j)).2.2.isLt)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · rwa [e, one_smul]
  · rwa [e, Units.neg_smul, one_smul, natDegree_neg]

/-- Each moving column costs at most z times the largest ordinate power.
The required number of integer checks is independent of the target depth. -/
theorem interpolate {d : ℕ} (g : ℤ) (r : Fin n → Row K L) (p : Fin n → Point)
    (P : ℤ[X]) (hp : P.natDegree ≤ d) (hd : ∑ j, (p j).2.2 * (L - 1) ≤ d)
    (h : ∀ i : Fin (d + 1), (sample g (i.val + 2) r p).det = P.eval ((i.val : ℤ) + 2)) (U : ℤ) :
    (sample g U r p).det = P.eval U := by
  have he : (symbolic g r p).det = P := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (d + 1) => (i.val : ℤ) + 2)
    · intro i j hij
      exact Fin.ext (Nat.cast_injective (R := ℤ) (add_right_cancel hij))
    · intro i
      rw [eval_det]
      exact h i
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le ((degree_bound g r p).trans hd) hp)
  rw [← eval_det, he]

def rows : Fin 18 → Row 3 3 :=
  ![row 0 0 0, row 1 0 0, row 0 1 0, row 1 1 0, row 2 0 0, row 0 2 0,
    row 0 0 1, row 0 1 1, row 0 2 1, row 1 1 1, row 0 2 2, row 2 0 1,
    row 0 1 2, row 1 0 2, row 2 0 2, row 0 0 2, row 1 1 2, row 1 0 1]

/-- Only the zero-based columns 13, 14 and 16 vary. -/
def points : Fin 18 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 0, 0), (0, 2, 0),
    (3, 0, 0), (2, 1, 0), (1, 2, 0), (3, 1, 0), (2, 2, 0), (4, 0, 0),
    (4, 1, 0), (0, 0, 1), (1, 0, 1), (5, 0, 0), (0, 1, 1), (6, 0, 0)]

theorem complete : Function.Bijective rows := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor <;> decide +kernel

theorem distinct : Function.Injective points := by decide +kernel

def value (h : ℤ) :=
  -(2 ^ 79 * 77209174535493375) * h ^ 3 *
    (46445507620552 + h * (1228047654828 + h * (2646939414 + h * 8569)))

private lemma checks (i : Fin 7) :
    (sample 9 (i.val + 2) rows points).det = value (i.val + 1) := by
  apply det_of_transform _ (reduceRows (sample 9 (i.val + 2) rows points) 18).2
  revert i
  decide +kernel

private noncomputable def formula : ℤ[X] :=
  let h := X - 1
  C (-(2 ^ 79 * 77209174535493375)) * h ^ 3 *
    (C 46445507620552 + h * (C 1228047654828 + h * (C 2646939414 + h * C 8569)))

private lemma formula_eval (x : ℤ) : formula.eval x = value (x - 1) := by
  simp only [formula, eval_mul, eval_C, eval_add, eval_pow, eval_sub, eval_X, eval_one, value]

/-- Seven integer checks certify the exact signed determinant for every integer U. -/
theorem identity (U : ℤ) : (sample 9 U rows points).det = value (U - 1) := by
  rw [← formula_eval]
  apply interpolate (d := 6)
  · dsimp only [formula]
    compute_degree
  · decide +kernel
  · intro i
    rw [formula_eval, show (i.val : ℤ) + 2 - 1 = i.val + 1 by omega]
    exact checks i

/-- The same eighteen points have exact depth 3V + 82 for every unit of
depth V ≥ 2. This includes the two sides threshold. -/
theorem profile {V : ℕ} (hv : 2 ≤ V) {U : ℤ} (hu : DyadicExchange.depth (U - 1) = V) :
    DyadicExchange.depth (sample 9 U rows points).det = ((3 * V + 82 : ℕ) : ℕ∞) := by
  rw [identity U, depth_iff]
  obtain ⟨a, ha, he⟩ := (depth_iff _ _).mp hu
  obtain ⟨b, hb⟩ := (pow_dvd_pow (2 : ℤ) hv).trans (show (2 : ℤ) ^ V ∣ U - 1 from ⟨a, he⟩)
  let c := 2 * (2902844226284 + 307011913707 * b + 2646939414 * b ^ 2 + 34276 * b ^ 3) + 1
  have hc : Odd c := ⟨_, rfl⟩
  have e : (46445507620552 + (U - 1) * (1228047654828 + (U - 1) *
      (2646939414 + (U - 1) * 8569))) = 8 * c := by
    rw [hb]
    unfold c
    ring
  refine ⟨-77209174535493375 * a ^ 3 * c, Odd.mul (Odd.mul ?_ ha.pow) hc, ?_⟩
  · rw [Int.odd_iff]; decide
  · rw [value, e, he, mul_pow, pow_add, Nat.mul_comm 3 V, pow_mul]
    ring

/-- At V = 1 the four terms of the residual cubic tie. Two units at this
depth give different answers on the same eighteen points. -/
theorem boundary_cancellation :
    DyadicExchange.depth (3 - 1) = 1 ∧ DyadicExchange.depth (7 - 1) = 1 ∧
    DyadicExchange.depth (sample 9 3 rows points).det = 88 ∧
    DyadicExchange.depth (sample 9 7 rows points).det = 91 := by
  rw [identity, identity]
  decide +kernel

private lemma as_grid (U : ℕ) (p : Fin 18 → Point) :
    (sample 9 U rows p).det = DyadicThreshold.grid 9 1 U 0 0 rows
      (fun j => (p j).1) (fun j => (p j).2.1) (fun j => (p j).2.2) := by
  simp [sample, entry, DyadicThreshold.grid]

/-- At depth fifteen one residue tuple works for every exact perturbation.
Three more coordinate bits per perturbation bit suffice by the uniform
depth-127 bound. -/
theorem moving_profile (t : ℕ) {U : ℕ}
    (hu : DyadicExchange.depth ((U : ℤ) - 1) = ((15 + t : ℕ) : ℕ∞))
    (p : Fin 18 → Point)
    (hx : ∀ i, (p i).1 ≡ (points i).1 [MOD 2 ^ (4 + 3 * t)])
    (hy : ∀ i, (p i).2.1 ≡ (points i).2.1 [MOD 2 ^ (2 + 3 * t)])
    (hz : ∀ i, (p i).2.2 ≡ (points i).2.2 [MOD 2 ^ (2 + 3 * t)]) :
    DyadicExchange.depth (sample 9 U rows p).det = ((127 + 3 * t : ℕ) : ℕ∞) := by
  have hU : U ≡ 1 [MOD 2 ^ 15] := by
    obtain ⟨a, _, ha⟩ := (depth_iff _ _).mp hu
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← neg_sub, dvd_neg, ha]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (Nat.le_add_right 15 t)) _
  have ho : Odd U := by
    rw [Nat.odd_iff]
    exact hU.of_dvd (by decide : 2 ∣ 2 ^ 15)
  have hd (x y z) : (2 : ℤ) ^ 127 ∣ DyadicThreshold.grid 9 1 U 0 0 rows x y z := by
    simpa [DyadicThreshold.grid, DyadicTransport.entry] using
      DyadicTransport.eighteen (A := 9) (B := 1) (by decide) (by decide) hU rows complete x y z
  have h := profile (V := 15 + t) (by omega) hu
  rw [show 3 * (15 + t) + 82 = 127 + 3 * t by omega] at h
  apply depth_of_modEq _ h
  rw [as_grid, as_grid]
  exact DyadicStability.grid_modEq (q := 3 * t) (bx := 4) (by' := 2) (bz := 2)
    (by decide) (by decide) ho (by decide) (by decide)
    (by rw [if_pos ⟨rfl, rfl⟩, one_mul]; unfold DyadicStability.roots; split <;> decide)
    rows hd hx hy hz

/-- the five moving columns, permuted to avoid zero elimination pivots. -/
def five : Fin 18 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (2, 0, 0), (0, 2, 0),
    (3, 0, 0), (2, 1, 0), (1, 2, 0), (3, 1, 0), (2, 2, 0), (0, 0, 1),
    (0, 1, 1), (4, 0, 0), (1, 0, 1), (5, 0, 0), (1, 1, 1), (2, 0, 1)]

private def residual {R : Type*} [CommRing R] (h : R) :=
  686024301952 + h * (1133100781520 + h * (-2084628580640 + h *
    (10157984200 + h * (-2783920 + h))))

private def fiveValue {R : Type*} [CommRing R] (h : R) :=
  -(2 ^ 55 * 12709329141645) * h ^ 5 * residual h

private lemma fiveChecks (i : Fin 11) :
    (sample 9 (i.val + 2) rows five).det = fiveValue ((i.val : ℤ) + 1) := by
  apply det_of_transform _ (reduceRows (sample 9 (i.val + 2) rows five) 18).2
  revert i
  decide +kernel

private lemma five_identity (U : ℤ) :
    (sample 9 U rows five).det = fiveValue (U - 1) := by
  have ev (x : ℤ) : eval x (fiveValue (X - 1)) = fiveValue (x - 1) := by
    simp [fiveValue, residual]
  rw [← ev]
  apply interpolate (d := 10)
  · unfold fiveValue residual
    compute_degree
  · decide +kernel
  · intro i
    rw [ev, show (i.val : ℤ) + 2 - 1 = i.val + 1 by omega]
    exact fiveChecks i

/-- The leading coefficient controls every odd part from depth four. -/
theorem five_profile {V : ℕ} (hv : 4 ≤ V) {U : ℤ} (hu : DyadicExchange.depth (U - 1) = V) :
    DyadicExchange.depth (sample 9 U rows five).det = ((5 * V + 62 : ℕ) : ℕ∞) := by
  rw [five_identity, depth_iff]
  obtain ⟨a, ha, he⟩ := (depth_iff _ _).mp hu
  obtain ⟨b, hb⟩ := (pow_dvd_pow (2 : ℤ) hv).trans (show (2 : ℤ) ^ V ∣ U - 1 from ⟨a, he⟩)
  let c := 2 * (2679782429 + b * (70818798845 + b * (-2084628580640 +
    b * (162527747200 + b * (-712683520 + b * 4096))))) + 1
  have e : residual (U - 1) = 2 ^ 7 * c := by
    unfold residual c
    rw [hb]
    ring
  refine ⟨-12709329141645 * a ^ 5 * c, Odd.mul (Odd.mul ?_ ha.pow) ⟨_, rfl⟩, ?_⟩
  · rw [Int.odd_iff]; decide
  · rw [fiveValue, e, he, mul_pow, pow_add, Nat.mul_comm 5 V, pow_mul]
    ring

/-- A competing tuple with all perturbation coordinates zero. -/
def quiet : Fin 18 → Point :=
  ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (4, 0, 0), (0, 2, 0),
    (6, 0, 0), (2, 1, 0), (1, 2, 0), (3, 1, 0), (4, 1, 0), (7, 0, 0),
    (2, 2, 0), (3, 0, 0), (5, 1, 0), (5, 0, 0), (8, 0, 0), (2, 0, 0)]

theorem quiet_profile (U : ℤ) : DyadicExchange.depth (sample 9 U rows quiet).det = 146 := by
  have hz : ∀ j, (quiet j).2.2 = 0 := by decide +kernel
  have he : sample 9 U rows quiet = sample 9 1 rows quiet := by
    ext i j
    simp [sample, entry, hz]
  rw [he]
  apply (depth_iff _ 146).mpr
  refine ⟨39435314265299519646803228759765625, by rw [Int.odd_iff]; decide, ?_⟩
  apply det_of_transform _ (reduceRows (sample 9 1 rows quiet) 18).2
  decide +kernel

/-- This particular competitor overtakes the moving tuple at V = 22. -/
theorem beats_iff {V : ℕ} (hv : 2 ≤ V) {U : ℤ} (hu : DyadicExchange.depth (U - 1) = V) :
    DyadicExchange.depth (sample 9 U rows quiet).det <
      DyadicExchange.depth (sample 9 U rows points).det ↔ 22 ≤ V := by
  rw [quiet_profile, profile hv hu]
  change ((146 : ℕ) : ℕ∞) < ((3 * V + 82 : ℕ) : ℕ∞) ↔ _
  rw [ENat.coe_lt_coe]
  omega

/-- The ordinate gap can cancel to arbitrary depth while the perturbation
stays at depth three. Squaring the slope removes the gain on this fixed tuple. -/
theorem cancellation {k : ℕ} (hk : 5 ≤ k) :
    let U := (9 : ℤ) + 2 ^ k
    DyadicExchange.depth (U - 1) = 3 ∧
    DyadicExchange.depth (sample 9 U nodes triple).det = ((k + 6 : ℕ) : ℕ∞) ∧
    DyadicExchange.depth (sample 81 U nodes triple).det = 10 := by
  let U := (9 : ℤ) + 2 ^ k
  obtain ⟨b, hb⟩ := pow_dvd_pow (2 : ℤ) hk
  have h : U - 1 = 8 * (4 * b + 1) := by unfold U; rw [hb]; ring
  have ho : Odd (4 * b + 1) := ⟨2 * b, by ring⟩
  refine ⟨(depth_iff _ 3).mpr ⟨_, ho, h⟩, ?_, ?_⟩
  · apply (depth_iff _ (k + 6)).mpr
    refine ⟨_, ho, ?_⟩
    rw [triple_det, h, show U - 9 = 2 ^ k by unfold U; ring, pow_add]
    ring
  · apply (depth_iff _ 10).mpr
    have ho' : Odd (4 * b - 9) := ⟨2 * b - 5, by ring⟩
    refine ⟨5 * (4 * b + 1) * (4 * b - 9), Odd.mul (Odd.mul ?_ ho) ho', ?_⟩
    · rw [Int.odd_iff]; decide
    · rw [triple_det, h, show U - 81 = 8 * (4 * b - 9) by unfold U; rw [hb]; ring]
      ring

end Max.Arithmetic.DyadicWitnessProfile
