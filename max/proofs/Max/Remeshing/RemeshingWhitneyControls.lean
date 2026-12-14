import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Rat.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact controls for the neutral-phase Whitney matrix pair

The matrices come from `whitney_exact_data.json` and `geometry_obstruction_data.json`
in the neutral-phase analysis. Electrical coordinates precede magnetic coordinates. The
equalities check the supplied coefficient matrices in those coordinates.
-/

namespace Max.RemeshingWhitneyControls

set_option autoImplicit false

open Matrix

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ

/-- Four blocks packed with electric coordinates before magnetic coordinates. -/
def blocks {m p n q : ℕ}
    (A : Mat m n) (B : Mat m q) (C : Mat p n) (D : Mat p q) : Mat (m + p) (n + q) :=
  (fromBlocks A B C D).reindex finSumFinEquiv finSumFinEquiv

def blockDiagonal {m p n q : ℕ} (A : Mat m n) (D : Mat p q) : Mat (m + p) (n + q) :=
  blocks A 0 0 D

def coarseElectricMass : Mat 3 3 := !![1 / 3, 1 / 6, 0; 1 / 6, 1 / 3, 0; 0, 0, 1 / 6]

def fineElectricMass : Mat 5 5 :=
  !![1 / 6, 0, 0, 0, 0;
     0, 1 / 6, 0, 0, 0;
     0, 0, 2 / 3, 1 / 6, 1 / 6;
     0, 0, 1 / 6, 1 / 3, 0;
     0, 0, 1 / 6, 0, 1 / 3]

def coarseMagneticMass : Mat 1 1 := !![2]
def fineMagneticMass : Mat 2 2 := !![4, 0; 0, 4]

def coarseCurl : Mat 1 3 := !![1, -1, 1]
def fineCurl : Mat 2 5 := !![1, 0, -1, 1, 0; 0, -1, 1, 0, -1]

def coarseAdjoint : Mat 3 1 := !![12; -12; 12]
def fineAdjoint : Mat 5 2 := !![24, 0; 0, -24; -12, 12; 18, -6; 6, -18]

theorem mass_adjoint_identities :
    coarseElectricMass * coarseAdjoint = coarseCurlᵀ * coarseMagneticMass ∧
      fineElectricMass * fineAdjoint = fineCurlᵀ * fineMagneticMass := by decide +kernel

def coarseH : Mat 4 4 := blockDiagonal coarseElectricMass coarseMagneticMass
def fineH : Mat 7 7 := blockDiagonal fineElectricMass fineMagneticMass

private def phaseMetric {e b : ℕ} (τ : ℚ) (M : Mat e e) (N : Mat b b) (C : Mat b e) :
    Mat (e + b) (e + b) :=
  blockDiagonal (M - (τ / 2) ^ 2 • (Cᵀ * N * C)) N

def coarseQ (τ : ℚ) : Mat 4 4 := phaseMetric τ coarseElectricMass coarseMagneticMass coarseCurl
def fineQ (τ : ℚ) : Mat 7 7 := phaseMetric τ fineElectricMass fineMagneticMass fineCurl

/-- Apply the magnetic half-kick, then the electric drift, then the second half-kick. -/
def synchronizedStep {e b : ℕ} (τ : ℚ) (C : Mat b e) (A : Mat e b) :
    Mat (e + b) (e + b) :=
  let kick := blocks (1 : Mat e e) 0 ((-(τ / 2)) • C) (1 : Mat b b)
  let drift := blocks (1 : Mat e e) (τ • A) 0 (1 : Mat b b)
  kick * drift * kick

def coarseStep (τ : ℚ) : Mat 4 4 := synchronizedStep τ coarseCurl coarseAdjoint
def fineStep (τ : ℚ) : Mat 7 7 := synchronizedStep τ fineCurl fineAdjoint

def unstableRefineE : Mat 5 3 :=
  !![1 / 3, -1 / 3, -1 / 6; 0, 0, 1 / 2; -1 / 6, 1 / 6, -1 / 6;
     0, 0, 1 / 2; 1 / 3, -1 / 3, -1 / 6]

def unstableRefineB : Mat 2 1 := !![1 / 2; -1 / 2]

def unstableCoarsenE : Mat 3 5 :=
  !![2 / 5, 1 / 15, -7 / 15, -1 / 10, 17 / 30;
     -2 / 5, -1 / 15, 7 / 15, 1 / 10, -17 / 30;
     -1 / 10, 17 / 30, -7 / 15, 9 / 10, -13 / 30]

def unstableCoarsenB : Mat 1 2 := !![7 / 10, -7 / 10]

def unstableRefine : Mat 7 4 := blockDiagonal unstableRefineE unstableRefineB
def unstableCoarsen : Mat 4 7 := blockDiagonal unstableCoarsenE unstableCoarsenB

def refineE : Mat 5 3 := !![1, 0, 0; 0, 1, 0; 1 / 2, 1 / 2, 0; 0, 0, 1 / 2; 0, 0, -1 / 2]
def refineB : Mat 2 1 := !![1 / 2; 1 / 2]

def coarsenE : Mat 3 5 :=
  !![2 / 3, -1 / 3, 2 / 3, 1 / 6, 1 / 6; -1 / 3, 2 / 3, 2 / 3, 1 / 6, 1 / 6; 0, 0, 0, 1, -1]

def coarsenB : Mat 1 2 := !![1, 1]

def refineTransfer : Mat 7 4 := blockDiagonal refineE refineB
def coarsenTransfer : Mat 4 7 := blockDiagonal coarsenE coarsenB

/-- Edge 01 minus edge 02 minus twice edge 12 in the coarse coordinates. -/
def coarseObservation : Mat 1 4 := !![1, -1, -2, 0]

/-- The same signed edge combination with edge 12 represented by edges 13 and 32. -/
def fineObservation : Mat 1 7 := !![1, -1, 0, -2, 2, 0, 0]

theorem unstable_transfer_identities :
    fineCurl * unstableRefineE = unstableRefineB * coarseCurl ∧
      coarseCurl * unstableCoarsenE = unstableCoarsenB * fineCurl ∧
      fineObservation * unstableRefine = coarseObservation ∧
      coarseObservation * unstableCoarsen = fineObservation := by decide +kernel

theorem safe_transfer_identities :
    fineCurl * refineE = refineB * coarseCurl ∧ coarseCurl * coarsenE = coarsenB * fineCurl ∧
      fineAdjoint * refineB = refineE * coarseAdjoint ∧
      coarseAdjoint * coarsenB = coarsenE * fineAdjoint ∧
      fineObservation * refineTransfer = coarseObservation ∧
      coarseObservation * coarsenTransfer = fineObservation := by decide +kernel

def coarseBasis : Mat 4 4 := !![1, 1, 1, 0; 1, -1, -1, 0; 0, -2, 1, 0; 0, 0, 0, 1]

def fineBasis : Mat 7 7 :=
  !![1, 1, 1, -1, 1, 0, 0;
     1, -1, -1, -1, 1, 0, 0;
     1, 0, 0, 0, -1, 0, 0;
     0, -1, 1 / 2, 1, 1, 0, 0;
     0, 1, -1 / 2, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 1 / 2, 1;
     0, 0, 0, 0, 0, 1 / 2, -1]

private def coarseBasisInverse : Mat 4 4 :=
  !![1 / 2, 1 / 2, 0, 0; 1 / 6, -1 / 6, -1 / 3, 0;
     1 / 3, -1 / 3, 1 / 3, 0; 0, 0, 0, 1]

private def fineBasisInverse : Mat 7 7 :=
  !![1 / 6, 1 / 6, 2 / 3, 1 / 6, 1 / 6, 0, 0;
     1 / 6, -1 / 6, 0, -1 / 3, 1 / 3, 0, 0;
     1 / 3, -1 / 3, 0, 1 / 3, -1 / 3, 0, 0;
     -1 / 6, -1 / 6, 1 / 3, 1 / 3, 1 / 3, 0, 0;
     1 / 6, 1 / 6, -1 / 3, 1 / 6, 1 / 6, 0, 0;
     0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 1 / 2, -1 / 2]

private theorem coarse_basis_inverse : coarseBasis * coarseBasisInverse = 1 := by decide +kernel
private theorem fine_basis_inverse : fineBasis * fineBasisInverse = 1 := by decide +kernel

def pullback {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (H : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Aᵀ * H * A

def squaredEnergy {R : Type*} [Semiring R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) (x : Fin n → R) : R :=
  x ⬝ᵥ (H *ᵥ x)

theorem squaredEnergy_pullback {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (H : Matrix (Fin m) (Fin m) R) (x : Fin n → R) :
    squaredEnergy (pullback A H) x = squaredEnergy H (A *ᵥ x) := by
  unfold squaredEnergy pullback
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

private theorem pullback_mul {R : Type*} [CommSemiring R] {k m n : ℕ}
    (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (H : Matrix (Fin k) (Fin k) R) : pullback (A * B) H = pullback B (pullback A H) := by
  simp only [pullback, transpose_mul, Matrix.mul_assoc]

private theorem pullback_sub {R : Type*} [Ring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (H P : Matrix (Fin m) (Fin m) R) :
    pullback A (H - P) = pullback A H - pullback A P := by
  simp only [pullback, Matrix.mul_sub, Matrix.sub_mul]

noncomputable def realMat {m n : ℕ} (M : Mat m n) : Matrix (Fin m) (Fin n) ℝ :=
  M.map (Rat.castHom ℝ)

noncomputable def realVec {n : ℕ} (x : Fin n → ℚ) : Fin n → ℝ := fun i => x i

theorem realMat_mul {k m n : ℕ} (A : Mat k m) (B : Mat m n) :
    realMat (A * B) = realMat A * realMat B := Matrix.map_mul (f := Rat.castHom ℝ)

theorem realMat_mulVec {m n : ℕ} (A : Mat m n) (x : Fin n → ℚ) :
    realMat A *ᵥ realVec x = realVec (A *ᵥ x) :=
  funext fun i => ((Rat.castHom ℝ).map_mulVec A x i).symm

theorem squaredEnergy_realVec {n : ℕ} (H : Mat n n) (x : Fin n → ℚ) :
    squaredEnergy (realMat H) (realVec x) = ((squaredEnergy H x : ℚ) : ℝ) := by
  simp only [squaredEnergy, realMat_mulVec]
  exact ((Rat.castHom ℝ).map_dotProduct x (H *ᵥ x)).symm

theorem realMat_one {n : ℕ} : realMat (1 : Mat n n) = 1 :=
  Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))

private theorem realMat_sub {m n : ℕ} (A B : Mat m n) :
    realMat (A - B) = realMat A - realMat B := by
  ext i j
  exact map_sub (Rat.castHom ℝ) (A i j) (B i j)

private theorem realMat_smul {m n : ℕ} (a : ℚ) (A : Mat m n) :
    realMat (a • A) = (a : ℝ) • realMat A := by
  ext i j
  exact map_mul (Rat.castHom ℝ) a (A i j)

private theorem realMat_pullback {m n : ℕ} (A : Mat m n) (H : Mat m m) :
    realMat (pullback A H) = pullback (realMat A) (realMat H) := by
  simp only [pullback, realMat_mul]
  rfl

private theorem realMat_diagonal {n : ℕ} (d : Fin n → ℚ) :
    realMat (diagonal d) = diagonal (fun i => (d i : ℝ)) := by
  ext i j
  by_cases hij : i = j <;> simp [realMat, hij]

private theorem diagonal_factor {n : ℕ} {T U H : Mat n n} {d : Fin n → ℚ}
    (inv : T * U = 1) (diag : pullback T H = diagonal d) : H = pullback U (diagonal d) := by
  rw [← diag, ← pullback_mul, inv]
  simp [pullback]

private abbrev RationalAndRealPSD {n : ℕ} (H : Mat n n) :=
  H.PosSemidef ∧ (realMat H).PosSemidef

private theorem diagonal_psd {n : ℕ} {T U H : Mat n n} {d : Fin n → ℚ}
    (inv : T * U = 1) (diag : pullback T H = diagonal d) (hn : ∀ i, 0 ≤ d i) :
    RationalAndRealPSD H := by
  have hr := diagonal_factor inv diag
  constructor
  · rw [hr]
    simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hn).conjTranspose_mul_mul_same U
  · rw [hr, realMat_pullback, realMat_diagonal]
    have hnR (i : Fin n) : 0 ≤ (d i : ℝ) := by exact_mod_cast hn i
    simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal hnR).conjTranspose_mul_mul_same (realMat U)

private theorem diagonal_pos {n : ℕ} {T U H : Mat n n} {d : Fin n → ℚ}
    (inv : T * U = 1) (diag : pullback T H = diagonal d) (hp : ∀ i, 0 < d i) :
    H.PosDef ∧ (realMat H).PosDef := by
  rw [diagonal_factor inv diag]
  constructor
  · have injective : Function.Injective U.mulVec := by
      intro x y h
      simpa only [mulVec_mulVec, inv, one_mulVec] using congrArg T.mulVec h
    simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
      (PosDef.diagonal hp).conjTranspose_mul_mul_same injective
  · rw [realMat_pullback, realMat_diagonal]
    have invR : realMat T * realMat U = 1 := by rw [← realMat_mul, inv, realMat_one]
    have injective : Function.Injective (realMat U).mulVec := by
      intro x y h
      simpa only [mulVec_mulVec, invR, one_mulVec] using congrArg (realMat T).mulVec h
    have hpR (i : Fin n) : 0 < (d i : ℝ) := by exact_mod_cast hp i
    simpa only [pullback, conjTranspose_eq_transpose_of_trivial] using
      (PosDef.diagonal hpR).conjTranspose_mul_mul_same injective

theorem physical_diagonals :
    pullback coarseBasis coarseH = diagonal ![1, 1, 1 / 2, 2] ∧
      pullback fineBasis fineH = diagonal ![1, 1, 1 / 2, 1, 1, 2, 8] := by decide +kernel

theorem coarse_physical_positive : coarseH.PosDef ∧ (realMat coarseH).PosDef :=
  diagonal_pos coarse_basis_inverse physical_diagonals.1 (by decide +kernel)

theorem fine_physical_positive : fineH.PosDef ∧ (realMat fineH).PosDef :=
  diagonal_pos fine_basis_inverse physical_diagonals.2 (by decide +kernel)

theorem phase_fifth_diagonals :
    pullback coarseBasis (coarseQ (1 / 5)) = diagonal ![1, 1, 8 / 25, 2] ∧
      pullback fineBasis (fineQ (1 / 5)) = diagonal ![1, 1, 8 / 25, 1, 7 / 25, 2, 8] :=
  by decide +kernel

theorem fifth_frozen_positive : (coarseQ (1 / 5)).PosDef ∧ (fineQ (1 / 5)).PosDef :=
  ⟨(diagonal_pos coarse_basis_inverse phase_fifth_diagonals.1 (by decide +kernel)).1,
   (diagonal_pos fine_basis_inverse phase_fifth_diagonals.2 (by decide +kernel)).1⟩

private theorem coarse_fifth_bounds_psd :
    RationalAndRealPSD (coarseQ (1 / 5) - (16 / 25 : ℚ) • coarseH) ∧
      RationalAndRealPSD (coarseH - coarseQ (1 / 5)) := by
  constructor
  · exact diagonal_psd (d := ![9 / 25, 9 / 25, 0, 18 / 25]) coarse_basis_inverse
      (by decide +kernel) (by decide +kernel)
  · exact diagonal_psd (d := ![0, 0, 9 / 50, 0]) coarse_basis_inverse
      (by decide +kernel) (by decide +kernel)

private theorem fine_fifth_bounds_psd :
    RationalAndRealPSD (fineQ (1 / 5) - (7 / 25 : ℚ) • fineH) ∧
      RationalAndRealPSD (fineH - fineQ (1 / 5)) := by
  constructor
  · exact diagonal_psd (d := ![18 / 25, 18 / 25, 9 / 50, 18 / 25, 0, 36 / 25, 144 / 25])
      fine_basis_inverse (by decide +kernel) (by decide +kernel)
  · exact diagonal_psd (d := ![0, 0, 9 / 50, 0, 18 / 25, 0, 0]) fine_basis_inverse
      (by decide +kernel) (by decide +kernel)

private theorem real_energy_le_of_psd {n : ℕ} (H P : Mat n n)
    (h : (realMat (H - P)).PosSemidef) (x : Fin n → ℝ) :
    squaredEnergy (realMat P) x ≤ squaredEnergy (realMat H) x := by
  have hx := h.dotProduct_mulVec_nonneg x
  rw [realMat_sub, sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] at hx
  exact hx

private theorem real_energy_smul {n : ℕ} (a : ℚ) (H : Mat n n) (x : Fin n → ℝ) :
    squaredEnergy (realMat (a • H)) x = (a : ℝ) * squaredEnergy (realMat H) x := by
  simp only [squaredEnergy, realMat_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem coarse_fifth_bounds (x : Fin 4 → ℝ) :
    (16 / 25 : ℝ) * squaredEnergy (realMat coarseH) x ≤ squaredEnergy (realMat (coarseQ (1 / 5))) x ∧
      squaredEnergy (realMat (coarseQ (1 / 5))) x ≤ squaredEnergy (realMat coarseH) x := by
  refine ⟨?_, real_energy_le_of_psd _ _ coarse_fifth_bounds_psd.2.2 x⟩
  have h := real_energy_le_of_psd _ _ coarse_fifth_bounds_psd.1.2 x
  rw [real_energy_smul] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem fine_fifth_bounds (x : Fin 7 → ℝ) :
    (7 / 25 : ℝ) * squaredEnergy (realMat fineH) x ≤ squaredEnergy (realMat (fineQ (1 / 5))) x ∧
      squaredEnergy (realMat (fineQ (1 / 5))) x ≤ squaredEnergy (realMat fineH) x := by
  refine ⟨?_, real_energy_le_of_psd _ _ fine_fifth_bounds_psd.2.2 x⟩
  have h := real_energy_le_of_psd _ _ fine_fifth_bounds_psd.1.2 x
  rw [real_energy_smul] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

theorem coarse_fifth_common_bounds (x : Fin 4 → ℝ) :
    (7 / 25 : ℝ) * squaredEnergy (realMat coarseH) x ≤ squaredEnergy (realMat (coarseQ (1 / 5))) x ∧
      squaredEnergy (realMat (coarseQ (1 / 5))) x ≤ squaredEnergy (realMat coarseH) x := by
  have hn : 0 ≤ squaredEnergy (realMat coarseH) x := by
    simpa only [star_trivial, squaredEnergy] using
      coarse_physical_positive.2.posSemidef.dotProduct_mulVec_nonneg x
  have h := coarse_fifth_bounds x
  exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) hn).trans h.1, h.2⟩

theorem unstable_slack_diagonals :
    pullback coarseBasis (coarseH - pullback unstableRefine fineH) = diagonal ![1, 0, 1 / 4, 0] ∧
      pullback fineBasis (fineH - pullback unstableCoarsen coarseH) =
        diagonal ![1, 0, 1 / 2, 1, 1 / 50, 2, 102 / 25] ∧
      pullback coarseBasis (coarseQ (1 / 5) - pullback unstableRefine (fineQ (1 / 5))) =
        diagonal ![1, 0, 1 / 4, 0] ∧
      pullback fineBasis (fineQ (1 / 5) - pullback unstableCoarsen (coarseQ (1 / 5))) =
        diagonal ![1, 0, 8 / 25, 1, -(217 / 625), 2, 102 / 25] := by decide +kernel

theorem unstable_physical_contractions :
    (coarseH - pullback unstableRefine fineH).PosSemidef ∧
      (fineH - pullback unstableCoarsen coarseH).PosSemidef :=
  ⟨(diagonal_psd coarse_basis_inverse unstable_slack_diagonals.1 (by decide +kernel)).1,
   (diagonal_psd fine_basis_inverse unstable_slack_diagonals.2.1 (by decide +kernel)).1⟩

def fineHighElectric : Fin 7 → ℚ := ![1, 1, -1, 1, 1, 0, 0]

theorem unstable_reverse_negative_slack :
    squaredEnergy (fineQ (1 / 5) - pullback unstableCoarsen (coarseQ (1 / 5))) fineHighElectric =
      -(217 / 625) := by decide +kernel

theorem unstable_reverse_phase_refused :
    ¬ (fineQ (1 / 5) - pullback unstableCoarsen (coarseQ (1 / 5))).PosSemidef := by
  intro h
  have hx := h.dotProduct_mulVec_nonneg fineHighElectric
  rw [star_trivial, ← squaredEnergy, unstable_reverse_negative_slack] at hx
  norm_num at hx

theorem fifth_steps_preserve_phase :
    pullback (coarseStep (1 / 5)) (coarseQ (1 / 5)) = coarseQ (1 / 5) ∧
      pullback (fineStep (1 / 5)) (fineQ (1 / 5)) = fineQ (1 / 5) := by decide +kernel

theorem fifth_steps_preserve_observation :
    coarseObservation * coarseStep (1 / 5) = coarseObservation ∧
      fineObservation * fineStep (1 / 5) = fineObservation := by decide +kernel

def unstableForwardEdge : Mat 7 4 := unstableRefine * coarseStep (1 / 5)
def unstableBackwardEdge : Mat 4 7 := unstableCoarsen * fineStep (1 / 5)

def safeForwardEdge (τ : ℚ) : Mat 7 4 := refineTransfer * coarseStep τ
def safeBackwardEdge (τ : ℚ) : Mat 4 7 := coarsenTransfer * fineStep τ

theorem safe_physical_forward : pullback refineTransfer fineH = coarseH := by decide +kernel

theorem safe_mass_adjoint : coarseH * coarsenTransfer = refineTransferᵀ * fineH := by decide +kernel

theorem safe_fifth_forward_jump : pullback refineTransfer (fineQ (1 / 5)) = coarseQ (1 / 5) :=
  by decide +kernel

private theorem safe_fifth_backward_jump_psd :
    RationalAndRealPSD (fineQ (1 / 5) - pullback coarsenTransfer (coarseQ (1 / 5))) :=
  diagonal_psd (d := ![0, 0, 0, 1, 7 / 25, 0, 8]) fine_basis_inverse
    (by decide +kernel) (by decide +kernel)

theorem safe_fifth_backward_jump :
    (fineQ (1 / 5) - pullback coarsenTransfer (coarseQ (1 / 5))).PosSemidef :=
  safe_fifth_backward_jump_psd.1

theorem safe_fifth_edge_slacks :
    pullback (safeForwardEdge (1 / 5)) (fineQ (1 / 5)) = coarseQ (1 / 5) ∧
      (fineQ (1 / 5) - pullback (safeBackwardEdge (1 / 5)) (coarseQ (1 / 5))).PosSemidef := by
  constructor
  · rw [safeForwardEdge, pullback_mul, safe_fifth_forward_jump, fifth_steps_preserve_phase.1]
  · have h := safe_fifth_backward_jump.conjTranspose_mul_mul_same (fineStep (1 / 5))
    rw [conjTranspose_eq_transpose_of_trivial] at h
    change (pullback (fineStep (1 / 5))
      (fineQ (1 / 5) - pullback coarsenTransfer (coarseQ (1 / 5)))).PosSemidef at h
    rwa [pullback_sub, ← pullback_mul, fifth_steps_preserve_phase.2] at h

private theorem real_energy_preserved {m n : ℕ} {A : Mat m n} {P : Mat m m} {H : Mat n n}
    (h : pullback A P = H) (x : Fin n → ℝ) :
    squaredEnergy (realMat P) (realMat A *ᵥ x) = squaredEnergy (realMat H) x := by
  rw [← squaredEnergy_pullback, ← realMat_pullback, h]

private theorem real_energy_nonincreasing {m n : ℕ} {A : Mat m n} {P : Mat m m} {H : Mat n n}
    (h : (realMat (H - pullback A P)).PosSemidef) (x : Fin n → ℝ) :
    squaredEnergy (realMat P) (realMat A *ᵥ x) ≤ squaredEnergy (realMat H) x := by
  have hx := real_energy_le_of_psd _ _ h x
  rwa [realMat_pullback, squaredEnergy_pullback] at hx

theorem safe_refine_physical (x : Fin 4 → ℝ) :
    squaredEnergy (realMat fineH) (realMat refineTransfer *ᵥ x) =
      squaredEnergy (realMat coarseH) x :=
  real_energy_preserved safe_physical_forward x

theorem safe_coarsen_physical (x : Fin 7 → ℝ) :
    squaredEnergy (realMat coarseH) (realMat coarsenTransfer *ᵥ x) ≤
      squaredEnergy (realMat fineH) x :=
  real_energy_nonincreasing
    (diagonal_psd (d := ![0, 0, 0, 1, 1, 0, 8]) fine_basis_inverse
      (by decide +kernel) (by decide +kernel)).2 x

theorem unstable_refine_physical (x : Fin 4 → ℝ) :
    squaredEnergy (realMat fineH) (realMat unstableRefine *ᵥ x) ≤ squaredEnergy (realMat coarseH) x :=
  real_energy_nonincreasing
    (diagonal_psd coarse_basis_inverse unstable_slack_diagonals.1 (by decide +kernel)).2 x

theorem unstable_coarsen_physical (x : Fin 7 → ℝ) :
    squaredEnergy (realMat coarseH) (realMat unstableCoarsen *ᵥ x) ≤ squaredEnergy (realMat fineH) x :=
  real_energy_nonincreasing
    (diagonal_psd fine_basis_inverse unstable_slack_diagonals.2.1 (by decide +kernel)).2 x

theorem coarse_fifth_dwell (x : Fin 4 → ℝ) :
    squaredEnergy (realMat (coarseQ (1 / 5))) (realMat (coarseStep (1 / 5)) *ᵥ x) =
      squaredEnergy (realMat (coarseQ (1 / 5))) x :=
  real_energy_preserved fifth_steps_preserve_phase.1 x

theorem fine_fifth_dwell (x : Fin 7 → ℝ) :
    squaredEnergy (realMat (fineQ (1 / 5))) (realMat (fineStep (1 / 5)) *ᵥ x) =
      squaredEnergy (realMat (fineQ (1 / 5))) x :=
  real_energy_preserved fifth_steps_preserve_phase.2 x

theorem safe_fifth_refine (x : Fin 4 → ℝ) :
    squaredEnergy (realMat (fineQ (1 / 5))) (realMat (safeForwardEdge (1 / 5)) *ᵥ x) =
      squaredEnergy (realMat (coarseQ (1 / 5))) x :=
  real_energy_preserved safe_fifth_edge_slacks.1 x

theorem safe_fifth_coarsen (x : Fin 7 → ℝ) :
    squaredEnergy (realMat (coarseQ (1 / 5))) (realMat (safeBackwardEdge (1 / 5)) *ᵥ x) ≤
      squaredEnergy (realMat (fineQ (1 / 5))) x := by
  rw [safeBackwardEdge, realMat_mul, ← mulVec_mulVec, ← fine_fifth_dwell x]
  exact real_energy_nonincreasing safe_fifth_backward_jump_psd.2 _

/-- The reverse step takes this fine state to the high electric test direction. -/
def reverseEdgeProbe : Fin 7 → ℚ := fineBasis *ᵥ ![0, 0, 0, 0, -(11 / 25), 0, 21 / 125]

theorem reverse_edge_probe_arrives : fineStep (1 / 5) *ᵥ reverseEdgeProbe = fineHighElectric :=
  by decide +kernel

theorem unstable_reverse_edge_negative_slack :
    squaredEnergy (fineQ (1 / 5) - pullback unstableBackwardEdge (coarseQ (1 / 5))) reverseEdgeProbe =
      -(217 / 625) := by
  rw [unstableBackwardEdge, pullback_mul, ← fifth_steps_preserve_phase.2, ← pullback_sub,
    squaredEnergy_pullback, reverse_edge_probe_arrives]
  exact unstable_reverse_negative_slack

theorem unstable_reverse_edge_refused :
    ¬ (fineQ (1 / 5) - pullback unstableBackwardEdge (coarseQ (1 / 5))).PosSemidef := by
  intro h
  have hx := h.dotProduct_mulVec_nonneg reverseEdgeProbe
  rw [star_trivial, ← squaredEnergy, unstable_reverse_edge_negative_slack] at hx
  norm_num at hx

/-- The energy increase occurs on a combined edge reached from a rational fine state. -/
theorem unstable_reverse_edge_increases_real_phase :
    squaredEnergy (realMat (fineQ (1 / 5))) (realVec reverseEdgeProbe) <
      squaredEnergy (realMat (coarseQ (1 / 5))) (realMat unstableBackwardEdge *ᵥ realVec reverseEdgeProbe) := by
  rw [realMat_mulVec, squaredEnergy_realVec, squaredEnergy_realVec]
  have h := unstable_reverse_edge_negative_slack
  simp only [squaredEnergy, sub_mulVec, dotProduct_sub] at h
  rw [← squaredEnergy, ← squaredEnergy, squaredEnergy_pullback] at h
  exact_mod_cast (show squaredEnergy (fineQ (1 / 5)) reverseEdgeProbe <
    squaredEnergy (coarseQ (1 / 5)) (unstableBackwardEdge *ᵥ reverseEdgeProbe) by linarith only [h])

/-- The fine-to-coarse edge acts after the coarse-to-fine edge. -/
def unstableReturn : Mat 4 4 := unstableBackwardEdge * unstableForwardEdge

def dynamicReturn : Mat 2 2 :=
  !![-(8603 / 6250), 126 / 625; 2667 / 31250, -(2303 / 6250)]

def coarseReturnModal : Mat 4 4 :=
  !![0, 0, 0, 0; 0, 1, 0, 0;
     0, 0, dynamicReturn 0 0, dynamicReturn 0 1;
     0, 0, dynamicReturn 1 0, dynamicReturn 1 1]

theorem unstable_chronological_return :
    unstableReturn * coarseBasis = coarseBasis * coarseReturnModal := by decide +kernel

private def dynamicUpdate (z : ℚ × ℚ) : ℚ × ℚ :=
  (dynamicReturn 0 0 * z.1 + dynamicReturn 0 1 * z.2,
   dynamicReturn 1 0 * z.1 + dynamicReturn 1 1 * z.2)

private def modalState (z : ℚ × ℚ) : Fin 4 → ℚ := ![0, 1, z.1, z.2]

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

private theorem modal_return_state (z : ℚ × ℚ) :
    coarseReturnModal *ᵥ modalState z = modalState (dynamicUpdate z) := by
  funext i
  fin_cases i <;> norm_num [coarseReturnModal, modalState, dynamicUpdate, mulVec, dotProduct,
    Fin.sum_univ_four, Matrix.cons_val]

def unstableInitial : Fin 4 → ℚ := ![2, -2, -1, 0]

def unstableCoarseOrbit : ℕ → Fin 4 → ℚ
  | 0 => unstableInitial
  | n + 1 => unstableReturn *ᵥ unstableCoarseOrbit n

def unstableFineOrbit (n : ℕ) : Fin 7 → ℚ := unstableForwardEdge *ᵥ unstableCoarseOrbit n

theorem unstable_orbit_edges (n : ℕ) :
    unstableFineOrbit n = unstableForwardEdge *ᵥ unstableCoarseOrbit n ∧
      unstableCoarseOrbit (n + 1) = unstableBackwardEdge *ᵥ unstableFineOrbit n := by
  exact ⟨rfl, (mulVec_mulVec _ _ _).symm⟩

theorem unstable_return_power (n : ℕ) : unstableCoarseOrbit n = unstableReturn ^ n *ᵥ unstableInitial := by
  induction n with
  | zero => simp [unstableCoarseOrbit]
  | succ n ih => rw [unstableCoarseOrbit, ih, mulVec_mulVec, ← pow_succ']

private def dynamicOrbit : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => dynamicUpdate (dynamicOrbit n)

private theorem native_orbit_modal (n : ℕ) :
    unstableCoarseOrbit n = coarseBasis *ᵥ modalState (dynamicOrbit n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [unstableCoarseOrbit, ih, mulVec_mulVec, unstable_chronological_return,
      ← mulVec_mulVec, modal_return_state, dynamicOrbit]

private def signedOrbit (n : ℕ) : ℚ × ℚ :=
  ((-1 : ℚ) ^ n * (dynamicOrbit n).1, -((-1 : ℚ) ^ n) * (dynamicOrbit n).2)

/-- Alternating the overall sign and reflecting the magnetic coordinate gives positive entries. -/
private theorem signed_orbit_update (n : ℕ) :
    signedOrbit (n + 1) =
      ((8603 / 6250) * (signedOrbit n).1 + (126 / 625) * (signedOrbit n).2,
       (2667 / 31250) * (signedOrbit n).1 + (2303 / 6250) * (signedOrbit n).2) := by
  apply Prod.ext <;>
    norm_num [signedOrbit, dynamicOrbit, dynamicUpdate, dynamicReturn, Matrix.cons_val, pow_succ] <;> ring

private theorem signed_orbit_growth (n : ℕ) :
    (8603 / 6250 : ℚ) ^ n ≤ (signedOrbit n).1 ∧ 0 ≤ (signedOrbit n).2 := by
  induction n with
  | zero => norm_num [signedOrbit, dynamicOrbit]
  | succ n ih =>
    rw [signed_orbit_update, pow_succ]
    have hn : 0 ≤ (signedOrbit n).1 := (pow_nonneg (by norm_num) _).trans ih.1
    constructor
    · rw [mul_comm ((8603 / 6250 : ℚ) ^ n)]
      exact (mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) ih.2))
    · exact add_nonneg (mul_nonneg (by norm_num) hn) (mul_nonneg (by norm_num) ih.2)

private theorem electric_growth (n : ℕ) : (8603 / 6250 : ℚ) ^ n ≤ |(dynamicOrbit n).1| := by
  have h : |(signedOrbit n).1| = |(dynamicOrbit n).1| := by simp [signedOrbit, abs_mul, abs_pow]
  rw [← h]
  exact (signed_orbit_growth n).1.trans (le_abs_self _)

private theorem modal_physical_energy (z : ℚ × ℚ) :
    squaredEnergy coarseH (coarseBasis *ᵥ modalState z) = 1 + (1 / 2) * z.1 ^ 2 + 2 * z.2 ^ 2 := by
  rw [← squaredEnergy_pullback, physical_diagonals.1]
  norm_num [squaredEnergy, modalState, mulVec_diagonal, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- The oscillatory part grows from one rational state for every number of returns. -/
theorem unstable_physical_growth (n : ℕ) :
    1 + (1 / 2) * (8603 / 6250 : ℚ) ^ (2 * n) ≤ squaredEnergy coarseH (unstableCoarseOrbit n) := by
  have h := (sq_le_sq₀ (pow_nonneg (by norm_num) _) (abs_nonneg _)).2 (electric_growth n)
  rw [sq_abs, ← pow_mul, mul_comm n 2] at h
  rw [native_orbit_modal, modal_physical_energy]
  nlinarith only [h, sq_nonneg (dynamicOrbit n).2]

private theorem initial_observation_row : coarseObservation * coarseBasis = !![0, 6, 0, 0] :=
  by decide +kernel

private theorem modal_observation (z : ℚ × ℚ) :
    coarseObservation *ᵥ (coarseBasis *ᵥ modalState z) = ![6] := by
  rw [mulVec_mulVec, initial_observation_row]
  funext i
  fin_cases i
  norm_num [modalState, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val]

theorem unstable_orbit_observation (n : ℕ) :
    coarseObservation *ᵥ unstableCoarseOrbit n = ![6] ∧ fineObservation *ᵥ unstableFineOrbit n = ![6] := by
  have hc := (native_orbit_modal n).symm ▸ modal_observation (dynamicOrbit n)
  refine ⟨hc, ?_⟩
  rw [unstableFineOrbit, unstableForwardEdge, mulVec_mulVec, ← Matrix.mul_assoc,
    unstable_transfer_identities.2.2.1, fifth_steps_preserve_observation.1]
  exact hc

theorem unstable_initial_energy : squaredEnergy coarseH unstableInitial = 3 / 2 := by decide +kernel

/-- The two registered changes can be repeated beyond any squared physical energy bound. -/
theorem unstable_physical_energy_unbounded (bound : ℚ) :
    ∃ n, bound < squaredEnergy coarseH (unstableCoarseOrbit n) ∧
      coarseObservation *ᵥ unstableCoarseOrbit n = ![6] ∧ fineObservation *ᵥ unstableFineOrbit n = ![6] := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * bound) (by norm_num : (1 : ℚ) < (8603 / 6250) ^ 2)
  rw [← pow_mul] at hn
  refine ⟨n, ?_, unstable_orbit_observation n⟩
  linarith only [hn, unstable_physical_growth n]

theorem unstable_real_orbit_edges (n : ℕ) :
    realVec (unstableFineOrbit n) = realMat unstableForwardEdge *ᵥ realVec (unstableCoarseOrbit n) ∧
      realVec (unstableCoarseOrbit (n + 1)) = realMat unstableBackwardEdge *ᵥ realVec (unstableFineOrbit n) := by
  rw [realMat_mulVec, realMat_mulVec, ← (unstable_orbit_edges n).1, ← (unstable_orbit_edges n).2]
  exact ⟨rfl, rfl⟩

theorem unstable_real_no_uniform_squared_gain (gain : ℝ) :
    ∃ n, gain * squaredEnergy (realMat coarseH) (realVec unstableInitial) <
      squaredEnergy (realMat coarseH) (realVec (unstableCoarseOrbit n)) := by
  obtain ⟨bound, hb⟩ := exists_rat_gt (gain * squaredEnergy (realMat coarseH) (realVec unstableInitial))
  obtain ⟨n, hn, _⟩ := unstable_physical_energy_unbounded bound
  refine ⟨n, hb.trans ?_⟩
  rw [squaredEnergy_realVec]
  exact_mod_cast hn

theorem unstable_first_return_energy :
    squaredEnergy coarseH (unstableCoarseOrbit 1) = 3831866781 / 1953125000 := by decide +kernel

end Max.RemeshingWhitneyControls

/-- info: 'Max.RemeshingWhitneyControls.safe_fifth_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyControls.safe_fifth_refine

/-- info: 'Max.RemeshingWhitneyControls.safe_fifth_coarsen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyControls.safe_fifth_coarsen

/-- info: 'Max.RemeshingWhitneyControls.unstable_chronological_return' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyControls.unstable_chronological_return

/-- info: 'Max.RemeshingWhitneyControls.unstable_reverse_edge_increases_real_phase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyControls.unstable_reverse_edge_increases_real_phase

/-- info: 'Max.RemeshingWhitneyControls.unstable_real_no_uniform_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyControls.unstable_real_no_uniform_squared_gain
