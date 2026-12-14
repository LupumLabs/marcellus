import Max.Contact.UnilateralWrenchTransfer
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Exact admission and strict exclusion for unilateral wrench transfer with an inclusive
energy cap on all target loads. Rational certificates use diagonal Gram factors so that
their entries and pivots can be checked without square roots. -/

namespace Max.UnilateralWrenchEnergy

open Matrix
open scoped BigOperators

set_option autoImplicit false

section Algebra

variable {R w s t k : Type*} [Fintype s]

/-- Assembled source amplitudes are nonnegative and preserve the declared wrench rows. -/
def IsUnilateralLift [Semiring R] [Preorder R] (Ws : Matrix w s R) (Wt : Matrix w t R)
    (T : Matrix s t R) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ Ws * T = Wt

def energyGram [Semiring R] (N : Matrix s s R) (T : Matrix s t R) : Matrix t t R :=
  Tᵀ * N * T

def energySlack [Ring R] (N : Matrix s s R) (M : Matrix t t R) (g : R)
    (T : Matrix s t R) : Matrix t t R :=
  g • M - energyGram N T

def weightedEnergy [Semiring R] [Fintype t] (N : Matrix s s R) (A : Matrix t t R)
    (T : Matrix s t R) : R :=
  trace (A * energyGram N T)

/-- A diagonal Gram factor with nonnegative, possibly zero pivots. -/
def NonnegativeDiagonalFactor [Semiring R] [Preorder R] [Fintype k] [DecidableEq k]
    (H : Matrix t t R) (B : Matrix k t R) (d : k → R) : Prop :=
  H = energyGram (diagonal d) B ∧ ∀ i, 0 ≤ d i

private theorem quadratic_energyGram [CommSemiring R] [Fintype t] (N : Matrix s s R)
    (T : Matrix s t R) (x : t → R) :
    x ⬝ᵥ (energyGram N T *ᵥ x) = (T *ᵥ x) ⬝ᵥ (N *ᵥ (T *ᵥ x)) := by
  rw [energyGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

private theorem energyGram_add [Semiring R] (N : Matrix s s R) (Q E : Matrix s t R) :
    energyGram N (Q + E) =
      energyGram N Q + Qᵀ * N * E + Eᵀ * N * Q + energyGram N E := by
  simp only [energyGram, transpose_add, Matrix.add_mul, Matrix.mul_add]
  ac_rfl

/-- Orthogonality to the wrench kernel separates the signed lift's Gram matrix from
that of every kernel perturbation. -/
theorem leastLift_gram_split [CommSemiring R] [Fintype k] {N : Matrix s s R}
    (hN : N.IsSymm) (Q : Matrix s t R) (K : Matrix s k R) (Z : Matrix k t R)
    (orthogonal : Kᵀ * N * Q = 0) :
    energyGram N (Q + K * Z) = energyGram N Q + energyGram (energyGram N K) Z := by
  have reverse : Qᵀ * N * K = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hN.eq, Matrix.mul_assoc]
      using congrArg Matrix.transpose orthogonal
  have leftCross : Qᵀ * N * (K * Z) = 0 := by
    rw [← Matrix.mul_assoc, reverse, Matrix.zero_mul]
  have rightCross : (K * Z)ᵀ * N * Q = 0 := by
    simpa only [transpose_mul, Matrix.mul_assoc, Matrix.mul_zero] using
      congrArg (fun H => Zᵀ * H) orthogonal
  rw [energyGram_add, leftCross, rightCross, add_zero, add_zero]
  simp only [energyGram, transpose_mul, Matrix.mul_assoc]

end Algebra

section Real

variable {w s t k : Type*} [Fintype s] [Fintype t]

/-- The full slack matrix checks the energy inequality on every signed target load. -/
theorem energySlack_posSemidef_iff {N : Matrix s s ℝ} {M : Matrix t t ℝ}
    (hN : N.IsSymm) (hM : M.IsSymm) (g : ℝ) (T : Matrix s t ℝ) :
    (energySlack N M g T).PosSemidef ↔ ∀ x : t → ℝ,
      (T *ᵥ x) ⬝ᵥ (N *ᵥ (T *ᵥ x)) ≤ g * (x ⬝ᵥ (M *ᵥ x)) := by
  have gramSymm : (energyGram N T).IsHermitian := by
    simpa only [energyGram, conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul T (isHermitian_iff_isSymm.2 hN)
  have slackSymm : (energySlack N M g T).IsHermitian :=
    isHermitian_iff_isSymm.2 ((hM.smul g).sub (isHermitian_iff_isSymm.1 gramSymm))
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right slackSymm]
  simp only [star_trivial, energySlack, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    quadratic_energyGram, smul_eq_mul, sub_nonneg]

theorem NonnegativeDiagonalFactor.posSemidef [Fintype k] [DecidableEq k]
    {H : Matrix t t ℝ} {B : Matrix k t ℝ} {d : k → ℝ}
    (factor : NonnegativeDiagonalFactor H B d) : H.PosSemidef := by
  rw [factor.1]
  simpa only [energyGram, conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal factor.2).conjTranspose_mul_mul_same B

private theorem trace_mul_nonneg_of_factor [Fintype k] [DecidableEq k]
    {A H : Matrix t t ℝ} {B : Matrix k t ℝ} {d : k → ℝ}
    (factor : NonnegativeDiagonalFactor A B d) (hH : H.PosSemidef) : 0 ≤ trace (A * H) := by
  have projected : (B * H * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.mul_mul_conjTranspose_same B
  calc
    0 ≤ trace (diagonal d * (B * H * Bᵀ)) := by
      exact Finset.sum_nonneg fun i _ => by
        rw [diag_apply, diagonal_mul]
        exact mul_nonneg (factor.2 i) projected.diag_nonneg
    _ = trace ((diagonal d * (B * H)) * Bᵀ) := by simp only [Matrix.mul_assoc]
    _ = trace (Bᵀ * (diagonal d * (B * H))) := trace_mul_comm _ _
    _ = trace (A * H) := by simp only [factor.1, energyGram, Matrix.mul_assoc]

private theorem weightedEnergy_expansion {N : Matrix s s ℝ} {A : Matrix t t ℝ}
    (hN : N.IsSymm) (hA : A.IsSymm) (Q E : Matrix s t ℝ) :
    weightedEnergy N A (Q + E) = weightedEnergy N A Q +
      (trace (Eᵀ * ((2 : ℝ) • (N * Q * A))) + weightedEnergy N A E) := by
  have crossFirst : trace (A * (Qᵀ * N * E)) = trace (Eᵀ * (N * Q * A)) := by
    rw [← trace_transpose (A * (Qᵀ * N * E))]
    simp only [transpose_mul, transpose_transpose, hN.eq, hA.eq, Matrix.mul_assoc]
  have crossSecond : trace (A * (Eᵀ * N * Q)) = trace (Eᵀ * (N * Q * A)) := by
    rw [trace_mul_comm A]
    simp only [Matrix.mul_assoc]
  simp only [weightedEnergy, energyGram_add, Matrix.mul_add, trace_add,
    crossFirst, crossSecond, Matrix.mul_smul, trace_smul, smul_eq_mul]
  ring

private theorem trace_transpose_mul_entries (E U : Matrix s t ℝ) :
    trace (Eᵀ * U) = ∑ j, ∑ i, E i j * U i j := rfl

/-- Stationarity and complementary slackness give a global weighted energy lower
bound on the unilateral wrench lifts. -/
theorem weightedEnergy_le_of_stationarity [Fintype w] [Fintype k] [DecidableEq k]
    {Ws : Matrix w s ℝ} {Wt : Matrix w t ℝ} {N : Matrix s s ℝ} {A : Matrix t t ℝ}
    {Q T U : Matrix s t ℝ} {Λ : Matrix w t ℝ} {B : Matrix k t ℝ} {d : k → ℝ}
    (hN : N.PosSemidef) (hA : NonnegativeDiagonalFactor A B d)
    (fitQ : IsUnilateralLift Ws Wt Q) (fitT : IsUnilateralLift Ws Wt T)
    (positiveU : ∀ i j, 0 ≤ U i j)
    (stationary : (2 : ℝ) • (N * Q * A) = Wsᵀ * Λ + U)
    (complement : ∀ i j, U i j * Q i j = 0) : weightedEnergy N A Q ≤ weightedEnergy N A T := by
  let E := T - Q
  have split : T = Q + E := by simp [E]
  have expansion : weightedEnergy N A T = weightedEnergy N A Q +
      (trace (Eᵀ * ((2 : ℝ) • (N * Q * A))) + weightedEnergy N A E) :=
    (congrArg (weightedEnergy N A) split).trans
      (weightedEnergy_expansion (isHermitian_iff_isSymm.1 hN.isHermitian)
        (isHermitian_iff_isSymm.1 hA.posSemidef.isHermitian) Q E)
  have kernel : Ws * E = 0 := by
    simp only [E, Matrix.mul_sub, fitT.2, fitQ.2, sub_self]
  have equalityTerm : trace (Eᵀ * (Wsᵀ * Λ)) = 0 := by
    rw [← Matrix.mul_assoc, ← transpose_mul, kernel, transpose_zero, Matrix.zero_mul, trace_zero]
  have inequalityTerm : 0 ≤ trace (Eᵀ * U) := by
    rw [trace_transpose_mul_entries]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ (T i j - Q i j) * U i j
    rw [sub_mul, mul_comm (Q i j), complement, sub_zero]
    exact mul_nonneg (fitT.1 i j) (positiveU i j)
  have remainder : (energyGram N E).PosSemidef := by
    simpa only [energyGram, conjTranspose_eq_transpose_of_trivial] using
      hN.conjTranspose_mul_mul_same E
  rw [expansion, stationary, Matrix.mul_add, trace_add, equalityTerm, zero_add]
  exact le_add_of_nonneg_right (add_nonneg inequalityTerm (trace_mul_nonneg_of_factor hA remainder))

/-- A strict exact certificate excludes every real nonnegative wrench lift at the
inclusive energy cap. -/
theorem strictExclusion_sound [Fintype w] [Fintype k] [DecidableEq k]
    {Ws : Matrix w s ℝ} {Wt : Matrix w t ℝ} {N : Matrix s s ℝ} {M A : Matrix t t ℝ}
    {Q U : Matrix s t ℝ} {Λ : Matrix w t ℝ} {B : Matrix k t ℝ} {d : k → ℝ} {g : ℝ}
    (hN : N.PosSemidef) (hA : NonnegativeDiagonalFactor A B d)
    (fitQ : IsUnilateralLift Ws Wt Q) (positiveU : ∀ i j, 0 ≤ U i j)
    (stationary : (2 : ℝ) • (N * Q * A) = Wsᵀ * Λ + U)
    (complement : ∀ i j, U i j * Q i j = 0)
    (gap : g * trace (A * M) < weightedEnergy N A Q) :
    ¬∃ T : Matrix s t ℝ, IsUnilateralLift Ws Wt T ∧ (energySlack N M g T).PosSemidef := by
  rintro ⟨T, fitT, cap⟩
  have lower := weightedEnergy_le_of_stationarity hN hA fitQ fitT positiveU stationary complement
  have upper := trace_mul_nonneg_of_factor hA cap
  rw [energySlack, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
    ← weightedEnergy, sub_nonneg] at upper
  exact (not_lt_of_ge (lower.trans upper)) gap

end Real

section Rational

variable {w s t k r : Type*} [Fintype s]

/-- The coordinatewise embedding of the matrix acted on by real loads. -/
noncomputable def realMatrix {i j : Type*} (H : Matrix i j ℚ) : Matrix i j ℝ :=
  H.map (Rat.castHom ℝ)

private theorem realMatrix_mul {i j l : Type*} [Fintype j]
    (A : Matrix i j ℚ) (B : Matrix j l ℚ) : realMatrix (A * B) = realMatrix A * realMatrix B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem realMatrix_add {i j : Type*} (A B : Matrix i j ℚ) :
    realMatrix (A + B) = realMatrix A + realMatrix B := by
  ext i j
  exact map_add (Rat.castHom ℝ) (A i j) (B i j)

private theorem realMatrix_sub {i j : Type*} (A B : Matrix i j ℚ) :
    realMatrix (A - B) = realMatrix A - realMatrix B := by
  ext i j
  exact map_sub (Rat.castHom ℝ) (A i j) (B i j)

private theorem realMatrix_smul {i j : Type*} (a : ℚ) (A : Matrix i j ℚ) :
    realMatrix (a • A) = (a : ℝ) • realMatrix A := by
  ext i j
  exact map_mul (Rat.castHom ℝ) a (A i j)

private theorem realMatrix_transpose {i j : Type*} (A : Matrix i j ℚ) :
    realMatrix Aᵀ = (realMatrix A)ᵀ := rfl

private theorem realMatrix_one {i : Type*} [DecidableEq i] :
    realMatrix (1 : Matrix i i ℚ) = 1 :=
  Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))

private theorem realMatrix_diagonal {i : Type*} [DecidableEq i] (d : i → ℚ) :
    realMatrix (diagonal d) = diagonal (fun i => (d i : ℝ)) :=
  diagonal_map (map_zero (Rat.castHom ℝ))

private theorem realMatrix_trace {i : Type*} [Fintype i] (A : Matrix i i ℚ) :
    trace (realMatrix A) = ((trace A : ℚ) : ℝ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm

private theorem realMatrix_energySlack (N : Matrix s s ℚ) (M : Matrix t t ℚ) (g : ℚ)
    (T : Matrix s t ℚ) :
    realMatrix (energySlack N M g T) = energySlack (realMatrix N) (realMatrix M) g (realMatrix T) := by
  simp only [energySlack, energyGram, realMatrix_sub, realMatrix_smul, realMatrix_mul,
    realMatrix_transpose]

theorem IsUnilateralLift.real {Ws : Matrix w s ℚ} {Wt : Matrix w t ℚ} {T : Matrix s t ℚ}
    (fit : IsUnilateralLift Ws Wt T) : IsUnilateralLift (realMatrix Ws) (realMatrix Wt) (realMatrix T) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change 0 ≤ (T i j : ℝ)
    exact_mod_cast fit.1 i j
  · simpa only [realMatrix_mul] using congrArg realMatrix fit.2

theorem NonnegativeDiagonalFactor.real [Fintype k] [DecidableEq k]
    {H : Matrix t t ℚ} {B : Matrix k t ℚ} {d : k → ℚ}
    (factor : NonnegativeDiagonalFactor H B d) :
    NonnegativeDiagonalFactor (realMatrix H) (realMatrix B) (fun i => (d i : ℝ)) := by
  refine ⟨?_, fun i => ?_⟩
  · simpa only [energyGram, realMatrix_mul, realMatrix_transpose, realMatrix_diagonal] using
      congrArg realMatrix factor.1
  · change 0 ≤ (d i : ℝ)
    exact_mod_cast factor.2 i

/-- A rational feasible scatter with a replayed slack factor works over the reals
at the same cap. -/
theorem rationalFit_sound [Fintype t] [Fintype k] [DecidableEq k]
    {Ws : Matrix w s ℚ} {Wt : Matrix w t ℚ} {N : Matrix s s ℚ} {M : Matrix t t ℚ}
    {T : Matrix s t ℚ} {B : Matrix k t ℚ} {d : k → ℚ} {g : ℚ}
    (fit : IsUnilateralLift Ws Wt T) (slack : NonnegativeDiagonalFactor (energySlack N M g T) B d) :
    IsUnilateralLift (realMatrix Ws) (realMatrix Wt) (realMatrix T) ∧
      (energySlack (realMatrix N) (realMatrix M) g (realMatrix T)).PosSemidef := by
  refine ⟨fit.real, ?_⟩
  have factor := slack.real
  rw [realMatrix_energySlack] at factor
  exact factor.posSemidef

/-- All hypotheses of this strict exclusion are exact rational comparisons and
identities. The conclusion quantifies over real scatter matrices. -/
theorem strictExclusion_sound_of_rational [Fintype w] [Fintype t] [Fintype k] [DecidableEq k]
    [Fintype r] [DecidableEq r]
    {Ws : Matrix w s ℚ} {Wt : Matrix w t ℚ} {N : Matrix s s ℚ} {M A : Matrix t t ℚ}
    {Q U : Matrix s t ℚ} {Λ : Matrix w t ℚ} {B : Matrix k t ℚ} {d : k → ℚ}
    {C : Matrix r s ℚ} {e : r → ℚ} {g : ℚ}
    (hN : NonnegativeDiagonalFactor N C e) (hA : NonnegativeDiagonalFactor A B d)
    (fitQ : IsUnilateralLift Ws Wt Q) (positiveU : ∀ i j, 0 ≤ U i j)
    (stationary : (2 : ℚ) • (N * Q * A) = Wsᵀ * Λ + U)
    (complement : ∀ i j, U i j * Q i j = 0)
    (gap : g * trace (A * M) < weightedEnergy N A Q) :
    ¬∃ T : Matrix s t ℝ, IsUnilateralLift (realMatrix Ws) (realMatrix Wt) T ∧
      (energySlack (realMatrix N) (realMatrix M) g T).PosSemidef := by
  have positiveRealU (i : s) (j : t) : 0 ≤ realMatrix U i j := by
    change 0 ≤ (U i j : ℝ)
    exact_mod_cast positiveU i j
  have stationaryReal : (2 : ℝ) • (realMatrix N * realMatrix Q * realMatrix A) =
      (realMatrix Ws)ᵀ * realMatrix Λ + realMatrix U := by
    simpa only [realMatrix_smul, realMatrix_mul, realMatrix_transpose, realMatrix_add,
      Rat.cast_ofNat] using congrArg realMatrix stationary
  have complementReal (i : s) (j : t) : realMatrix U i j * realMatrix Q i j = 0 := by
    change (U i j : ℝ) * (Q i j : ℝ) = 0
    exact_mod_cast complement i j
  have gapReal : (g : ℝ) * trace (realMatrix A * realMatrix M) <
      weightedEnergy (realMatrix N) (realMatrix A) (realMatrix Q) := by
    have castGap : ((g * trace (A * M) : ℚ) : ℝ) < ((weightedEnergy N A Q : ℚ) : ℝ) := by
      exact_mod_cast gap
    simpa only [Rat.cast_mul, weightedEnergy, ← realMatrix_trace, realMatrix_mul, energyGram,
      realMatrix_transpose] using castGap
  exact strictExclusion_sound hN.real.posSemidef hA.real fitQ.real positiveRealU stationaryReal
    complementReal gapReal

end Rational

/-- On registered rational contacts the lift predicates are the existing assembled
unilateral and wrench replay conditions. -/
theorem rationalWrenchLift_iff {s t : Type*} [Fintype s] [Fintype t]
    (origin : TransferRigidMotion.Vec3 ℚ)
    (source : s → UnilateralWrenchTransfer.ContactRay) (target : t → UnilateralWrenchTransfer.ContactRay)
    (T : Matrix s t ℚ) :
    IsUnilateralLift (UnilateralWrenchTransfer.wrenchRows origin source)
        (UnilateralWrenchTransfer.wrenchRows origin target) T ↔
      UnilateralWrenchTransfer.PreservesUnilateral T ∧
        UnilateralWrenchTransfer.PreservesWrench origin source target T := by
  rw [UnilateralWrenchTransfer.preservesUnilateral_iff, UnilateralWrenchTransfer.preservesWrench_iff]
  rfl

namespace Controls

open TransferRigidMotion UnilateralWrenchTransfer

private def yRay (x : ℚ) : ContactRay := ContactRay.ofSample ⟨![x, 0, 0], 1, false⟩

private theorem identityFactor (n : ℕ) :
    NonnegativeDiagonalFactor (1 : Matrix (Fin n) (Fin n) ℚ)
      (1 : Matrix (Fin n) (Fin n) ℚ) (fun _ => 1) := by
  refine ⟨?_, fun _ => zero_le_one⟩
  simp [energyGram]

def endpointSource : Matrix Probe (Fin 3) ℚ := wrenchRows 0 (fun i => yRay (i.val : ℚ))

def endpointTarget : Matrix Probe (Fin 1) ℚ := wrenchRows 0 (fun _ => yRay 0)

def endpointScatter : Matrix (Fin 3) (Fin 1) ℚ := !![1; 0; 0]

def endpointSignedLift : Matrix (Fin 3) (Fin 1) ℚ := !![5 / 6; 1 / 3; -1 / 6]

private def endpointMultiplier : Matrix Probe (Fin 1) ℚ :=
  Matrix.of fun p _ => Sum.elim ![0, 2, 0] ![0, 0, -2] p

private def endpointReaction : Matrix (Fin 3) (Fin 1) ℚ := !![0; 0; 2]

private theorem endpointFit : IsUnilateralLift endpointSource endpointTarget endpointScatter := by
  unfold IsUnilateralLift
  decide +kernel

/-- The signed lift preserves wrench and fits the cap `9/10` with
a tensile coefficient. -/
theorem endpoint_signed_fit :
    endpointSource * endpointSignedLift = endpointTarget ∧ endpointSignedLift 2 0 < 0 ∧
      (energySlack 1 1 (9 / 10) (realMatrix endpointSignedLift)).PosSemidef := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have factor : NonnegativeDiagonalFactor (energySlack 1 1 (9 / 10) endpointSignedLift)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 1 / 15) := by
    unfold NonnegativeDiagonalFactor
    decide +kernel
  simpa only [realMatrix_energySlack, realMatrix_one, Rat.cast_div, Rat.cast_ofNat] using
    factor.real.posSemidef

/-- The exact weighted gap `1/10` excludes a joint lift at cap `9/10`. -/
theorem endpoint_cap_excluded :
    ¬∃ T : Matrix (Fin 3) (Fin 1) ℝ,
      IsUnilateralLift (realMatrix endpointSource) (realMatrix endpointTarget) T ∧
        (energySlack 1 1 (9 / 10) T).PosSemidef := by
  have excluded := strictExclusion_sound_of_rational (g := 9 / 10) (M := 1)
    (U := endpointReaction) (Λ := endpointMultiplier)
    (identityFactor 3) (identityFactor 1) endpointFit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [realMatrix_one, Rat.cast_div, Rat.cast_ofNat] using excluded

/-- The same nonnegative scatter is accepted at the tight cap `1`. -/
theorem endpoint_tight_fit :
    energySlack 1 1 1 endpointScatter = 0 ∧
      IsUnilateralLift (realMatrix endpointSource) (realMatrix endpointTarget)
        (realMatrix endpointScatter) ∧ (energySlack 1 1 1 (realMatrix endpointScatter)).PosSemidef := by
  have factor : NonnegativeDiagonalFactor (energySlack 1 1 1 endpointScatter)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (fun _ => 0) := by
    unfold NonnegativeDiagonalFactor
    decide +kernel
  exact ⟨by decide +kernel, by
    simpa only [realMatrix_one, Rat.cast_one] using rationalFit_sound endpointFit factor⟩

def duplicateSource : Matrix Probe (Fin 1) ℚ := wrenchRows 0 (fun _ => yRay 0)

def duplicateTarget : Matrix Probe (Fin 2) ℚ := wrenchRows 0 (fun _ => yRay 0)

def duplicateScatter : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]

private def duplicateMultiplier : Matrix Probe (Fin 2) ℚ :=
  Matrix.of fun p _ => Sum.elim ![0, 3, 0] ![0, 0, 0] p

private theorem duplicateFit : IsUnilateralLift duplicateSource duplicateTarget duplicateScatter := by
  unfold IsUnilateralLift
  decide +kernel

private theorem duplicateWeightFactor :
    NonnegativeDiagonalFactor (!![1, 1/2; 1/2, 1] : Matrix (Fin 2) (Fin 2) ℚ)
      (!![1, 1/2; 0, 1]) ![1, 3/4] := by
  unfold NonnegativeDiagonalFactor
  decide +kernel

/-- The two unit loads meet cap `1`, but loading both independent
target channels gives quadratic slack `-2`. -/
theorem duplicate_column_checks_miss_coupling :
    let D := energySlack 1 1 1 duplicateScatter
    (∀ j, D j j = 0) ∧ ![1, 1] ⬝ᵥ (D *ᵥ ![1, 1]) = -2 := by
  dsimp only
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- A nondiagonal trace weight gives a strict certificate at cap `1`
for independently labeled copies of the same physical ray. -/
theorem duplicate_cap_excluded :
    ¬∃ T : Matrix (Fin 1) (Fin 2) ℝ,
      IsUnilateralLift (realMatrix duplicateSource) (realMatrix duplicateTarget) T ∧
        (energySlack 1 1 1 T).PosSemidef := by
  have excluded := strictExclusion_sound_of_rational (g := 1) (M := 1)
    (U := 0) (Λ := duplicateMultiplier) (identityFactor 1) duplicateWeightFactor duplicateFit
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [realMatrix_one, Rat.cast_one] using excluded

/-- At cap `2`, the duplicate-ray scatter is admitted with a rank-one slack. -/
theorem duplicate_fit_at_two :
    IsUnilateralLift (realMatrix duplicateSource) (realMatrix duplicateTarget)
      (realMatrix duplicateScatter) ∧ (energySlack 1 1 2 (realMatrix duplicateScatter)).PosSemidef := by
  have factor : NonnegativeDiagonalFactor (energySlack 1 1 2 duplicateScatter)
      (!![1, -1] : Matrix (Fin 1) (Fin 2) ℚ) (fun _ => 1) := by
    unfold NonnegativeDiagonalFactor
    decide +kernel
  simpa only [realMatrix_one, Rat.cast_ofNat] using rationalFit_sound duplicateFit factor

end Controls

end Max.UnilateralWrenchEnergy

/-- info: 'Max.UnilateralWrenchEnergy.strictExclusion_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.strictExclusion_sound

/-- info: 'Max.UnilateralWrenchEnergy.strictExclusion_sound_of_rational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.strictExclusion_sound_of_rational

/-- info: 'Max.UnilateralWrenchEnergy.rationalFit_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.rationalFit_sound

/-- info: 'Max.UnilateralWrenchEnergy.Controls.endpoint_cap_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.Controls.endpoint_cap_excluded

/-- info: 'Max.UnilateralWrenchEnergy.Controls.endpoint_tight_fit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.Controls.endpoint_tight_fit

/-- info: 'Max.UnilateralWrenchEnergy.Controls.duplicate_cap_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralWrenchEnergy.Controls.duplicate_cap_excluded
