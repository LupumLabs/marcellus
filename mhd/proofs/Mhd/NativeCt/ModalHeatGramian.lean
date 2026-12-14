import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separate modal heat forms from finite-time Lyapunov residuals

The real phase coordinates have two amplitudes. The damping rates are positive
and the exchange coefficient is signed. Each loss channel has its own Lyapunov
right-hand side for the supplied propagator. The estimates are exact real
arithmetic and allow the right-hand side to be supplied independently. A
physical use binds the reference right-hand side to the exact propagator
`exp(h A)` and the dissipator for that channel.
-/

namespace Mhd.ModalHeatGramian

open Matrix
open scoped Interval

noncomputable section

/-- The two diagonal entries and common off-diagonal entry of a symmetric form. -/
@[ext] structure Form where
  x : ℝ
  y : ℝ
  z : ℝ

/-- The symmetric matrix represented by the three entries. -/
def Form.matrix (X : Form) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X.x, X.y; X.y, X.z]

/-- Read the upper triangle of a two-amplitude matrix. -/
def Form.ofMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Form :=
  ⟨M 0 0, M 0 1, M 1 1⟩

private theorem Form.matrix_ofMatrix (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : Mᵀ = M) : (Form.ofMatrix M).matrix = M := by
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Form.ofMatrix, Form.matrix, ← h01]

/-- The signed generator in real phase coordinates. -/
def generator (a d w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-a, -w; w, -d]

/-- The viscous dissipator acts on the first amplitude. -/
def viscous (a : ℝ) : Form := ⟨a, 0, 0⟩

/-- The Joule dissipator acts on the second amplitude. -/
def joule (d : ℝ) : Form := ⟨0, 0, d⟩

/-- The right-hand side for dissipator D and propagator P. -/
def load (P : Matrix (Fin 2) (Fin 2) ℝ) (D : Form) : Form :=
  Form.ofMatrix (Pᵀ * D.matrix * P - D.matrix)

theorem load_matrix (P : Matrix (Fin 2) (Fin 2) ℝ) (D : Form) :
    (load P D).matrix = Pᵀ * D.matrix * P - D.matrix := by
  have symm : D.matrixᵀ = D.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply Form.matrix_ofMatrix
  simp [transpose_sub, transpose_mul, symm, Matrix.mul_assoc]

/-- Coordinate action of the Lyapunov operator. -/
def lyapunov (a d w : ℝ) (X : Form) : Form :=
  ⟨-2 * a * X.x + 2 * w * X.y,
    -w * X.x - (a + d) * X.y + w * X.z,
    -2 * d * X.z - 2 * w * X.y⟩

theorem lyapunov_matrix (a d w : ℝ) (X : Form) :
    (lyapunov a d w X).matrix = (generator a d w)ᵀ * X.matrix + X.matrix * generator a d w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lyapunov, generator, Form.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Entrywise difference between two symmetric forms. -/
def Form.sub (X Y : Form) : Form := ⟨X.x - Y.x, X.y - Y.y, X.z - Y.z⟩

theorem lyapunov_sub (a d w : ℝ) (X Y : Form) :
    lyapunov a d w (X.sub Y) = (lyapunov a d w X).sub (lyapunov a d w Y) := by
  ext <;> simp [lyapunov, Form.sub] <;> ring

/-- Frobenius pairing. The common off-diagonal entry appears twice. -/
def pairing (X Y : Form) : ℝ := X.x * Y.x + 2 * X.y * Y.y + X.z * Y.z

theorem pairing_matrix (X Y : Form) :
    pairing X Y = ∑ i, ∑ j, X.matrix i j * Y.matrix i j := by
  simp [pairing, Form.matrix, Fin.sum_univ_two]
  ring

/-- Squared Frobenius norm. -/
def normSq (X : Form) : ℝ := X.x ^ 2 + 2 * X.y ^ 2 + X.z ^ 2

theorem normSq_nonneg (X : Form) : 0 ≤ normSq X := by
  unfold normSq
  positivity

/-- The skew exchange cancels exactly in the Frobenius pairing. -/
theorem pairing_lyapunov (a d w : ℝ) (X : Form) :
    pairing X (lyapunov a d w X) =
      -2 * (a * X.x ^ 2 + (a + d) * X.y ^ 2 + d * X.z ^ 2) := by
  unfold pairing lyapunov
  ring

/-- The smallest damping rate gives a scalar coercivity constant. -/
theorem coercivity (a d w : ℝ) (X : Form) :
    2 * min a d * normSq X ≤ -pairing X (lyapunov a d w X) := by
  rw [pairing_lyapunov]
  have hx := mul_nonneg (sub_nonneg.mpr (min_le_left a d)) (sq_nonneg X.x)
  have hz := mul_nonneg (sub_nonneg.mpr (min_le_right a d)) (sq_nonneg X.z)
  have hy := mul_nonneg
    (show 0 ≤ a + d - 2 * min a d by linarith [min_le_left a d, min_le_right a d])
    (sq_nonneg X.y)
  unfold normSq
  nlinarith only [hx, hy, hz]

/-- Squared Cauchy–Schwarz in symmetric Frobenius coordinates. -/
theorem pairing_sq_le (X Y : Form) : pairing X Y ^ 2 ≤ normSq X * normSq Y := by
  unfold pairing normSq
  nlinarith only [sq_nonneg (X.x * Y.y - X.y * Y.x),
    sq_nonneg (X.x * Y.z - X.z * Y.x), sq_nonneg (X.y * Y.z - X.z * Y.y)]

/-- The Lyapunov residual controls the squared error norm. -/
theorem lyapunov_norm_bound {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ) (X : Form) :
    normSq X ≤ normSq (lyapunov a d w X) / (4 * min a d ^ 2) := by
  have hmu : 0 < min a d := lt_min ha hd
  have hden : 0 < 4 * min a d ^ 2 := by positivity
  by_cases hzero : normSq X = 0
  · rw [hzero]
    exact div_nonneg (normSq_nonneg _) hden.le
  have hnorm : 0 < normSq X := lt_of_le_of_ne (normSq_nonneg X) (Ne.symm hzero)
  have hnonneg : 0 ≤ 2 * min a d * normSq X := by positivity
  have hco := coercivity a d w X
  have hsq := mul_le_mul hco hco hnonneg (hnonneg.trans hco)
  have hCS := pairing_sq_le X (lyapunov a d w X)
  apply (le_div_iff₀ hden).2
  apply (mul_le_mul_iff_right₀ hnorm).mp
  calc
    normSq X * (normSq X * (4 * min a d ^ 2)) =
        (2 * min a d * normSq X) * (2 * min a d * normSq X) := by ring
    _ ≤ (-pairing X (lyapunov a d w X)) * (-pairing X (lyapunov a d w X)) := hsq
    _ = pairing X (lyapunov a d w X) ^ 2 := by ring
    _ ≤ _ := hCS

theorem normSq_eq_pairing (X : Form) : normSq X = pairing X X := by
  unfold normSq pairing
  ring

/-- The weighted sum of squares that appears in the Lyapunov dissipation. -/
def dampingSq (a d : ℝ) (X : Form) : ℝ :=
  a * X.x ^ 2 + (a + d) * X.y ^ 2 + d * X.z ^ 2

/-- The dual weights for the Frobenius pairing. -/
def dualDampingSq (a d : ℝ) (Y : Form) : ℝ :=
  Y.x ^ 2 / a + 4 * Y.y ^ 2 / (a + d) + Y.z ^ 2 / d

theorem weighted_pairing_sq_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (X Y : Form) :
    pairing X Y ^ 2 ≤ dampingSq a d X * dualDampingSq a d Y := by
  have hs : 0 < a + d := add_pos ha hd
  apply sub_nonneg.mp
  calc
    0 ≤ (a * X.x * (2 * Y.y) - (a + d) * X.y * Y.x) ^ 2 / (a * (a + d)) +
        (a * X.x * Y.z - d * X.z * Y.x) ^ 2 / (a * d) +
        ((a + d) * X.y * Y.z - d * X.z * (2 * Y.y)) ^ 2 / ((a + d) * d) := by positivity
    _ = _ := by
      unfold dampingSq dualDampingSq pairing
      field_simp [ha.ne', hd.ne', hs.ne']
      ring

/-- The individual damping weights improve the residual estimate in
a strongly damped observable direction. -/
theorem weighted_lyapunov_norm_bound {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (w : ℝ) (X : Form) :
    dampingSq a d X ≤ dualDampingSq a d (lyapunov a d w X) / 4 := by
  have hs : 0 < a + d := add_pos ha hd
  have hn : 0 ≤ dampingSq a d X := by unfold dampingSq; positivity
  by_cases hz : dampingSq a d X = 0
  · rw [hz]
    unfold dualDampingSq
    positivity
  have hp : 0 < dampingSq a d X := lt_of_le_of_ne hn (Ne.symm hz)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    dampingSq a d X * (dampingSq a d X * 4) = pairing X (lyapunov a d w X) ^ 2 := by
      rw [pairing_lyapunov]
      unfold dampingSq
      ring
    _ ≤ _ := weighted_pairing_sq_le ha hd _ _

/-- Candidate Lyapunov action minus the channel's admitted right-hand side. -/
def residual (a d w : ℝ) (candidate rhs : Form) : Form :=
  (lyapunov a d w candidate).sub rhs

/-- A computable norm bound relative to any exact solution of the channel equation. -/
theorem norm_error_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (candidate reference rhs : Form) (exactEquation : lyapunov a d w reference = rhs) :
    normSq (candidate.sub reference) ≤ normSq (residual a d w candidate rhs) / (4 * min a d ^ 2) := by
  simpa only [lyapunov_sub, exactEquation, residual] using
    lyapunov_norm_bound ha hd w (candidate.sub reference)

/-- A given channel equation admits at most one symmetric loss form. -/
theorem lyapunov_unique {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (X Y : Form) (heq : lyapunov a d w X = lyapunov a d w Y) : X = Y := by
  have hbound := norm_error_le ha hd w X Y (lyapunov a d w Y) rfl
  rw [← heq] at hbound
  simp [residual, normSq, Form.sub] at hbound
  ext <;> nlinarith only [hbound, sq_nonneg (X.x - Y.x), sq_nonneg (X.y - Y.y),
    sq_nonneg (X.z - Y.z)]

/-- Loss along the initial amplitudes. -/
def loss (X : Form) (u v : ℝ) : ℝ := X.x * u ^ 2 + 2 * X.y * u * v + X.z * v ^ 2

theorem loss_matrix (X : Form) (u v : ℝ) :
    loss X u v = ![u, v] ⬝ᵥ (X.matrix *ᵥ ![u, v]) := by
  simp [loss, Form.matrix, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The symmetric outer product of the initial amplitudes. -/
def outerForm (u v : ℝ) : Form := ⟨u ^ 2, u * v, v ^ 2⟩

private theorem loss_difference_eq_pairing (candidate reference : Form) (u v : ℝ) :
    loss candidate u v - loss reference u v = pairing (candidate.sub reference) (outerForm u v) := by
  unfold loss pairing Form.sub outerForm
  ring

/-- Squared loss error from an enclosed per-channel residual. -/
theorem loss_error_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (candidate reference rhs : Form) (exactEquation : lyapunov a d w reference = rhs)
    (u v : ℝ) :
    (loss candidate u v - loss reference u v) ^ 2 ≤
      normSq (residual a d w candidate rhs) / (4 * min a d ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := by
  have outerNorm : normSq (outerForm u v) = (u ^ 2 + v ^ 2) ^ 2 := by
    unfold normSq outerForm
    ring
  rw [loss_difference_eq_pairing]
  calc
    _ ≤ normSq (candidate.sub reference) * normSq (outerForm u v) := pairing_sq_le _ _
    _ ≤ _ := by
      rw [outerNorm]
      exact mul_le_mul_of_nonneg_right (norm_error_le ha hd w _ _ _ exactEquation) (sq_nonneg _)

/-- Squared loss error with the state projected onto the dual damping weights. -/
theorem weighted_loss_error_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (candidate reference rhs : Form) (exactEquation : lyapunov a d w reference = rhs)
    (u v : ℝ) :
    (loss candidate u v - loss reference u v) ^ 2 ≤
      dualDampingSq a d (residual a d w candidate rhs) / 4 * dualDampingSq a d (outerForm u v) := by
  have hs : 0 < a + d := add_pos ha hd
  have residualBound : dampingSq a d (candidate.sub reference) ≤
      dualDampingSq a d (residual a d w candidate rhs) / 4 := by
    simpa only [lyapunov_sub, exactEquation, residual] using
      weighted_lyapunov_norm_bound ha hd w (candidate.sub reference)
  have hp : 0 ≤ dualDampingSq a d (outerForm u v) := by unfold dualDampingSq; positivity
  rw [loss_difference_eq_pairing]
  exact (weighted_pairing_sq_le ha hd _ _).trans (mul_le_mul_of_nonneg_right residualBound hp)

private theorem normSq_sub_le (X Y : Form) : normSq (X.sub Y) ≤ 2 * (normSq X + normSq Y) := by
  unfold normSq Form.sub
  nlinarith only [sq_nonneg (X.x + Y.x), sq_nonneg (X.y + Y.y), sq_nonneg (X.z + Y.z)]

/-- A residual computed with an approximate load can be combined with a
separate squared error budget for that load. -/
theorem loss_error_with_load_uncertainty {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (w : ℝ)
    (candidate reference approximateLoad exactLoad : Form)
    (exactEquation : lyapunov a d w reference = exactLoad) (u v : ℝ)
    (residualBudget loadBudget : ℝ)
    (hResidual : normSq (residual a d w candidate approximateLoad) ≤ residualBudget)
    (hLoad : normSq (exactLoad.sub approximateLoad) ≤ loadBudget) :
    (loss candidate u v - loss reference u v) ^ 2 ≤
      (2 * (residualBudget + loadBudget)) / (4 * min a d ^ 2) * (u ^ 2 + v ^ 2) ^ 2 := by
  have transport : residual a d w candidate exactLoad =
      (residual a d w candidate approximateLoad).sub (exactLoad.sub approximateLoad) := by
    ext <;> simp [residual, Form.sub]
  have hnorm : normSq (residual a d w candidate exactLoad) ≤ 2 * (residualBudget + loadBudget) := by
    rw [transport]
    exact (normSq_sub_le _ _).trans (by linarith)
  have hmu : 0 < min a d := lt_min ha hd
  exact (loss_error_le ha hd w _ _ _ exactEquation u v).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm (by positivity)) (sq_nonneg _))

namespace Controls

/-- Pure first-coordinate error along the weakly damped axis saturates the
squared norm estimate, with a residual tending to zero. -/
theorem weak_damping_equality {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    normSq (⟨1, 0, 0⟩ : Form) = 1 ∧
    normSq (lyapunov a 1 0 ⟨1, 0, 0⟩) = 4 * a ^ 2 ∧
    normSq (⟨1, 0, 0⟩ : Form) =
      normSq (lyapunov a 1 0 ⟨1, 0, 0⟩) / (4 * min a 1 ^ 2) := by
  have hden : 4 * a ^ 2 ≠ 0 := by positivity
  refine ⟨by norm_num [normSq], ?_, ?_⟩
  · simp [normSq, lyapunov]
    ring
  · rw [min_eq_left ha1]
    have hnum : normSq (lyapunov a 1 0 ⟨1, 0, 0⟩) = 4 * a ^ 2 := by
      simp [normSq, lyapunov]
      ring
    rw [hnum, div_self hden]
    norm_num [normSq]

theorem arbitrarily_small_residual {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      normSq (lyapunov a 1 0 ⟨1, 0, 0⟩) < ε ^ 2 ∧ normSq (⟨1, 0, 0⟩ : Form) = 1 := by
  let a := min (1 : ℝ) (ε / 4)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hal : a ≤ ε / 4 := min_le_right _ _
  obtain ⟨hone, hres, _⟩ := weak_damping_equality ha ha1
  refine ⟨a, ha, ha1, ?_, hone⟩
  rw [hres]
  have hsq := mul_le_mul hal hal ha.le (show 0 ≤ ε / 4 by positivity)
  nlinarith only [hsq, sq_pos_of_pos hε]

/-- Along the strongly damped coordinate the weighted bound is a, while
the unweighted estimate from the same residual is one. -/
theorem weak_damping_weighted_comparison {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let X : Form := ⟨1, 0, 0⟩
    let R := lyapunov a 1 0 X
    loss X 0 1 = 0 ∧
    dualDampingSq a 1 R / 4 * dualDampingSq a 1 (outerForm 0 1) = a ∧
    normSq R / (4 * min a 1 ^ 2) * ((0 : ℝ) ^ 2 + 1 ^ 2) ^ 2 = 1 := by
  dsimp only
  obtain ⟨hnorm, _, hbound⟩ := weak_damping_equality ha ha1
  refine ⟨by norm_num [loss], ?_, ?_⟩
  · norm_num [dualDampingSq, outerForm, lyapunov]
    field_simp [ha.ne']
    ring
  · rw [← hbound, hnorm]
    norm_num

/-- The scalar decoupled flow at rates one and interval log 2. -/
def halfPropagator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (-Real.log 2), 0; 0, Real.exp (-Real.log 2)]

theorem halfPropagator_exact :
    halfPropagator = !![(1 / 2 : ℝ), 0; 0, 1 / 2] := by
  simp [halfPropagator, Real.exp_neg, Real.exp_log (show (0 : ℝ) < 2 by norm_num), one_div]

/-- Analytic stock loss on one decoupled amplitude over the same interval. -/
def halfLoss : ℝ := (1 - Real.exp (-2 * Real.log 2)) / 2

theorem halfLoss_exact : halfLoss = 3 / 8 := by
  have decay : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  unfold halfLoss
  rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, decay]
  norm_num

theorem halfPropagator_is_exp :
    halfPropagator = NormedSpace.exp (Real.log 2 • generator 1 1 0) := by
  have diagonalGenerator : Real.log 2 • generator 1 1 0 =
      diagonal (fun _ : Fin 2 => -Real.log 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.smul_apply]
  rw [diagonalGenerator, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfPropagator, Real.exp_eq_exp_ℝ]

/-- The analytic stock loss is the exact dissipated heat along the unit
decoupled trajectory. -/
theorem halfLoss_integral :
    (∫ t in (0 : ℝ)..Real.log 2, Real.exp (-2 * t)) = halfLoss := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (show (-2 : ℝ) ≠ 0 by norm_num),
    integral_exp]
  norm_num [halfLoss, smul_eq_mul]
  ring

/-- The analytic decoupled loss forms satisfy their respective channel equations.
Swapping the forms keeps the combined heat and gives a different split. -/
theorem split_collision :
    let V : Form := ⟨halfLoss, 0, 0⟩
    let J : Form := ⟨0, 0, halfLoss⟩
    lyapunov 1 1 0 V = load halfPropagator (viscous 1) ∧
    lyapunov 1 1 0 J = load halfPropagator (joule 1) ∧
    (∀ u v : ℝ, 0 ≤ loss V u v ∧ 0 ≤ loss J u v ∧
      loss V u v + loss J u v = (u ^ 2 + v ^ 2 - ((u / 2) ^ 2 + (v / 2) ^ 2)) / 2 ∧
      loss V u v + loss J u v = loss J u v + loss V u v) ∧
    loss V 0 1 = 0 ∧ loss J 0 1 = 3 / 8 ∧
    loss V 1 2 = 3 / 8 ∧ loss J 1 2 = 3 / 2 ∧
    lyapunov 1 1 0 J ≠ load halfPropagator (viscous 1) ∧
    lyapunov 1 1 0 V ≠ load halfPropagator (joule 1) := by
  dsimp only
  rw [halfLoss_exact, halfPropagator_exact]
  have hv : lyapunov 1 1 0 (⟨3 / 8, 0, 0⟩ : Form) =
      load !![(1 / 2 : ℝ), 0; 0, 1 / 2] (viscous 1) := by
    ext <;> norm_num [lyapunov, load, viscous, Form.ofMatrix, Form.matrix,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hj : lyapunov 1 1 0 (⟨0, 0, 3 / 8⟩ : Form) =
      load !![(1 / 2 : ℝ), 0; 0, 1 / 2] (joule 1) := by
    ext <;> norm_num [lyapunov, load, joule, Form.ofMatrix, Form.matrix,
      Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hv, hj, ?_, by norm_num [loss], by norm_num [loss], by norm_num [loss],
    by norm_num [loss], ?_, ?_⟩
  · intro u v
    refine ⟨?_, ?_, ?_, add_comm _ _⟩ <;> simp [loss] <;> ring_nf <;> positivity
  · rw [← hv]
    intro h
    have hfirst := congrArg Form.x h
    norm_num [lyapunov] at hfirst
  · rw [← hj]
    intro h
    have hfirst := congrArg Form.x h
    norm_num [lyapunov] at hfirst

/-- The two-stage Radau equations close the stiff scalar stock ledger at
z = 100000. The stage heat still differs substantially from physical heat. -/
theorem radau_stiff_stock :
    let z : ℝ := 100000
    let den := z ^ 2 + 4 * z + 6
    let s₁ := (6 + 2 * z) / den
    let s₂ := (6 - 2 * z) / den
    let endpointEnergy := s₂ ^ 2 / 2
    let stageHeat := z * ((3 / 4) * s₁ ^ 2 + (1 / 4) * s₂ ^ 2)
    let numericalLoss := (z * (s₁ - s₂)) ^ 2 / 32
    let physicalHeat := (1 - Real.exp (-2 * z)) / 2
    s₁ = 1 - z * ((5 / 12) * s₁ - (1 / 12) * s₂) ∧
    s₂ = 1 - z * ((3 / 4) * s₁ + (1 / 4) * s₂) ∧
    endpointEnergy + stageHeat + numericalLoss = 1 / 2 ∧
    endpointEnergy < 1 / 1000000000 ∧
    0 < stageHeat ∧ stageHeat < 1 / 10000 ∧
    0 < numericalLoss ∧
    49 / 100 < physicalHeat - stageHeat := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hlarge : (200001 : ℝ) < Real.exp 200000 := by
    have h := Real.add_one_lt_exp (show (200000 : ℝ) ≠ 0 by norm_num)
    norm_num at h
    exact h
  have hsmall : Real.exp (-(200000 : ℝ)) < 1 / 200001 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
  norm_num
  linarith

end Controls

/-- info: 'Mhd.ModalHeatGramian.lyapunov_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lyapunov_matrix
/-- info: 'Mhd.ModalHeatGramian.load_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_matrix
/-- info: 'Mhd.ModalHeatGramian.pairing_lyapunov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairing_lyapunov
/-- info: 'Mhd.ModalHeatGramian.coercivity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coercivity
/-- info: 'Mhd.ModalHeatGramian.norm_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_error_le
/-- info: 'Mhd.ModalHeatGramian.lyapunov_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lyapunov_unique
/-- info: 'Mhd.ModalHeatGramian.loss_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_error_le
/-- info: 'Mhd.ModalHeatGramian.weighted_loss_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_loss_error_le
/-- info: 'Mhd.ModalHeatGramian.loss_error_with_load_uncertainty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_error_with_load_uncertainty
/-- info: 'Mhd.ModalHeatGramian.Controls.weak_damping_weighted_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.weak_damping_weighted_comparison
/-- info: 'Mhd.ModalHeatGramian.Controls.arbitrarily_small_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.arbitrarily_small_residual
/-- info: 'Mhd.ModalHeatGramian.Controls.weak_damping_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.weak_damping_equality
/-- info: 'Mhd.ModalHeatGramian.Controls.halfPropagator_is_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.halfPropagator_is_exp
/-- info: 'Mhd.ModalHeatGramian.Controls.halfLoss_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.halfLoss_integral
/-- info: 'Mhd.ModalHeatGramian.Controls.split_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.split_collision
/-- info: 'Mhd.ModalHeatGramian.Controls.radau_stiff_stock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.radau_stiff_stock

end

end Mhd.ModalHeatGramian
