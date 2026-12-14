import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Exact replay for a switched quadratic read

A read matrix `H` acts on the full outer product of the registered initial
state. A witness supplies columns `V`, seed coordinates, and the coordinates
of the derivative of each column for each physical generator. Both copies of
an off-diagonal entry participate in the read. Columns may be dependent.
-/

namespace Max.SwitchedQuadraticRead

open Matrix
open scoped BigOperators Matrix

set_option autoImplicit false

variable {ι Mode C K : Type*}

/-- Rational physical data. Generator `L` means the differential equation `x' = -L x`. -/
structure Model (ι Mode : Type*) where
  initial : ι → ℚ
  generator : Mode → Matrix ι ι ℚ
  read : Matrix ι ι ℚ

/-- `vectors (a,b) c` is entry `(a,b)` of column `c`. The `j`th column
of `coefficients i` gives the derivative coordinates of column `j`. -/
structure Witness (ι Mode C : Type*) where
  vectors : Matrix (ι × ι) C ℚ
  seed : C → ℚ
  coefficients : Mode → Matrix C C ℚ

section Equations

variable [CommRing K] [Fintype ι]

def outer (x : ι → K) (p : ι × ι) : K := x p.1 * x p.2

/-- `-L Z - Z Lᵀ` on full matrix coordinates. -/
def generatorAction (L : Matrix ι ι K) (z : ι × ι → K) (p : ι × ι) : K :=
  -((∑ k, L p.1 k * z (k, p.2)) + ∑ k, L p.2 k * z (p.1, k))

def readout (H : Matrix ι ι K) (z : ι × ι → K) : K := ∑ p, H p.1 p.2 * z p

/-- The seed, generator, and read identities checked entrywise. -/
def Equations [Fintype C] (x : ι → K) (L : Mode → Matrix ι ι K) (H : Matrix ι ι K)
    (V : Matrix (ι × ι) C K) (s : C → K) (M : Mode → Matrix C C K) : Prop :=
  (∀ p, (V *ᵥ s) p = outer x p) ∧
  (∀ i j p, generatorAction (L i) (fun q => V q j) p = (V * M i) p j) ∧
  (∀ j, readout H (fun p => V p j) = 0)

end Equations

variable [Fintype ι] [Fintype Mode] [Fintype C]

/-- Finite rational arithmetic over the supplied model and witness. -/
def check (model : Model ι Mode) (w : Witness ι Mode C) : Bool :=
  @decide (Equations model.initial model.generator model.read w.vectors w.seed w.coefficients)
    (by unfold Equations; infer_instance)

theorem check_eq_true_iff (model : Model ι Mode) (w : Witness ι Mode C) :
    check model w = true ↔
      Equations model.initial model.generator model.read w.vectors w.seed w.coefficients := by
  unfold check Equations
  exact decide_eq_true_iff

section Linear

variable [Field K]

/-- The signed derivative as a linear operator on full outer-product coordinates. -/
def actionLinear (L : Matrix ι ι K) : (ι × ι → K) →ₗ[K] (ι × ι → K) where
  toFun := generatorAction L
  map_add' x y := by
    funext p
    simp only [generatorAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r z := by
    funext p
    simp only [generatorAction, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg,
      mul_add, Finset.mul_sum]
    congr 2 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

omit [Fintype ι] in
private theorem mulVec_as_sum (V : Matrix (ι × ι) C K) (s : C → K) :
    V *ᵥ s = ∑ j, s j • (fun p => V p j) := by
  funext p
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Each derivative of a represented state is represented by its submitted coordinate table. -/
theorem action_mulVec (L : Matrix ι ι K) (V : Matrix (ι × ι) C K) (M : Matrix C C K)
    (row : ∀ j p, generatorAction L (fun q => V q j) p = (V * M) p j) (u : C → K) :
    generatorAction L (V *ᵥ u) = V *ᵥ (M *ᵥ u) := by
  change (actionLinear L) (V *ᵥ u) = _
  rw [Matrix.mulVec_mulVec, mulVec_as_sum (V * M), mulVec_as_sum V, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg (u j • ·) (funext (row j))

/-- The submitted column read equations propagate to all their linear combinations. -/
theorem readout_mulVec_zero (H : Matrix ι ι K) (V : Matrix (ι × ι) C K)
    (zero : ∀ j, readout H (fun p => V p j) = 0) (u : C → K) : readout H (V *ᵥ u) = 0 := by
  calc
    readout H (V *ᵥ u) = ∑ j, (∑ p, H p.1 p.2 * V p j) * u j := by
      simp only [readout, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by
      change (∑ j, readout H (fun p => V p j) * u j) = 0
      simp [zero]

end Linear

/-- An infinitesimal word, listed in chronological order. -/
def jets (L : Mode → Matrix ι ι ℚ) (z : ι × ι → ℚ) (word : List Mode) : ι × ι → ℚ :=
  word.foldl (fun y i => generatorAction (L i) y) z

/-- A nonzero rational infinitesimal read disproves every accepted witness for this model. -/
theorem check_implies_jet_zero (model : Model ι Mode) (w : Witness ι Mode C)
    (accepted : check model w = true) (word : List Mode) :
    readout model.read (jets model.generator (outer model.initial) word) = 0 := by
  obtain ⟨seed, closed, invisible⟩ := (check_eq_true_iff model w).mp accepted
  have go (path : List Mode) (u : C → ℚ) :
      readout model.read (jets model.generator (w.vectors *ᵥ u) path) = 0 := by
    induction path generalizing u with
    | nil => exact readout_mulVec_zero _ _ invisible u
    | cons i rest ih =>
      change readout model.read (jets model.generator (generatorAction _ (w.vectors *ᵥ u)) rest) = 0
      rw [action_mulVec _ _ _ (closed i)]
      exact ih _
  rw [← funext seed]
  exact go word w.seed

end Max.SwitchedQuadraticRead
