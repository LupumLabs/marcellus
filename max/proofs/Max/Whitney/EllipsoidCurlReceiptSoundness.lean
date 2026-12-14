import Max.Whitney.EllipsoidCurlAdmission
import Max.Whitney.EllipsoidCurlSupport
import Max.Whitney.ReceiptCurlComposition
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Rational replay identities for an ellipsoidal signed-work frame, with its
center in the last column. Physical target work and curl Gram entries are supplied
in the declared target basis. The source is bound through its original receipt. -/

namespace Max.EllipsoidCurlReceiptSoundness

open Matrix
open LinearMap (BilinForm)
open FrozenWorkReceipt (Receipt)
open ReceiptCurlComposition (OriginalWork)

set_option autoImplicit false

abbrev Vec (n : ℕ) (R : Type*) := Fin n → R
abbrev Mat (m n : ℕ) (R : Type*) := Matrix (Fin m) (Fin n) R
abbrev Homogeneous (p : ℕ) := Fin p ⊕ Unit

/-- The Rust row stores the parameter columns first, followed by its center. -/
def columnIndex (p : ℕ) : Homogeneous p ≃ Fin (p + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ => Fin.last p)
  invFun := Fin.lastCases (.inr ()) (fun i => .inl i)
  left_inv x := by cases x <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

variable {m n c p k s : ℕ} {I J K : Type*}

noncomputable def realMat (A : Matrix I J ℚ) : Matrix I J ℝ := A.map (Rat.castHom ℝ)
def realVec (x : I → ℚ) : I → ℝ := fun i => x i

private theorem cast_mul [Fintype J] (A : Matrix I J ℚ) (B : Matrix J K ℚ) :
    realMat (A * B) = realMat A * realMat B := Matrix.map_mul

private theorem cast_action [Fintype J] (A : Matrix I J ℚ) (z : J → ℚ) :
    realVec (A *ᵥ z) = realMat A *ᵥ realVec z :=
  funext ((Rat.castHom ℝ).map_mulVec A z)

private theorem cast_dot [Fintype I] (x y : I → ℚ) :
    ((x ⬝ᵥ y : ℚ) : ℝ) = realVec x ⬝ᵥ realVec y := (Rat.castHom ℝ).map_dotProduct x y

private theorem cast_diag [DecidableEq I] (d : I → ℚ) :
    realMat (diagonal d) = diagonal (realVec d) := Matrix.diagonal_map (map_zero _)

def quad {R : Type*} [CommRing R] [Fintype I] (M : Matrix I I R) (z : I → R) : R :=
  z ⬝ᵥ (M *ᵥ z)

private theorem cast_quad [Fintype I] (D : Matrix I I ℚ) (z : I → ℚ) :
    ((quad D z : ℚ) : ℝ) = quad (realMat D) (realVec z) := by
  rw [quad, cast_dot, cast_action, quad]

def gram {R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (F : Matrix I J R) (d : I → R) : Matrix J J R := Fᵀ * diagonal d * F

private theorem cast_gram [Fintype I] [DecidableEq I] (F : Matrix I J ℚ) (d : I → ℚ) :
    realMat (gram F d) = gram (realMat F) (realVec d) := by
  simp only [gram, cast_mul, cast_diag]
  rfl

private theorem quad_gram {R : Type*} [CommRing R] [Fintype I] [Fintype J] [DecidableEq I]
    (F : Matrix I J R) (d : I → R) (z : J → R) :
    quad (gram F d) z = quad (diagonal d) (F *ᵥ z) := by
  unfold quad gram
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem gram_psd [Fintype I] [Fintype J] [DecidableEq I]
    (F : Matrix I J ℝ) {d : I → ℝ} (h : ∀ i, 0 ≤ d i) : (gram F d).PosSemidef := by
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal h).conjTranspose_mul_mul_same F

private theorem bilin_psd [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} (h : M.PosSemidef) :
    (Matrix.toBilin' M).IsPosSemidef := by
  refine ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr ?_, ⟨fun x => ?_⟩⟩
  · exact isHermitian_iff_isSymm.mp h.isHermitian
  · simpa only [Matrix.toBilin'_apply', star_trivial] using h.dotProduct_mulVec_nonneg x

/-- Exact tables use the actual work and curl row orders. -/
structure Tables (m n c p : ℕ) where
  T : Mat m n ℚ
  C : Mat c n ℚ
  w : Vec c ℚ
  L : Mat m p ℚ
  center : Vec m ℚ
  U : Mat p p ℚ
  metricWeights : Vec p ℚ

namespace Tables

variable (P : Tables m n c p)

def D := gram P.U P.metricWeights

def frame : Matrix (Fin m) (Homogeneous p) ℚ := fromCols P.L (of fun i _ => P.center i)

def hom {R : Type*} [One R] (z : Vec p R) : Homogeneous p → R := Sum.elim z (fun _ => 1)

noncomputable def datum (z : Vec p ℝ) := realVec P.center + realMat P.L *ᵥ z

def Valid (P : Tables m n c p) : Prop :=
  (∀ i, 0 < P.w i) ∧ (∀ i, 0 < P.metricWeights i) ∧
    P.U.BlockTriangular id ∧ (∀ i, P.U i i = 1)

/-- The checked unit upper factor is invertible, including for zero parameters. -/
theorem metric_posDef (h : P.Valid) : (realMat P.D).PosDef := by
  have upper : (realMat P.U).BlockTriangular id := fun i j hij => by
    change (P.U i j : ℝ) = 0
    exact_mod_cast h.2.2.1 hij
  have det : (realMat P.U).det = 1 := by
    rw [det_of_upperTriangular upper]
    simp [realMat, h.2.2.2]
  have inj := Matrix.mulVec_injective_of_isUnit ((realMat P.U).isUnit_iff_isUnit_det.mpr
    (det ▸ isUnit_one))
  have pos : ∀ i, 0 < realVec P.metricWeights i := fun i => by
    change (0 : ℝ) < (P.metricWeights i : ℝ)
    exact_mod_cast h.2.1 i
  rw [D, cast_gram]
  simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal pos).conjTranspose_mul_mul_same inj

private theorem frame_action (z : Vec p ℝ) :
    realMat P.frame *ᵥ hom z = P.datum z := by
  have blocks : realMat P.frame = fromCols (realMat P.L)
      (of fun i (_ : Unit) => realVec P.center i) := by
    ext i j
    cases j <;> rfl
  rw [blocks, hom, fromCols_mulVec_sumElim, datum, add_comm]
  congr 1
  ext i
  simp [mulVec, dotProduct]

/-- Entries of the physical work and energy forms in the frozen target basis. -/
structure Physical (W : Mat m n ℝ) (E : BilinForm ℝ (Vec n ℝ)) : Prop where
  rows : W = realMat P.T
  curlGram : ∀ i j, E (Pi.single i 1) (Pi.single j 1) = realMat (gram P.C P.w) i j

variable {P} {W : Mat m n ℝ} {E : BilinForm ℝ (Vec n ℝ)}

theorem Physical.energy (bound : P.Physical W E) (v : Vec n ℝ) :
    E v v = quad (diagonal (realVec P.w)) (realMat P.C *ᵥ v) := by
  have eq : E = Matrix.toBilin' (realMat (gram P.C P.w)) := by
    apply LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin n))
    intro i j
    simpa only [Pi.basisFun_apply, Matrix.toBilin'_single] using bound.curlGram i j
  rw [eq, Matrix.toBilin'_apply', ← quad, cast_gram, quad_gram]

variable {G : Mat m s ℚ} {a : Vec s ℚ}

/-- Both checks use the same supplied parameter and the designated receipt. -/
structure SourceBound (P : Tables m n c p) (receipt : Receipt G a) (z : Vec p ℚ) : Prop where
  inside : quad P.D z ≤ 1
  moments : P.center + P.L *ᵥ z = receipt.moments

theorem SourceBound.real_data {receipt : Receipt G a} {z : Vec p ℚ}
    (source : P.SourceBound receipt z) :
    quad (realMat P.D) (realVec z) ≤ 1 ∧ P.datum (realVec z) = realVec (G *ᵥ a) := by
  constructor
  · rw [← cast_quad]
    exact_mod_cast source.inside
  · rw [← receipt.moments_eq, ← source.moments, datum, ← cast_action]
    ext i
    exact (Rat.cast_add _ _).symm

theorem reachable {X : Matrix (Fin n) (Homogeneous p) ℚ} (work : P.T * X = P.frame)
    (rows : W = realMat P.T) (z : Vec p ℝ) :
    W *ᵥ (realMat X *ᵥ hom z) = P.datum z := by
  rw [rows, mulVec_mulVec, ← cast_mul, work, frame_action]

/-- The block diagonal part of the homogeneous upper pencil. -/
def allowance {R : Type*} [CommRing R] (D : Mat p p R) (β μ : R) :
    Matrix (Homogeneous p) (Homogeneous p) R :=
  fromBlocks (μ • D) 0 0 (of fun (_ _ : Unit) => β - μ)

private theorem cast_allowance (D : Mat p p ℚ) (β μ : ℚ) :
    realMat (allowance D β μ) = allowance (realMat D) (β : ℝ) (μ : ℝ) := by
  ext (i | i) (j | j) <;> simp [realMat, allowance]

private theorem allowance_eval (D : Mat p p ℝ) (β μ h : ℝ) (z : Vec p ℝ) :
    quad (allowance D β μ) (Sum.elim z (fun _ => h)) =
      μ * quad D z + (β - μ) * (h * h) := by
  rw [quad, allowance, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  simp [dotProduct, mulVec]
  ring

private def pack : (Vec p ℝ × ℝ) →ₗ[ℝ] (Homogeneous p → ℝ) where
  toFun q := Sum.elim q.1 (fun _ => q.2)
  map_add' _ _ := funext fun i => by cases i <;> rfl
  map_smul' _ _ := funext fun i => by cases i <;> rfl

/-- All entries of the upper pencil are compared against the supplied weighted
squares. The curl image of the feasible lift includes its center column. -/
structure Upper (P : Tables m n c p) (X : Matrix (Fin n) (Homogeneous p) ℚ)
    (β μ : ℚ) (F : Matrix (Fin k) (Homogeneous p) ℚ) (d : Vec k ℚ) : Prop where
  multiplier : 0 ≤ μ
  weights : ∀ i, 0 ≤ d i
  pencil : allowance P.D β μ - gram (P.C * X) P.w = gram F d

private theorem Upper.real_pencil {X : Matrix (Fin n) (Homogeneous p) ℚ} {β μ : ℚ}
    {F : Matrix (Fin k) (Homogeneous p) ℚ} {d : Vec k ℚ}
    (upper : P.Upper X β μ F d) (physical : P.Physical W E) :
    (EllipsoidCurlAdmission.upperPencil (Matrix.toBilin' (realMat P.D)) E
      ((realMat X).mulVecLin.comp pack) (β : ℝ) (μ : ℝ)).IsNonneg := by
  have pencil := congrArg realMat upper.pencil
  have cast_sub (A B : Matrix (Homogeneous p) (Homogeneous p) ℚ) :
      realMat (A - B) = realMat A - realMat B := by ext i j; exact Rat.cast_sub _ _
  rw [cast_sub, cast_allowance, cast_gram, cast_gram, cast_mul] at pencil
  have psd := gram_psd (realMat F) (d := realVec d)
    (fun i => (Rat.cast_nonneg (K := ℝ)).mpr (upper.weights i))
  rw [← pencil] at psd
  refine ⟨fun ⟨z, h⟩ => ?_⟩
  have bound := psd.dotProduct_mulVec_nonneg (Sum.elim z (fun _ => h))
  change 0 ≤ (μ : ℝ) * Matrix.toBilin' (realMat P.D) z z + ((β : ℝ) - μ) * (h * h) -
    E (realMat X *ᵥ Sum.elim z (fun _ => h)) (realMat X *ᵥ Sum.elim z (fun _ => h))
  rw [physical.energy, Matrix.toBilin'_apply', ← quad]
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at bound
  change 0 ≤ quad _ (Sum.elim z (fun _ => h)) - quad _ (Sum.elim z (fun _ => h)) at bound
  simpa only [allowance_eval, quad_gram, ← mulVec_mulVec] using bound

/-- One real target may be chosen independently for each enclosed parameter.
The second conclusion names the exact original cross-Gram work. -/
theorem upper_original {receipt : Receipt G a} {sourceZ : Vec p ℚ}
    {X : Matrix (Fin n) (Homogeneous p) ℚ} {β μ : ℚ}
    {F : Matrix (Fin k) (Homogeneous p) ℚ} {d : Vec k ℚ}
    (source : P.SourceBound receipt sourceZ) (physical : P.Physical W E)
    (work : P.T * X = P.frame) (upper : P.Upper X β μ F d) :
    (∀ z, quad (realMat P.D) z ≤ 1 → ∃ v, W *ᵥ v = P.datum z ∧ E v v ≤ (β : ℝ)) ∧
      ∃ v, OriginalWork G a W v ∧ E v v ≤ (β : ℝ) := by
  let lift := (realMat X).mulVecLin.comp pack
  let frameMap := W.mulVecLin.comp lift
  have family (z : Vec p ℝ) (inside : quad (realMat P.D) z ≤ 1) :
      ∃ v, W *ᵥ v = P.datum z ∧ E v v ≤ (β : ℝ) := by
    apply EllipsoidCurlAdmission.admits_of_upperPencil (T := W.mulVecLin)
      (frame := frameMap) (lift := lift) rfl (Rat.cast_nonneg.mpr upper.multiplier)
      (upper.real_pencil physical) (z := z) ?_ (reachable work physical.rows z)
    simpa only [Matrix.toBilin'_apply', quad] using inside
  refine ⟨family, ?_⟩
  obtain ⟨inside, original⟩ := source.real_data
  obtain ⟨v, feasible, affordable⟩ := family _ inside
  exact ⟨v, feasible.trans original, affordable⟩

private def row (u : Vec m ℝ) : Vec m ℝ →ₗ[ℝ] ℝ where
  toFun x := u ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

private theorem transpose_pair {R : Type*} [CommRing R] [Fintype I] [Fintype J]
    (M : Matrix I J R) (u : I → R) (v : J → R) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [dotProduct_mulVec, mulVec_transpose]

def equilibrium (P : Tables m n c p) (r : Vec c ℚ) (y : Vec m ℚ) : Prop :=
  P.Cᵀ *ᵥ (diagonal P.w *ᵥ r) = P.Tᵀ *ᵥ y

private theorem equilibrium_real {r : Vec c ℚ} {y : Vec m ℚ} (h : P.equilibrium r y) :
    WorkCurlBudget.Equilibrated (Matrix.toBilin' (diagonal (realVec P.w)))
      (realMat P.C).mulVecLin (realMat P.T).mulVecLin (realVec r) (row (realVec y)) := by
  have checked := congrArg realVec h
  unfold equilibrium at h
  change realVec (P.Cᵀ *ᵥ (diagonal P.w *ᵥ r)) = realVec (P.Tᵀ *ᵥ y) at checked
  simp only [cast_action, cast_diag] at checked
  intro v
  change Matrix.toBilin' _ _ (realMat P.C *ᵥ v) = realVec y ⬝ᵥ (realMat P.T *ᵥ v)
  rw [Matrix.toBilin'_apply', transpose_pair (diagonal _), diagonal_transpose,
    transpose_pair (realMat P.C), transpose_pair (realMat P.T)]
  exact congrArg (· ⬝ᵥ v) checked

private theorem solve_real {t : Vec p ℚ} {y : Vec m ℚ} (valid : P.Valid)
    (solve : P.D *ᵥ t = P.Lᵀ *ᵥ y) :
    Matrix.toBilin' (realMat P.D) (realVec t) = (row (realVec y)).comp (realMat P.L).mulVecLin := by
  have checked := congrArg realVec solve
  simp only [cast_action] at checked
  have symm := isHermitian_iff_isSymm.mp (P.metric_posDef valid).isHermitian
  apply LinearMap.ext
  intro z
  change Matrix.toBilin' (realMat P.D) (realVec t) z = realVec y ⬝ᵥ (realMat P.L *ᵥ z)
  rw [Matrix.toBilin'_apply', transpose_pair (realMat P.D), symm.eq, transpose_pair (realMat P.L)]
  exact congrArg (· ⬝ᵥ z) checked

def witnessEnergy (P : Tables m n c p) (r : Vec c ℚ) := quad (diagonal P.w) r

def gap (P : Tables m n c p) (r : Vec c ℚ) (y : Vec m ℚ) (t : Vec p ℚ) (β : ℚ) :=
  (y ⬝ᵥ P.center) ^ 2 - quad P.D t - β * P.witnessEnergy r

/-- Replay preserves the signed equilibrium and solve before checking either
strict comparison. The gap sign is independent of the squared test. -/
structure StrictSupport (P : Tables m n c p) (r : Vec c ℚ) (y : Vec m ℚ)
    (t : Vec p ℚ) (β : ℚ) : Prop where
  equilibrated : P.equilibrium r y
  solve : P.D *ᵥ t = P.Lᵀ *ᵥ y
  positiveEnergy : 0 < P.witnessEnergy r
  budget : 0 ≤ β
  positiveGap : 0 < P.gap r y t β
  strict : 4 * quad P.D t * (β * P.witnessEnergy r) < (P.gap r y t β) ^ 2

private theorem real_witnessEnergy (P : Tables m n c p) (r : Vec c ℚ) :
    WorkCurlBudget.energy (Matrix.toBilin' (diagonal (realVec P.w))) (realVec r) =
      (P.witnessEnergy r : ℝ) := by
  rw [WorkCurlBudget.energy, Matrix.toBilin'_apply', ← quad, ← cast_diag, ← cast_quad, witnessEnergy]

private theorem curl_psd (valid : P.Valid) :
    (Matrix.toBilin' (diagonal (realVec P.w))).IsPosSemidef :=
  bilin_psd (.diagonal (fun i => (Rat.cast_nonneg (K := ℝ)).mpr (valid.1 i).le))

private theorem StrictSupport.excludes {r : Vec c ℚ} {y : Vec m ℚ} {t : Vec p ℚ} {β : ℚ}
    (cert : P.StrictSupport r y t β) (valid : P.Valid) (physical : P.Physical W E)
    {z : Vec p ℝ} (inside : quad (realMat P.D) z ≤ 1) {v : Vec n ℝ} (hv : W *ᵥ v = P.datum z) :
    (β : ℝ) < E v v := by
  rw [physical.rows] at hv
  have h := EllipsoidCurlSupport.energy_gt_of_support_certificate
    (B := Matrix.toBilin' (diagonal (realVec P.w))) (D := Matrix.toBilin' (realMat P.D))
    (r := realVec r) (t := realVec t) (β := (β : ℝ)) (b₀ := realVec P.center)
    (curl_psd valid) (bilin_psd (P.metric_posDef valid).posSemidef)
    (equilibrium_real cert.equilibrated) (solve_real valid cert.solve)
  have energyCast := real_witnessEnergy P r
  have varianceCast : WorkCurlBudget.energy (Matrix.toBilin' (realMat P.D)) (realVec t) =
      ((quad P.D t : ℚ) : ℝ) := by
    rw [WorkCurlBudget.energy, Matrix.toBilin'_apply', ← quad, ← cast_quad]
  have centerCast : row (realVec y) (realVec P.center) = ((y ⬝ᵥ P.center : ℚ) : ℝ) :=
    (cast_dot y P.center).symm
  rw [energyCast, varianceCast, centerCast] at h
  have hz : WorkCurlBudget.energy (Matrix.toBilin' (realMat P.D)) z ≤ 1 := by
    simpa only [WorkCurlBudget.energy, Matrix.toBilin'_apply', quad] using inside
  have gapCast := Rat.cast_pos (K := ℝ) |>.mpr cert.positiveGap
  have strictCast := Rat.cast_lt (K := ℝ) |>.mpr cert.strict
  simp only [gap, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_ofNat] at gapCast strictCast
  have result := h (Rat.cast_pos.mpr cert.positiveEnergy) (Rat.cast_nonneg.mpr cert.budget)
    gapCast strictCast hz hv
  rw [physical.energy]
  change (β : ℝ) < Matrix.toBilin' (diagonal (realVec P.w)) (realMat P.C *ᵥ v) (realMat P.C *ᵥ v) at result
  rw [Matrix.toBilin'_apply'] at result
  exact result

/-- The strict branch proves feasibility throughout the family and excludes
the budget for every real realization. The original work has both properties. -/
theorem support_original {receipt : Receipt G a} {sourceZ : Vec p ℚ}
    {X : Matrix (Fin n) (Homogeneous p) ℚ} {r : Vec c ℚ} {y : Vec m ℚ} {t : Vec p ℚ} {β : ℚ}
    (source : P.SourceBound receipt sourceZ) (physical : P.Physical W E) (valid : P.Valid)
    (work : P.T * X = P.frame) (cert : P.StrictSupport r y t β) :
    (∀ z, quad (realMat P.D) z ≤ 1 → (∃ v, W *ᵥ v = P.datum z) ∧
      ∀ v, W *ᵥ v = P.datum z → (β : ℝ) < E v v) ∧
    (∃ v, OriginalWork G a W v) ∧ (∀ v, OriginalWork G a W v → (β : ℝ) < E v v) := by
  have family (z : Vec p ℝ) (inside : quad (realMat P.D) z ≤ 1) :
      (∃ v, W *ᵥ v = P.datum z) ∧ ∀ v, W *ᵥ v = P.datum z → (β : ℝ) < E v v :=
    ⟨⟨_, reachable work physical.rows z⟩, fun _ hv => cert.excludes valid physical inside hv⟩
  obtain ⟨inside, original⟩ := source.real_data
  obtain ⟨⟨v, hv⟩, strict⟩ := family _ inside
  exact ⟨family, ⟨v, hv.trans original⟩, fun u hu => strict u (hu.trans original.symm)⟩

def datumRat (P : Tables m n c p) (z : Vec p ℚ) := P.center + P.L *ᵥ z

private theorem cast_datum (P : Tables m n c p) (z : Vec p ℚ) :
    realVec (P.datumRat z) = P.datum (realVec z) := by
  rw [datum, ← cast_action]
  ext i
  exact Rat.cast_add _ _

/-- For an assembled source Gram, original work is equivalent to agreement
with the physical pairing on every signed rational combination of test rows. -/
theorem original_iff_assembled {physicalSource : FrozenWorkReceipt.Pairing (Fin m) (Fin s)}
    (assembly : FrozenWorkReceipt.Assembles G physicalSource) (W : Mat m n ℝ) (v : Vec n ℝ) :
    OriginalWork G a W v ↔ ∀ d : Vec m ℚ, realVec d ⬝ᵥ (W *ᵥ v) = (physicalSource d a : ℝ) := by
  constructor
  · intro work d
    rw [assembly.work_eq, cast_dot]
    exact congrArg (realVec d ⬝ᵥ ·) work
  · intro allTests
    funext i
    have tested := allTests (Pi.single i 1)
    have singleCast : realVec (Pi.single i (1 : ℚ)) = Pi.single i (1 : ℝ) := by
      ext j
      by_cases h : j = i <;> simp [realVec, h]
    simpa only [singleCast, assembly.work_eq, single_dotProduct, one_mul] using tested

/-- One equilibrated direction suffices to rule out every target at a single
specified datum of a mixed certificate. -/
theorem point_excludes {z : Vec p ℚ} {r : Vec c ℚ} {y : Vec m ℚ} {β : ℚ}
    (valid : P.Valid) (physical : P.Physical W E) (eq : P.equilibrium r y)
    (positive : 0 < P.witnessEnergy r)
    (strict : β * P.witnessEnergy r < (y ⬝ᵥ P.datumRat z) ^ 2)
    {v : Vec n ℝ} (feasible : W *ᵥ v = P.datum (realVec z)) : (β : ℝ) < E v v := by
  rw [physical.rows] at feasible
  have lower := WorkCurlBudget.lower_product (curl_psd valid) (equilibrium_real eq) feasible
  have centerCast : row (realVec y) (P.datum (realVec z)) = ((y ⬝ᵥ P.datumRat z : ℚ) : ℝ) := by
    rw [← cast_datum]
    exact (cast_dot y (P.datumRat z)).symm
  have energy : WorkCurlBudget.energy (Matrix.toBilin' (diagonal (realVec P.w)))
      ((realMat P.C).mulVecLin v) = E v v := by
    rw [physical.energy, WorkCurlBudget.energy, Matrix.toBilin'_apply']
    rfl
  rw [real_witnessEnergy, centerCast, energy] at lower
  have cmp : (β : ℝ) * (P.witnessEnergy r : ℝ) < ((y ⬝ᵥ P.datumRat z : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast strict
  exact lt_of_mul_lt_mul_left (by simpa only [mul_comm (P.witnessEnergy r : ℝ)] using cmp.trans_le lower)
    (Rat.cast_pos.mpr positive).le

/-- The affordable point uses the submitted affine lift. The strict point
uses a dual certificate and may be a different parameter. -/
structure Mixed (P : Tables m n c p) (X : Matrix (Fin n) (Homogeneous p) ℚ)
    (lo hi : Vec p ℚ) (r : Vec c ℚ) (y : Vec m ℚ) (β : ℚ) : Prop where
  insideLow : quad P.D lo ≤ 1
  insideHigh : quad P.D hi ≤ 1
  affordable : quad (diagonal P.w) (P.C *ᵥ (X *ᵥ hom lo)) ≤ β
  equilibrated : P.equilibrium r y
  positiveEnergy : 0 < P.witnessEnergy r
  strict : β * P.witnessEnergy r < (y ⬝ᵥ P.datumRat hi) ^ 2

private theorem cast_hom (z : Vec p ℚ) : realVec (hom z) = hom (realVec z) := by
  ext (i | i)
  · rfl
  · exact Rat.cast_one

private theorem cast_inside {D : Mat p p ℚ} {z : Vec p ℚ} (h : quad D z ≤ 1) :
    quad (realMat D) (realVec z) ≤ 1 := by rw [← cast_quad]; exact_mod_cast h

theorem mixed_points {receipt : Receipt G a} {sourceZ lo hi : Vec p ℚ}
    {X : Matrix (Fin n) (Homogeneous p) ℚ} {r : Vec c ℚ} {y : Vec m ℚ} {β : ℚ}
    (source : P.SourceBound receipt sourceZ) (physical : P.Physical W E) (valid : P.Valid)
    (work : P.T * X = P.frame) (cert : P.Mixed X lo hi r y β) :
    (∃ v, OriginalWork G a W v) ∧
    (quad (realMat P.D) (realVec lo) ≤ 1 ∧
      ∃ v, W *ᵥ v = P.datum (realVec lo) ∧ E v v ≤ (β : ℝ)) ∧
    (quad (realMat P.D) (realVec hi) ≤ 1 ∧ (∃ v, W *ᵥ v = P.datum (realVec hi)) ∧
      ∀ v, W *ᵥ v = P.datum (realVec hi) → (β : ℝ) < E v v) := by
  refine ⟨⟨_, (reachable work physical.rows (realVec sourceZ)).trans source.real_data.2⟩,
    ⟨cast_inside cert.insideLow, _, reachable work physical.rows (realVec lo), ?_⟩,
    cast_inside cert.insideHigh, ⟨_, reachable work physical.rows (realVec hi)⟩,
    fun _ hv => point_excludes valid physical cert.equilibrated cert.positiveEnergy cert.strict hv⟩
  rw [physical.energy, ← cast_hom, ← cast_action, ← cast_action, ← cast_diag, ← cast_quad]
  exact_mod_cast cert.affordable

private theorem outside_of_pairing {z : Vec p ℚ} {y : Vec m ℚ}
    (rows : W = realMat P.T) (annihilates : P.Tᵀ *ᵥ y = 0) (miss : y ⬝ᵥ P.datumRat z ≠ 0) :
    ¬ ∃ v, W *ᵥ v = P.datum (realVec z) := by
  rintro ⟨v, feasible⟩
  have annihilatesReal : (realMat P.T)ᵀ *ᵥ realVec y = 0 := by
    change realMat P.Tᵀ *ᵥ realVec y = _
    rw [← cast_action, annihilates]
    ext i
    exact Rat.cast_zero
  have paired := congrArg (realVec y ⬝ᵥ ·) feasible
  rw [rows, transpose_pair, annihilatesReal, zero_dotProduct, ← cast_datum, ← cast_dot] at paired
  exact miss (by exact_mod_cast paired.symm)

/-- A rational coordinate step stays in the ellipsoid and preserves the
nonzero pairing of the selected direction when the center pairing vanishes. -/
private theorem axis_witness {j : Fin p} {y : Vec m ℚ} (center : y ⬝ᵥ P.center = 0)
    (visible : (P.Lᵀ *ᵥ y) j ≠ 0) : ∃ z, quad P.D z ≤ 1 ∧ y ⬝ᵥ P.datumRat z ≠ 0 := by
  let axis : Vec p ℚ := Pi.single j 1
  let a := quad P.D axis
  let ε := (1 + |a|)⁻¹
  have denom : 0 < 1 + |a| := by positivity
  have eps : 0 < ε := inv_pos.mpr denom
  have unit : ε ≤ 1 := (inv_le_one₀ denom).mpr (by linarith [abs_nonneg a])
  have charge : ε * a ≤ 1 := by
    calc ε * a ≤ ε * (1 + |a|) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self a]) eps.le
         _ = 1 := inv_mul_cancel₀ denom.ne'
  refine ⟨ε • axis, ?_, ?_⟩
  · calc
      quad P.D (ε • axis) = ε * (ε * a) := by
        simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rfl
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left charge eps.le
      _ ≤ 1 := by rwa [mul_one]
  · rw [datumRat, dotProduct_add, center, zero_add, transpose_pair, dotProduct_smul]
    change ε * ((P.Lᵀ *ᵥ y) ⬝ᵥ Pi.single j 1) ≠ 0
    rw [dotProduct_single, mul_one]
    exact mul_ne_zero eps.ne' visible

/-- Failure of a homogeneous frame column to lie in the target range gives
a concrete rational parameter in the ellipsoid with no real realization.
The receipt's source may lie at a different parameter. -/
theorem range_mismatch {y : Vec m ℚ} (rows : W = realMat P.T)
    (annihilates : P.Tᵀ *ᵥ y = 0) {j : Homogeneous p} (miss : (P.frameᵀ *ᵥ y) j ≠ 0) :
    ∃ z : Vec p ℚ, quad (realMat P.D) (realVec z) ≤ 1 ∧ ¬ ∃ v, W *ᵥ v = P.datum (realVec z) := by
  have witness : ∃ z : Vec p ℚ, quad P.D z ≤ 1 ∧ y ⬝ᵥ P.datumRat z ≠ 0 := by
    by_cases center : y ⬝ᵥ P.center = 0
    · cases j with
      | inl j => exact axis_witness center miss
      | inr j =>
        exact (miss ((dotProduct_comm _ _).trans center)).elim
    · exact ⟨0, by simp [quad], by simpa [datumRat] using center⟩
  obtain ⟨z, inside, detects⟩ := witness
  exact ⟨z, cast_inside inside, outside_of_pairing rows annihilates detects⟩

end Tables

/-! A one-dimensional translated ellipsoid reaches its upper budget at the
actual original source (three). Its center (two) has different work. -/
namespace Regression

private def shifted : Tables 1 1 1 1 where
  T := 1
  C := 1
  w := fun _ => 1
  L := 1
  center := fun _ => 2
  U := 1
  metricWeights := fun _ => 1

private def G : Mat 1 1 ℚ := 1
private def a : Vec 1 ℚ := fun _ => 3
private def one : Vec 1 ℚ := fun _ => 1
private noncomputable def physicalGram := Matrix.toBilin' (realMat (gram shifted.C shifted.w))

theorem shifted_original :
    (∃ v, OriginalWork G a (realMat shifted.T) v ∧ physicalGram v v ≤ 9) ∧
    (∀ v, OriginalWork G a (realMat shifted.T) v → 1 / 4 < physicalGram v v) := by
  let X := shifted.frame
  let F : Matrix (Fin 1) (Homogeneous 1) ℚ := of fun _ => Sum.elim (fun _ => 1) (fun _ => -1)
  have source : shifted.SourceBound (Receipt.capture G a) one :=
    ⟨by decide +kernel, by decide +kernel⟩
  have physical : shifted.Physical (realMat shifted.T) physicalGram :=
    ⟨rfl, fun i j => Matrix.toBilin'_single _ i j⟩
  have valid : shifted.Valid :=
    ⟨by decide +kernel, by decide +kernel, by unfold Matrix.BlockTriangular; decide +kernel,
      by decide +kernel⟩
  have work : shifted.T * X = shifted.frame := by change (1 : Mat 1 1 ℚ) * X = X; exact Matrix.one_mul _
  have upper : shifted.Upper X 9 3 F (fun _ => 2) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  have support : shifted.StrictSupport one one one (1 / 4) :=
    ⟨by unfold Tables.equilibrium; decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  constructor
  · simpa using (Tables.upper_original source physical work upper).2
  · simpa using (Tables.support_original source physical valid work support).2.2

end Regression

end Max.EllipsoidCurlReceiptSoundness

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.metric_posDef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.metric_posDef

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.upper_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.upper_original

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.support_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.support_original

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.mixed_points' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.mixed_points

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.range_mismatch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.range_mismatch

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Tables.original_iff_assembled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Tables.original_iff_assembled

/-- info: 'Max.EllipsoidCurlReceiptSoundness.Regression.shifted_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReceiptSoundness.Regression.shifted_original
