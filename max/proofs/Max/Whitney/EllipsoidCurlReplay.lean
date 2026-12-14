import Max.Whitney.EllipsoidCurlVerifiedChecks

/-! The certificate checks derive their operands from submitted entries.
Each finite sum replays the checked word operations in index order. -/

namespace Max.EllipsoidCurlReplay

open Matrix EllipsoidCurlReceiptSoundness EllipsoidCurlVerifiedChecks
open FrozenWorkReceipt (Receipt)
open Tables (hom)

set_option autoImplicit false

abbrev ReplayVec {I : Type} (v : I → ℚ) := ∀ i, Option (Exact (v i))
abbrev ReplayMat {I J : Type} (A : Matrix I J ℚ) := ∀ i j, Option (Exact (A i j))

variable {m n c p k s : Nat} {P : Tables m n c p}

structure Inputs (P : Tables m n c p) where
  work : ReplayMat P.T
  frame : ReplayMat P.frame
  curl : ReplayMat P.C
  curlWeights : ReplayVec P.w
  parameter : ReplayMat P.U
  parameterWeights : ReplayVec P.metricWeights

def dotEntries {l : Nat} {x y : Vec l ℚ} (left : ReplayVec x) (right : ReplayVec y) :
    Option (Exact (x ⬝ᵥ y)) :=
  Exact.sum fun i => do Exact.mul (← left i) (← right i)

def actionEntries {I : Type} {l : Nat} {A : Matrix I (Fin l) ℚ} {x : Vec l ℚ}
    (coefficients : ReplayMat A) (input : ReplayVec x) : ReplayVec (A *ᵥ x) :=
  fun i => dotEntries (coefficients i) input

private def productEntries {I J : Type} {l : Nat} {A : Matrix I (Fin l) ℚ}
    {B : Matrix (Fin l) J ℚ} (left : ReplayMat A) (right : ReplayMat B) :
    ReplayMat (A * B) := fun i j =>
  dotEntries (left i) fun q => right q j

def homEntries {z : Vec p ℚ} (input : ReplayVec z) : ReplayVec (hom z)
  | .inl i => input i
  | .inr _ => some Exact.one

def homAction {I : Type} {A : Matrix I (Homogeneous p) ℚ} {z : Homogeneous p → ℚ}
    (coefficients : ReplayMat A) (input : ReplayVec z) : ReplayVec (A *ᵥ z) := fun i =>
  (Exact.sum (n := p + 1) fun j => do
    let col := (columnIndex p).symm j
    Exact.mul (← coefficients i col) (← input col)).map fun q =>
      q.reindex ((columnIndex p).symm.sum_comp (fun col => A i col * z col))

private theorem gram_entry {I : Type} {l : Nat} (A : Matrix (Fin l) I ℚ)
    (w : Vec l ℚ) (i j : I) : gram A w i j = ∑ q, A q i * w q * A q j := by
  rw [gram, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

private def gramEntries {I : Type} {l : Nat} {A : Matrix (Fin l) I ℚ} {w : Vec l ℚ}
    (coefficients : ReplayMat A) (weights : ReplayVec w) : ReplayMat (gram A w) := fun i j =>
  (Exact.sum fun q => do
    Exact.mul (← Exact.mul (← coefficients q i) (← weights q)) (← coefficients q j)).map
    fun out => out.reindex (gram_entry A w i j).symm

private theorem energy_eq {l r : Nat} (A : Mat l r ℚ) (w : Vec l ℚ) (z : Vec r ℚ) :
    quad (gram A w) z = ∑ i, (A *ᵥ z) i * (w i * (A *ᵥ z) i) := by
  unfold quad gram
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]

def diagonalEnergy {l : Nat} {w x : Vec l ℚ} (weights : ReplayVec w) (input : ReplayVec x) :
    Option (Exact (quad (diagonal w) x)) :=
  (Exact.sum fun i => do
    let v ← input i
    Exact.mul v (← Exact.mul (← weights i) v)).map fun q =>
      q.reindex (by simp only [quad, dotProduct, mulVec_diagonal])

def checkedEnergy {l r : Nat} {A : Mat l r ℚ} {w : Vec l ℚ} {z : Vec r ℚ}
    (coefficients : ReplayMat A) (weights : ReplayVec w) (input : ReplayVec z) :
    Option (Exact (quad (gram A w) z)) :=
  (diagonalEnergy weights (actionEntries coefficients input)).map fun q =>
    q.reindex (by
      rw [energy_eq A w z]
      simp only [quad, dotProduct, mulVec_diagonal])

def checkInside {z : Vec p ℚ} (input : Inputs P) (point : ReplayVec z) :
    Option (PLift (quad P.D z ≤ 1)) := do
  (← checkedEnergy input.parameter input.parameterWeights point).atMost Exact.one

private theorem frame_action (P : Tables m n c p) (z : Vec p ℚ) :
    P.frame *ᵥ hom z = P.datumRat z := by
  rw [Tables.frame, Tables.hom, fromCols_mulVec_sumElim, Tables.datumRat, add_comm]
  congr 1
  ext i
  simp [mulVec, dotProduct]

def datumEntries {z : Vec p ℚ} (input : Inputs P) (point : ReplayVec z) :
    ReplayVec (P.datumRat z) := fun i =>
  (homAction input.frame (homEntries point) i).map fun q =>
    q.reindex (congrFun (frame_action P z) i)

def checkSource {G : Mat m s ℚ} {a : Vec s ℚ} {z : Vec p ℚ} {receipt : Receipt G a}
    (input : Inputs P) (point : ReplayVec z) (moments : ReplayVec receipt.moments) :
    Option (PLift (P.SourceBound receipt z)) := do
  let inside ← checkInside input point
  let equal ← checkAll fun i => do (← datumEntries input point i).same (← moments i)
  return ⟨⟨inside.down, funext equal.down⟩⟩

variable {X : Matrix (Fin n) (Homogeneous p) ℚ}

def checkReachability (input : Inputs P) (lift : ReplayMat X) :
    Option (PLift (P.T * X = P.frame)) := do
  let work := productEntries input.work lift
  let equal ← checkAll fun i => checkColumns fun j => do (← work i j).same (← input.frame i j)
  return ⟨Matrix.ext fun i j => equal.down i j⟩

private theorem gram_symmetric {I J : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I J ℚ) (w : I → ℚ) : (gram A w).IsSymm := by
  simp only [Matrix.IsSymm, gram, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

private theorem allowance_symmetric (P : Tables m n c p) (β μ : ℚ) :
    (Tables.allowance P.D β μ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  cases i <;> cases j <;>
    simp [Tables.allowance, (gram_symmetric P.U P.metricWeights).apply, Tables.D]

private def allowanceEntries {β μ : ℚ} (input : Inputs P) (budget : Exact β)
    (multiplier : Exact μ) : ReplayMat (Tables.allowance P.D β μ)
  | .inl i, .inl j => do
    if let some zero := multiplier.same Exact.zero then
      return Exact.zero.reindex (by simp [Tables.allowance, zero.down])
    Exact.mul multiplier (← gramEntries input.parameter input.parameterWeights i j)
  | .inr _, .inr _ => Exact.sub budget multiplier
  | .inr _, .inl _ | .inl _, .inr _ => some Exact.zero

def checkUpper {β μ : ℚ} {F : Matrix (Fin k) (Homogeneous p) ℚ} {d : Vec k ℚ}
    (input : Inputs P) (lift : ReplayMat X) (budget : Exact β) (multiplier : Exact μ)
    (factor : ReplayMat F) (weights : ReplayVec d) : Option (PLift (P.Upper X β μ F d)) := do
  if k > p + 1 then failure
  let sign ← Exact.zero.atMost multiplier
  let nonnegative ← checkAll fun i => do Exact.zero.atMost (← weights i)
  let base := allowanceEntries input budget multiplier
  let energy := gramEntries (productEntries input.curl lift) input.curlWeights
  let claimed := gramEntries factor weights
  let checks ← checkColumns fun i => checkColumns fun j => do
    if ordered : columnIndex p i ≤ columnIndex p j then
      let equality ← (← base i j).upperMatches (← energy i j) (← claimed i j)
      return PLift.up (fun _ : columnIndex p i ≤ columnIndex p j => equality.down)
    else
      return PLift.up (fun h : columnIndex p i ≤ columnIndex p j => (ordered h).elim)
  return ⟨⟨sign.down, nonnegative.down, Matrix.ext fun i j => by
    rcases le_total (columnIndex p i) (columnIndex p j) with ij | ji
    · exact checks.down i j ij
    · have entry := checks.down j i ji
      change Tables.allowance P.D β μ i j - gram (P.C * X) P.w i j = gram F d i j
      rwa [(allowance_symmetric P β μ).apply i j, (gram_symmetric (P.C * X) P.w).apply i j,
        (gram_symmetric F d).apply i j] at entry⟩⟩

private def largest : Int := 2 ^ 63 - 1
private def signed (i : Fin 6) : Int := if i.val < 3 then largest else -largest

/-- The third positive product overflows even though the exact sum is zero. -/
theorem overflowing_prefix_rejected :
    (∑ i : Fin 6, (largest : ℚ) * (signed i : ℚ)) = 0 ∧
    (dotEntries (x := fun _ => (largest : ℚ) / 1) (y := fun i => (signed i : ℚ) / 1)
      (fun _ => Exact.decode (largest, 1)) (fun i => Exact.decode (signed i, 1))).isNone :=
  by decide +kernel

end Max.EllipsoidCurlReplay

/-- info: 'Max.EllipsoidCurlReplay.checkUpper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReplay.checkUpper

/-- info: 'Max.EllipsoidCurlReplay.overflowing_prefix_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlReplay.overflowing_prefix_rejected
