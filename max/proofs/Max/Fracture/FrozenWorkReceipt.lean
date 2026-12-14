import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Exact signed work for a frozen source and test frame

The finite checks certify row identities over rationals. Evidence for physical
Gram entries, including the oriented basis and geometry, enters separately.
The native solve and the receipt certify different pairings of the same input.
-/

namespace Max.FrozenWorkReceipt

open Matrix

set_option autoImplicit false

abbrev Pairing (D A : Type*) := (D → ℚ) →ₗ[ℚ] (A → ℚ) →ₗ[ℚ] ℚ

/-- A geometry proof supplies the physical pairing of each ordered basis pair. -/
def Assembles {A D : Type*} [DecidableEq A] [DecidableEq D]
    (gram : Matrix D A ℚ) (physical : Pairing D A) : Prop :=
  ∀ i j, gram i j = physical (Pi.single i 1) (Pi.single j 1)

private theorem sum_coordinate_basis {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℚ) :
    (∑ i, x i • Pi.single i (1 : ℚ)) = x := by
  simp_rw [← Pi.single_smul, smul_eq_mul, mul_one]
  exact LinearMap.sum_single_apply (fun _ : I => ℚ) x

/-- Entrywise physical assembly determines signed work for arbitrary coefficients. -/
theorem Assembles.work_eq {A D : Type*} [Fintype A] [Fintype D] [DecidableEq A]
    [DecidableEq D] {gram : Matrix D A ℚ} {physical : Pairing D A}
    (assembly : Assembles gram physical) (d : D → ℚ) (a : A → ℚ) :
    physical d a = d ⬝ᵥ (gram *ᵥ a) := by
  calc
    physical d a =
        physical (∑ i, d i • Pi.single i 1) (∑ j, a j • Pi.single j 1) := by
      rw [sum_coordinate_basis, sum_coordinate_basis]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      unfold Assembles at assembly
      simp_rw [← assembly, mul_comm (a _)]
      rw [Finset.sum_comm]
      simp only [mul_assoc]

section Direct

variable {A B D : Type*} [Fintype A]

/-- The native coefficient vector solves its own mass and cross-Gram equations. -/
def Projects [Fintype B] (mass : Matrix B B ℚ) (sourceToNative : Matrix B A ℚ)
    (a : A → ℚ) (b : B → ℚ) : Prop :=
  mass *ᵥ b = sourceToNative *ᵥ a

/-- Physically assembled equations are equivalent to testing the native residual
against every native test, the orthogonality condition for the native solve. -/
theorem projects_iff_native_test_work [Fintype B] [DecidableEq A] [DecidableEq B]
    {mass : Matrix B B ℚ} {sourceToNative : Matrix B A ℚ}
    {nativeNative : Pairing B B} {nativeSource : Pairing B A}
    (hmass : Assembles mass nativeNative) (hcross : Assembles sourceToNative nativeSource)
    (a : A → ℚ) (b : B → ℚ) :
    Projects mass sourceToNative a b ↔ ∀ e, nativeNative e b = nativeSource e a := by
  simp only [Projects, hmass.work_eq, hcross.work_eq]
  constructor
  · intro h e
    rw [h]
  · intro h
    funext i
    simpa only [single_dotProduct, one_mul] using h (Pi.single i 1)

/-- Every retained moment is bound to the designated source coefficients. -/
def MomentsBound (gram : Matrix D A ℚ) (a : A → ℚ) (moments : D → ℚ) : Prop :=
  ∀ i, moments i = (gram *ᵥ a) i

/-- The exact reference predicate for a finite direct receipt check. -/
def checkMoments [Fintype D] (gram : Matrix D A ℚ) (a : A → ℚ) (moments : D → ℚ) : Bool :=
  decide (∀ i, moments i = (gram *ᵥ a) i)

theorem checkMoments_eq_true_iff [Fintype D] (gram : Matrix D A ℚ) (a : A → ℚ) (moments : D → ℚ) :
    checkMoments gram a moments = true ↔ MomentsBound gram a moments := by
  simp [checkMoments, MomentsBound]

/-- The source and test Gram fix the scope of this receipt. Its only data field
is the vector of retained moments. -/
structure Receipt (gram : Matrix D A ℚ) (a : A → ℚ) where
  moments : D → ℚ
  bound : MomentsBound gram a moments

namespace Receipt

variable {gram : Matrix D A ℚ} {a : A → ℚ}

def capture (gram : Matrix D A ℚ) (a : A → ℚ) : Receipt gram a :=
  ⟨gram *ᵥ a, fun _ => rfl⟩

/-- Admit a supplied moment vector after exact replay of all its rows. -/
def ofChecked [Fintype D] (moments : D → ℚ)
    (checked : checkMoments gram a moments = true) : Receipt gram a :=
  ⟨moments, (checkMoments_eq_true_iff gram a moments).mp checked⟩

def work [Fintype D] (r : Receipt gram a) (d : D → ℚ) : ℚ := d ⬝ᵥ r.moments

theorem moments_eq (r : Receipt gram a) : r.moments = gram *ᵥ a := funext r.bound

/-- The sidecar evaluates the source pairing for every signed declared test. -/
theorem work_eq [Fintype D] [DecidableEq A] [DecidableEq D] {physical : Pairing D A}
    (r : Receipt gram a) (assembly : Assembles gram physical) (d : D → ℚ) :
    r.work d = physical d a := by
  rw [work, r.moments_eq, assembly.work_eq]

/-- Subtract native work with its sign intact, using the same test frame. -/
def correction [Fintype B] (r : Receipt gram a) (nativeGram : Matrix D B ℚ) (b : B → ℚ) : D → ℚ :=
  r.moments - nativeGram *ᵥ b

theorem native_moments_add_correction [Fintype B] (r : Receipt gram a)
    (nativeGram : Matrix D B ℚ) (b : B → ℚ) :
    nativeGram *ᵥ b + r.correction nativeGram b = gram *ᵥ a := by
  rw [correction, r.moments_eq, add_sub_cancel]

/-- Native signed work plus the correction gives the original physical work. -/
theorem native_work_add_correction [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
    {original : Pairing D A} {native : Pairing D B} {nativeGram : Matrix D B ℚ}
    (r : Receipt gram a) (originalAssembly : Assembles gram original)
    (nativeAssembly : Assembles nativeGram native) (b : B → ℚ) (d : D → ℚ) :
    native d b + d ⬝ᵥ r.correction nativeGram b = original d a := by
  rw [nativeAssembly.work_eq, ← dotProduct_add, r.native_moments_add_correction, originalAssembly.work_eq]

end Receipt

/-- A new native state can use a different type while the source receipt keeps
its original Gram and source indices. -/
structure Handoff (gram : Matrix D A ℚ) (a : A → ℚ) (Native : Type*) where
  receipt : Receipt gram a
  native : Native

namespace Handoff

variable {gram : Matrix D A ℚ} {a : A → ℚ} {Native Next : Type*}

def advance (state : Handoff gram a Native) (step : Native → Next) : Handoff gram a Next :=
  ⟨state.receipt, step state.native⟩

/-- Each step acts on the native state and carries the original receipt. -/
def run (NativeAt : ℕ → Type*) (step : ∀ n, NativeAt n → NativeAt (n + 1))
    (initial : Handoff gram a (NativeAt 0)) : (n : ℕ) → Handoff gram a (NativeAt n)
  | 0 => initial
  | n + 1 => (run NativeAt step initial n).advance (step n)

@[simp] theorem run_receipt (NativeAt : ℕ → Type*) (step : ∀ n, NativeAt n → NativeAt (n + 1))
    (initial : Handoff gram a (NativeAt 0)) (n : ℕ) :
    (run NativeAt step initial n).receipt = initial.receipt := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Every hop evaluates the same physical work of the original source. -/
theorem run_work_eq [Fintype D] [DecidableEq A] [DecidableEq D] {physical : Pairing D A}
    (assembly : Assembles gram physical) (NativeAt : ℕ → Type*)
    (step : ∀ n, NativeAt n → NativeAt (n + 1)) (initial : Handoff gram a (NativeAt 0))
    (n : ℕ) (d : D → ℚ) : (run NativeAt step initial n).receipt.work d = physical d a := by
  rw [run_receipt, initial.receipt.work_eq assembly d]

end Handoff

end Direct

/-- Each patch supplies its own finite restriction coordinates and factor channels.
The local cross Gram has test rows and source columns, so its factor is `V * Uᵀ`. -/
structure PatchFactors (A D : Type*) {P : Type*} (S T K : P → Type*) where
  restrictSource : (p : P) → Matrix (S p) A ℚ
  restrictTest : (p : P) → Matrix (T p) D ℚ
  sourceFactor : (p : P) → Matrix (S p) (K p) ℚ
  testFactor : (p : P) → Matrix (T p) (K p) ℚ

namespace PatchFactors

variable {A D P : Type*} {S T K : P → Type*}
variable [∀ p, Fintype (S p)] [∀ p, Fintype (T p)] [∀ p, Fintype (K p)]
variable (factors : PatchFactors A D S T K)

def encoder (p : P) : Matrix (K p) A ℚ := (factors.sourceFactor p)ᵀ * factors.restrictSource p

def testLift (p : P) : Matrix D (K p) ℚ := (factors.restrictTest p)ᵀ * factors.testFactor p

def crossGram (p : P) : Matrix D A ℚ := factors.testLift p * factors.encoder p

variable [Fintype P] [Fintype A] [Fintype D]

/-- Every ordered global cross-Gram entry equals the sum of the restricted factors. -/
def Registered (gram : Matrix D A ℚ) : Prop :=
  ∀ i j, gram i j = ∑ p, factors.crossGram p i j

/-- Every supplied channel value is the encoding of this particular source. -/
def ChannelsBound (a : A → ℚ) (channels : (p : P) → K p → ℚ) : Prop :=
  ∀ p k, channels p k = (factors.encoder p *ᵥ a) k

def checkRegistration (gram : Matrix D A ℚ) : Bool :=
  decide (∀ i j, gram i j = ∑ p, factors.crossGram p i j)

def checkChannels (a : A → ℚ) (channels : (p : P) → K p → ℚ) : Bool :=
  decide (∀ p k, channels p k = (factors.encoder p *ᵥ a) k)

theorem checkRegistration_eq_true_iff (gram : Matrix D A ℚ) :
    factors.checkRegistration gram = true ↔ factors.Registered gram := by
  simp [checkRegistration, Registered]

omit [(p : P) → Fintype (T p)] [Fintype D] in
theorem checkChannels_eq_true_iff (a : A → ℚ) (channels : (p : P) → K p → ℚ) :
    factors.checkChannels a channels = true ↔ factors.ChannelsBound a channels := by
  simp [checkChannels, ChannelsBound]

omit [Fintype A] [Fintype D] in
/-- Local physical cross Grams and a checked partition sum can discharge the
reusable registration, via an entrywise factor identity for each local block. -/
theorem registered_of_local_assembly {gram : Matrix D A ℚ}
    (localCross : (p : P) → Matrix (T p) (S p) ℚ)
    (assembly : ∀ i j,
      gram i j = ∑ p, ((factors.restrictTest p)ᵀ * localCross p * factors.restrictSource p) i j)
    (identity : ∀ p, localCross p = factors.testFactor p * (factors.sourceFactor p)ᵀ) :
    factors.Registered gram := by
  intro i j
  rw [assembly i j]
  apply Finset.sum_congr rfl
  intro p _
  rw [identity p]
  simp only [crossGram, testLift, encoder, Matrix.mul_assoc]

omit [(p : P) → Fintype (T p)] [(p : P) → Fintype (K p)] [Fintype P] [Fintype D] in
theorem channelsBound_iff (a : A → ℚ) (channels : (p : P) → K p → ℚ) :
    factors.ChannelsBound a channels ↔
      ∀ p, channels p = (factors.sourceFactor p)ᵀ *ᵥ (factors.restrictSource p *ᵥ a) := by
  constructor
  · intro h p
    rw [Matrix.mulVec_mulVec]
    exact funext (h p)
  · intro h p k
    simpa only [encoder, Matrix.mulVec_mulVec] using congrFun (h p) k

/-- The recipient only needs the stored channels and the restricted test factors
for evaluation. The two source-side checks are used when admitting the receipt. -/
def work (channels : (p : P) → K p → ℚ) (d : D → ℚ) : ℚ :=
  ∑ p, channels p ⬝ᵥ ((factors.testFactor p)ᵀ *ᵥ (factors.restrictTest p *ᵥ d))

omit [Fintype D] in
/-- Reusable factor registration and per-field binding recover the full direct
moment action before testing against any vector. -/
theorem moments_eq {gram : Matrix D A ℚ} {a : A → ℚ} {channels : (p : P) → K p → ℚ}
    (registration : factors.Registered gram) (bound : factors.ChannelsBound a channels) :
    (∑ p, factors.testLift p *ᵥ channels p) = gram *ᵥ a := by
  have gramSum : (∑ p, factors.crossGram p) = gram := by
    ext i j
    simpa only [Matrix.sum_apply] using (registration i j).symm
  rw [← gramSum, Matrix.sum_mulVec]
  apply Finset.sum_congr rfl
  intro p _
  rw [show channels p = factors.encoder p *ᵥ a from funext (bound p)]
  rw [Matrix.mulVec_mulVec]
  rfl

/-- The signed patch evaluator agrees with any checked direct receipt of the
same source and test frame. -/
theorem work_eq_receipt {gram : Matrix D A ℚ} {a : A → ℚ} {channels : (p : P) → K p → ℚ}
    (registration : factors.Registered gram) (bound : factors.ChannelsBound a channels)
    (r : Receipt gram a) (d : D → ℚ) : factors.work channels d = r.work d := by
  rw [Receipt.work, r.moments_eq, ← factors.moments_eq registration bound, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.dotProduct_mulVec d, ← Matrix.mulVec_transpose, dotProduct_comm (channels p)]
  simp only [testLift, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]

/-- The finite registration and channel checks imply exact physical signed work
when a geometry proof supplies the direct cross Gram. -/
theorem checked_work_eq [DecidableEq A] [DecidableEq D]
    {gram : Matrix D A ℚ} {a : A → ℚ} {channels : (p : P) → K p → ℚ} {physical : Pairing D A}
    (assembly : Assembles gram physical) (registration : factors.checkRegistration gram = true)
    (bound : factors.checkChannels a channels = true) (d : D → ℚ) :
    factors.work channels d = physical d a :=
  (factors.work_eq_receipt ((factors.checkRegistration_eq_true_iff gram).mp registration)
    ((factors.checkChannels_eq_true_iff a channels).mp bound) (Receipt.capture gram a) d).trans
    ((Receipt.capture gram a).work_eq assembly d)

end PatchFactors

namespace Regressions

private abbrev Plane := Fin 2 → ℚ
private abbrev Line := Fin 1 → ℚ

private def axis : Plane := Pi.single 0 1
private def diagonal : Plane := fun _ => 1
private def unit : Line := fun _ => 1

private def lineField (v : Plane) : Line →ₗ[ℚ] Plane where
  toFun a i := a 0 * v i
  map_add' a b := funext fun i => add_mul (a 0) (b 0) (v i)
  map_smul' q a := funext fun i => mul_assoc q (a 0) (v i)

private def linePairing (test source : Plane) : Pairing (Fin 1) (Fin 1) :=
  LinearMap.mk₂ ℚ (fun d a => lineField test d ⬝ᵥ lineField source a)
    (fun _ _ _ => by rw [map_add, add_dotProduct])
    (fun _ _ _ => by rw [map_smul, smul_dotProduct])
    (fun _ _ _ => by rw [map_add, dotProduct_add])
    (fun _ _ _ => by rw [map_smul, dotProduct_smul])

private def lineGram (test source : Plane) : Matrix (Fin 1) (Fin 1) ℚ :=
  Matrix.of fun _ _ => test ⬝ᵥ source

private theorem lineField_basis (v : Plane) : lineField v (Pi.single 0 1) = v := by
  funext i
  change (Pi.single (0 : Fin 1) (1 : ℚ) : Line) 0 * v i = v i
  simp

private theorem lineAssembly (test source : Plane) :
    Assembles (lineGram test source) (linePairing test source) := by
  intro i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  change test ⬝ᵥ source = lineField test (Pi.single 0 1) ⬝ᵥ lineField source (Pi.single 0 1)
  rw [lineField_basis, lineField_basis]

private def lineStep (hop : ℕ) (a : Line) : Line :=
  if hop % 2 = 0 then fun i => a i / 2 else a

private def lineChain (hop : ℕ) : Handoff (lineGram axis axis) unit Line :=
  Handoff.run (fun _ => Line) lineStep ⟨Receipt.ofChecked unit (by decide +kernel), unit⟩ hop

/-- Both legs are the Euclidean projections in the plane, first onto the
span of `(1,1)` and then onto the span of `(1,0)`. -/
theorem roundTrip_native_projections :
    (∀ e, linePairing diagonal diagonal e (lineChain 1).native = linePairing diagonal axis e unit) ∧
    (∀ e, linePairing axis axis e (lineChain 2).native = linePairing axis diagonal e (lineChain 1).native) := by
  constructor
  · apply (projects_iff_native_test_work (lineAssembly diagonal diagonal) (lineAssembly diagonal axis)
      unit (lineChain 1).native).mp
    exact funext (by decide +kernel)
  · apply (projects_iff_native_test_work (lineAssembly axis axis) (lineAssembly axis diagonal)
      (lineChain 1).native (lineChain 2).native).mp
    exact funext (by decide +kernel)

/-- Rebinding the receipt to the returned field loses half the original work.
The original binding rejects those overwritten moments. -/
theorem roundTrip_overwrites_original_work :
    let state := lineChain 2
    let gram := lineGram axis axis
    let overwritten := Receipt.capture gram state.native
    state.receipt.work unit = 1 ∧
      linePairing axis axis unit state.native = 1 / 2 ∧
      overwritten.work unit = 1 / 2 ∧
      checkMoments gram unit overwritten.moments = false ∧
      linePairing axis axis unit state.native + (unit ⬝ᵥ state.receipt.correction gram state.native) = 1 := by
  decide +kernel

private def twoPatches :
    PatchFactors (Fin 2) (Fin 1) (fun _ : Fin 2 => Fin 1) (fun _ => Fin 1) (fun _ => Fin 1) where
  restrictSource p := Matrix.of fun _ j => if j = p then 1 else 0
  restrictTest _ := Matrix.of fun _ _ => 1
  sourceFactor p := Matrix.of fun _ _ => if p = 0 then 2 else 3
  testFactor p := Matrix.of fun _ _ => if p = 0 then -1 else 1

private def twoPatchGram : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of fun _ j => if j = 0 then -2 else 3
private def newSource (j : Fin 2) : ℚ := if j = 0 then 2 else 1
private def oldSource (_ : Fin 2) : ℚ := 1
private def newChannels (p : Fin 2) (_ : Fin 1) : ℚ := if p = 0 then 4 else 3
private def oldChannels (p : Fin 2) (_ : Fin 1) : ℚ := if p = 0 then 2 else 3

/-- The reusable factor identity passes. The stale channels even pass for a different source,
but fail for the designated source and reverse the signed work on the test. -/
theorem stale_channels_pass_registration_but_fail_binding :
    twoPatches.checkRegistration twoPatchGram = true ∧
      twoPatches.checkChannels newSource newChannels = true ∧
      twoPatches.checkChannels oldSource oldChannels = true ∧
      twoPatches.checkChannels newSource oldChannels = false ∧
      (Receipt.capture twoPatchGram newSource).work unit = -1 ∧
      twoPatches.work newChannels unit = -1 ∧ twoPatches.work oldChannels unit = 1 := by
  decide +kernel

end Regressions

end Max.FrozenWorkReceipt
