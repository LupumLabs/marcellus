import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorReadBlock
import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorSynthesis
import Max.Remeshing.RemeshingQuadraticEnvelopeGeneratorWord
import Mathlib.Tactic.DeriveFintype

/-! # A four-piece generator certificate for Instance B

The kernel pieces pull back the anchor payoff by the fixed-space projectors.
This retains the quadratic and read terms on each kernel exactly. Each
terminal generator row uses its own kernel piece. A switch from a kernel
piece uses the common energy piece, whose read term is zero.
-/

namespace Max.RemeshingQuadraticEnvelope.GeneratorB

set_option autoImplicit false

open FlowReadBlock (A3 B3)
open GeneratorReadBlock (ReadCoord AugCoord firstKernel secondKernel lambdaDirection)
open Matrix
open scoped Matrix NNReal

inductive Generator where
  | first | second
  deriving DecidableEq, Fintype

inductive Piece where
  | anchor | firstFixed | secondFixed | energy
  deriving DecidableEq, Fintype, Nonempty

def model : GeneratorModel ReadCoord Generator where
  gram := Projectors.G3
  load := Projectors.f3
  generator
    | .first => A3
    | .second => B3
  budget := 1/10

private def fixedPayoff (p : Form ReadCoord) (offset : ℚ) : Form AugCoord :=
  let a := liftStep p
  aᵀ * payoffForm model.gram model.load offset * a

def pieces : Piece → Form AugCoord
  | .anchor => payoffForm model.gram model.load 0
  | .firstFixed => fixedPayoff (Projectors.actionMatrix .q) (1/1000)
  | .secondFixed => fixedPayoff (Projectors.actionMatrix .p) (1/100)
  | .energy => payoffForm ((2/5 : ℚ) • model.gram) 0 (3/100)

private def rate (g : Generator) (i j : Piece) : ℚ :=
  match g, i, j with
  | .first, .anchor, .firstFixed => 5/2
  | .second, .anchor, .secondFixed => 2
  | .first, .secondFixed, .energy | .second, .firstFixed, .energy => 3
  | _, _, _ => 0

private def order : List AugCoord := [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ()]

private def stateDirection (v : ReadCoord → ℚ) : AugCoord → ℚ := Sum.elim v 0

private def stateAxes : List (AugCoord → ℚ) :=
  (List.finRange 3).map fun i => stateDirection (Pi.single i 1)

private def fixedDirection : Generator → AugCoord → ℚ
  | .first => stateDirection firstKernel
  | .second => stateDirection secondKernel

/-- Prescribed residual kernels. The two cross-generator rows use a full
residual, so the fixed directions of their generators are unconstrained. -/
def rowKernel (g : Generator) (i : Piece) : List (AugCoord → ℚ) :=
  match g, i with
  | _, .anchor => [fixedDirection g]
  | _, .energy => [fixedDirection g, lambdaDirection]
  | .first, .firstFixed | .second, .secondFixed => lambdaDirection :: stateAxes
  | .first, .secondFixed | .second, .firstFixed => []

private def capKernel : Piece → List (AugCoord → ℚ)
  | .anchor => stateAxes
  | .firstFixed => [fixedDirection .first]
  | .secondFixed => [fixedDirection .second]
  | .energy => []

private def rowFactor (g : Generator) (i : Piece) : Option (PsdFactor AugCoord) :=
  synthesizePsdOn order (rowKernel g i) (generatorResidual (model.generator g) pieces i (rate g i))

private def capFactor (i : Piece) : Option (PsdFactor AugCoord) :=
  synthesizePsdOn order (capKernel i) (payoffForm model.gram model.load model.budget - pieces i)

private theorem rowFactor_exists (g : Generator) (i : Piece) : (rowFactor g i).isSome := by
  cases g <;> cases i <;> decide +kernel

private theorem capFactor_exists (i : Piece) : (capFactor i).isSome := by
  cases i <;> decide +kernel

def certificate : GeneratorCertificate ReadCoord Generator Piece where
  piece := pieces
  row g i := ⟨rate g i, (rowFactor g i).get (rowFactor_exists g i)⟩
  cap i := (capFactor i).get (capFactor_exists i)
  terminal := ⟨fun i => if i = .anchor then 1 else 0, ⟨0, 0⟩⟩

/-- Every successful factor synthesis used the declared exact kernel equations. -/
theorem row_annihilates (g : Generator) (i : Piece) {v : AugCoord → ℚ}
    (hv : v ∈ rowKernel g i) :
    generatorResidual (model.generator g) certificate.piece i (certificate.row g i).rates *ᵥ v =
      0 :=
  annihilates_of_synthesizePsdOn (Option.some_get (rowFactor_exists g i)).symm hv

/-- The multiplier axis is fixed by the generator, but the anchor is inactive
there. Requiring this extra null direction blocks synthesis of the anchor row. -/
theorem inactive_kernel_constraint_refused :
    synthesizePsdOn order [lambdaDirection]
        (generatorResidual (model.generator .first) pieces .anchor (rate .first .anchor)) =
      none := by decide +kernel

theorem accepted : checkGeneratorCertificate model certificate = true := by decide +kernel

/-- The full squared-energy drop controls every finite word of the two generators. -/
theorem read_sq_le (w : List (Generator × ℝ≥0)) (x : Projectors.State) :
    (Projectors.read (run model.apply w x) - Projectors.read x) ^ 2 ≤
      (1/10 : ℝ) * (Projectors.energy x - Projectors.energy (run model.apply w x)) := by
  have h := read_sq_le_of_checkGeneratorCertificate accepted w x
  change _ ≤ ((1/10 : ℚ) : ℝ) * (Projectors.energy x - Projectors.energy (run model.apply w x))
    at h
  norm_num at h
  exact h

/-- Continuity retains the same bound on limits of finite switching outputs. -/
theorem read_sq_le_of_mem_closure (x y : Projectors.State)
    (hy : y ∈ closure (Set.range fun w : List (Generator × ℝ≥0) => run model.apply w x)) :
    (Projectors.read y - Projectors.read x) ^ 2 ≤
      (1/10 : ℝ) * (Projectors.energy x - Projectors.energy y) := by
  have hread : Continuous fun z : Projectors.State =>
      (Projectors.read z - Projectors.read x) ^ 2 := by
    simp only [Projectors.read_eq]
    fun_prop
  have henergy : Continuous fun z : Projectors.State =>
      (1/10 : ℝ) * (Projectors.energy x - Projectors.energy z) := by
    simp only [Projectors.energy_eq]
    fun_prop
  apply closure_minimal _ (isClosed_le hread henergy) hy
  rintro _ ⟨w, rfl⟩
  exact read_sq_le w x

end Max.RemeshingQuadraticEnvelope.GeneratorB

/-- info: 'Max.RemeshingQuadraticEnvelope.GeneratorB.read_sq_le_of_mem_closure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.GeneratorB.read_sq_le_of_mem_closure
