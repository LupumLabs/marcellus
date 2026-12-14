import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transported block envelope

The stages of one query are a startup prefix, complete blocks of pairs, and the
unfinished block. Linearity and positivity give the algebraic bound for the
supplied matrices and residuals. `ReachedQuery` constructs them from the orbit.
-/

namespace Navier.ReachedBlockOrbit.Blocks

open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A transport includes all coordinates, including the endpoint rows. -/
abbrev Transport (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.rowStochastic ℝ ι

def magnitude (x : ι → ℝ) : ι → ℝ := fun i => |x i|

private theorem abs_mulVec_le (M : Transport ι) {x y : ι → ℝ}
    (hxy : ∀ i, |x i| ≤ y i) (i : ι) : |(M.val *ᵥ x) i| ≤ (M.val *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hM := Matrix.nonneg_of_mem_rowStochastic M.property (i := i) (j := j)
  rw [abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (hxy j) hM

private theorem abs_mulVec_le_const (M : Transport ι) {x : ι → ℝ} {c : ℝ}
    (hx : ∀ i, |x i| ≤ c) (i : ι) : |(M.val *ᵥ x) i| ≤ c := by
  refine (abs_mulVec_le M hx i).trans_eq ?_
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
    Matrix.sum_row_of_mem_rowStochastic M.property, one_mul]

omit [DecidableEq ι] in
private theorem abs_dotProduct_le {w x y : ι → ℝ} (hxy : ∀ i, |x i| ≤ y i) :
    |w ⬝ᵥ x| ≤ magnitude w ⬝ᵥ y := by
  unfold dotProduct magnitude
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxy i) (abs_nonneg _)

structure Evolution (ι : Type*) [Fintype ι] [DecidableEq ι] where
  transport : Transport ι
  residual : ι → ℝ
  abs_residual_le : ∀ i, |residual i| ≤ 1 / 2

/-- Evolution uses its actual elapsed duration. Remaps transport without injecting a source. -/
inductive Stage (ι : Type*) [Fintype ι] [DecidableEq ι]
  | evolve (input : Evolution ι) (duration : ℝ) (nonneg : 0 ≤ duration)
  | remap (matrix : Transport ι)

namespace Stage

def transport : Stage ι → Transport ι
  | .evolve p _ _ => p.transport
  | .remap M => M

def duration : Stage ι → ℝ
  | .evolve _ s _ => s
  | .remap _ => 0

def source : Stage ι → ι → ℝ
  | .evolve p s _ => s • p.residual
  | .remap _ => 0

theorem duration_nonneg (stage : Stage ι) : 0 ≤ stage.duration := by
  cases stage with
  | evolve _ _ hs => exact hs
  | remap => exact le_rfl

theorem abs_source_le (stage : Stage ι) (i : ι) : |stage.source i| ≤ stage.duration / 2 := by
  cases stage with
  | evolve p s hs =>
    change |s * p.residual i| ≤ s / 2
    rw [abs_mul, abs_of_nonneg hs]
    calc
      _ ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left (p.abs_residual_le i) hs
      _ = _ := by ring
  | remap => simp [source, duration]

theorem normalized_step (stage : Stage ι) (ρ : ℝ) (x : ι → ℝ) :
    (-ρ) • (stage.transport.val *ᵥ x + stage.source) =
      stage.transport.val *ᵥ ((-ρ) • x) - ρ • stage.source := by
  rw [Matrix.mulVec_smul, smul_add, sub_eq_add_neg, neg_smul ρ stage.source]

end Stage

/-- The last stage is the leftmost factor in the transport product. -/
def transport : List (Stage ι) → Transport ι
  | [] => 1
  | stage :: rest => transport rest * stage.transport

def elapsed : List (Stage ι) → ℝ
  | [] => 0
  | stage :: rest => stage.duration + elapsed rest

/-- Signed response before multiplication by `-ρ`. The source is added after
the transport of the current state. -/
def run : List (Stage ι) → (ι → ℝ) → (ι → ℝ)
  | [], x => x
  | stage :: rest, x => run rest (stage.transport.val *ᵥ x + stage.source)

theorem transport_append (first later : List (Stage ι)) :
    transport (first ++ later) = transport later * transport first := by
  induction first with
  | nil => simp [transport]
  | cons stage rest ih => simp [transport, ih, mul_assoc]

theorem elapsed_append (first later : List (Stage ι)) :
    elapsed (first ++ later) = elapsed first + elapsed later := by
  induction first with
  | nil => simp [elapsed]
  | cons stage rest ih => simp [elapsed, ih, add_assoc]

theorem elapsed_nonneg (stages : List (Stage ι)) : 0 ≤ elapsed stages := by
  induction stages with
  | nil => exact le_rfl
  | cons stage rest ih => exact add_nonneg stage.duration_nonneg ih

theorem run_append (first later : List (Stage ι)) (x : ι → ℝ) :
    run (first ++ later) x = run later (run first x) := by
  induction first generalizing x with
  | nil => rfl
  | cons stage rest ih => exact ih _

theorem run_add_input (stages : List (Stage ι)) (x y : ι → ℝ) :
    run stages (x + y) = (transport stages).val *ᵥ x + run stages y := by
  induction stages generalizing x y with
  | nil => simp [run, transport]
  | cons stage rest ih =>
    simp only [run, transport, Submonoid.coe_mul, Matrix.mulVec_add]
    rw [add_assoc, ih, Matrix.mulVec_mulVec]

theorem run_affine (stages : List (Stage ι)) (x : ι → ℝ) :
    run stages x = (transport stages).val *ᵥ x + run stages 0 := by
  simpa only [add_zero] using run_add_input stages x 0

theorem run_abs_le (stages : List (Stage ι)) (x : ι → ℝ) {c : ℝ}
    (hx : ∀ i, |x i| ≤ c) (i : ι) : |run stages x i| ≤ c + elapsed stages / 2 := by
  induction stages generalizing x c with
  | nil => simpa [run, elapsed] using hx i
  | cons stage rest ih =>
    have hstep (j : ι) : |(stage.transport.val *ᵥ x + stage.source) j| ≤ c + stage.duration / 2 :=
      (abs_add_le _ _).trans (add_le_add (abs_mulVec_le_const stage.transport hx j)
        (stage.abs_source_le j))
    calc
      _ ≤ (c + stage.duration / 2) + elapsed rest / 2 := ih _ hstep
      _ = _ := by simp only [elapsed]; ring

/-- One pair starts on the uniform mesh and ends after the reverse remap. -/
structure Pair (ι : Type*) [Fintype ι] [DecidableEq ι] where
  uniform : Evolution ι
  forward : Transport ι
  shifted : Evolution ι
  reverse : Transport ι

def Pair.stages (p : Pair ι) (h : ℝ) (hh : 0 ≤ h) : List (Stage ι) :=
  [.evolve p.uniform h hh, .remap p.forward, .evolve p.shifted h hh, .remap p.reverse]

/-- The first residual traverses `A`, the shifted evolution, and `B`.
The second residual traverses `B`. -/
theorem Pair.run_eq (p : Pair ι) {h : ℝ} (hh : 0 ≤ h) (x : ι → ℝ) :
    run (p.stages h hh) x =
      p.reverse.val *ᵥ (p.shifted.transport.val *ᵥ (p.forward.val *ᵥ
        (p.uniform.transport.val *ᵥ x))) + h •
      (p.reverse.val *ᵥ (p.shifted.transport.val *ᵥ (p.forward.val *ᵥ p.uniform.residual)) +
        p.reverse.val *ᵥ p.shifted.residual) := by
  simp only [stages, run, Stage.transport, Stage.source, add_zero, Matrix.mulVec_add,
    Matrix.mulVec_smul, add_assoc, ← smul_add]

def pairsStages (pairs : List (Pair ι)) (h : ℝ) (hh : 0 ≤ h) : List (Stage ι) :=
  pairs.flatMap fun p => p.stages h hh

theorem elapsed_pairsStages (pairs : List (Pair ι)) {h : ℝ} (hh : 0 ≤ h) :
    elapsed (pairsStages pairs h hh) = 2 * (pairs.length : ℝ) * h := by
  induction pairs with
  | nil => simp [pairsStages, elapsed]
  | cons p rest ih =>
    change elapsed (p.stages h hh ++ pairsStages rest h hh) = _
    rw [elapsed_append, ih]
    simp only [Pair.stages, elapsed, Stage.duration, add_zero, zero_add, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem run_pairsStages_smul (pairs : List (Pair ι)) {h : ℝ} (hh : 0 ≤ h)
    (x : ι → ℝ) : run (pairsStages pairs h hh) (h • x) =
      h • run (pairsStages pairs 1 zero_le_one) x := by
  induction pairs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    change run (p.stages h hh ++ pairsStages rest h hh) (h • x) =
      h • run (p.stages 1 zero_le_one ++ pairsStages rest 1 zero_le_one) x
    rw [run_append, run_append, p.run_eq, p.run_eq, one_smul]
    simp only [Matrix.mulVec_smul, ← smul_add]
    exact ih _

structure Block (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) where
  pairs : List (Pair ι)
  length_eq : pairs.length = m

variable {m : ℕ}

def Block.stages (b : Block ι m) (h : ℝ) (hh : 0 ≤ h) : List (Stage ι) :=
  pairsStages b.pairs h hh

/-- `C_b` uses one signed residual per full window. Setting the source multiplier
to one keeps the supplied transport matrices fixed. -/
def Block.response (b : Block ι m) : ι → ℝ := run (b.stages 1 zero_le_one) 0

def Block.centeredResponse (b : Block ι m) (center : ℝ) : ι → ℝ :=
  b.response - center • (1 : ι → ℝ)

theorem Block.run_zero (b : Block ι m) {h : ℝ} (hh : 0 ≤ h) :
    run (b.stages h hh) 0 = h • b.response := by
  simpa only [smul_zero, Block.stages, Block.response] using
    run_pairsStages_smul b.pairs hh (0 : ι → ℝ)

theorem Block.abs_response_le (b : Block ι m) (i : ι) : |b.response i| ≤ (m : ℝ) := by
  have hbound := run_abs_le (b.stages 1 zero_le_one) 0 (c := 0) (fun _ => by simp) i
  rw [Block.stages, elapsed_pairsStages, b.length_eq] at hbound
  change |run (pairsStages b.pairs 1 zero_le_one) 0 i| ≤ (m : ℝ)
  linarith only [hbound]

def blocksStages (blocks : List (Block ι m)) (h : ℝ) (hh : 0 ≤ h) : List (Stage ι) :=
  blocks.flatMap fun b => b.stages h hh

/-- Transport each supplied endpoint field through its chronological suffix,
which starts after the block's final reverse remap. -/
def transportBlocks (field : Block ι m → ι → ℝ) (h : ℝ) (hh : 0 ≤ h)
    (tail : List (Stage ι)) : List (Block ι m) → ι → ℝ
  | [] => 0
  | b :: rest =>
    (transport (blocksStages rest h hh ++ tail)).val *ᵥ field b +
      transportBlocks field h hh tail rest

/-- A response joins the envelope immediately after its final reverse remap. -/
theorem transportBlocks_append_block (field : Block ι m → ι → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (tail : List (Stage ι)) (blocks : List (Block ι m)) (b : Block ι m) :
    transportBlocks field h hh tail (blocks ++ [b]) =
      transportBlocks field h hh (b.stages h hh ++ tail) blocks +
        (transport tail).val *ᵥ field b := by
  induction blocks with
  | nil => simp [transportBlocks, blocksStages]
  | cons first rest ih =>
    simp only [List.cons_append, transportBlocks, ih, add_assoc]
    simp [blocksStages, List.append_assoc]

/-- Between completed endpoints, the accumulated block field propagates
homogeneously through every evolution and remap. -/
theorem transportBlocks_append_tail (field : Block ι m → ι → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (tail later : List (Stage ι)) (blocks : List (Block ι m)) :
    transportBlocks field h hh (tail ++ later) blocks =
      (transport later).val *ᵥ transportBlocks field h hh tail blocks := by
  induction blocks with
  | nil => simp [transportBlocks]
  | cons b rest ih =>
    simp only [transportBlocks, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [← List.append_assoc, transport_append]
    rfl

theorem transportBlocks_abs_le {signed bound : Block ι m → ι → ℝ}
    (hbound : ∀ b i, |signed b i| ≤ bound b i) {h : ℝ} (hh : 0 ≤ h)
    (tail : List (Stage ι)) (blocks : List (Block ι m)) (i : ι) :
    |transportBlocks signed h hh tail blocks i| ≤ transportBlocks bound h hh tail blocks i := by
  induction blocks with
  | nil => simp [transportBlocks]
  | cons b rest ih =>
    simp only [transportBlocks, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_mulVec_le _ (hbound b) i) ih)

theorem transported_signed_blocks_eq {h : ℝ} (hh : 0 ≤ h) (tail : List (Stage ι))
    (blocks : List (Block ι m)) :
    (transport tail).val *ᵥ run (blocksStages blocks h hh) 0 =
      h • transportBlocks Block.response h hh tail blocks := by
  induction blocks with
  | nil => simp [blocksStages, run, transportBlocks]
  | cons b rest ih =>
    change (transport tail).val *ᵥ run (b.stages h hh ++ blocksStages rest h hh) 0 = _
    rw [run_append, run_affine (blocksStages rest h hh), b.run_zero hh, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ih]
    simp only [transportBlocks, transport_append, Submonoid.coe_mul, smul_add]

/-- The absolute value is formed after the signed within-block accumulation. -/
def envelope (h : ℝ) (hh : 0 ≤ h) (tail : List (Stage ι)) (blocks : List (Block ι m)) : ι → ℝ :=
  transportBlocks (fun b => magnitude b.response) h hh tail blocks

theorem envelope_nonneg {h : ℝ} (hh : 0 ≤ h) (tail : List (Stage ι))
    (blocks : List (Block ι m)) (i : ι) : 0 ≤ envelope h hh tail blocks i :=
  (abs_nonneg _).trans (transportBlocks_abs_le (signed := Block.response) (fun _ _ => le_rfl)
    hh tail blocks i)

theorem completed_abs_le_envelope {h : ℝ} (hh : 0 ≤ h) (tail : List (Stage ι))
    (blocks : List (Block ι m)) (i : ι) :
    |((transport tail).val *ᵥ run (blocksStages blocks h hh) 0) i| ≤
      h * envelope h hh tail blocks i := by
  rw [transported_signed_blocks_eq hh tail blocks, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (transportBlocks_abs_le (fun _ _ => le_rfl) hh tail blocks i) hh

/-- A signed terminal row of total weight zero ignores any constant removed at
a completed endpoint. Full row-stochastic transport preserves that constant. -/
theorem dotProduct_transportBlocks_centered {ell : ι → ℝ} (hsum : ∑ i, ell i = 0)
    (center : Block ι m → ℝ) {h : ℝ} (hh : 0 ≤ h) (tail : List (Stage ι))
    (blocks : List (Block ι m)) :
    ell ⬝ᵥ transportBlocks (fun b => b.centeredResponse (center b)) h hh tail blocks =
      ell ⬝ᵥ transportBlocks Block.response h hh tail blocks := by
  have hone : ell ⬝ᵥ (1 : ι → ℝ) = 0 := by simpa [dotProduct] using hsum
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    simp only [Block.centeredResponse] at ih
    simp only [transportBlocks, Block.centeredResponse, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_add, dotProduct_sub, dotProduct_smul, ih]
    rw [Matrix.one_vecMul_of_mem_rowStochastic (transport (blocksStages rest h hh ++ tail)).property,
      hone, smul_zero, sub_zero]

/-- A query within the next pair can stop at either side of the forward cut.
An incoming query at the reverse cut uses a full shifted evolution. -/
inductive PairFragment (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℝ)
  | start
  | uniform (p : Evolution ι) (s : ℝ) (nonneg : 0 ≤ s) (within : s ≤ h)
  | afterForward (p : Evolution ι) (A : Transport ι)
  | shifted (p : Evolution ι) (A : Transport ι) (shifted : Evolution ι)
      (s : ℝ) (nonneg : 0 ≤ s) (within : s ≤ h)

def PairFragment.stages {h : ℝ} (fragment : PairFragment ι h) (hh : 0 ≤ h) : List (Stage ι) :=
  match fragment with
  | .start => []
  | .uniform p s hs _ => [.evolve p s hs]
  | .afterForward p A => [.evolve p h hh, .remap A]
  | .shifted p A ps s hs _ => [.evolve p h hh, .remap A, .evolve ps s hs]

theorem PairFragment.elapsed_le {h : ℝ} (fragment : PairFragment ι h) (hh : 0 ≤ h) :
    elapsed (fragment.stages hh) ≤ 2 * h := by
  cases fragment <;> simp only [stages, elapsed, Stage.duration, add_zero, zero_add] <;> linarith

/-- The full shifted duration is already present in the incoming reverse-cut
trace. The outgoing trace appends the source-free reverse remap. -/
theorem Pair.stages_eq_append_reverse (p : Pair ι) {h : ℝ} (hh : 0 ≤ h) :
    p.stages h hh =
      (PairFragment.shifted p.uniform p.forward p.shifted h hh le_rfl).stages hh ++
        [Stage.remap p.reverse] := rfl

/-- The unfinished block consists of fewer than `m` complete pairs and a
fragment of the next pair. A final reverse remap moves the pair into `pairs`
or completes the block. -/
structure Tail (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℝ) (m : ℕ) where
  pairs : List (Pair ι)
  length_lt : pairs.length < m
  fragment : PairFragment ι h

def Tail.stages {h : ℝ} (tail : Tail ι h m) (hh : 0 ≤ h) : List (Stage ι) :=
  pairsStages tail.pairs h hh ++ tail.fragment.stages hh

theorem Tail.elapsed_le {h : ℝ} (tail : Tail ι h m) (hh : 0 ≤ h) :
    elapsed (tail.stages hh) ≤ 2 * (m : ℝ) * h := by
  have hlength : (tail.pairs.length : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast tail.length_lt
  rw [stages, elapsed_append, elapsed_pairsStages]
  calc
    _ ≤ 2 * (tail.pairs.length : ℝ) * h + 2 * h :=
      add_le_add le_rfl (tail.fragment.elapsed_le hh)
    _ = 2 * ((tail.pairs.length : ℝ) + 1) * h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlength (by norm_num)) hh

/-- A chronological partition for one query. The terminal row belongs to the
cut trace or the inside-window query at which these stages end. -/
structure Query (ι : Type*) [Fintype ι] [DecidableEq ι] (h : ℝ) (m : ℕ) where
  startup : List (Pair ι)
  completed : List (Block ι m)
  tail : Tail ι h m
  ell : ι → ℝ
  mass_le : ∑ i, |ell i| ≤ 3 / 16

namespace Query

variable {h : ℝ} (q : Query ι h m) (hh : 0 ≤ h)

def stages : List (Stage ι) :=
  pairsStages q.startup h hh ++ (blocksStages q.completed h hh ++ q.tail.stages hh)

def cutoff : ℝ := elapsed (pairsStages q.startup h hh)

theorem cutoff_eq : q.cutoff hh = 2 * (q.startup.length : ℝ) * h :=
  elapsed_pairsStages q.startup hh

def response : ι → ℝ := run (q.stages hh) 0

def observedEnvelope : ℝ := h * (magnitude q.ell ⬝ᵥ envelope h hh (q.tail.stages hh) q.completed)

def observedCenteredEnvelope (center : Block ι m → ℝ) : ℝ :=
  h * (magnitude q.ell ⬝ᵥ transportBlocks (fun b => magnitude (b.centeredResponse (center b)))
    h hh (q.tail.stages hh) q.completed)

def observation (ρ : ℝ) : ℝ := -ρ * (q.ell ⬝ᵥ q.response hh)

/-- Startup, completed blocks, and the unfinished fragment are disjoint parts
of the same signed response. -/
theorem response_eq : q.response hh =
    (transport (blocksStages q.completed h hh ++ q.tail.stages hh)).val *ᵥ
      run (pairsStages q.startup h hh) 0 +
    ((transport (q.tail.stages hh)).val *ᵥ run (blocksStages q.completed h hh) 0 +
      run (q.tail.stages hh) 0) := by
  unfold response stages
  rw [run_append, run_affine (blocksStages q.completed h hh ++ q.tail.stages hh), run_append,
    run_affine (q.tail.stages hh)]

private theorem abs_response_with_blocks_le {completed bound : ι → ℝ}
    (hcompleted : ∀ i, |completed i| ≤ h * bound i) (i : ι) :
    |((transport (blocksStages q.completed h hh ++ q.tail.stages hh)).val *ᵥ
        run (pairsStages q.startup h hh) 0 + (completed + run (q.tail.stages hh) 0)) i| ≤
      q.cutoff hh / 2 + h * bound i + |run (q.tail.stages hh) 0 i| := by
  rw [← add_assoc]
  simp only [Pi.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · apply abs_mulVec_le_const
    intro j
    simpa only [Pi.zero_apply, abs_zero, zero_add, cutoff] using
      (run_abs_le (pairsStages q.startup h hh) 0 (c := 0) (fun _ => by simp) j)
  · exact hcompleted i

theorem abs_response_le (i : ι) : |q.response hh i| ≤ q.cutoff hh / 2 +
    h * envelope h hh (q.tail.stages hh) q.completed i + |run (q.tail.stages hh) 0 i| := by
  rw [q.response_eq hh]
  exact q.abs_response_with_blocks_le hh (completed_abs_le_envelope hh (q.tail.stages hh) q.completed) i

private theorem abs_observation_of_response_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {x bound : ι → ℝ}
    (hresponse : ∀ i, |x i| ≤ q.cutoff hh / 2 + h * bound i + |run (q.tail.stages hh) 0 i|) :
    |-ρ * (q.ell ⬝ᵥ x)| ≤ ρ * (h * (magnitude q.ell ⬝ᵥ bound)) + (3 * ρ / 32) * q.cutoff hh +
      (3 * ρ / 32) * elapsed (q.tail.stages hh) := by
  let startupAndTail := q.cutoff hh / 2 + elapsed (q.tail.stages hh) / 2
  have htime : 0 ≤ startupAndTail := add_nonneg
    (div_nonneg (elapsed_nonneg _) (by norm_num)) (div_nonneg (elapsed_nonneg _) (by norm_num))
  have hpoint (i : ι) : |x i| ≤ ((fun _ : ι => startupAndTail) + h • bound) i := by
    have htail := run_abs_le (q.tail.stages hh) 0 (c := 0) (fun _ => by simp) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, startupAndTail]
    linarith [hresponse i]
  have hrow : |q.ell ⬝ᵥ x| ≤ (3 / 16) * startupAndTail + h * (magnitude q.ell ⬝ᵥ bound) := by
    calc
      _ ≤ magnitude q.ell ⬝ᵥ ((fun _ : ι => startupAndTail) + h • bound) := abs_dotProduct_le hpoint
      _ = (∑ i, |q.ell i|) * startupAndTail + h * (magnitude q.ell ⬝ᵥ bound) := by
        rw [dotProduct_add, dotProduct_smul]
        simp only [dotProduct, magnitude, Finset.sum_mul, smul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right q.mass_le htime) le_rfl
  rw [abs_mul, abs_neg, abs_of_nonneg hρ]
  calc
    _ ≤ ρ * ((3 / 16) * startupAndTail + h * (magnitude q.ell ⬝ᵥ bound)) :=
      mul_le_mul_of_nonneg_left hrow hρ
    _ = _ := by dsimp only [startupAndTail]; ring

private theorem unfinished_charge_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (3 * ρ / 32) * elapsed (q.tail.stages hh) ≤ (3 * ρ / 16) * (m : ℝ) * h := by
  calc
    _ ≤ (3 * ρ / 32) * (2 * (m : ℝ) * h) :=
      mul_le_mul_of_nonneg_left (q.tail.elapsed_le hh) (by positivity)
    _ = _ := by ring

/-- The query bound with its actual unfinished duration. -/
theorem abs_observation_le_elapsed {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |q.observation hh ρ| ≤ ρ * q.observedEnvelope hh + (3 * ρ / 32) * q.cutoff hh +
      (3 * ρ / 32) * elapsed (q.tail.stages hh) :=
  q.abs_observation_of_response_bound hh hρ (q.abs_response_le hh)

/-- Any common upper bound on the observed
envelopes gives a uniform bound over the corresponding queries. -/
theorem abs_observation_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    |q.observation hh ρ| ≤ ρ * q.observedEnvelope hh + (3 * ρ / 32) * q.cutoff hh +
      (3 * ρ / 16) * (m : ℝ) * h :=
  (q.abs_observation_le_elapsed hh hρ).trans (add_le_add le_rfl (q.unfinished_charge_le hh hρ))

/-- For a zero-total terminal row, centering each signed endpoint response
before its absolute value gives the same finite attenuation theorem. -/
theorem abs_observation_le_centered {ρ : ℝ} (hρ : 0 ≤ ρ) (hsum : ∑ i, q.ell i = 0)
    (center : Block ι m → ℝ) :
    |q.observation hh ρ| ≤ ρ * q.observedCenteredEnvelope hh center + (3 * ρ / 32) * q.cutoff hh +
      (3 * ρ / 16) * (m : ℝ) * h := by
  let centered := fun b => Block.centeredResponse b (center b)
  let centeredCompleted := h • transportBlocks centered h hh (q.tail.stages hh) q.completed
  let x := (transport (blocksStages q.completed h hh ++ q.tail.stages hh)).val *ᵥ
    run (pairsStages q.startup h hh) 0 + (centeredCompleted + run (q.tail.stages hh) 0)
  have hobs : q.ell ⬝ᵥ x = q.ell ⬝ᵥ q.response hh := by
    rw [q.response_eq hh, transported_signed_blocks_eq hh (q.tail.stages hh) q.completed]
    simp only [x, centeredCompleted, centered, dotProduct_add, dotProduct_smul]
    rw [dotProduct_transportBlocks_centered hsum center hh (q.tail.stages hh) q.completed]
  have hcompleted (i : ι) : |centeredCompleted i| ≤
      h * transportBlocks (fun b => magnitude (centered b)) h hh (q.tail.stages hh) q.completed i := by
    simp only [centeredCompleted, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (transportBlocks_abs_le (fun _ _ => le_rfl)
      hh (q.tail.stages hh) q.completed i) hh
  rw [observation, ← hobs]
  exact (q.abs_observation_of_response_bound hh hρ (q.abs_response_with_blocks_le hh hcompleted)).trans
    (add_le_add le_rfl (q.unfinished_charge_le hh hρ))

end Query

/-- Opposite signed sources cancel in the actual completed response even when
taking an absolute value at each evolution would charge a full unit. -/
theorem opposite_residuals_cancel_in_block :
    ∃ (p : Pair Unit) (b : Block Unit 1), b.pairs = [p] ∧ b.response = 0 ∧
      |p.uniform.residual ()| + |p.shifted.residual ()| = 1 := by
  let p : Pair Unit :=
    { uniform := ⟨1, fun _ => 1 / 2, by intro i; norm_num⟩
      forward := 1
      shifted := ⟨1, fun _ => -(1 / 2), by intro i; norm_num⟩
      reverse := 1 }
  refine ⟨p, ⟨[p], rfl⟩, rfl, ?_, ?_⟩
  · funext i
    change run (p.stages 1 zero_le_one) 0 i = 0
    rw [p.run_eq]
    norm_num [p, Submonoid.coe_one]
  · norm_num [p]

end

end Navier.ReachedBlockOrbit.Blocks
