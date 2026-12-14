import Navier.Semantics.MultirateWork

/-! An exact work receipt for a ratio-two atomic Radau transfer.

Both sides publish their stages at the macro endpoint after a checked joint solve. The receipt
takes the owner's joint publication outcome and uses zero carried link energy. Collocation nodes
still determine the polynomial samples, and individual stage work can have either sign.
-/

namespace Navier.Semantics.AtomicRadauTransfer

open MultirateWork MultirateWork.Allocation
open scoped Matrix

set_option autoImplicit false

/-- Incoming fine waves from the two outgoing coarse stages. -/
def T : Matrix (Fin 4) (Fin 2) ℚ :=
  !![5/4, -1/4; 3/4, 1/4; 1/2, 1/2; 0, 1]

/-- Incoming coarse waves from the four outgoing fine stages. -/
def S : Matrix (Fin 2) (Fin 4) ℚ :=
  !![5/8, 1/8, 1/4, 0; -3/8, 1/8, 3/4, 1/2]

def B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal radauFullAtNodes.weight
def D : Matrix (Fin 4) (Fin 4) ℚ := Matrix.diagonal radauHalvesAtNodes.weight

theorem weighted_isometry : T.transpose * D * T = B := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem weighted_adjoint : B * S = T.transpose * D := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem left_inverse : S * T = 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The atomic policy holds the first fine pair until the whole macro step can publish. -/
def fineAtMacroEnd : Clock (Fin 4) ℚ := { radauHalvesAtNodes with time := fun _ => 1 }

theorem causal_at_macro_end :
    Causal radauFullAtEnd fineAtMacroEnd T ∧ Causal fineAtMacroEnd radauFullAtEnd S := by
  unfold Causal
  decide +kernel

theorem future_endpoint_coefficient : T 0 1 = -1/4 := by decide +kernel

/-- The first fine row requires the coarse endpoint, which is still unpublished at the half-step. -/
theorem not_causal_at_half_step : ¬ Causal radauFullAtEnd radauHalvesAtEnds T := by
  intro causal
  have zero := causal 0 1 (by decide +kernel)
  rw [future_endpoint_coefficient] at zero
  exact (by decide +kernel : (-1/4 : ℚ) ≠ 0) zero

/-- Even if the first coarse sample has been published, the half-step data alone cannot determine
the first fine incoming wave for independently chosen coarse waves. -/
theorem firstFine_not_determined_at_half_step :
    ¬ ∀ u u' : Fin 2 → ℚ,
      (∀ i, radauFullAtNodes.time i ≤ radauHalvesAtEnds.time 0 → u i = u' i) →
      sample T u 0 = sample T u' 0 := by
  intro determines
  have equal := determines ![0, 0] ![0, 1] (by decide +kernel)
  exact (by decide +kernel : sample T ![0, 0] 0 ≠ sample T ![0, 1] 0) equal

/-! The polynomial controls use the physical nodes in normalized time. The quadratic defects
multiply `h²` for the input `t ↦ t²` on the first macro interval. -/

theorem reproduces_constants :
    sample T (fun _ => 1) = (fun _ => 1) ∧ sample S (fun _ => 1) = (fun _ => 1) := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

theorem reproduces_ramps :
    sample T radauFullAtNodes.time = radauHalvesAtNodes.time ∧
    sample S radauHalvesAtNodes.time = radauFullAtNodes.time := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

def fineQuadraticDefect (j : Fin 4) : ℚ :=
  sample T (fun i => radauFullAtNodes.time i ^ 2) j - radauHalvesAtNodes.time j ^ 2

def coarseQuadraticDefect (i : Fin 2) : ℚ :=
  sample S (fun j => radauHalvesAtNodes.time j ^ 2) i - radauFullAtNodes.time i ^ 2

theorem quadratic_defects :
    fineQuadraticDefect = ![-5/36, 1/12, 1/9, 0] ∧ coarseQuadraticDefect = ![7/144, -7/48] := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

/-- Both leading transfer defects cancel in the weighted endpoint quadrature. -/
theorem quadratic_weighted_cancellation :
    (∑ j, radauHalvesAtNodes.weight j * fineQuadraticDefect j) = 0 ∧
    (∑ i, radauFullAtNodes.weight i * coarseQuadraticDefect i) = 0 := by
  decide +kernel

private theorem quadratic_defect_scale {I J : Type*} [Fintype I] (M : J → I → ℚ)
    (source : I → ℚ) (target : J → ℚ) (h : ℚ) (j : J) :
    sample M (fun i => (h * source i)^2) j - (h * target j)^2 =
      h^2 * (sample M (fun i => source i^2) j - target j^2) := by
  simp only [sample, mul_pow, mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadratic_defects_at_step (h : ℚ) :
    (∀ j, sample T (fun i => (h * radauFullAtNodes.time i)^2) j -
      (h * radauHalvesAtNodes.time j)^2 = h^2 * fineQuadraticDefect j) ∧
    (∀ i, sample S (fun j => (h * radauHalvesAtNodes.time j)^2) i -
      (h * radauFullAtNodes.time i)^2 = h^2 * coarseQuadraticDefect i) :=
  ⟨quadratic_defect_scale T _ _ h, quadratic_defect_scale S _ _ h⟩

/-- Only successful joint publication supplies accepted outgoing waves. -/
inductive PublicationOutcome (R : Type*) where
  | pending
  | refused
  | failed
  | canceled
  | published (coarse : Fin 2 → R) (fine : Fin 4 → R)

section Work

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def castClock {I : Type*} (c : Clock I ℚ) : Clock I R where
  time i := (c.time i : R)
  weight i := (c.weight i : R)
  weight_pos i := Rat.cast_pos.mpr (c.weight_pos i)

def incomingFine (u : Fin 2 → R) : Fin 4 → R := sample (fun j i => (T j i : R)) u
def incomingCoarse (q : Fin 4 → R) : Fin 2 → R := sample (fun i j => (S i j : R)) q

private def scheduledWorkAt (fine : Clock (Fin 4) ℚ) (h cut : R)
    (u : Fin 2 → R) (q : Fin 4 → R) : R :=
  h * (portWork (castClock radauFullAtEnd) cut u (incomingCoarse q) +
    portWork (castClock fine) cut q (incomingFine u))

/-- Work accepted through a normalized cut in one attempt of duration `h`. The owner supplies
`.published` for the whole checked joint solve. Its incoming waves use the fixed transfer. -/
def atomicWorkAt (h cut : R) (outcome : PublicationOutcome R) : R :=
  match outcome with
  | .published u q => scheduledWorkAt fineAtMacroEnd h cut u q
  | _ => 0

def macroWork (h : R) (outcome : PublicationOutcome R) : R := atomicWorkAt h 1 outcome

/-- Link dissipation per unit step length. -/
def dissipation (q : Fin 4 → R) : R :=
  (3/64) * (q 0 - q 1 - q 2 + q 3)^2 + (1/16) * (q 1 - (3/2) * q 2 + (1/2) * q 3)^2

theorem dissipation_nonneg (q : Fin 4 → R) : 0 ≤ dissipation q := by
  unfold dissipation
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _))

/-- The complete signed receipt pays exactly the dissipation of the accepted block. -/
theorem macroWork_eq_dissipation (h : R) (u : Fin 2 → R) (q : Fin 4 → R) :
    macroWork h (.published u q) = h * dissipation q := by
  change scheduledWorkAt fineAtMacroEnd h 1 u q = h * dissipation q
  unfold scheduledWorkAt
  rw [portWork_eq, portWork_eq]
  apply congrArg (h * ·)
  norm_num [energy, available, castClock, radauFullAtEnd, fineAtMacroEnd, radauFullAtNodes,
    radauHalvesAtNodes, Fin.sum_univ_succ, incomingFine, incomingCoarse, sample, T, S, dissipation]
  rw [show (2 : Fin 3).succ = (3 : Fin 4) by decide +kernel]
  ring

theorem macroWork_div_step {h : R} (hh : h ≠ 0) (u : Fin 2 → R) (q : Fin 4 → R) :
    macroWork h (.published u q) / h = dissipation q := by
  rw [macroWork_eq_dissipation]
  field_simp

theorem macroWork_nonneg {h : R} (hh : 0 ≤ h) (outcome : PublicationOutcome R) :
    0 ≤ macroWork h outcome := by
  cases outcome with
  | published u q =>
    rw [macroWork_eq_dissipation]
    exact mul_nonneg hh (dissipation_nonneg q)
  | _ => exact le_rfl

private theorem coarse_commit_time (i : Fin 2) : radauFullAtEnd.time i = 1 := by
  fin_cases i <;> decide +kernel

/-- The accepted receipt requires both the macro cutoff and successful publication. -/
theorem atomicWorkAt_eq (h cut : R) (outcome : PublicationOutcome R) :
    atomicWorkAt h cut outcome =
      match outcome with
      | .published _ q => if 1 ≤ cut then h * dissipation q else 0
      | _ => 0 := by
  cases outcome with
  | published u q =>
    change atomicWorkAt h cut (.published u q) = (if 1 ≤ cut then h * dissipation q else 0)
    rw [← macroWork_eq_dissipation h u q]
    by_cases ready : 1 ≤ cut
    · simp [atomicWorkAt, macroWork, scheduledWorkAt, portWork, available, castClock, fineAtMacroEnd,
        coarse_commit_time, ready]
    · simp [atomicWorkAt, scheduledWorkAt, portWork, available, castClock, fineAtMacroEnd,
        coarse_commit_time, ready]
  | _ => rfl

theorem atomicWorkAt_before_macro (h : R) {cut : R} (before : cut < 1)
    (outcome : PublicationOutcome R) : atomicWorkAt h cut outcome = 0 := by
  cases outcome with
  | published u q => simp [atomicWorkAt_eq, not_le.mpr before]
  | _ => rfl

theorem unpublished_work_zero (h cut : R) :
    atomicWorkAt h cut .pending = 0 ∧ atomicWorkAt h cut .refused = 0 ∧
      atomicWorkAt h cut .failed = 0 ∧ atomicWorkAt h cut .canceled = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem atomic_interval_nonneg {h start finish : R} (hh : 0 ≤ h) (ordered : start ≤ finish)
    (outcome : PublicationOutcome R) :
    0 ≤ atomicWorkAt h finish outcome - atomicWorkAt h start outcome := by
  rw [atomicWorkAt_eq, atomicWorkAt_eq]
  cases outcome with
  | published u q =>
    by_cases hs : 1 ≤ start
    · simp [hs, hs.trans ordered]
    · by_cases ht : 1 ≤ finish
      · simpa [hs, ht] using mul_nonneg hh (dissipation_nonneg q)
      · simp [hs, ht]
  | _ => rw [sub_self]

/-- Mutation of publication only: expose the first fine pair at the half-step and retain both
transfer matrices, even though the coarse step remains unpublished until the macro end. -/
def prematureFineWork (h : R) (u : Fin 2 → R) (q : Fin 4 → R) : R :=
  scheduledWorkAt radauHalvesAtEnds h (1/2) u q

theorem early_commit_mutation (h : R) :
    macroWork h (.published ![0, 1] (fun _ => 0)) = 0 ∧
    prematureFineWork h ![0, 1] (fun _ => 0) = -h/32 := by
  constructor
  · rw [macroWork_eq_dissipation]
    simp [dissipation]
  · unfold prematureFineWork scheduledWorkAt
    rw [portWork_eq, portWork_eq]
    norm_num [energy, available, castClock, coarse_commit_time, radauHalvesAtEnds,
      radauHalvesAtNodes, Fin.sum_univ_succ, incomingFine, sample, T]
    ring

theorem early_commit_negative {h : R} (hh : 0 < h) :
    prematureFineWork h ![0, 1] (fun _ => 0) < 0 := by
  rw [(early_commit_mutation h).2, neg_div]
  exact neg_lt_zero.mpr (div_pos hh (by norm_num))

end Work

theorem early_commit_unit_control :
    atomicWorkAt (1 : ℚ) (1/2) (.published ![0, 1] (fun _ => 0)) = 0 ∧
    macroWork (1 : ℚ) (.published ![0, 1] (fun _ => 0)) = 0 ∧
    prematureFineWork (1 : ℚ) ![0, 1] (fun _ => 0) = -1/32 := by
  decide +kernel

theorem non_affine_work_control :
    macroWork (2 : ℚ) (.published ![4, -3] ![1, 2, 0, -1]) = 21/32 := by
  decide +kernel

/-- The dry-run work can be positive even when the attempt publishes nothing. -/
theorem unpublished_outcome_control :
    let h : ℚ := 1
    let u : Fin 2 → ℚ := fun _ => 0
    let q : Fin 4 → ℚ := ![1, 0, 0, 0]
    scheduledWorkAt fineAtMacroEnd h 1 u q = 3/64 ∧
      atomicWorkAt h 1 .pending = 0 ∧ atomicWorkAt h 1 .refused = 0 ∧
      atomicWorkAt h 1 .failed = 0 ∧ atomicWorkAt h 1 .canceled = 0 ∧
      atomicWorkAt h (1/2) (.published u q) = 0 ∧
      atomicWorkAt h 1 (.published u q) = 3/64 ∧ atomicWorkAt h 2 (.published u q) = 3/64 := by
  decide +kernel

/-- info: 'Navier.Semantics.AtomicRadauTransfer.weighted_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_isometry

/-- info: 'Navier.Semantics.AtomicRadauTransfer.weighted_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_adjoint

/-- info: 'Navier.Semantics.AtomicRadauTransfer.left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_inverse

/-- info: 'Navier.Semantics.AtomicRadauTransfer.quadratic_weighted_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadratic_weighted_cancellation

/-- info: 'Navier.Semantics.AtomicRadauTransfer.macroWork_eq_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroWork_eq_dissipation

/-- info: 'Navier.Semantics.AtomicRadauTransfer.atomicWorkAt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms atomicWorkAt_eq

/-- info: 'Navier.Semantics.AtomicRadauTransfer.atomic_interval_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms atomic_interval_nonneg

/-- info: 'Navier.Semantics.AtomicRadauTransfer.firstFine_not_determined_at_half_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firstFine_not_determined_at_half_step

/-- info: 'Navier.Semantics.AtomicRadauTransfer.early_commit_unit_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms early_commit_unit_control

/-- info: 'Navier.Semantics.AtomicRadauTransfer.unpublished_outcome_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unpublished_outcome_control

end Navier.Semantics.AtomicRadauTransfer
