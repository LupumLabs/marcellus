import Max.Remeshing.RemeshingWhitneyCollarRelation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Exact obstructions for variable Whitney collars

The resolved source certificate starts from six assembled rows. The switching
example is an abstract Schur system with a zero mean map, fixed algebraic cap
laws, and a signed observer at a prescribed dilation.
-/

namespace Max.RemeshingWhitneyCollarObstructions

open RemeshingWhitneyCollarRelation

set_option autoImplicit false

section SourceCap

/-- The six free midpoint values that occur in the resolved source witness. -/
structure SourceMidpoints where
  diagonal : ℝ
  vertical : ℝ
  top : ℝ
  left : ℝ
  sourceLeft : ℝ
  cornerTop : ℝ

noncomputable def resolvedMeans (q : SourceMidpoints) : ℝ × ℝ × ℝ :=
  ((q.vertical + q.diagonal) / 3, (q.diagonal + q.top + q.left) / 3,
    (q.sourceLeft + q.cornerTop + q.vertical) / 3)

def resolvedStiffness (q : SourceMidpoints) : ℝ × ℝ × ℝ :=
  (8 * q.diagonal - 2 * q.vertical - 2 * q.top - 2 * q.left,
    4 * q.vertical - 2 * q.diagonal - 2 * q.sourceLeft,
    6 * q.sourceLeft - 2 * q.cornerTop - 2 * q.vertical)

/-- The area and the two horizontal gradients in the assembled source load. -/
noncomputable def resolvedSourceLoad (h : ℝ) : ℝ := h ^ 2 * (1 / h) * (-(1 / h))

/-- Assembly premise for a scale-`h` patch with homogeneous wall values.
The third stiffness row includes the contribution from the source parent. -/
def ResolvedSourceAssembly (h : ℝ) (q : SourceMidpoints) : Prop :=
  resolvedMeans q = (0, 0, 0) ∧ resolvedStiffness q = (0, 0, resolvedSourceLoad h)

theorem resolved_source_six_row_identity (q : SourceMidpoints) :
    let m := resolvedMeans q
    let k := resolvedStiffness q
    36 * m.1 - 12 * m.2.1 - 6 * m.2.2 - 2 * k.1 - 4 * k.2.1 - k.2.2 = 0 := by
  dsimp [resolvedMeans, resolvedStiffness]
  ring

theorem resolved_source_load (h : ℝ) (positive : 0 < h) : resolvedSourceLoad h = -1 := by
  unfold resolvedSourceLoad
  field_simp [positive.ne']

/-- Every choice of the free traces fails the six assembled equations at every
positive scale, regardless of what equations follow this source cap. -/
theorem resolved_source_refusal (h : ℝ) (positive : 0 < h) (q : SourceMidpoints) :
    ¬ ResolvedSourceAssembly h q := by
  rintro ⟨means, stiffness⟩
  have witness := resolved_source_six_row_identity q
  dsimp only at witness
  rw [means, stiffness, resolved_source_load h positive] at witness
  norm_num at witness

end SourceCap

section AbstractSwitching

inductive SwitchingMotif where
  | a
  | b

def SwitchingMotif.transpose : SwitchingMotif → SwitchingMotif
  | .a => .b
  | .b => .a

abbrev SwitchingTrace := ℝ × ℝ

private noncomputable def transferCoordinates (motif : SwitchingMotif)
    (u : SwitchingTrace) : SwitchingTrace :=
  match motif with
  | .a => (u.1 / 8 + u.2 / 2, u.2 / 16)
  | .b => (u.1 / 8, u.1 / 2 + u.2 / 16)

/-- The two exact transfer matrices on the invariant contracting branch. -/
noncomputable def switchingTransfer (motif : SwitchingMotif) : SwitchingTrace →ₗ[ℝ] SwitchingTrace where
  toFun := transferCoordinates motif
  map_add' u v := by
    cases motif <;> apply Prod.ext <;> dsimp [transferCoordinates] <;> ring
  map_smul' a u := by
    rcases u with ⟨u₁, u₂⟩
    cases motif <;> apply Prod.ext <;> simp [transferCoordinates, smul_eq_mul] <;> ring

def switchingDot (u v : SwitchingTrace) : ℝ := u.1 * v.1 + u.2 * v.2

def switchingNormSq (u : SwitchingTrace) : ℝ := switchingDot u u

private theorem norm_sq_nonneg (u : SwitchingTrace) : 0 ≤ switchingNormSq u := by
  unfold switchingNormSq switchingDot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem norm_sq_pos {u : SwitchingTrace} (nonzero : u ≠ 0) : 0 < switchingNormSq u := by
  rcases u with ⟨a, b⟩
  by_contra! nonpos
  change a * a + b * b ≤ 0 at nonpos
  have a_zero : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have b_zero : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact nonzero (Prod.ext a_zero b_zero)

private noncomputable def switchingConormals (motif : SwitchingMotif)
    (uv : SwitchingTrace × SwitchingTrace) : SwitchingTrace × SwitchingTrace :=
  let (u, v) := uv
  let Tu := switchingTransfer motif u
  (u + (2 : ℝ) • switchingTransfer motif.transpose (Tu - v), v - (2 : ℝ) • Tu)

/-- The exact block matrix `[I + 2 TᵀT, -2 Tᵀ; -2 T, I]`. -/
noncomputable def switchingSchur (motif : SwitchingMotif) :
    (SwitchingTrace × SwitchingTrace) →ₗ[ℝ] (SwitchingTrace × SwitchingTrace) where
  toFun := switchingConormals motif
  map_add' x y := by
    rcases x with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
    rcases y with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    cases motif <;> apply Prod.ext <;> apply Prod.ext <;>
      simp [switchingConormals, switchingTransfer, transferCoordinates, SwitchingMotif.transpose,
        smul_eq_mul] <;> ring
  map_smul' a x := by
    rcases x with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
    cases motif <;> apply Prod.ext <;> apply Prod.ext <;>
      simp [switchingConormals, switchingTransfer, transferCoordinates, SwitchingMotif.transpose,
        smul_eq_mul] <;> ring

def switchingBoundaryDot (x y : SwitchingTrace × SwitchingTrace) : ℝ :=
  switchingDot x.1 y.1 + switchingDot x.2 y.2

theorem switching_schur_symmetric (motif : SwitchingMotif) (x y : SwitchingTrace × SwitchingTrace) :
    switchingBoundaryDot x (switchingSchur motif y) =
      switchingBoundaryDot y (switchingSchur motif x) := by
  cases motif <;>
    simp [switchingBoundaryDot, switchingDot, switchingSchur, switchingConormals, switchingTransfer,
      transferCoordinates, SwitchingMotif.transpose, smul_eq_mul] <;> ring

private theorem transfer_norm_le (motif : SwitchingMotif) (u : SwitchingTrace) :
    switchingNormSq (switchingTransfer motif u) ≤ (69 / 256 : ℝ) * switchingNormSq u := by
  cases motif with
  | a =>
    change (u.1 / 8 + u.2 / 2) * (u.1 / 8 + u.2 / 2) + (u.2 / 16) * (u.2 / 16) ≤
      (69 / 256) * (u.1 * u.1 + u.2 * u.2)
    nlinarith [sq_nonneg (u.1 / 2 - u.2 / 8), sq_nonneg (u.1 / 16)]
  | b =>
    change (u.1 / 8) * (u.1 / 8) + (u.1 / 2 + u.2 / 16) * (u.1 / 2 + u.2 / 16) ≤
      (69 / 256) * (u.1 * u.1 + u.2 * u.2)
    nlinarith [sq_nonneg (u.1 / 16 - u.2 / 2), sq_nonneg (u.2 / 8)]

theorem switching_schur_energy (motif : SwitchingMotif) (u v : SwitchingTrace) :
    switchingBoundaryDot (u, v) (switchingSchur motif (u, v)) =
      switchingNormSq (v - (2 : ℝ) • switchingTransfer motif u) + switchingNormSq u -
        2 * switchingNormSq (switchingTransfer motif u) := by
  cases motif <;>
    simp [switchingBoundaryDot, switchingNormSq, switchingDot, switchingSchur, switchingConormals,
      switchingTransfer, transferCoordinates, SwitchingMotif.transpose, smul_eq_mul] <;> ring

theorem switching_schur_pos (motif : SwitchingMotif) (u v : SwitchingTrace)
    (nonzero : (u, v) ≠ 0) :
    0 < switchingBoundaryDot (u, v) (switchingSchur motif (u, v)) := by
  rw [switching_schur_energy]
  by_cases hu : u = 0
  · subst u
    have hv : v ≠ 0 := fun zero => nonzero (by simp [zero])
    simpa [switchingNormSq, switchingDot] using norm_sq_pos hv
  · linarith [norm_sq_nonneg (v - (2 : ℝ) • switchingTransfer motif u), norm_sq_pos hu,
      transfer_norm_le motif u]

/-- The complete relation of the abstract block has only the Schur conormal
equations, with zero mean map. It uses the same propagation signs as `condensed`. -/
noncomputable def switchingRelation (motif : SwitchingMotif) :
    Submodule ℝ (State SwitchingTrace × State SwitchingTrace) :=
  condensed (0 : (SwitchingTrace × SwitchingTrace) →ₗ[ℝ] ℝ) (switchingSchur motif)

/-- Interface states on this branch have propagation conormal `-u`. -/
def switchingState (u : SwitchingTrace) : State SwitchingTrace := (u, -u)

theorem switching_schur_branch (motif : SwitchingMotif) (u : SwitchingTrace) :
    switchingSchur motif (u, switchingTransfer motif u) = (u, -switchingTransfer motif u) := by
  change (u + (2 : ℝ) • switchingTransfer motif.transpose (switchingTransfer motif u -
    switchingTransfer motif u), switchingTransfer motif u - (2 : ℝ) • switchingTransfer motif u) = _
  rw [sub_self, map_zero, smul_zero, add_zero, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

theorem switching_branch_step (motif : SwitchingMotif) (u : SwitchingTrace) :
    (switchingState u, switchingState (switchingTransfer motif u)) ∈ switchingRelation motif := by
  rw [switchingRelation, mem_condensed]
  simp [switchingState, switching_schur_branch]

/-- The conormal equations in the sum and difference of each state. -/
theorem switching_relation_coordinates (motif : SwitchingMotif) (u j v k : SwitchingTrace) :
    ((u, j), (v, k)) ∈ switchingRelation motif ↔
      u + j = switchingTransfer motif.transpose (v + k) ∧
      v - k = (2 : ℝ) • switchingTransfer motif u := by
  let Tu := switchingTransfer motif u
  let Tt := switchingTransfer motif.transpose
  have sum : v + (v - (2 : ℝ) • Tu) = -((2 : ℝ) • (Tu - v)) := by
    simp only [smul_sub, two_smul]
    abel
  rw [switchingRelation, mem_condensed]
  change (0 = (0 : ℝ) ∧ (u + (2 : ℝ) • Tt (Tu - v), v - (2 : ℝ) • Tu) = (-j, k)) ↔
    u + j = Tt (v + k) ∧ v - k = (2 : ℝ) • Tu
  simp only [true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨inner, outer⟩
    rw [← outer, sum, map_neg, map_smul]
    constructor
    · calc
        u + j = (u + (2 : ℝ) • Tt (Tu - v)) + j - (2 : ℝ) • Tt (Tu - v) := by abel
        _ = _ := by rw [inner, neg_add_cancel, zero_sub]
    · abel
  · rintro ⟨conormal_sum, conormal_sub⟩
    have outer : v - (2 : ℝ) • Tu = k := by rw [← conormal_sub]; abel
    rw [← outer, sum, map_neg, map_smul] at conormal_sum
    refine ⟨?_, outer⟩
    calc
      u + (2 : ℝ) • Tt (Tu - v) = (u + j) - j + (2 : ℝ) • Tt (Tu - v) := by abel
      _ = -j := by rw [conormal_sum]; abel

private noncomputable def transferInverse (motif : SwitchingMotif)
    (u : SwitchingTrace) : SwitchingTrace :=
  match motif with
  | .a => (8 * u.1 - 64 * u.2, 16 * u.2)
  | .b => (8 * u.1, 16 * u.2 - 64 * u.1)

theorem switching_transfer_bijective (motif : SwitchingMotif) :
    Function.Bijective (switchingTransfer motif) := by
  have left : Function.LeftInverse (transferInverse motif) (switchingTransfer motif) := by
    intro x
    cases motif <;> apply Prod.ext <;>
      dsimp [transferInverse, switchingTransfer, transferCoordinates] <;> ring
  have right : Function.RightInverse (transferInverse motif) (switchingTransfer motif) := by
    intro x
    cases motif <;> apply Prod.ext <;>
      dsimp [transferInverse, switchingTransfer, transferCoordinates] <;> ring
  exact ⟨left.injective, right.surjective⟩

/-- The full abstract conormal relation is a bijective graph on four real
coordinates, including directions outside the contracting branch. -/
theorem switching_complete_bijective (motif : SwitchingMotif) :
    (∀ x, ∃! y, (x, y) ∈ switchingRelation motif) ∧
      (∀ y, ∃! x, (x, y) ∈ switchingRelation motif) := by
  have transfer := switching_transfer_bijective motif
  have transpose := switching_transfer_bijective motif.transpose
  constructor
  · rintro ⟨u, j⟩
    let Tu := switchingTransfer motif u
    obtain ⟨q, hq⟩ := transpose.2 (u + j)
    let half := (1 / 2 : ℝ) • q
    have halves : half + half = q := by
      dsimp only [half]
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    refine ⟨(Tu + half, half - Tu), ?_, ?_⟩
    · change ((u, j), (Tu + half, half - Tu)) ∈ switchingRelation motif
      rw [switching_relation_coordinates, show Tu + half + (half - Tu) = q by rw [← halves]; abel]
      exact ⟨hq.symm, by rw [two_smul]; abel⟩
    · rintro ⟨v, k⟩ related
      obtain ⟨match_conormal, difference⟩ := (switching_relation_coordinates motif u j v k).mp related
      have sum : v + k = q := transpose.1 (match_conormal.symm.trans hq.symm)
      change v - k = (2 : ℝ) • Tu at difference
      have first_sum := congrArg Prod.fst sum
      have second_sum := congrArg Prod.snd sum
      have first_diff := congrArg Prod.fst difference
      have second_diff := congrArg Prod.snd difference
      apply Prod.ext <;> apply Prod.ext <;>
        simp [half, smul_eq_mul] at first_sum second_sum first_diff second_diff ⊢ <;> linarith
  · rintro ⟨v, k⟩
    obtain ⟨u, hu⟩ := transfer.2 ((1 / 2 : ℝ) • (v - k))
    have difference : v - k = (2 : ℝ) • switchingTransfer motif u := by
      rw [hu, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    let q := switchingTransfer motif.transpose (v + k)
    refine ⟨(u, q - u), ?_, ?_⟩
    · change ((u, q - u), (v, k)) ∈ switchingRelation motif
      rw [switching_relation_coordinates]
      exact ⟨by abel, difference⟩
    · rintro ⟨u', j'⟩ related
      obtain ⟨sum, difference'⟩ := (switching_relation_coordinates motif u' j' v k).mp related
      have eq : switchingTransfer motif u' = switchingTransfer motif u :=
        smul_right_injective SwitchingTrace (by norm_num : (2 : ℝ) ≠ 0)
          (difference'.symm.trans difference)
      have u_eq : u' = u := transfer.1 eq
      apply Prod.ext u_eq
      rw [u_eq] at sum
      calc
        j' = (u + j') - u := by abel
        _ = q - u := by rw [sum]

/-- The two exact roots on the contracting branch are realized for each motif. -/
theorem switching_transfer_eigenvalues (motif : SwitchingMotif) (rate : ℝ) :
    (∃ u : SwitchingTrace, u ≠ 0 ∧ switchingTransfer motif u = rate • u) ↔
      rate = 1 / 8 ∨ rate = 1 / 16 := by
  constructor
  · rintro ⟨⟨x, y⟩, nonzero, eigen⟩
    by_contra! neither
    have first := congrArg Prod.fst eigen
    have second := congrArg Prod.snd eigen
    have eighth : (1 / 8 : ℝ) - rate ≠ 0 := sub_ne_zero.mpr neither.1.symm
    have sixteenth : (1 / 16 : ℝ) - rate ≠ 0 := sub_ne_zero.mpr neither.2.symm
    cases motif with
    | a =>
      change x / 8 + y / 2 = rate * x at first
      change y / 16 = rate * y at second
      have hy := (mul_eq_zero.mp (show ((1 / 16 : ℝ) - rate) * y = 0 by linarith)).resolve_left sixteenth
      rw [hy] at first
      have hx := (mul_eq_zero.mp (show ((1 / 8 : ℝ) - rate) * x = 0 by linarith)).resolve_left eighth
      exact nonzero (Prod.ext hx hy)
    | b =>
      change x / 8 = rate * x at first
      change x / 2 + y / 16 = rate * y at second
      have hx := (mul_eq_zero.mp (show ((1 / 8 : ℝ) - rate) * x = 0 by linarith)).resolve_left eighth
      rw [hx] at second
      have hy := (mul_eq_zero.mp (show ((1 / 16 : ℝ) - rate) * y = 0 by linarith)).resolve_left sixteenth
      exact nonzero (Prod.ext hx hy)
  · rintro (rfl | rfl)
    · cases motif with
      | a => exact ⟨(1, 0), by norm_num,
          by norm_num [switchingTransfer, transferCoordinates, smul_eq_mul]⟩
      | b => exact ⟨(1, 8), by norm_num,
          by norm_num [switchingTransfer, transferCoordinates, smul_eq_mul]⟩
    · cases motif with
      | a => exact ⟨(-8, 1), by norm_num,
          by norm_num [switchingTransfer, transferCoordinates, smul_eq_mul]⟩
      | b => exact ⟨(0, 1), by norm_num,
          by norm_num [switchingTransfer, transferCoordinates, smul_eq_mul]⟩

private theorem norm_sq_smul (rate : ℝ) (u : SwitchingTrace) :
    switchingNormSq (rate • u) = rate ^ 2 * switchingNormSq u := by
  simp [switchingNormSq, switchingDot, smul_eq_mul]
  ring

/-- Every contracting real mode of either full relation lies on the displayed
branch and is strictly below the dilation-two amplitude threshold `1/4`. -/
theorem switching_stable_mode (motif : SwitchingMotif) (rate : ℝ) (u j : SwitchingTrace)
    (nonzero : (u, j) ≠ 0) (contracting : |rate| < 1)
    (mode : ((u, j), rate • ((u, j) : State SwitchingTrace)) ∈ switchingRelation motif) :
    j = -u ∧ (rate = 1 / 8 ∨ rate = 1 / 16) ∧ |rate| < 1 / 4 := by
  change ((u, j), (rate • u, rate • j)) ∈ switchingRelation motif at mode
  obtain ⟨sum, difference⟩ := (switching_relation_coordinates motif u j (rate • u) (rate • j)).mp mode
  have q_zero : u + j = 0 := by
    by_contra q_nonzero
    have estimate := transfer_norm_le motif.transpose (rate • (u + j))
    rw [smul_add, ← sum, ← smul_add, norm_sq_smul] at estimate
    have rate_sq : rate ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using pow_le_pow_left₀ (abs_nonneg _) contracting.le 2
    have bound := mul_le_of_le_one_left (norm_sq_nonneg (u + j)) rate_sq
    linarith [norm_sq_pos q_nonzero]
  have impedance : j = -u := eq_neg_of_add_eq_zero_right q_zero
  rw [impedance, smul_neg, sub_neg_eq_add, ← two_smul ℝ] at difference
  have eigen : switchingTransfer motif u = rate • u :=
    smul_right_injective SwitchingTrace (by norm_num : (2 : ℝ) ≠ 0) difference.symm
  have trace_nonzero : u ≠ 0 := fun zero => nonzero (by simp [impedance, zero])
  have exact_rate := (switching_transfer_eigenvalues motif rate).mp ⟨u, trace_nonzero, eigen⟩
  refine ⟨impedance, exact_rate, ?_⟩
  rcases exact_rate with rfl | rfl <;> norm_num

theorem switching_stable_eigenvalues (motif : SwitchingMotif) (rate : ℝ) (contracting : |rate| < 1) :
    (∃ x : State SwitchingTrace, x ≠ 0 ∧ (x, rate • x) ∈ switchingRelation motif) ↔
      rate = 1 / 8 ∨ rate = 1 / 16 := by
  constructor
  · rintro ⟨⟨u, j⟩, nonzero, mode⟩
    exact (switching_stable_mode motif rate u j nonzero contracting mode).2.1
  · intro roots
    obtain ⟨u, nonzero, eigen⟩ := (switching_transfer_eigenvalues motif rate).mpr roots
    refine ⟨switchingState u, fun zero => nonzero (congrArg Prod.fst zero), ?_⟩
    have step := switching_branch_step motif u
    rw [eigen] at step
    change (switchingState u, (rate • u, rate • (-u))) ∈ switchingRelation motif
    rw [smul_neg]
    exact step

def alternatingMotif (n : ℕ) : SwitchingMotif := if n % 2 = 0 then .a else .b

def sourceTrace : SwitchingTrace := (0, 1)

noncomputable def alternatingTrace : ℕ → SwitchingTrace
  | 0 => sourceTrace
  | n + 1 => switchingTransfer (alternatingMotif n) (alternatingTrace n)

theorem alternating_step (n : ℕ) :
    (switchingState (alternatingTrace n), switchingState (alternatingTrace (n + 1))) ∈
      switchingRelation (alternatingMotif n) :=
  switching_branch_step _ _

def sourceConormal (u : SwitchingTrace) : SwitchingTrace := u - (2 : ℝ) • sourceTrace

/-- The fixed affine source and the identity exterior law match the full
propagation state at both endpoints, with a passive exterior at every length. -/
theorem alternating_caps (n : ℕ) :
    sourceConormal (alternatingTrace 0) - (switchingState (alternatingTrace 0)).2 = 0 ∧
      (switchingState (alternatingTrace n)).2 + alternatingTrace n = 0 ∧
      0 ≤ switchingDot (alternatingTrace n) (alternatingTrace n) := by
  refine ⟨?_, neg_add_cancel _, norm_sq_nonneg _⟩
  simp [sourceConormal, alternatingTrace, switchingState, two_smul]

theorem alternating_block_energy (n : ℕ) :
    switchingBoundaryDot (alternatingTrace n, alternatingTrace (n + 1))
        (switchingSchur (alternatingMotif n) (alternatingTrace n, alternatingTrace (n + 1))) =
      switchingNormSq (alternatingTrace n) - switchingNormSq (alternatingTrace (n + 1)) := by
  have conormals := switching_schur_branch (alternatingMotif n) (alternatingTrace n)
  change switchingSchur (alternatingMotif n) (alternatingTrace n, alternatingTrace (n + 1)) =
    (alternatingTrace n, -alternatingTrace (n + 1)) at conormals
  rw [conormals]
  simp [switchingBoundaryDot, switchingNormSq, switchingDot]
  ring

open scoped BigOperators in
/-- The block energies and the passive exterior energy sum to the input work. -/
theorem alternating_energy (n : ℕ) :
    (∑ j ∈ Finset.range n, switchingBoundaryDot (alternatingTrace j, alternatingTrace (j + 1))
      (switchingSchur (alternatingMotif j) (alternatingTrace j, alternatingTrace (j + 1)))) +
      switchingNormSq (alternatingTrace n) = 1 := by
  induction n with
  | zero => norm_num [alternatingTrace, sourceTrace, switchingNormSq, switchingDot]
  | succ n ih =>
    rw [Finset.sum_range_succ, alternating_block_energy]
    linarith

/-- The local dilation-two work loss already fails for the stable A-step
from the source, even though both its stable roots are below the threshold. -/
theorem switching_A_work_defect :
    switchingNormSq (switchingTransfer .a sourceTrace) - switchingNormSq sourceTrace / 16 = 49 / 256 := by
  norm_num [switchingNormSq, switchingDot, switchingTransfer, transferCoordinates, sourceTrace]

theorem switching_return (u : SwitchingTrace) :
    switchingTransfer .b (switchingTransfer .a u) =
      ((4 * u.1 + 16 * u.2) / 256, (16 * u.1 + 65 * u.2) / 256) := by
  apply Prod.ext <;> dsimp [switchingTransfer, transferCoordinates] <;> ring

theorem alternating_return (k : ℕ) :
    alternatingTrace (2 * (k + 1)) =
      switchingTransfer .b (switchingTransfer .a (alternatingTrace (2 * k))) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, alternatingTrace, alternatingTrace]
  simp [alternatingMotif, show (2 * k) % 2 = 0 by omega]

/-- The fixed signed observer is the second-coordinate row. -/
noncomputable def alternatingObservation (n : ℕ) : ℝ := (alternatingTrace n).2

private theorem alternating_even_bound (k : ℕ) :
    0 ≤ (alternatingTrace (2 * k)).1 ∧ (65 / 256 : ℝ) ^ k ≤ alternatingObservation (2 * k) := by
  induction k with
  | zero => norm_num [alternatingObservation, alternatingTrace, sourceTrace]
  | succ k ih =>
    obtain ⟨first_nonneg, second_bound⟩ := ih
    change (65 / 256 : ℝ) ^ k ≤ (alternatingTrace (2 * k)).2 at second_bound
    have second_nonneg : 0 ≤ (alternatingTrace (2 * k)).2 := (by positivity :
      0 ≤ (65 / 256 : ℝ) ^ k).trans second_bound
    rw [alternatingObservation, alternating_return, switching_return, pow_succ]
    constructor <;> dsimp <;> linarith

theorem alternating_signed_lower (k : ℕ) :
    (65 / 256 : ℝ) ^ k ≤ alternatingObservation (2 * k) := (alternating_even_bound k).2

theorem alternating_odd_observation (k : ℕ) :
    alternatingObservation (2 * k + 1) = alternatingObservation (2 * k) / 16 := by
  unfold alternatingObservation
  rw [alternatingTrace, show alternatingMotif (2 * k) = .a by
    simp [alternatingMotif, show (2 * k) % 2 = 0 by omega]]
  rfl

theorem alternating_signed_pos (n : ℕ) : 0 < alternatingObservation n := by
  have even_pos (k : ℕ) : 0 < alternatingObservation (2 * k) :=
    (by positivity : 0 < (65 / 256 : ℝ) ^ k).trans_le (alternating_signed_lower k)
  have parity : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases parity with pos | pos
  · exact pos ▸ even_pos (n / 2)
  · rw [pos, alternating_odd_observation]
    exact div_pos (even_pos _) (by norm_num)

noncomputable def alternatingScale (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem alternating_scale_pos (n : ℕ) : 0 < alternatingScale n := by
  unfold alternatingScale
  positivity

theorem alternating_quartic_ratio_lower (k : ℕ) :
    (65 / 16 : ℝ) ^ (2 * k) ≤ alternatingObservation (2 * k) ^ 2 / alternatingScale (2 * k) ^ 4 := by
  have scale_sq : alternatingScale (2 * k) ^ 2 = (1 / 16 : ℝ) ^ k := by
    rw [alternatingScale, ← pow_mul, show 2 * k * 2 = 4 * k by omega, pow_mul]
    norm_num
  have normalized :
      (65 / 16 : ℝ) ^ k ≤ alternatingObservation (2 * k) / alternatingScale (2 * k) ^ 2 := by
    apply (le_div_iff₀ (pow_pos (alternating_scale_pos _) _)).mpr
    rw [scale_sq, ← mul_pow]
    norm_num
    exact alternating_signed_lower k
  calc
    (65 / 16 : ℝ) ^ (2 * k) = ((65 / 16 : ℝ) ^ k) ^ 2 := by rw [Nat.mul_comm 2 k, pow_mul]
    _ ≤ (alternatingObservation (2 * k) / alternatingScale (2 * k) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) normalized _
    _ = alternatingObservation (2 * k) ^ 2 / alternatingScale (2 * k) ^ 4 := by
      rw [div_pow, ← pow_mul]

theorem alternating_quartic_ratio_odd (k : ℕ) :
    alternatingObservation (2 * k + 1) ^ 2 / alternatingScale (2 * k + 1) ^ 4 =
      alternatingObservation (2 * k) ^ 2 / alternatingScale (2 * k) ^ 4 / 16 := by
  have scale : alternatingScale (2 * k + 1) = alternatingScale (2 * k) / 2 := by
    simp [alternatingScale, pow_succ, div_eq_mul_inv]
  rw [alternating_odd_observation, scale]
  field_simp [(alternating_scale_pos (2 * k)).ne']
  ring

/-- The alternating abstract capped chain has no uniform quartic bound for
its fixed signed observer at dilation two. -/
theorem alternating_no_uniform_quartic :
    ¬ ∃ C : ℝ, ∀ n : ℕ, alternatingObservation n ^ 2 ≤ C * alternatingScale n ^ 4 := by
  rintro ⟨C, bound⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < (65 / 16) ^ 2 by norm_num)
  rw [← pow_mul] at hk
  have ratio_le := (div_le_iff₀ (pow_pos (alternating_scale_pos _) _)).mpr (bound (2 * k))
  exact (not_lt_of_ge ((alternating_quartic_ratio_lower k).trans ratio_le)) hk

end AbstractSwitching

section IncompleteStationarity

private def midpointSum (u : ℝ × ℝ × ℝ) : ℝ := u.1 + u.2.1 + u.2.2

private def triangleWork (u v : ℝ × ℝ × ℝ) : ℝ :=
  (u.1 - u.2.1) * (v.1 - v.2.1) + (u.2.1 - u.2.2) * (v.2.1 - v.2.2) +
    (u.2.2 - u.1) * (v.2.2 - v.1)

/-- In this local algebraic control the first two positions are internal and
the third is outgoing. The stiffness annihilates every internal test with
zero mean, but the cutoff test has mean sum `-1` and includes internal work `3`. -/
theorem mean_zero_stationarity_cutoff_control :
    let u : ℝ × ℝ × ℝ := (1, 1, -2)
    let eta : ℝ × ℝ × ℝ := (0, 1, 1)
    let test := (eta.1 * u.1, eta.2.1 * u.2.1, eta.2.2 * u.2.2)
    midpointSum u = 0 ∧
      (∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 → midpointSum w = 0 → triangleWork u w = 0) ∧
      midpointSum test = -1 ∧ triangleWork u test = 15 ∧ triangleWork u (0, 0, test.2.2) = 12 := by
  norm_num [midpointSum, triangleWork]
  intro w outer mean_zero
  linarith

end IncompleteStationarity

end Max.RemeshingWhitneyCollarObstructions

/-- info: 'Max.RemeshingWhitneyCollarObstructions.resolved_source_refusal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.resolved_source_refusal

/-- info: 'Max.RemeshingWhitneyCollarObstructions.switching_schur_symmetric' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.switching_schur_symmetric

/-- info: 'Max.RemeshingWhitneyCollarObstructions.switching_schur_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.switching_schur_pos

/-- info: 'Max.RemeshingWhitneyCollarObstructions.switching_complete_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.switching_complete_bijective

/-- info: 'Max.RemeshingWhitneyCollarObstructions.switching_stable_eigenvalues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.switching_stable_eigenvalues

/-- info: 'Max.RemeshingWhitneyCollarObstructions.alternating_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.alternating_step

/-- info: 'Max.RemeshingWhitneyCollarObstructions.alternating_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.alternating_caps

/-- info: 'Max.RemeshingWhitneyCollarObstructions.alternating_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.alternating_energy

/-- info: 'Max.RemeshingWhitneyCollarObstructions.alternating_no_uniform_quartic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.alternating_no_uniform_quartic

/-- info: 'Max.RemeshingWhitneyCollarObstructions.mean_zero_stationarity_cutoff_control' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyCollarObstructions.mean_zero_stationarity_cutoff_control
