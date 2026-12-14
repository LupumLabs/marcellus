import Max.Heat.SteadyDriveResponse
import Mathlib.Tactic.Linarith

/-!
# Candidate heat and work enclosures

A supplied current that balances every free cell row and any trial potential bound the
squared resistance error by the hypercircle gap. One balanced adjoint per signed
observable then encloses its exact steady value. Heat uses the face offset `h`, the
motional voltage plus the electrode drop. No basis, spectrum or target solve is used.
-/

namespace Max.CandidateHeat

open Max.CurrentCertificate (Circuit finiteSum)
open Max.SteadyDriveResponse (Balanced driveWork)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) : finiteSum f = ∑ i, f i :=
  List.sum_ofFn

private theorem conductance_ne_zero (e : Fin faces) : c.conductance e ≠ 0 :=
  ne_of_gt (c.conductance_pos e)

/-- Primal constitutive residual `R j − h − Aᵀ u` on one face, in volts. -/
def residual (j : Fin faces → Rat) (u : Fin cells → Rat) (e : Fin faces) : Rat :=
  j e / c.conductance e - c.offset e - c.gradient u e

/-- Adjoint residual `R a − w − Aᵀ ψ` for a fixed voltage row `w`, in volts. -/
def adjointResidual (w a : Fin faces → Rat) (ψ : Fin cells → Rat) (e : Fin faces) : Rat :=
  a e / c.conductance e - w e - c.gradient ψ e

/-- Inverse-resistance energy `Σ g x²` of a face voltage, in watts. -/
def dualEnergy (x : Fin faces → Rat) : Rat :=
  finiteSum (fun e => c.conductance e * x e ^ 2)

/-- Adjoint correction `aᵀ(R j − h)` of a candidate current, in watts. -/
def correction (a j : Fin faces → Rat) : Rat :=
  finiteSum (fun e => a e * (j e / c.conductance e - c.offset e))

/-- Steady objective `H(j)/2 − hᵀ j`, in watts. -/
def objective (j : Fin faces → Rat) : Rat := c.heat j / 2 - driveWork c.offset j

/-- The physically defined steady work of a fixed voltage row. -/
def IsSteadyWork (w : Fin faces → Rat) (W : Rat) : Prop :=
  ∃ p : Fin cells → Rat, c.Steady p ∧ driveWork w (c.replay p) = W

theorem isSteadyWork_unique {w : Fin faces → Rat} {W V : Rat} (hW : IsSteadyWork c w W)
    (hV : IsSteadyWork c w V) : W = V := by
  obtain ⟨p, hp, rfl⟩ := hW
  obtain ⟨q, hq, rfl⟩ := hV
  rw [c.steadyReplay_eq hp hq]

/-- A current feasible on every free row fixes a unique steady current. -/
theorem steadyCurrent_existsUnique {j : Fin faces → Rat} (hj : c.Feasible j) :
    ∃! i : Fin faces → Rat, ∃ p : Fin cells → Rat, c.Steady p ∧ c.replay p = i := by
  obtain ⟨p, hp⟩ := c.steady_exists_of_feasible hj
  refine ⟨c.replay p, ⟨p, hp, rfl⟩, ?_⟩
  rintro i ⟨q, hq, rfl⟩
  exact c.steadyReplay_eq hq hp

theorem driveWork_sub (w f g : Fin faces → Rat) :
    driveWork w (f - g) = driveWork w f - driveWork w g := by
  simp only [driveWork, finiteSum_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dualEnergy_nonneg (x : Fin faces → Rat) : 0 ≤ dualEnergy c x := by
  simp only [dualEnergy, finiteSum_eq_sum]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (le_of_lt (c.conductance_pos e)) (sq_nonneg _)

/-- The zero current is a balanced adjoint. It yields the energy-only enclosure. -/
theorem balanced_zero : Balanced c 0 := by
  intro v
  simp [Circuit.outflow, finiteSum_eq_sum]

/-- The squared residual in the inverse resistance metric is the hypercircle gap. -/
theorem dualEnergy_residual_eq_gap (j : Fin faces → Rat) (u : Fin cells → Rat) :
    dualEnergy c (residual c j u) = c.gap u j := by
  unfold dualEnergy Circuit.gap Circuit.heat
  apply congrArg finiteSum
  funext e
  have hg := conductance_ne_zero c e
  simp only [residual, Circuit.faceHeat, Circuit.replay]
  field_simp
  ring

/-- Resistance pairing of a constitutive replay with any current. -/
theorem weightedInner_replay (p : Fin cells → Rat) (f : Fin faces → Rat) :
    c.weightedInner (c.replay p) f =
      finiteSum (fun v => p v * c.outflow f v) + driveWork c.offset f := by
  rw [← c.green p f]
  simp only [Circuit.weightedInner, Circuit.replay, driveWork, finiteSum_eq_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hg := conductance_ne_zero c e
  field_simp

/-- The correction pairs the adjoint with the error from any replay, plus the potential
paired with the adjoint outflow. -/
theorem correction_eq (a j : Fin faces → Rat) (p : Fin cells → Rat) :
    correction c a j =
      c.weightedInner a (j - c.replay p) + finiteSum (fun v => p v * c.outflow a v) := by
  rw [← c.green p a]
  simp only [correction, Circuit.weightedInner, Circuit.replay, Pi.sub_apply, finiteSum_eq_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hg := conductance_ne_zero c e
  field_simp
  ring

/-- For a balanced adjoint the correction is `aᵀ r` for the residual of every potential. -/
theorem correction_eq_residual_pair {a : Fin faces → Rat} (ha : Balanced c a)
    (j : Fin faces → Rat) (u : Fin cells → Rat) :
    correction c a j = finiteSum (fun e => a e * residual c j u e) := by
  have hGreen := c.green u a
  have hZero : finiteSum (fun v => u v * c.outflow a v) = 0 := by
    simp only [show ∀ v, c.outflow a v = 0 from ha, mul_zero, finiteSum_eq_sum,
      Finset.sum_const_zero]
  rw [hZero] at hGreen
  have hSplit : finiteSum (fun e => a e * residual c j u e) =
      correction c a j - finiteSum (fun e => c.gradient u e * a e) := by
    simp only [residual, correction, finiteSum_eq_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hSplit, hGreen, sub_zero]

/-- A feasible candidate minus a steady replay has zero outflow on every free row. -/
theorem error_balanced {p : Fin cells → Rat} (hp : c.Steady p) {j : Fin faces → Rat}
    (hj : c.Feasible j) : Balanced c (j - c.replay p) := by
  intro v
  rw [c.outflow_sub_current, Pi.sub_apply, hj v, hp v, sub_self]

/-- Heat identity `H(j) − H(i) = eᵀ R e + 2 hᵀ e` for `e = j − i`. -/
theorem heat_sub_steady {p : Fin cells → Rat} (hp : c.Steady p) {j : Fin faces → Rat}
    (hj : c.Feasible j) :
    c.heat j - c.heat (c.replay p) =
      c.heat (j - c.replay p) + 2 * driveWork c.offset (j - c.replay p) := by
  have hBal := error_balanced c hp hj
  have hPair : c.weightedInner (c.replay p) (j - c.replay p) =
      driveWork c.offset (j - c.replay p) := by
    rw [weightedInner_replay]
    simp only [show ∀ v, c.outflow (j - c.replay p) v = 0 from hBal, mul_zero,
      finiteSum_eq_sum, Finset.sum_const_zero, zero_add]
  have hSum : c.replay p + (j - c.replay p) = j := by
    funext e
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h := c.heat_add_current (c.replay p) (j - c.replay p)
  rw [hSum, hPair] at h
  rw [h]
  ring

/-- Objective identity `F(j) − F(i) = ½ eᵀ R e` for `e = j − i`. -/
theorem objective_sub_steady {p : Fin cells → Rat} (hp : c.Steady p) {j : Fin faces → Rat}
    (hj : c.Feasible j) :
    objective c j - objective c (c.replay p) = c.heat (j - c.replay p) / 2 := by
  have h := heat_sub_steady c hp hj
  have hw := driveWork_sub c.offset j (c.replay p)
  unfold objective
  linarith

/-- The gap of any potential bounds the squared resistance error of a feasible current. -/
theorem error_heat_le_gap {p : Fin cells → Rat} (hp : c.Steady p) {j : Fin faces → Rat}
    (hj : c.Feasible j) (u : Fin cells → Rat) : c.heat (j - c.replay p) ≤ c.gap u j := by
  rw [c.hypercircle (p := u) hp hj]
  have hSelf : c.gap p j = c.heat (j - c.replay p) := by
    have hNeg : (fun e => c.replay p e - j e) = fun e => -((j - c.replay p) e) := by
      funext e
      simp only [Pi.sub_apply, neg_sub]
    unfold Circuit.gap
    rw [hNeg, c.heat_neg_current]
  have hErr := c.heat_nonneg (fun e => c.replay u e - c.replay p e)
  unfold Circuit.currentErrorSq
  linarith

/-- Exact signed adjoint identity `wᵀ i = wᵀ j − aᵀ(R j − h) + tᵀ e`. -/
theorem probe_eq {p : Fin cells → Rat} (hp : c.Steady p) {j a : Fin faces → Rat}
    (hj : c.Feasible j) (ha : Balanced c a) (w : Fin faces → Rat) (ψ : Fin cells → Rat) :
    driveWork w (c.replay p) = driveWork w j - correction c a j +
      driveWork (adjointResidual c w a ψ) (j - c.replay p) := by
  have hBal := error_balanced c hp hj
  have hCorr := correction_eq c a j p
  have hA : finiteSum (fun v => p v * c.outflow a v) = 0 := by
    simp only [show ∀ v, c.outflow a v = 0 from ha, mul_zero, finiteSum_eq_sum,
      Finset.sum_const_zero]
  have hGreen := c.green ψ (j - c.replay p)
  have hE : finiteSum (fun v => ψ v * c.outflow (j - c.replay p) v) = 0 := by
    simp only [show ∀ v, c.outflow (j - c.replay p) v = 0 from hBal, mul_zero,
      finiteSum_eq_sum, Finset.sum_const_zero]
  have hw := driveWork_sub w j (c.replay p)
  have hSplit : driveWork (adjointResidual c w a ψ) (j - c.replay p) =
      c.weightedInner a (j - c.replay p) - driveWork w (j - c.replay p) -
        finiteSum (fun e => c.gradient ψ e * (j - c.replay p) e) := by
    simp only [driveWork, adjointResidual, Circuit.weightedInner, finiteSum_eq_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  linarith

/-- Inverse-resistance Cauchy–Schwarz for a face voltage paired with a current. -/
theorem driveWork_sq_le (x f : Fin faces → Rat) :
    driveWork x f ^ 2 ≤ dualEnergy c x * c.heat f := by
  have h := c.weightedInner_sq_le_heat_mul (fun e => c.conductance e * x e) f
  have hw : c.weightedInner (fun e => c.conductance e * x e) f = driveWork x f := by
    unfold Circuit.weightedInner driveWork
    apply congrArg finiteSum
    funext e
    have hg := conductance_ne_zero c e
    field_simp
  have hh : c.heat (fun e => c.conductance e * x e) = dualEnergy c x := by
    unfold Circuit.heat dualEnergy
    apply congrArg finiteSum
    funext e
    have hg := conductance_ne_zero c e
    simp only [Circuit.faceHeat]
    field_simp
  rwa [hw, hh] at h

private theorem radius_bound {x Z E μ err : Rat} (hx : x ^ 2 ≤ Z * err) (hErr : err ≤ E) (hZ : 0 ≤ Z) (hEZ : E * Z ≤ μ ^ 2) (hμ : 0 ≤ μ) : -μ ≤ x ∧ x ≤ μ := by
  have hSq : x ^ 2 ≤ μ ^ 2 := by
    calc x ^ 2 ≤ Z * err := hx
      _ ≤ Z * E := mul_le_mul_of_nonneg_left hErr hZ
      _ = E * Z := mul_comm _ _
      _ ≤ μ ^ 2 := hEZ
  exact abs_le_of_sq_le_sq' hSq hμ

/-- The adjoint remainder `tᵀ e` is at most the radius `μ`, given `μ² ≥ E Z`. -/
theorem adjointRemainder_bounds {p : Fin cells → Rat} (hp : c.Steady p)
    {w j a : Fin faces → Rat} {u ψ : Fin cells → Rat} {E Z μ : Rat} (hj : c.Feasible j)
    (hE : c.gap u j ≤ E) (hZ : dualEnergy c (adjointResidual c w a ψ) ≤ Z) (hμ : 0 ≤ μ)
    (hEZ : E * Z ≤ μ ^ 2) :
    -μ ≤ driveWork (adjointResidual c w a ψ) (j - c.replay p) ∧
      driveWork (adjointResidual c w a ψ) (j - c.replay p) ≤ μ := by
  have hSq := (driveWork_sq_le c (adjointResidual c w a ψ) (j - c.replay p)).trans
    (mul_le_mul_of_nonneg_right hZ (c.heat_nonneg _))
  exact radius_bound hSq ((error_heat_le_gap c hp hj u).trans hE)
    ((dualEnergy_nonneg c _).trans hZ) hEZ hμ

/-- Signed probe bounds at a given steady potential. -/
theorem candidateWork_bounds {p : Fin cells → Rat} (hp : c.Steady p) {w j a : Fin faces → Rat}
    {u ψ : Fin cells → Rat} {E Z μ : Rat} (hj : c.Feasible j) (hE : c.gap u j ≤ E)
    (ha : Balanced c a) (hZ : dualEnergy c (adjointResidual c w a ψ) ≤ Z) (hμ : 0 ≤ μ)
    (hEZ : E * Z ≤ μ ^ 2) :
    driveWork w j - correction c a j - μ ≤ driveWork w (c.replay p) ∧
      driveWork w (c.replay p) ≤ driveWork w j - correction c a j + μ := by
  have hEq := probe_eq c hp hj ha w ψ
  obtain ⟨hLo, hHi⟩ := adjointRemainder_bounds c hp hj hE hZ hμ hEZ
  constructor <;> linarith

/-- Heat bounds at a given steady potential, from the drive-row adjoint. -/
theorem candidateHeat_bounds {p : Fin cells → Rat} (hp : c.Steady p) {j a : Fin faces → Rat}
    {u ψ : Fin cells → Rat} {E Z μ : Rat} (hj : c.Feasible j) (hE : c.gap u j ≤ E)
    (ha : Balanced c a) (hZ : dualEnergy c (adjointResidual c c.offset a ψ) ≤ Z) (hμ : 0 ≤ μ)
    (hEZ : E * Z ≤ μ ^ 2) :
    c.heat j - E - 2 * correction c a j - 2 * μ ≤ c.heat (c.replay p) ∧
      c.heat (c.replay p) ≤ c.heat j - 2 * correction c a j + 2 * μ := by
  have hHeat := heat_sub_steady c hp hj
  have hEq := probe_eq c hp hj ha c.offset ψ
  have hw := driveWork_sub c.offset j (c.replay p)
  have hErr := (error_heat_le_gap c hp hj u).trans hE
  have hErr0 := c.heat_nonneg (j - c.replay p)
  obtain ⟨hLo, hHi⟩ := adjointRemainder_bounds c hp hj hE hZ hμ hEZ
  constructor <;> linarith

/-- Candidate heat enclosure. `j` balances every free row including gauge rows, `u` is any
potential, `a` is any current with zero outflow on every free row, and `ψ` is any
multiplier. With `E ≥ gap(u, j)`, `Z ≥ Σ g (R a − h − Aᵀ ψ)²`, `μ ≥ 0` and `μ² ≥ E Z`,
the unique steady heat lies in the closed interval with corrected centre
`H(j) − 2 aᵀ(R j − h)`. -/
theorem candidateHeat_enclosure {j a : Fin faces → Rat} {u ψ : Fin cells → Rat} {E Z μ : Rat}
    (hj : c.Feasible j) (hE : c.gap u j ≤ E) (ha : Balanced c a)
    (hZ : dualEnergy c (adjointResidual c c.offset a ψ) ≤ Z) (hμ : 0 ≤ μ)
    (hEZ : E * Z ≤ μ ^ 2) :
    ∃! H : Rat, c.IsSteadyHeat H ∧
      max 0 (c.heat j - E - 2 * correction c a j - 2 * μ) ≤ H ∧
      H ≤ c.heat j - 2 * correction c a j + 2 * μ := by
  obtain ⟨p, hp⟩ := c.steady_exists_of_feasible hj
  obtain ⟨hLo, hHi⟩ := candidateHeat_bounds c hp hj hE ha hZ hμ hEZ
  have hHeat : c.IsSteadyHeat (c.heat (c.replay p)) := ⟨p, hp, rfl⟩
  exact ⟨_, ⟨hHeat, max_le (c.heat_nonneg _) hLo, hHi⟩,
    fun _ h => c.isSteadyHeat_unique h.1 hHeat⟩

/-- Candidate work enclosure for one fixed voltage row `w`, with its own balanced adjoint
`a`, multiplier `ψ` and `Z ≥ Σ g (R a − w − Aᵀ ψ)²`. The centre is `wᵀ j − aᵀ(R j − h)`. -/
theorem candidateWork_enclosure {w j a : Fin faces → Rat} {u ψ : Fin cells → Rat}
    {E Z μ : Rat} (hj : c.Feasible j) (hE : c.gap u j ≤ E) (ha : Balanced c a)
    (hZ : dualEnergy c (adjointResidual c w a ψ) ≤ Z) (hμ : 0 ≤ μ) (hEZ : E * Z ≤ μ ^ 2) :
    ∃! W : Rat, IsSteadyWork c w W ∧
      driveWork w j - correction c a j - μ ≤ W ∧ W ≤ driveWork w j - correction c a j + μ := by
  obtain ⟨p, hp⟩ := c.steady_exists_of_feasible hj
  obtain ⟨hLo, hHi⟩ := candidateWork_bounds c hp hj hE ha hZ hμ hEZ
  have hWork : IsSteadyWork c w (driveWork w (c.replay p)) := ⟨p, hp, rfl⟩
  exact ⟨_, ⟨hWork, hLo, hHi⟩, fun _ h => isSteadyWork_unique c h.1 hWork⟩

/-- A free-row gradient probe `w = Aᵀ φ` needs no adjoint. Its steady work is `φᵀ q`. -/
theorem constraintProbe_work {j : Fin faces → Rat} (hj : c.Feasible j) (φ : Fin cells → Rat) :
    IsSteadyWork c (c.gradient φ) (c.portWork φ) := by
  obtain ⟨p, hp⟩ := c.steady_exists_of_feasible hj
  refine ⟨p, hp, ?_⟩
  have hGreen := c.green φ (c.replay p)
  unfold driveWork Circuit.portWork
  rw [hGreen]
  apply congrArg finiteSum
  funext v
  rw [hp v]

end Max.CandidateHeat

/-- info: 'Max.CandidateHeat.dualEnergy_residual_eq_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.dualEnergy_residual_eq_gap

/-- info: 'Max.CandidateHeat.correction_eq_residual_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.correction_eq_residual_pair

/-- info: 'Max.CandidateHeat.heat_sub_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.heat_sub_steady

/-- info: 'Max.CandidateHeat.objective_sub_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.objective_sub_steady

/-- info: 'Max.CandidateHeat.probe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.probe_eq

/-- info: 'Max.CandidateHeat.candidateHeat_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.candidateHeat_enclosure

/-- info: 'Max.CandidateHeat.candidateWork_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.candidateWork_enclosure

/-- info: 'Max.CandidateHeat.constraintProbe_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CandidateHeat.constraintProbe_work
