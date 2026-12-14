import Minerva.Petri.Relaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Amount ledgers for moving radial shells. No discretization or floating refinement claim. -/

namespace Navier.Semantics.MovingRadial

open MinervaOrder.PetriNet Finset

noncomputable section

/-- Solid, radial shells, then cumulative signed outer exchange. -/
abbrev Account (cells : ℕ) := Fin (cells + 2) → ℝ

/-- Each face transfers amount to the next account in radial order. -/
def faceNet (cells : ℕ) : Net (Fin (cells + 2)) (Fin (cells + 1)) where
  pre p f := if p = f.castSucc then 1 else 0
  post p f := if p = f.succ then 1 else 0
  initial _ := 0

theorem faceNet_balanced (cells : ℕ) (f : Fin (cells + 1)) :
    ∑ p, (faceNet cells).pre p f = ∑ p, (faceNet cells).post p f := by
  simp [faceNet]

theorem faceNet_semiflow (cells : ℕ) :
    Minerva.Petri.Semiflow (faceNet cells) (fun _ => (1 : ℝ)) :=
  Minerva.Petri.total_semiflow _ (faceNet_balanced cells)

def change {cells : ℕ} (transfer : Fin (cells + 1) → ℝ) : Account cells :=
  fun p => ∑ f, transfer f * (effect (faceNet cells) p f : ℝ)

/-- Conservation needs balanced incidence, not a sign restriction on face transfer. -/
theorem change_total {cells : ℕ} (transfer : Fin (cells + 1) → ℝ) :
    ∑ p, change transfer p = 0 := by
  unfold change
  rw [sum_comm]
  apply sum_eq_zero
  intro f _
  rw [← mul_sum]
  have balanced := faceNet_semiflow cells f
  simp only [one_mul] at balanced
  rw [balanced, mul_zero]

def advance {cells : ℕ} (amount : Account cells) (transfer : Fin (cells + 1) → ℝ) :
    Account cells := fun p => amount p + change transfer p

theorem advance_total {cells : ℕ} (amount : Account cells) (transfer : Fin (cells + 1) → ℝ) :
    ∑ p, advance amount transfer p = ∑ p, amount p := by
  simp [advance, sum_add_distrib, change_total]

def account {cells : ℕ} (stock : ℝ) (fluid : Fin cells → ℝ) (escaped : ℝ) : Account cells :=
  Fin.cons stock (Fin.snoc fluid escaped)

theorem account_total {cells : ℕ} (stock : ℝ) (fluid : Fin cells → ℝ) (escaped : ℝ) :
    ∑ p, account stock fluid escaped p = stock + ∑ i, fluid i + escaped := by
  unfold account
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Fin.sum_univ_castSucc]
  simp [add_assoc]

theorem discrete_ledger {cells : ℕ} (stock₀ stock₁ escaped₀ escaped₁ : ℝ)
    (fluid₀ fluid₁ : Fin cells → ℝ) (transfer : Fin (cells + 1) → ℝ)
    (balance : account stock₁ fluid₁ escaped₁ = advance (account stock₀ fluid₀ escaped₀) transfer) :
    stock₁ + ∑ i, fluid₁ i + escaped₁ = stock₀ + ∑ i, fluid₀ i + escaped₀ := by
  rw [← account_total, balance, advance_total, account_total]

/-- Minerva's continuous consumer also permits signed exchange with the exterior. -/
theorem continuous_ledger {cells : ℕ} {rate : Fin (cells + 1) → ℝ → ℝ}
    {amount : ℝ → Account cells} {t₀ t₁ : ℝ}
    (solution : Minerva.Petri.RelaxedSolution (faceNet cells) rate amount t₀ t₁) :
    ∀ t ∈ Set.Icc t₀ t₁, ∑ p, amount t p = ∑ p, amount t₀ p :=
  solution.total_const (faceNet_balanced cells)

/-- A swept face transports concentration relative to that face's motion. -/
def relativeTransfer (diffusive swept concentration : ℝ) : ℝ :=
  diffusive - swept * concentration

theorem geometric_constant (volume₀ volume₁ sweptLeft sweptRight concentration : ℝ)
    (geometry : volume₁ - volume₀ = sweptRight - sweptLeft) :
    volume₁ * concentration = volume₀ * concentration +
      relativeTransfer 0 sweptLeft concentration - relativeTransfer 0 sweptRight concentration := by
  dsimp [relativeTransfer]
  nlinarith [congrArg (fun x => x * concentration) geometry]

theorem ale_diagonal_gap (volume₀ volume₁ sweptLeft sweptRight diffusionLeft diffusionRight : ℝ)
    (geometry : volume₁ - volume₀ = sweptRight - sweptLeft) :
    (volume₁ + diffusionLeft + diffusionRight - sweptRight) -
      (diffusionLeft - sweptLeft) - diffusionRight = volume₀ := by
  linarith

theorem ale_diagonal_strict (volume₀ volume₁ sweptLeft sweptRight diffusionLeft diffusionRight : ℝ)
    (volume : 0 < volume₀) (geometry : volume₁ - volume₀ = sweptRight - sweptLeft) :
    (diffusionLeft - sweptLeft) + diffusionRight <
      volume₁ + diffusionLeft + diffusionRight - sweptRight := by
  linarith [ale_diagonal_gap volume₀ volume₁ sweptLeft sweptRight diffusionLeft diffusionRight geometry]

theorem relative_flux_difference (diffusive swept concentration : ℝ) :
    relativeTransfer diffusive swept concentration - diffusive = -swept * concentration := by
  unfold relativeTransfer
  ring

theorem stefan_balance_iff (solid concentration loss diffusive : ℝ) :
    solid * loss = relativeTransfer diffusive (-loss) concentration ↔
      (solid - concentration) * loss = diffusive := by
  dsimp [relativeTransfer]
  constructor <;> intro h <;> nlinarith

theorem stefan_loss (solid concentration diffusive : ℝ) (gap : concentration < solid) :
    solid * (diffusive / (solid - concentration)) =
      relativeTransfer diffusive (-(diffusive / (solid - concentration))) concentration := by
  apply (stefan_balance_iff _ _ _ _).2
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt gap))

/-- Radius powers are only geometry; the ledger uses actual liquid volume. -/
def shellVolume (inner outer : ℝ) : ℝ := (outer ^ 3 - inner ^ 3) / 3

theorem shellVolume_geometric (left₀ right₀ left₁ right₁ : ℝ) :
    shellVolume left₁ right₁ - shellVolume left₀ right₀ =
      shellVolume right₀ right₁ - shellVolume left₀ left₁ := by
  unfold shellVolume
  ring

theorem shellVolume_factored (inner outer : ℝ) :
    shellVolume inner outer = (outer - inner) * (outer ^ 2 + outer * inner + inner ^ 2) / 3 := by
  unfold shellVolume
  ring

theorem signed_outer_exchange_regression :
    advance (account 3 (fun _ : Fin 1 => (2 : ℝ)) 1)
      (fun f : Fin 2 => if f = 0 then 1 else -1) =
      account 2 (fun _ : Fin 1 => (4 : ℝ)) 0 := by
  funext p
  change account 3 (fun _ : Fin 1 => (2 : ℝ)) 1 p +
    (∑ f : Fin 2, (if f = 0 then (1 : ℝ) else -1) * (effect (faceNet 1) p f : ℝ)) =
    account 2 (fun _ : Fin 1 => (4 : ℝ)) 0 p
  rw [Fin.sum_univ_two]
  fin_cases p
  · change account 3 (fun _ : Fin 1 => (2 : ℝ)) 1 0 + _ =
      account 2 (fun _ : Fin 1 => (4 : ℝ)) 0 0
    norm_num [account, faceNet, effect, Fin.ext_iff]
  · change account 3 (fun _ : Fin 1 => (2 : ℝ)) 1 (0 : Fin 2).succ + _ =
      account 2 (fun _ : Fin 1 => (4 : ℝ)) 0 (0 : Fin 2).succ
    norm_num [account, faceNet, effect, Fin.ext_iff]
  · change account 3 (fun _ : Fin 1 => (2 : ℝ)) 1 (Fin.last 2) + _ =
      account 2 (fun _ : Fin 1 => (4 : ℝ)) 0 (Fin.last 2)
    norm_num [account, faceNet, effect, Fin.ext_iff]

theorem nonzero_sweep_regression : relativeTransfer 2 (-1) 1 = 3 := by
  norm_num [relativeTransfer]

end

end Navier.Semantics.MovingRadial

/-- info: 'Navier.Semantics.MovingRadial.faceNet_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.faceNet_balanced

/-- info: 'Navier.Semantics.MovingRadial.faceNet_semiflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.faceNet_semiflow

/-- info: 'Navier.Semantics.MovingRadial.change_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.change_total

/-- info: 'Navier.Semantics.MovingRadial.advance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.advance_total

/-- info: 'Navier.Semantics.MovingRadial.account_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.account_total

/-- info: 'Navier.Semantics.MovingRadial.discrete_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.discrete_ledger

/-- info: 'Navier.Semantics.MovingRadial.continuous_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.continuous_ledger

/-- info: 'Navier.Semantics.MovingRadial.geometric_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.geometric_constant

/-- info: 'Navier.Semantics.MovingRadial.ale_diagonal_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.ale_diagonal_gap

/-- info: 'Navier.Semantics.MovingRadial.ale_diagonal_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.ale_diagonal_strict

/-- info: 'Navier.Semantics.MovingRadial.relative_flux_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.relative_flux_difference

/-- info: 'Navier.Semantics.MovingRadial.stefan_balance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.stefan_balance_iff

/-- info: 'Navier.Semantics.MovingRadial.stefan_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.stefan_loss

/-- info: 'Navier.Semantics.MovingRadial.shellVolume_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.shellVolume_geometric

/-- info: 'Navier.Semantics.MovingRadial.shellVolume_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.shellVolume_factored

/-- info: 'Navier.Semantics.MovingRadial.signed_outer_exchange_regression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.signed_outer_exchange_regression

/-- info: 'Navier.Semantics.MovingRadial.nonzero_sweep_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.MovingRadial.nonzero_sweep_regression
