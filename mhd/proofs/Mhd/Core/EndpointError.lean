import Mhd.Core.Energy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Exact rational endpoint estimates for one fixed finite step. The native velocity and
current occupy the oriented faces of the same periodic grid. A stencil link joins two
native velocity slots of the same component. On the Cartesian grid its weight is
`ρ V ν / hβ²`. Each forward link is counted, including repeated or self links.
Applying these results to a binary64 receipt requires binding its stored fields and
source to common exact coefficients and enclosing the corresponding residual arithmetic. -/

namespace Mhd.EndpointError

open scoped BigOperators
open Mhd.Energy (FaceIncidence)

abbrev Field (n : Nat) := Fin n → ℚ

/-- The tail-minus-head difference. Both electrical potential and pressure admit constants. -/
def jump {n k : Nat} (g : FaceIncidence n k) (v : Field n) (i : Fin k) : ℚ :=
  v (g.tail i) - v (g.head i)

/-- `mass = ρV`, `areaOverVolume f = A_f/V`, and `resistance f = 1/C_f`.
The same motional-voltage matrix supplies the transpose in momentum. -/
structure Step (cells faces links : Nat) where
  circuit : FaceIncidence cells faces
  stencil : FaceIncidence faces links
  mass : ℚ
  timestep : ℚ
  areaOverVolume : Field faces
  viscosityWeight : Field links
  resistance : Field faces
  motional : Fin faces → Fin faces → ℚ
  mass_pos : 0 < mass
  timestep_pos : 0 < timestep
  viscosity_nonneg : ∀ l, 0 ≤ viscosityWeight l
  resistance_pos : ∀ f, 0 < resistance f

private def diag {n : Nat} (w x : Field n) (i : Fin n) : ℚ := w i * x i

def pairing {n : Nat} (x y : Field n) : ℚ := ∑ i, x i * y i

private def weighted {n : Nat} (w x y : Field n) : ℚ := ∑ i, w i * x i * y i

private def applyRows {n k : Nat} (rows : Fin n → Fin k → ℚ) (x : Field k) (i : Fin n) : ℚ :=
  ∑ j, rows i j * x j

private def transposeRows {n k : Nat} (rows : Fin n → Fin k → ℚ) (x : Field n) : Field k :=
  applyRows (fun j i => rows i j) x

variable {c f l : Nat}

def Step.massRate (m : Step c f l) : ℚ := m.mass / m.timestep

private theorem massRate_pos (m : Step c f l) : 0 < m.massRate :=
  div_pos m.mass_pos m.timestep_pos

/-- Integrated momentum residual in force units. The supplied pressure is `ρV p`,
where `p` is kinematic pressure. The source comprises the stored velocity components. -/
def Step.momentum (m : Step c f l) (source u j : Field f) (p : Field c) : Field f :=
  diag (fun _ => m.massRate) (u - source) -
    m.stencil.netInflow (diag m.viscosityWeight (jump m.stencil u)) +
    transposeRows m.motional j - diag m.areaOverVolume (jump m.circuit p)

/-- Face voltage residual `C⁻¹ I − M u − Dᵀ φ`. -/
def Step.constitutive (m : Step c f l) (u j : Field f) (phi : Field c) : Field f :=
  diag m.resistance j - applyRows m.motional u - jump m.circuit phi

def Step.velocityInflow (m : Step c f l) (u : Field f) : Field c :=
  m.circuit.netInflow (diag m.areaOverVolume u)

/-- Zero inflow of the area-scaled velocity and of the actual current. Cycle currents
around periodic directions are included in the second kernel. -/
def Step.Feasible (m : Step c f l) (u j : Field f) : Prop :=
  m.velocityInflow u = 0 ∧ m.circuit.netInflow j = 0

structure Step.Solves (m : Step c f l) (source u j : Field f) (p phi : Field c) : Prop where
  feasible : m.Feasible u j
  momentum_zero : m.momentum source u j p = 0
  constitutive_zero : m.constitutive u j phi = 0

/-- The three components paired with backward-Euler mass, viscous weights and resistance. -/
structure Channels (faces links : Nat) where
  velocity : Field faces
  strain : Field links
  current : Field faces

def Step.channels (m : Step c f l) (u j : Field f) : Channels f l :=
  ⟨u, jump m.stencil u, j⟩

def Step.inner (m : Step c f l) (x y : Channels f l) : ℚ :=
  weighted (fun _ => m.massRate) x.velocity y.velocity +
  weighted m.viscosityWeight x.strain y.strain + weighted m.resistance x.current y.current

def Step.normSq (m : Step c f l) (x : Channels f l) : ℚ := m.inner x x

/-- Squared product energy norm, in watts. Multiplying the electrical part by the
timestep gives ideal discrete Joule energy in joules. -/
def Step.energySq (m : Step c f l) (u j : Field f) : ℚ :=
  m.normSq (m.channels u j)

private theorem diag_sub {n : Nat} (w x y : Field n) :
    diag w (x - y) = diag w x - diag w y := by
  funext i
  exact mul_sub _ _ _

private theorem jump_sub {n k : Nat} (g : FaceIncidence n k) (x y : Field n) :
    jump g (x - y) = jump g x - jump g y := by
  funext i
  simp only [jump, Pi.sub_apply]
  ring

private theorem inflow_sub {n k : Nat} (g : FaceIncidence n k) (x y : Field k) :
    g.netInflow (x - y) = g.netInflow x - g.netInflow y := by
  funext i
  simp only [FaceIncidence.netInflow, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Mhd.atSlot]
  split_ifs <;> ring

private theorem applyRows_sub {n k : Nat} (rows : Fin n → Fin k → ℚ) (x y : Field k) :
    applyRows rows (x - y) = applyRows rows x - applyRows rows y := by
  funext i
  simp [applyRows, mul_sub, Finset.sum_sub_distrib]

private theorem transpose_pairing {n k : Nat} (rows : Fin n → Fin k → ℚ)
    (v : Field k) (j : Field n) :
    pairing v (transposeRows rows j) = pairing j (applyRows rows v) := by
  unfold pairing transposeRows applyRows
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem incidence_pairing {n k : Nat} (g : FaceIncidence n k) (x : Field n) (y : Field k) :
    pairing x (g.netInflow y) = -pairing (jump g x) y := by
  have h := Mhd.Energy.electrical_pairing g x y
  change pairing (jump g x) y = -pairing x (g.netInflow y) at h
  linarith only [h]

/-- Every exact inflow is orthogonal to all componentwise constant gauges. In particular
its entries sum to zero when the test potential is one, including for either lift. -/
theorem inflow_compatibility {n k : Nat} (g : FaceIncidence n k) (x : Field k)
    (p : Field n) (flat : jump g p = 0) : pairing p (g.netInflow x) = 0 := by
  rw [incidence_pairing, flat]
  simp [pairing]

private theorem pairing_add {n : Nat} (v x y : Field n) :
    pairing v (x + y) = pairing v x + pairing v y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

private theorem pairing_sub {n : Nat} (v x y : Field n) :
    pairing v (x - y) = pairing v x - pairing v y := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

private theorem pairing_zero {n : Nat} (x : Field n) : pairing x 0 = 0 := by simp [pairing]

private theorem pairing_diag {n : Nat} (w x y : Field n) :
    pairing x (diag w y) = weighted w x y := by
  unfold pairing diag weighted
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem weighted_comm {n : Nat} (w x y : Field n) :
    weighted w x y = weighted w y x := by
  unfold weighted
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pressure_pairing {n k : Nat} (g : FaceIncidence n k) (w x : Field k)
    (p : Field n) :
    pairing x (diag w (jump g p)) = -pairing p (g.netInflow (diag w x)) := by
  rw [incidence_pairing, neg_neg, pairing_diag, pairing_diag, weighted_comm]

private theorem momentum_difference (m : Step c f l) (source u v j k : Field f) (p q : Field c) :
    m.momentum 0 (u - v) (j - k) (p - q) =
    m.momentum source u j p - m.momentum source v k q := by
  simp only [Step.momentum, sub_zero, jump_sub, diag_sub, inflow_sub, transposeRows, applyRows_sub]
  abel

private theorem constitutive_difference (m : Step c f l) (u v j k : Field f) (phi psi : Field c) :
    m.constitutive (u - v) (j - k) (phi - psi) =
    m.constitutive u j phi - m.constitutive v k psi := by
  simp only [Step.constitutive, jump_sub, diag_sub, applyRows_sub]
  abel

private theorem self_work (m : Step c f l) (u j : Field f) (p phi : Field c) :
    pairing u (m.momentum 0 u j p) + pairing j (m.constitutive u j phi) =
      m.energySq u j + pairing p (m.circuit.netInflow (diag m.areaOverVolume u)) +
        pairing phi (m.circuit.netInflow j) := by
  simp only [Step.momentum, Step.constitutive, sub_zero, pairing_sub, pairing_add,
    pressure_pairing, transpose_pairing]
  rw [incidence_pairing m.stencil, incidence_pairing m.circuit phi]
  have voltage : pairing j (jump m.circuit phi) = pairing (jump m.circuit phi) j := by
    unfold pairing
    simp only [mul_comm]
  rw [voltage]
  simp only [pairing_diag, Step.energySq, Step.normSq, Step.inner, Step.channels]
  ring

/-- Exact error identity also for infeasible candidates. Pressure and potential difference
work against the two inflows. The opposite motional couplings cancel at every field strength. -/
theorem mixed_residual_identity (m : Step c f l) (source u j uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (sol : m.Solves source uStar jStar pStar phiStar) :
    pairing (u - uStar) (m.momentum source u j p) +
      pairing (j - jStar) (m.constitutive u j phi) =
        m.energySq (u - uStar) (j - jStar) +
        pairing (p - pStar) (m.velocityInflow u) +
        pairing (phi - phiStar) (m.circuit.netInflow j) := by
  have h := self_work m (u - uStar) (j - jStar) (p - pStar) (phi - phiStar)
  rw [momentum_difference m source, constitutive_difference, sol.momentum_zero,
    sol.constitutive_zero, sub_zero, sub_zero, diag_sub, inflow_sub, inflow_sub,
    ← Step.velocityInflow, ← Step.velocityInflow, sol.feasible.1, sol.feasible.2,
    sub_zero, sub_zero] at h
  exact h

/-- No source feasibility is needed. At a feasible comparison the field error work
uses neither unknown multipliers nor an inverse or projection. -/
theorem feasible_residual_identity (m : Step c f l) (source u j uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (sol : m.Solves source uStar jStar pStar phiStar)
    (feasible : m.Feasible u j) :
    pairing (u - uStar) (m.momentum source u j p) +
      pairing (j - jStar) (m.constitutive u j phi) = m.energySq (u - uStar) (j - jStar) := by
  simpa only [feasible.1, feasible.2, pairing_zero, add_zero] using
    mixed_residual_identity m source u j uStar jStar p phi pStar phiStar sol

private def divideBy {n : Nat} (x w : Field n) (i : Fin n) : ℚ := x i / w i

/-- Any stencil strain `s` splits the momentum residual between mass and viscous work.
The two residual fields have force and voltage units. Constructing this witness requires
one stencil transpose and positive diagonal divisions. -/
def Step.witness (m : Step c f l) (rm rc : Field f) (s : Field l) : Channels f l :=
  ⟨divideBy (rm + m.stencil.netInflow (diag m.viscosityWeight s)) (fun _ => m.massRate),
   s, divideBy rc m.resistance⟩

def Step.majorantSq (m : Step c f l) (rm rc : Field f) (s : Field l) : ℚ :=
  m.normSq (m.witness rm rc s)

private theorem weighted_div {n : Nat} (w x y : Field n) (positive : ∀ i, 0 < w i) :
    weighted w x (divideBy y w) = pairing x y := by
  unfold weighted divideBy pairing
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(positive i).ne']

private theorem witness_work (m : Step c f l) (rm rc v k : Field f) (s : Field l) :
    m.inner (m.channels v k) (m.witness rm rc s) = pairing v rm + pairing k rc := by
  simp only [Step.inner, Step.channels, Step.witness]
  rw [weighted_div _ _ _ (fun _ => massRate_pos m), weighted_div _ _ _ m.resistance_pos,
    pairing_add, incidence_pairing, pairing_diag]
  ring

def Channels.sub (x y : Channels f l) : Channels f l :=
  ⟨x.velocity - y.velocity, x.strain - y.strain, x.current - y.current⟩

private theorem weighted_sub_left {n : Nat} (w x y z : Field n) :
    weighted w (x - y) z = weighted w x z - weighted w y z := by
  simp [weighted, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem inner_comm (m : Step c f l) (x y : Channels f l) :
    m.inner x y = m.inner y x := by
  unfold Step.inner
  rw [weighted_comm _ x.velocity, weighted_comm _ x.strain, weighted_comm _ x.current]

private theorem inner_sub_left (m : Step c f l) (x y z : Channels f l) :
    m.inner (x.sub y) z = m.inner x z - m.inner y z := by
  simp only [Step.inner, Channels.sub, weighted_sub_left]
  ring

private theorem inner_sub_right (m : Step c f l) (x y z : Channels f l) :
    m.inner x (y.sub z) = m.inner x y - m.inner x z := by
  rw [inner_comm, inner_sub_left, inner_comm m y x, inner_comm m z x]

private theorem weighted_nonneg {n : Nat} (w x : Field n) (nonneg : ∀ i, 0 ≤ w i) :
    0 ≤ weighted w x x := by
  apply Finset.sum_nonneg
  intro i _
  rw [mul_assoc]
  exact mul_nonneg (nonneg i) (mul_self_nonneg (x i))

theorem normSq_nonneg (m : Step c f l) (x : Channels f l) : 0 ≤ m.normSq x :=
  add_nonneg (add_nonneg (weighted_nonneg _ _ (fun _ => (massRate_pos m).le))
    (weighted_nonneg _ _ m.viscosity_nonneg)) (weighted_nonneg _ _ fun i => (m.resistance_pos i).le)

/-- The excess of the computable majorant is itself a squared mismatch. The stress witness
and both multipliers may be selected independently of the solver. -/
theorem feasible_witness_identity (m : Step c f l) (source u j uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (s : Field l)
    (sol : m.Solves source uStar jStar pStar phiStar) (feasible : m.Feasible u j) :
    let err := m.channels (u - uStar) (j - jStar)
    let w := m.witness (m.momentum source u j p) (m.constitutive u j phi) s
    m.energySq (u - uStar) (j - jStar) + m.normSq (err.sub w) = m.normSq w := by
  dsimp only
  let err := m.channels (u - uStar) (j - jStar)
  let w := m.witness (m.momentum source u j p) (m.constitutive u j phi) s
  have h : m.inner err w = m.inner err err :=
    (witness_work m _ _ _ _ s).trans
      (feasible_residual_identity m source u j uStar jStar p phi pStar phiStar sol feasible)
  change m.inner err err + m.inner (err.sub w) (err.sub w) = m.inner w w
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_comm m w err, h]
  ring

theorem feasible_witness_bound (m : Step c f l) (source u j uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (s : Field l)
    (sol : m.Solves source uStar jStar pStar phiStar) (feasible : m.Feasible u j) :
    m.energySq (u - uStar) (j - jStar) ≤
      m.majorantSq (m.momentum source u j p) (m.constitutive u j phi) s := by
  have h := feasible_witness_identity m source u j uStar jStar p phi pStar phiStar s sol feasible
  dsimp only at h
  unfold Step.majorantSq
  exact h ▸ le_add_of_nonneg_right (normSq_nonneg m _)

private theorem jump_add {n k : Nat} (g : FaceIncidence n k) (x y : Field n) :
    jump g (x + y) = jump g x + jump g y := by
  funext i
  simp only [jump, Pi.add_apply]
  ring

private theorem weighted_add_bound {n : Nat} (w a b : Field n) (nonneg : ∀ i, 0 ≤ w i) (t : ℚ) :
    t * weighted w (a + b) (a + b) ≤ (1 + t) * (t * weighted w a a + weighted w b b) := by
  simp only [weighted, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [mul_nonneg (nonneg i) (sq_nonneg (t * a i - b i))]

private theorem energy_add_bound (m : Step c f l) (a b j k : Field f) (t : ℚ) :
    t * m.energySq (a + b) (j + k) ≤ (1 + t) * (t * m.energySq a j + m.energySq b k) := by
  simp only [Step.energySq, Step.normSq, Step.inner, Step.channels, jump_add]
  linarith only [weighted_add_bound _ a b (fun _ => (massRate_pos m).le) t,
    weighted_add_bound _ (jump m.stencil a) (jump m.stencil b) m.viscosity_nonneg t,
    weighted_add_bound _ j k (fun i => (m.resistance_pos i).le) t]

/-- For the actual, possibly infeasible endpoint, give any feasible comparison `(v,k)`.
The first cost is exactly computable from their difference, including both constraint lifts.
Division by a positive rational `t` gives a squared-error upper bound. -/
theorem reconstructed_witness_bound (m : Step c f l) (source u j v k uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (s : Field l) (t : ℚ) (positive : 0 < t)
    (sol : m.Solves source uStar jStar pStar phiStar) (feasible : m.Feasible v k) :
    t * m.energySq (u - uStar) (j - jStar) ≤ (1 + t) * (t * m.energySq (u - v) (j - k) +
      m.majorantSq (m.momentum source v k p) (m.constitutive v k phi) s) := by
  have h := energy_add_bound m (u - v) (v - uStar) (j - k) (k - jStar) t
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (feasible_witness_bound m source v k uStar jStar p phi pStar phiStar s sol feasible) _)
    (by linarith))

private theorem energy_reverse (m : Step c f l) (u v j k : Field f) :
    m.energySq (u - v) (j - k) = m.energySq (v - u) (k - j) := by
  have reverse {n : Nat} (w a b : Field n) :
      weighted w (a - b) (a - b) = weighted w (b - a) (b - a) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  simp only [Step.energySq, Step.normSq, Step.inner, Step.channels, jump_sub]
  rw [reverse _ u v, reverse _ (jump _ u) (jump _ v), reverse _ j k]

/-- An accurate comparison also gives a lower bound for the actual field error.
A positive left side can rule out a tolerance when the upper bound alone is inconclusive. -/
theorem reconstructed_witness_lower (m : Step c f l) (source u j v k uStar jStar : Field f)
    (p phi pStar phiStar : Field c) (s : Field l) (t : ℚ) (positive : 0 < t)
    (sol : m.Solves source uStar jStar pStar phiStar) (feasible : m.Feasible v k) :
    t * m.energySq (u - v) (j - k) -
      (1 + t) * m.majorantSq (m.momentum source v k p) (m.constitutive v k phi) s ≤
      (1 + t) * t * m.energySq (u - uStar) (j - jStar) := by
  have h := energy_add_bound m (u - uStar) (uStar - v) (j - jStar) (jStar - k) t
  rw [sub_add_sub_cancel, sub_add_sub_cancel, energy_reverse m uStar v jStar k] at h
  have hb := feasible_witness_bound m source v k uStar jStar p phi pStar phiStar s sol feasible
  linarith only [h, mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + t)]

/-- A pair of lifts is checkable through its two inflows. Momentum gains the
transpose-current correction and voltage gains the motional-velocity correction. -/
theorem corrected_residuals (m : Step c f l) (source u j du dj : Field f) (p phi : Field c)
    (hu : m.velocityInflow du = m.velocityInflow u)
    (hj : m.circuit.netInflow dj = m.circuit.netInflow j) :
    m.Feasible (u - du) (j - dj) ∧
    m.momentum source (u - du) (j - dj) p =
      m.momentum source u j p - m.momentum 0 du dj 0 ∧
    m.constitutive (u - du) (j - dj) phi =
      m.constitutive u j phi - m.constitutive du dj 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change m.circuit.netInflow (diag m.areaOverVolume (u - du)) = 0
    rw [diag_sub, inflow_sub]
    change m.velocityInflow u - m.velocityInflow du = 0
    rw [hu, sub_self]
  · rw [inflow_sub, hj, sub_self]
  · have h := momentum_difference m source u (u - du) j (j - dj) p p
    simp only [sub_sub_cancel, sub_self] at h
    rw [h, sub_sub_cancel]
  · have h := constitutive_difference m u (u - du) j (j - dj) phi phi
    simp only [sub_sub_cancel, sub_self] at h
    rw [h, sub_sub_cancel]

private theorem inflow_zero {n k : Nat} (g : FaceIncidence n k) : g.netInflow 0 = 0 := by
  funext i
  simp [FaceIncidence.netInflow, Mhd.atSlot]

private theorem diag_zero {n : Nat} (w : Field n) : diag w 0 = 0 := by
  funext i
  simp [diag]

private theorem jump_zero {n k : Nat} (g : FaceIncidence n k) : jump g 0 = 0 := by
  funext i
  simp [jump]

private theorem weighted_div_sq {n : Nat} (w x : Field n) (positive : ∀ i, 0 < w i) :
    weighted w (divideBy x w) (divideBy x w) = ∑ i, x i ^ 2 / w i := by
  unfold weighted divideBy
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(positive i).ne']

/-- Without a stencil witness the bound is the sum of the mass-inverse momentum residual
and conductance-weighted voltage residual, both squared. -/
theorem zero_strain_majorant (m : Step c f l) (rm rc : Field f) :
    m.majorantSq rm rc 0 =
    (∑ i, rm i ^ 2 / m.massRate) + ∑ i, rc i ^ 2 / m.resistance i := by
  simp only [Step.majorantSq, Step.normSq, Step.inner, Step.witness, diag_zero,
    inflow_zero, add_zero, weighted_div_sq _ _ (fun _ => massRate_pos m),
    weighted_div_sq _ _ m.resistance_pos]
  simp [weighted]

/-- The field equations are invariant under independent additive constants in the two gauges. -/
theorem gauge_invariance (m : Step c f l) (source u j : Field f) (p phi : Field c) (a b : ℚ) :
    m.momentum source u j (fun i => p i + a) = m.momentum source u j p ∧
    m.constitutive u j (fun i => phi i + b) = m.constitutive u j phi := by
  have shift (x : Field c) (t : ℚ) :
      jump m.circuit (fun i => x i + t) = jump m.circuit x := by
    funext i
    simp [jump]
  simp [Step.momentum, Step.constitutive, shift]

def Step.fluidEnergySq (m : Step c f l) (u : Field f) : ℚ :=
  weighted (fun _ => m.massRate) u u + weighted m.viscosityWeight (jump m.stencil u) (jump m.stencil u)

def Step.currentEnergySq (m : Step c f l) (j : Field f) : ℚ := weighted m.resistance j j

theorem energySq_zero_velocity (m : Step c f l) (j : Field f) :
    m.energySq 0 j = m.currentEnergySq j := by
  simp [Step.energySq, Step.normSq, Step.inner, Step.channels, Step.currentEnergySq, jump_zero, weighted]

/-- Either field's squared norm can be compared with the same product-energy certificate. -/
theorem component_bounds (m : Step c f l) (u j : Field f) :
    m.fluidEnergySq u ≤ m.energySq u j ∧ m.currentEnergySq j ≤ m.energySq u j := by
  change _ ≤ m.fluidEnergySq u + m.currentEnergySq j ∧ _ ≤ m.fluidEnergySq u + m.currentEnergySq j
  exact ⟨le_add_of_nonneg_right (weighted_nonneg _ _ fun i => (m.resistance_pos i).le),
    le_add_of_nonneg_left (add_nonneg (weighted_nonneg _ _ fun _ => (massRate_pos m).le)
      (weighted_nonneg _ _ m.viscosity_nonneg))⟩

def Step.jouleHeat (m : Step c f l) (j : Field f) : ℚ := m.timestep * m.currentEnergySq j

/-- From an upper bound on the squared current error, bound the error in ideal step Joule
heat using the candidate current and any positive rational parameter. Deposited or
reported heat needs a separate enclosure of its arithmetic discrepancy. -/
theorem joule_heat_error_bound (m : Step c f l) (j k : Field f) (B t : ℚ)
    (bound : m.currentEnergySq (j - k) ≤ B) (positive : 0 < t) :
    t * |m.jouleHeat j - m.jouleHeat k| ≤
      m.timestep * (t ^ 2 * m.currentEnergySq j + (1 + t) * B) := by
  let radius := t ^ 2 * m.currentEnergySq j + (1 + t) * m.currentEnergySq (j - k)
  have upper : t * (m.currentEnergySq j - m.currentEnergySq k) ≤ radius := by
    simp only [radius, Step.currentEnergySq, weighted, Pi.sub_apply, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (m.resistance_pos i).le (sq_nonneg (t * j i - (j i - k i))),
      mul_nonneg (mul_nonneg positive.le (m.resistance_pos i).le) (sq_nonneg (j i - k i))]
  have lower : t * (m.currentEnergySq k - m.currentEnergySq j) ≤ radius := by
    simp only [radius, Step.currentEnergySq, weighted, Pi.sub_apply, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [mul_nonneg (m.resistance_pos i).le (sq_nonneg (t * j i + (j i - k i)))]
  have habs : |t * (m.currentEnergySq j - m.currentEnergySq k)| ≤ radius :=
    abs_le.mpr ⟨by linarith only [lower], upper⟩
  calc
    _ = m.timestep * |t * (m.currentEnergySq j - m.currentEnergySq k)| := by
      simp only [Step.jouleHeat, ← mul_sub, abs_mul, abs_of_pos m.timestep_pos, abs_of_pos positive]
      ring
    _ ≤ m.timestep * radius := mul_le_mul_of_nonneg_left habs m.timestep_pos.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 1 + t)) _) m.timestep_pos.le

private theorem field_zero_of_weighted_zero {n : Nat} (w x : Field n) (positive : ∀ i, 0 < w i)
    (h : weighted w x x = 0) : x = 0 := by
  have terms (i : Fin n) : 0 ≤ w i * x i * x i := by
    rw [mul_assoc]
    exact mul_nonneg (positive i).le (mul_self_nonneg _)
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => terms i)).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with hx | hx
  · exact (mul_eq_zero.mp hx).resolve_left (positive i).ne'
  · exact hx

/-- The positive mass controls mean flow and the positive face resistances control
harmonic currents. Solutions have unique fields even if either multiplier is nonunique. -/
theorem exact_fields_unique (m : Step c f l) (source u j v k : Field f) (p phi q psi : Field c)
    (a : m.Solves source u j p phi) (b : m.Solves source v k q psi) : u = v ∧ j = k := by
  have h := feasible_residual_identity m source u j v k p phi q psi b a.feasible
  rw [a.momentum_zero, a.constitutive_zero, pairing_zero, pairing_zero, zero_add] at h
  change 0 = weighted (fun _ => m.massRate) (u - v) (u - v) +
    weighted m.viscosityWeight (jump m.stencil (u - v)) (jump m.stencil (u - v)) +
    weighted m.resistance (j - k) (j - k) at h
  have hu := weighted_nonneg _ (u - v) (fun _ => (massRate_pos m).le)
  have hs := weighted_nonneg _ (jump m.stencil (u - v)) m.viscosity_nonneg
  have hj := weighted_nonneg _ (j - k) (fun i => (m.resistance_pos i).le)
  exact ⟨sub_eq_zero.mp (field_zero_of_weighted_zero _ _ (fun _ => massRate_pos m) (by linarith)),
    sub_eq_zero.mp (field_zero_of_weighted_zero _ _ m.resistance_pos (by linarith))⟩

theorem zero_solves (m : Step c f l) : m.Solves 0 0 0 0 0 := by
  have rowZero (rows : Fin f → Fin f → ℚ) : applyRows rows 0 = 0 := by
    funext i
    simp [applyRows]
  constructor
  · simp [Step.Feasible, Step.velocityInflow, diag_zero, inflow_zero]
  · simp [Step.momentum, jump_zero, diag_zero, inflow_zero, transposeRows, rowZero]
  · simp [Step.constitutive, jump_zero, diag_zero, rowZero]

namespace TwoCell

/-- Two opposite periodic longitudinal faces, with all transverse variables zero. -/
def circuit : FaceIncidence 2 2 := ⟨id, fun i => if i = 0 then 1 else 0⟩

def field (left right : ℚ) (i : Fin 2) : ℚ := if i = 0 then left else right

/-- Unit mass, face scale and viscous weight at zero magnetic field. -/
def step (r : ℚ) (hr : 0 < r) (dt : {t : ℚ // 0 < t} := ⟨1, by decide⟩) : Step 2 2 2 where
  circuit := circuit
  stencil := circuit
  mass := 1
  timestep := dt
  areaOverVolume := fun _ => 1
  viscosityWeight := fun _ => 1
  resistance := fun _ => r
  motional := fun _ _ => 0
  mass_pos := by decide
  timestep_pos := dt.property
  viscosity_nonneg := fun _ => by decide
  resistance_pos := fun _ => hr

private theorem inflow (x : Field 2) : circuit.netInflow x = field (x 1 - x 0) (x 0 - x 1) := by
  funext i
  fin_cases i <;> simp [circuit, FaceIncidence.netInflow, Mhd.atSlot, field, Fin.sum_univ_two]

private theorem jump_field (x : Field 2) : jump circuit x = field (x 0 - x 1) (x 1 - x 0) := by
  funext i
  fin_cases i <;> simp [jump, circuit, field]

private theorem step_energySq (r : ℚ) (hr : 0 < r) (u j : Field 2) :
    (step r hr).energySq u j = u 0 ^ 2 + u 1 ^ 2 + 2 * (u 0 - u 1) ^ 2 +
      r * (j 0 ^ 2 + j 1 ^ 2) := by
  simp [Step.energySq, Step.normSq, Step.inner, Step.channels, Step.massRate, step,
    weighted, jump_field, field, Fin.sum_univ_two]
  ring

/-- A zero trial has zero signed energy defect and residual work at every amplitude.
The exact steady mean remains the source and the squared error is `2a²`. -/
theorem zero_defect_unbounded_error (a : ℚ) :
    let m := step 1 (by decide)
    let source : Field 2 := fun _ => a
    m.Solves source source 0 0 0 ∧ m.Feasible 0 0 ∧
    Mhd.Energy.kineticEnergy m.mass (0 : Field 2) - Mhd.Energy.kineticEnergy m.mass source +
      Mhd.Energy.temporalDissipation m.mass source 0 = 0 ∧
    m.momentum source 0 0 0 = (fun _ => -a) ∧ pairing 0 (m.momentum source 0 0 0) = 0 ∧
    m.energySq (0 - source) 0 = 2 * a ^ 2 := by
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, (zero_solves _).feasible, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [Step.velocityInflow, step, inflow, field, diag]
  · exact inflow_zero _
  · funext i
    fin_cases i <;> simp [Step.momentum, Step.massRate, step, diag, inflow, jump_field,
      field, applyRows, transposeRows]
  · funext i
    simp [Step.constitutive, step, diag, applyRows, jump_zero]
  · simp [Mhd.Energy.kineticEnergy, Mhd.Energy.temporalDissipation, step]
  · funext i
    fin_cases i <;> simp [Step.momentum, Step.massRate, step, diag, inflow, jump_field,
      field, applyRows, transposeRows]
  · simp [pairing]
  · simp [step_energySq]
    ring

/-- Exact momentum and voltage laws allow charge errors `±2ε` and squared current
error `2a²` at resistance `(a/ε)²`. At `dt = ε/(2a²)` even the integrated heat
and absolute potential work are just ε. The potential is pinned at cell one. -/
theorem small_charge_unbounded_error (ε a dt : ℚ) (hε : 0 < ε) (ha : 0 < a) (hdt : 0 < dt) :
    let r := (a / ε) ^ 2
    let m := step r (sq_pos_of_pos (div_pos ha hε)) ⟨dt, hdt⟩
    let j := field ε (-ε)
    let phi := field (r * ε) 0
    m.Solves 0 0 0 0 0 ∧ m.velocityInflow 0 = 0 ∧ m.momentum 0 0 j 0 = 0 ∧
      m.constitutive 0 j phi = 0 ∧ m.circuit.netInflow j = field (-(2 * ε)) (2 * ε) ∧
      m.energySq 0 j = 2 * a ^ 2 ∧ m.jouleHeat j = dt * (2 * a ^ 2) ∧
      dt * pairing phi (m.circuit.netInflow j) = -(dt * (2 * a ^ 2)) := by
  dsimp only
  let m := step ((a / ε) ^ 2) (sq_pos_of_pos (div_pos ha hε)) ⟨dt, hdt⟩
  let j := field ε (-ε)
  have currentSq : m.currentEnergySq j = 2 * a ^ 2 := by
    simp [Step.currentEnergySq, m, j, step, weighted, field, Fin.sum_univ_two]
    field_simp [hε.ne']
    ring
  refine ⟨zero_solves _, (zero_solves _).feasible.1, ?_, ?_, ?_,
    (energySq_zero_velocity m j).trans currentSq, congrArg (dt * ·) currentSq, ?_⟩
  · funext i
    fin_cases i <;> simp [Step.momentum, step, diag, inflow, jump_field, field, applyRows, transposeRows]
  · funext i
    fin_cases i <;> simp [Step.constitutive, step, diag, applyRows, jump_field, field]
  · funext i
    fin_cases i <;> simp [step, inflow, field] <;> ring
  · simp [pairing, step, inflow, field, Fin.sum_univ_two]
    field_simp [hε.ne']
    ring

/-- An arbitrary periodic circulation at zero field conserves charge. Its voltage
residual fully detects the field error even though the momentum residual also vanishes. -/
theorem harmonic_current_requires_constitutive (a : ℚ) :
    let m := step 1 (by decide)
    let j : Field 2 := fun _ => a
    m.Solves 0 0 0 0 0 ∧ m.Feasible 0 j ∧ m.momentum 0 0 j 0 = 0 ∧
      m.constitutive 0 j 0 = j ∧ m.energySq 0 j = 2 * a ^ 2 := by
  dsimp only
  refine ⟨zero_solves _, ⟨(zero_solves _).feasible.1, ?_⟩, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [step, inflow, field]
  · funext i
    fin_cases i <;> simp [Step.momentum, step, diag, inflow, jump_field, field, applyRows, transposeRows]
  · funext i
    simp [Step.constitutive, step, diag, applyRows, jump_zero]
  · simp [step_energySq]
    ring

end TwoCell

namespace MeanPlane

/-- The constant x/y modes in a periodic plane with unit mass, time, conductance and
normal spacing. Diffusion vanishes on these modes and the two mean currents circulate. -/
def step (b : ℚ) : Step 1 2 0 where
  circuit := ⟨fun _ => 0, fun _ => 0⟩
  stencil := ⟨Fin.elim0, Fin.elim0⟩
  mass := 1
  timestep := 1
  areaOverVolume := fun _ => 1
  viscosityWeight := Fin.elim0
  resistance := fun _ => 1
  motional := fun i k =>
    if i = 0 ∧ k = 1 then b else if i = 1 ∧ k = 0 then -b else 0
  mass_pos := by decide
  timestep_pos := by decide
  viscosity_nonneg := fun i => i.elim0
  resistance_pos := fun _ => by decide

/-- Exact electrical replay and both constraints hold. The zero-strain upper bound
divided by the true squared error equals `1 + b²`, even on constant modes. -/
theorem strong_field_loose_bound (b : ℚ) :
    let m := step b
    let u := TwoCell.field 1 0
    let j := TwoCell.field 0 (-b)
    m.Solves 0 0 0 0 0 ∧ m.Feasible u j ∧ m.constitutive u j 0 = 0 ∧
      m.energySq u j = 1 + b ^ 2 ∧
      m.majorantSq (m.momentum 0 u j 0) (m.constitutive u j 0) 0 = (1 + b ^ 2) ^ 2 := by
  dsimp only
  let u := TwoCell.field 1 0
  let j := TwoCell.field 0 (-b)
  have rc : (step b).constitutive u j 0 = 0 := by
    funext i
    fin_cases i <;> simp [Step.constitutive, step, applyRows, diag, jump_zero, u, j, TwoCell.field]
  have rm : (step b).momentum 0 u j 0 = TwoCell.field (1 + b ^ 2) 0 := by
    funext i
    fin_cases i <;> simp [Step.momentum, Step.massRate, step, FaceIncidence.netInflow,
      transposeRows, applyRows, diag, jump_zero, Fin.sum_univ_two, u, j, TwoCell.field]
    ring
  refine ⟨zero_solves _, ?_, rc, ?_, ?_⟩
  · constructor <;> funext i <;> simp [Step.velocityInflow, step, FaceIncidence.netInflow]
  · simp [Step.energySq, Step.normSq, Step.inner, Step.channels, Step.massRate, step, weighted,
      Fin.sum_univ_two, TwoCell.field]
    ring
  · change (step b).majorantSq ((step b).momentum 0 u j 0) ((step b).constitutive u j 0) 0 = _
    rw [rm, rc, zero_strain_majorant]
    simp [step, Step.massRate, TwoCell.field]

end MeanPlane

/-- info: 'Mhd.EndpointError.feasible_witness_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms feasible_witness_bound

/-- info: 'Mhd.EndpointError.reconstructed_witness_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reconstructed_witness_bound

/-- info: 'Mhd.EndpointError.TwoCell.zero_defect_unbounded_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoCell.zero_defect_unbounded_error

/-- info: 'Mhd.EndpointError.TwoCell.small_charge_unbounded_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoCell.small_charge_unbounded_error

/-- info: 'Mhd.EndpointError.TwoCell.harmonic_current_requires_constitutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TwoCell.harmonic_current_requires_constitutive

/-- info: 'Mhd.EndpointError.MeanPlane.strong_field_loose_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeanPlane.strong_field_loose_bound

end Mhd.EndpointError
