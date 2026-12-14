import Max.Heat.CandidateHeatSeries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Sharp heat bounds on a registered resistive layer

A layer is a nonempty oriented series path inside one original circuit. Its registration
identifies every incidence at its cells, including both exterior leads. Nonnegative port
inflows and steady continuity bound all internal currents by the two replayed traces.
The endpoint voltage jump and the heat use the original potentials and face conductances.
-/

namespace Max.CollapsingLayerHeat

open CurrentCertificate (Circuit finiteSum)
open scoped BigOperators

set_option autoImplicit false

/-- Feasible joint measurements of entrance and exit current, resistance, voltage jump
and heat. The comparisons are polynomial in the five measured quantities. -/
def Bounds (a b R D H : ℚ) : Prop :=
  0 < R ∧ R*a ≤ D ∧ D ≤ R*b ∧ D^2 ≤ R*H ∧ H ≤ (a+b)*D-a*b*R

theorem bounds_iff_mean {a b R m H : ℚ} (hR : 0 < R) :
    Bounds a b R (R*m) H ↔
      a ≤ m ∧ m ≤ b ∧ R*m^2 ≤ H ∧ H ≤ R*((a+b)*m-a*b) := by
  unfold Bounds
  rw [show (R*m)^2 = R*(R*m^2) by ring,
    show (a+b)*(R*m)-a*b*R = R*((a+b)*m-a*b) by ring]
  simp [hR, mul_le_mul_iff_right₀ hR]

variable {cells electrodes faces n : ℕ} {c : Circuit cells electrodes faces}

/-- Traverse a stored face in its registered direction or in reverse. -/
def fromNode (c : Circuit cells electrodes faces) (forward : Fin faces → Bool) (e : Fin faces) :=
  if forward e then c.tail e else c.head e

def toNode (c : Circuit cells electrodes faces) (forward : Fin faces → Bool) (e : Fin faces) :=
  if forward e then c.head e else c.tail e

/-- Positions 0 and n+1 of `face` are the incoming and outgoing leads. Positions
1 through n are the resistive layer. Both endpoint tests range over every original
face, so a side branch or a missing incidence cannot silently change a port row. -/
structure Path (c : Circuit cells electrodes faces) (n : ℕ) where
  nonempty : 0 < n
  cell : Fin (n+1) ↪ Fin cells
  face : Fin (n+2) ↪ Fin faces
  forward : Fin faces → Bool
  tail_iff (k : Fin (n+1)) (e : Fin faces) : fromNode c forward e = .cell (cell k) ↔ e = face k.succ
  head_iff (k : Fin (n+1)) (e : Fin faces) : toNode c forward e = .cell (cell k) ↔ e = face k.castSucc
  zeroMotion (i : Fin n) : c.motionalVoltage (face i.castSucc.succ) = 0

namespace Path

variable (s : Path c n)

def internal (i : Fin n) : Fin faces := s.face i.castSucc.succ

/-- Signed current in the traversal direction of a stored face. -/
def oriented (j : Fin faces → ℚ) (e : Fin faces) : ℚ := if s.forward e then j e else -j e

def entrance (p : Fin cells → ℚ) : ℚ := s.oriented (c.replay p) (s.face 0)

def exitCurrent (p : Fin cells → ℚ) : ℚ := s.oriented (c.replay p) (s.face (Fin.last (n+1)))

def resistance : ℚ := ∑ i, (c.conductance (s.internal i))⁻¹

def voltageJump (p : Fin cells → ℚ) : ℚ := p (s.cell 0) - p (s.cell (Fin.last n))

def heat (p : Fin cells → ℚ) : ℚ := ∑ i, c.faceHeat (c.replay p) (s.internal i)

def NonnegativePorts : Prop := ∀ k, 0 ≤ c.portInflow (s.cell k)

/-- The original incidence sum at a registered node has exactly these two terms. -/
theorem outflow_eq (j : Fin faces → ℚ) (k : Fin (n+1)) :
    c.outflow j (s.cell k) = s.oriented j (s.face k.succ) - s.oriented j (s.face k.castSucc) := by
  have term (e : Fin faces) : c.incidence (s.cell k) e * j e =
      ((if e = s.face k.succ then 1 else 0) - (if e = s.face k.castSucc then 1 else 0)) *
        s.oriented j e := by
    have head := s.head_iff k e
    have tail := s.tail_iff k e
    rw [CandidateHeat.incidence_eq]
    cases h : s.forward e <;> simp [fromNode, toNode, h] at tail head <;>
      simp only [oriented, h, Bool.false_eq_true, if_false, if_true, tail, head]
    ring
  change finiteSum _ = _
  rw [show finiteSum (fun e => c.incidence (s.cell k) e * j e) = ∑ e, c.incidence (s.cell k) e * j e
    from List.sum_ofFn]
  simp [term, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem current_monotone {p : Fin cells → ℚ} (hp : c.Steady p) (hports : s.NonnegativePorts) :
    Monotone (fun i => s.oriented (c.replay p) (s.face i)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro k
  have h := hp (s.cell k)
  rw [s.outflow_eq] at h
  exact sub_nonneg.mp (h.symm ▸ hports k)

/-- The layer faces have zero motion and two registered cell endpoints. -/
theorem internal_drop (p : Fin cells → ℚ) (i : Fin n) :
    (c.conductance (s.internal i))⁻¹ * s.oriented (c.replay p) (s.internal i) =
      p (s.cell i.castSucc) - p (s.cell i.succ) := by
  have tail := (s.tail_iff i.castSucc (s.internal i)).mpr rfl
  have head := (s.head_iff i.succ (s.internal i)).mpr rfl
  have motion : c.motionalVoltage (s.internal i) = 0 := s.zeroMotion i
  unfold oriented
  rw [CandidateHeat.replay_eq_nodes, motion, zero_add]
  cases h : s.forward (s.internal i) <;> simp [fromNode, toNode, h] at tail head <;>
    simp [tail, head, CandidateHeat.nodeVoltage, (c.conductance_pos (s.internal i)).ne', neg_sub]

private theorem oriented_sq (j : Fin faces → ℚ) (e : Fin faces) : (s.oriented j e)^2 = (j e)^2 := by
  cases h : s.forward e <;> simp [oriented, h]

theorem voltageJump_eq (p : Fin cells → ℚ) :
    s.voltageJump p = ∑ i, (c.conductance (s.internal i))⁻¹ * s.oriented (c.replay p) (s.internal i) := by
  simp only [s.internal_drop, voltageJump, Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ (fun i => p (s.cell i))).symm.trans
    (Fin.sum_univ_castSucc (fun i => p (s.cell i)))
  linarith only [h]

theorem resistance_pos : 0 < s.resistance := by
  letI : Nonempty (Fin n) := ⟨⟨0, s.nonempty⟩⟩
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (c.conductance_pos (s.internal i))) Finset.univ_nonempty

private theorem quadratic_nonnegative (p : Fin cells → ℚ) (u v w : ℚ)
    (hq : ∀ i, let j := s.oriented (c.replay p) (s.internal i); 0 ≤ u*j^2+v*j+w) :
    0 ≤ u*s.heat p + v*s.voltageJump p + w*s.resistance := by
  rw [s.voltageJump_eq, heat, resistance]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Circuit.faceHeat]
  apply Finset.sum_nonneg
  intro i _
  rw [div_eq_mul_inv, ← s.oriented_sq]
  calc
    0 ≤ (c.conductance (s.internal i))⁻¹ * (u*(s.oriented (c.replay p) (s.internal i))^2 +
        v*s.oriented (c.replay p) (s.internal i) + w) :=
      mul_nonneg (inv_pos.mpr (c.conductance_pos (s.internal i))).le (hq i)
    _ = _ := by ring

/-- All five entries come from the same steady replay on the original graph. -/
theorem bounds {p : Fin cells → ℚ} (hp : c.Steady p) (hports : s.NonnegativePorts) :
    Bounds (s.entrance p) (s.exitCurrent p) s.resistance (s.voltageJump p) (s.heat p) := by
  let a := s.entrance p
  let b := s.exitCurrent p
  let R := s.resistance
  let D := s.voltageJump p
  let H := s.heat p
  let m := D/R
  have hR : 0 < R := s.resistance_pos
  have hm : R*m = D := by dsimp [m]; field_simp
  have mono := s.current_monotone hp hports
  have lo (i : Fin n) : a ≤ s.oriented (c.replay p) (s.internal i) := mono (Fin.zero_le _)
  have hi (i : Fin n) : s.oriented (c.replay p) (s.internal i) ≤ b := mono (Fin.le_last _)
  have lower : 0 ≤ 0*H + 1*D + (-a)*R :=
    s.quadratic_nonnegative p 0 1 (-a) (fun i => by dsimp; linarith only [lo i])
  have upper : 0 ≤ 0*H + (-1)*D + b*R :=
    s.quadratic_nonnegative p 0 (-1) b (fun i => by dsimp; linarith only [hi i])
  have centered : 0 ≤ 1*H + (-2*m)*D + m^2*R := s.quadratic_nonnegative p 1 (-2*m) (m^2)
    (fun i => by dsimp; nlinarith only [sq_nonneg (s.oriented (c.replay p) (s.internal i)-m)])
  have secant : 0 ≤ (-1)*H + (a+b)*D + (-a*b)*R := s.quadratic_nonnegative p (-1) (a+b) (-a*b)
    (fun i => by dsimp; nlinarith only [mul_nonneg (sub_nonneg.mpr (lo i)) (sub_nonneg.mpr (hi i))])
  change Bounds a b R D H
  rw [← hm] at lower upper centered secant ⊢
  exact (bounds_iff_mean hR).mpr ⟨(mul_le_mul_iff_right₀ hR).mp (by nlinarith only [lower]),
    (mul_le_mul_iff_right₀ hR).mp (by nlinarith only [upper]),
    by nlinarith only [centered], by nlinarith only [secant]⟩

end Path

end Max.CollapsingLayerHeat
