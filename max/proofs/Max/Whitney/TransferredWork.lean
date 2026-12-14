import Max.Heat.CurrentCertificate
import Max.BackwardEuler.ReducedDrag

/-!
# Transferred work from a certified periodic current

Match the coupled periodic row to the circuit incidence model. At fixed velocity, the
mechanical power is `dot u (transfer i) = dot (motion u) i`. The constitutive
motional voltage in the incidence circuit therefore has the opposite sign to `motion u`.
All powers and bounds in this module use exact rational data.
-/

namespace Max.TransferredWork

open CurrentCertificate ReducedDrag

set_option autoImplicit false

/-- Index one ordered row as cells or faces, with index 2 carrying the face seam. -/
def rowValues (r : Row) (e : Fin 3) : Rat :=
  Fin.cases r.at0 (Fin.cases r.at1 (fun _ => r.at2)) e

private theorem finThree (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by omega

private theorem finiteSumThree (f : Fin 3 → Rat) :
    finiteSum f = f 0 + f 1 + f 2 := by
  simp only [finiteSum, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, Rat.add_zero]
  exact (Rat.add_assoc (f 0) (f 1) (f 2)).symm

/-- The cycle 0 → 1 → 2 → 0 with the coupled periodic weights and velocity held fixed. -/
def circuit (w u : Row) (hw : positiveWeights w) : Circuit 3 0 3 where
  tail := .cell
  head := fun e => .cell (e + 1)
  conductance := rowValues w
  conductance_pos := by
    obtain ⟨h0, h1, h2⟩ := hw
    intro e
    rcases finThree e with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  electrodePotential := Fin.elim0
  motionalVoltage := fun e => -rowValues (motion u) e
  portInflow := fun _ => 0

private theorem cycleDrop (p : Row) (e : Fin 3) :
    rowValues p e - rowValues p (e + 1) = rowValues (drop p) e := by
  rcases finThree e with rfl | rfl | rfl <;> rfl

/-- The incidence replay and coupled endpoint constitutive current agree on all three faces. -/
theorem replay_eq_current (w u p : Row) (hw : positiveWeights w) :
    (circuit w u hw).replay (rowValues p) = rowValues (current w u p) := by
  funext e
  change rowValues w e * ((rowValues p e - rowValues p (e + 1)) +
    (-rowValues (motion u) e + ((0 : Rat) - 0))) = rowValues (current w u p) e
  rw [cycleDrop, Rat.sub_self, Rat.add_zero, ← Rat.sub_eq_add_neg]
  rcases finThree e with rfl | rfl | rfl <;> rfl

/-- The two balance operators agree after reversing the outflow and inflow signs. -/
theorem outflow_eq_neg_netInflow (w u i : Row) (hw : positiveWeights w) :
    (circuit w u hw).outflow (rowValues i) = fun v => -rowValues (netInflow i) v := by
  funext v
  unfold Circuit.outflow
  rw [finiteSumThree]
  rcases finThree v with rfl | rfl | rfl
  · change (1 - 0) * i.at0 + (0 - 0) * i.at1 + (0 - 1) * i.at2 = -(i.at2 - i.at0)
    grind
  · change (0 - 1) * i.at0 + (1 - 0) * i.at1 + (0 - 0) * i.at2 = -(i.at0 - i.at1)
    grind
  · change (0 - 0) * i.at0 + (0 - 1) * i.at1 + (1 - 0) * i.at2 = -(i.at1 - i.at2)
    grind

/-- The circuit steady condition is exactly zero coupled inflow on all cells, including the gauge. -/
theorem steady_iff_netInflow_zero (w u p : Row) (hw : positiveWeights w) :
    (circuit w u hw).Steady (rowValues p) ↔ netInflow (current w u p) = ⟨0, 0, 0⟩ := by
  unfold Circuit.Steady Circuit.Feasible
  rw [replay_eq_current, outflow_eq_neg_netInflow]
  let i := netInflow (current w u p)
  change (∀ v : Fin 3, -rowValues i v = 0) ↔ i = ⟨0, 0, 0⟩
  constructor
  · intro h
    have h0 : -i.at0 = 0 := h 0
    have h1 : -i.at1 = 0 := h 1
    have h2 : -i.at2 = 0 := h 2
    apply Row.ext <;> grind
  · intro h v
    rw [h]
    rcases finThree v with rfl | rfl | rfl <;> rfl

private def difference (a b : Row) : Row :=
  ⟨a.at0 - b.at0, a.at1 - b.at1, a.at2 - b.at2⟩

private theorem rowValues_difference (a b : Row) :
    rowValues (difference a b) = fun e => rowValues a e - rowValues b e := by
  funext e
  rcases finThree e with rfl | rfl | rfl <;> rfl

private theorem current_difference (w u p pStar : Row) :
    difference (current w u p) (current w u pStar) = weighted w (drop (difference p pStar)) := by
  apply Row.ext <;> simp only [difference, current, voltage, weighted, drop] <;> grind

private theorem weighted_square_div (g x : Rat) (hg : 0 < g) :
    (g * x) ^ 2 / g = x * (g * x) := by
  calc
    _ = (x * (g * x)) * g / g := by congr 1; grind
    _ = _ := Rat.mul_div_cancel (Rat.ne_of_gt hg)

private theorem heat_of_weighted_current (w u x : Row) (hw : positiveWeights w) :
    (circuit w u hw).heat (rowValues (weighted w x)) = dot x (weighted w x) := by
  obtain ⟨h0, h1, h2⟩ := hw
  unfold Circuit.heat
  rw [finiteSumThree]
  change (w.at0 * x.at0) ^ 2 / w.at0 + (w.at1 * x.at1) ^ 2 / w.at1 +
    (w.at2 * x.at2) ^ 2 / w.at2 = dot x (weighted w x)
  rw [weighted_square_div _ _ h0, weighted_square_div _ _ h1, weighted_square_div _ _ h2]
  rfl

/-- Weighted Cauchy–Schwarz on the three faces via the sum of pairwise squared minors. -/
private theorem weighted_cauchySchwarz (w a b : Row) (hw : positiveWeights w) :
    dot a (weighted w b) ^ 2 ≤ dot a (weighted w a) * dot b (weighted w b) := by
  obtain ⟨h0, h1, h2⟩ := hw
  let s01 := w.at0 * w.at1 * (a.at0 * b.at1 - a.at1 * b.at0) ^ 2
  let s02 := w.at0 * w.at2 * (a.at0 * b.at2 - a.at2 * b.at0) ^ 2
  let s12 := w.at1 * w.at2 * (a.at1 * b.at2 - a.at2 * b.at1) ^ 2
  have h01 : 0 ≤ s01 := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt h0) (Rat.le_of_lt h1)) Lean.Grind.OrderedRing.sq_nonneg
  have h02 : 0 ≤ s02 := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt h0) (Rat.le_of_lt h2)) Lean.Grind.OrderedRing.sq_nonneg
  have h12 : 0 ≤ s12 := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt h1) (Rat.le_of_lt h2)) Lean.Grind.OrderedRing.sq_nonneg
  have hIdentity :
      dot a (weighted w a) * dot b (weighted w b) - dot a (weighted w b) ^ 2 = s01 + s02 + s12 := by
    simp only [dot, weighted, s01, s02, s12]
    grind
  apply (Rat.le_iff_sub_nonneg _ _).2
  rw [hIdentity]
  exact Rat.add_nonneg (Rat.add_nonneg h01 h02) h12

/-- Signed difference of mechanical power paired with the same native velocity. -/
def workError (w u p pStar : Row) : Rat :=
  dot u (transfer (current w u p)) - dot u (transfer (current w u pStar))

private theorem workError_eq_dot (w u p pStar : Row) :
    workError w u p pStar = dot (motion u) (weighted w (drop (difference p pStar))) := by
  unfold workError
  rw [transfer_adjoint, transfer_adjoint, ← current_difference w u p pStar]
  simp only [dot, difference]
  grind

/-- The fixed-velocity work error is controlled by the resistance-weighted current error. -/
theorem workErrorSq_le_currentError (w u p pStar : Row) (hw : positiveWeights w) :
    workError w u p pStar ^ 2 ≤ voltageNormSq w u *
      (circuit w u hw).currentErrorSq (rowValues p) (rowValues pStar) := by
  unfold Circuit.currentErrorSq
  rw [workError_eq_dot, replay_eq_current, replay_eq_current, ← rowValues_difference, current_difference,
    heat_of_weighted_current]
  exact weighted_cauchySchwarz w (motion u) (drop (difference p pStar)) hw

private theorem workErrorSq_le_of_error_bound (w u p pStar : Row) (hw : positiveWeights w) {U : Rat}
    (h : (circuit w u hw).currentErrorSq (rowValues p) (rowValues pStar) ≤ U) :
    workError w u p pStar ^ 2 ≤ voltageNormSq w u * U := by
  have hNorm : 0 ≤ voltageNormSq w u := by
    unfold voltageNormSq
    rw [← heat_of_weighted_current w u (motion u) hw]
    exact (circuit w u hw).heat_nonneg _
  exact Rat.le_trans (workErrorSq_le_currentError w u p pStar hw)
    (Rat.mul_le_mul_of_nonneg_left h hNorm)

/-- A fully feasible witness bounds squared mechanical work error through its exact gap. -/
theorem workErrorSq_le_gap (w u p pStar : Row) (hw : positiveWeights w) {f : Fin 3 → Rat}
    (hStar : (circuit w u hw).Steady (rowValues pStar))
    (hFlow : (circuit w u hw).Feasible f) :
    workError w u p pStar ^ 2 ≤ voltageNormSq w u * (circuit w u hw).gap (rowValues p) f :=
  workErrorSq_le_of_error_bound w u p pStar hw ((circuit w u hw).currentError_le_gap hStar hFlow)

/-- A successful exact gap check bounds the squared error of the transferred endpoint work. -/
theorem workErrorSq_le_certifiedGap (w u p pStar : Row) (hw : positiveWeights w) {f : Fin 3 → Rat}
    {U : Rat} (hStar : (circuit w u hw).Steady (rowValues pStar))
    (hGap : (circuit w u hw).certifyGap (rowValues p) f = some U) :
    workError w u p pStar ^ 2 ≤ voltageNormSq w u * U :=
  workErrorSq_le_of_error_bound w u p pStar hw ((circuit w u hw).certifyGap_sound hStar hGap)

/-- The periodic half-inverse gradient fixture attains the bound with the exact zero witness. -/
theorem halfInverse_fixture_sharp :
    let c := circuit fixtureWeights fixtureVelocity fixture_gradient.1
    let p := approximatePotential fixtureWeights fixtureVelocity (1 / 2)
    let pStar := pinned fixturePotential
    c.Steady (rowValues pStar) ∧
      c.certifyGap (rowValues p) (fun _ => 0) = some (13 / 16) ∧
      workError fixtureWeights fixtureVelocity p pStar = -13 / 8 ∧
      workError fixtureWeights fixtureVelocity p pStar ^ 2 =
        voltageNormSq fixtureWeights fixtureVelocity * (13 / 16) := by
  dsimp only
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (steady_iff_netInflow_zero _ _ _ _).mpr (by decide +kernel)

end Max.TransferredWork
