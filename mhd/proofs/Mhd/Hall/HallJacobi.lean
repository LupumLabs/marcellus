import Mhd.Hall.NativeHallGuide

/-!
# A Jacobi counterexample for the native Hall update

Unit Hall coefficient and zero guide are used throughout. Linear observables
are represented by face densities in the volume metric. Their bracket is
again linear in the magnetic state.
-/

namespace Mhd.HallJacobi

open Mhd.HallAdjoint (Triple dot hallCross)
open Mhd.HallAdjoint.Periodic (Field Wraps pair)
open Mhd.NativeHallGuide

noncomputable section

variable {S : Type*} [Fintype S]

private abbrev U (m : Grid S) (u : Density S) := gatherEdges m (current m u)
private abbrev V (m : Grid S) (b : Density S) := gatherEdges m (pairing m b)

private def backFace (m : Grid S) (a : Density S) : Density S := fun q ↦
  (forwardAverage m.wraps.x.symm a.x q, forwardAverage m.wraps.y.symm a.y q,
    forwardAverage m.wraps.z.symm a.z q)

private theorem sum_average (s : Equiv.Perm S) (a b : S → ℝ) :
    (∑ q, a q * forwardAverage s b q) = ∑ q, forwardAverage s.symm a q * b q := by
  have move : (∑ q, a q * b (s q)) = ∑ q, a (s.symm q) * b q := by
    simpa using Equiv.sum_comp s (fun q ↦ a (s.symm q) * b q)
  simp only [forwardAverage_apply, mul_div_assoc', div_mul_eq_mul_div, mul_add, add_mul,
    ← Finset.sum_div, Finset.sum_add_distrib, move]

private theorem backFace_adjoint (m : Grid S) (a b : Density S) :
    metricPair m a (gatherFaces m b) = metricPair m (backFace m a) b := by
  simp only [metricPair, pair, dot, Finset.sum_add_distrib]
  congr 1
  change ((∑ q, a.x q * forwardAverage m.wraps.x b.x q) +
    (∑ q, a.y q * forwardAverage m.wraps.y b.y q) +
    ∑ q, a.z q * forwardAverage m.wraps.z b.z q) = _
  rw [sum_average, sum_average, sum_average]
  rfl

private theorem pair_comm (m : Grid S) (a b : Density S) :
    metricPair m a b = metricPair m b a := by simp [metricPair, pair, dot, mul_comm]

private theorem pair_neg (m : Grid S) (a b : Density S) :
    metricPair m (-a) b = -metricPair m a b := by
  unfold metricPair pair
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  dsimp [dot]
  ring

/-- Covector of the bracket of two linear observables, using the native adjoints. -/
def gradient (m : Grid S) (u v : Density S) : Density S :=
  -backFace m (gatherEdges m (scatter m fun q ↦ hallCross 1 (U m u q) (U m v q)))

/-- The associated bivector uses the native magnetic energy gradient `b` when `v = b`. -/
def action (m : Grid S) (b v : Density S) : Density S :=
  -curl m (scatter m fun q ↦ hallCross 1 (U m v q) (V m b q))

/-- On all states the bracket covector and the Faraday action give the same pairing. -/
theorem gradient_action (m : Grid S) (b u v : Density S) :
    metricPair m (gradient m u v) b = metricPair m u (action m b v) := by
  rw [gradient, pair_neg, ← backFace_adjoint, ← scatter_adjoint,
    pair_comm m _ (scatter m (gatherFaces m b)), scatter_adjoint]
  rw [action, pair_comm m u, pair_neg, pair_comm m (curl m _), curl_adjoint, scatter_adjoint]
  congr 1
  unfold metricPair pair
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  dsimp [V, pairing, dot, hallCross]
  ring

omit [Fintype S] in
theorem action_energy (m : Grid S) (b : Density S) :
    action m b b = -curl m (electricField m (fun _ ↦ 1) b) := rfl

/-- The coefficient of the linear energy variation is the covector represented by `b`. -/
theorem energy_along (m : Grid S) (b d : Density S) (t : ℝ) :
    energy m (b + t • d) = energy m b + t * metricPair m b d + t ^ 2 * energy m d := by
  have row (q : S) : dot ((b + t • d) q) ((b + t • d) q) =
      dot (b q) (b q) + (2 * t) * dot (b q) (d q) + t ^ 2 * dot (d q) (d q) := by
    dsimp [dot]
    ring
  simp only [energy, metricPair, pair, row, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fintype S] in
/-- The bracket depends on the two covectors through their adjoint currents. -/
theorem gradient_congr (m : Grid S) {u u' v v' : Density S}
    (hu : current m u = current m u') (hv : current m v = current m v') :
    gradient m u v = gradient m u' v' := by simp only [gradient, U, hu, hv]

private theorem pair_point (m : Grid S) [DecidableEq S] (a : Density S) (q : S) (d : Triple) :
    metricPair m a (fun i ↦ if i = q then d else 0) = m.volume * dot (a q) d := by
  have row (i : S) : dot (a i) (if i = q then d else 0) = if i = q then dot (a i) d else 0 := by
    split <;> simp [*, dot]
  simp [metricPair, pair, row]

/-- Two covectors induce the same observable on all curls exactly when their native
adjoint currents agree. This makes the bracket independent of the representatives. -/
theorem observables_agree_iff (m : Grid S) (u v : Density S) :
    (∀ a, metricPair m u (curl m a) = metricPair m v (curl m a)) ↔ current m u = current m v := by
  classical
  simp only [curl_adjoint]
  refine ⟨fun h ↦ ?_, fun h a ↦ by rw [h]⟩
  funext q
  have coord (d : Triple) : dot (current m u q) d = dot (current m v q) d := by
    have eq := h (fun i ↦ if i = q then d else 0)
    rw [pair_point, pair_point] at eq
    exact mul_left_cancel₀ m.volume_pos.ne' eq
  exact Prod.ext (by simpa [dot] using coord (1, 0, 0))
    (Prod.ext (by simpa [dot] using coord (0, 1, 0)) (by simpa [dot] using coord (0, 0, 1)))

/-- Left-nested bracket of three linear observables at the given face state. -/
def nested (m : Grid S) (b u v w' : Density S) : ℝ :=
  metricPair m (gradient m (gradient m u v) w') b

abbrev Site := Fin 3 × Fin 3 × Fin 1

def grid : Grid Site where
  wraps := Mhd.HallAdjoint.Periodic.cartesian 3 3 1
  spacing := (1, 1, 1)
  spacing_pos := by norm_num

-- The rational fields below use the same wraps, with unit lengths and volume.
private abbrev QTriple := ℚ × ℚ × ℚ
private abbrev QField := Site → QTriple
private def lift (a : QField) : Density Site := fun q ↦ ((a q).1, (a q).2.1, (a q).2.2)
private abbrev w := grid.wraps

private def diff (s : Equiv.Perm Site) (f : Site → ℚ) (q : Site) := f q - f (s.symm q)
private def avg (s : Equiv.Perm Site) (f : Site → ℚ) (q : Site) := (f q + f (s q)) / 2

private def qCurrent (a : QField) : QField := fun q ↦
  (diff w.y (fun i ↦ (a i).2.2) q - diff w.z (fun i ↦ (a i).2.1) q,
   diff w.z (fun i ↦ (a i).1) q - diff w.x (fun i ↦ (a i).2.2) q,
   diff w.x (fun i ↦ (a i).2.1) q - diff w.y (fun i ↦ (a i).1) q)

private def qGather (a : QField) : QField := fun q ↦
  (avg w.y (avg w.z (fun i ↦ (a i).1)) q,
   avg w.z (avg w.x (fun i ↦ (a i).2.1)) q,
   avg w.x (avg w.y (fun i ↦ (a i).2.2)) q)

private def qScatter (a : QField) : QField := fun q ↦
  (avg w.z.symm (avg w.y.symm (fun i ↦ (a i).1)) q,
   avg w.x.symm (avg w.z.symm (fun i ↦ (a i).2.1)) q,
   avg w.y.symm (avg w.x.symm (fun i ↦ (a i).2.2)) q)

private def qBackFace (a : QField) : QField := fun q ↦
  (avg w.x.symm (fun i ↦ (a i).1) q, avg w.y.symm (fun i ↦ (a i).2.1) q,
    avg w.z.symm (fun i ↦ (a i).2.2) q)

private def qCross (a b : QField) : QField := fun q ↦
  (((a q).2.1 * (b q).2.2 - (a q).2.2 * (b q).2.1),
   ((a q).2.2 * (b q).1 - (a q).1 * (b q).2.2),
   ((a q).1 * (b q).2.1 - (a q).2.1 * (b q).1))

private def qGradient (a b : QField) : QField :=
  -qBackFace (qGather (qScatter (qCross (qGather (qCurrent a)) (qGather (qCurrent b)))))

private theorem current_lift (a : QField) : current grid (lift a) = lift (qCurrent a) := by
  funext q
  simp [current, qCurrent, diff, lift, w, grid, Field.ofComponents, Field.x, Field.y, Field.z]

private theorem gather_lift (a : QField) : gatherEdges grid (lift a) = lift (qGather a) := by
  funext q
  simp [gatherEdges, qGather, avg, lift, w, Field.ofComponents, Field.x, Field.y, Field.z,
    Module.End.mul_apply]

private theorem scatter_lift (a : QField) : scatter grid (lift a) = lift (qScatter a) := by
  funext q
  simp [scatter, qScatter, avg, lift, w, Field.ofComponents, Field.x, Field.y, Field.z,
    Module.End.mul_apply]

private theorem back_lift (a : QField) : backFace grid (lift a) = lift (qBackFace a) := by
  funext q
  simp [backFace, qBackFace, avg, lift, w, Field.x, Field.y, Field.z]

private theorem cross_lift (a b : QField) :
    (fun q ↦ hallCross 1 (lift a q) (lift b q)) = lift (qCross a b) := by
  funext q
  simp [hallCross, lift, qCross]

private theorem gradient_lift (a b : QField) : gradient grid (lift a) (lift b) =
    lift (qGradient a b) := by
  simp only [gradient, U, current_lift, gather_lift, cross_lift, scatter_lift, back_lift, qGradient]
  funext q
  simp [lift]

private def point (i : Site) (v : QTriple) : QField := fun q ↦ if q = i then v else 0
private def x₀ := point (0, 0, 0) (1, 0, 0)
private def z₀ := point (0, 0, 0) (0, 0, 1)
private def z₁ := point (0, 1, 0) (0, 0, 1)

/-- Positive coordinate face covectors at the stated lower-vertex anchors. -/
def xAtOrigin : Density Site := lift x₀
def zAtOrigin : Density Site := lift z₀
def zAtYOne : Density Site := lift z₁

/-- The state is the native curl of one positive axial edge. -/
def state : Density Site := curl grid zAtOrigin

theorem state_closed : divergence grid state = 0 := divergence_curl grid _

private theorem pair_state (a : QField) :
    metricPair grid (lift a) state = (((qCurrent a (0, 0, 0)).2.2 : ℚ) : ℝ) := by
  rw [state, zAtOrigin, curl_adjoint, current_lift]
  simp [metricPair, Grid.volume, grid, pair, dot, lift, z₀, point, apply_ite]

/-- The three inner gradients expressed in native face coordinates. -/
private def uv : QField := fun q ↦
  (0, ((if q.1 = 0 then 2 else 1) * (if q.2.1 = 2 then 2 else 1) : ℚ) / 64, 0)
private def wu : QField := fun q ↦
  (((if q.1 = 1 then 0 else 1) * (if q.2.1 = 1 then 2 else 1) : ℚ) / 64,
   ((if q.1 = 0 then 2 else 1) * (if q.2.1 = 1 then 0 else 1) : ℚ) / 64, 0)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem inner_tables :
    qGradient x₀ z₀ = uv ∧ qGradient z₀ z₁ = 0 ∧ qGradient z₁ x₀ = wu := by
  refine ⟨?_, ?_, ?_⟩
  all_goals funext q
  all_goals decide +revert +kernel

/-- In left-nested cyclic order, the Jacobi sum is nonzero on the exact leaf. -/
theorem native_jacobi_counterexample :
    nested grid state xAtOrigin zAtOrigin zAtYOne = 0 ∧
    nested grid state zAtOrigin zAtYOne xAtOrigin = 0 ∧
    nested grid state zAtYOne xAtOrigin zAtOrigin = -(1 / 2048 : ℝ) := by
  have vals :
    (qCurrent (qGradient uv z₁) (0, 0, 0)).2.2 = 0 ∧
    (qCurrent (qGradient 0 x₀) (0, 0, 0)).2.2 = 0 ∧
    (qCurrent (qGradient wu z₀) (0, 0, 0)).2.2 = -(1 / 2048 : ℚ) := by decide +kernel
  simp only [nested, xAtOrigin, zAtOrigin, zAtYOne, gradient_lift, inner_tables.1,
    inner_tables.2.1, inner_tables.2.2, pair_state, vals.1, vals.2.1, vals.2.2]
  norm_num

/-- Jacobi fails even when quantified only over magnetic states in the range of native curl. -/
theorem not_jacobi_on_curls : ¬ ∀ a u v w' : Density Site,
    nested grid (curl grid a) u v w' + nested grid (curl grid a) v w' u +
      nested grid (curl grid a) w' u v = 0 := by
  intro h
  have eq := h zAtOrigin xAtOrigin zAtOrigin zAtYOne
  change nested grid state _ _ _ + nested grid state _ _ _ + nested grid state _ _ _ = 0 at eq
  obtain ⟨hu, hv, hw⟩ := native_jacobi_counterexample
  rw [hu, hv, hw] at eq
  norm_num at eq


end

end Mhd.HallJacobi
