import Navier.Analysis.ShearColumnReachableTail
import Navier.Analysis.ShearColumnDiagonalPrice

/-!
# A smaller evaluation disk after the diagonal price test

The velocity spend in a possible violation is below 14.45. The
terminal scalar must retain the square of the unpenalized reading
so the exterior comparison cannot spend all the initial energy
and source work on dissipation.
-/

namespace Navier.Shear.Nonlinear.Column.Reachable

open Set Pair Galerkin

set_option autoImplicit false
noncomputable section

variable {V : ℝ → Velocity} {e w z D F P : ℝ → ℝ}
  {S : Finset Index} {T a Y x y I B K M N : ℝ}

theorem Correction.competitive (c : Correction V D F P S 100 K M N T)
    (positive : 0 ≤ M)
    (path : Path V e w z T) (peak : LinearPeak T)
    (s : Scalar D T a Y x y I) (launch : e 0 ≤ B) (spend : B ≤ 14.45)
    (score : 1.68 < Y - 0.192*(B + a^2)) :
    F T - F 0 ≤ P T - P 0 + (7.225*M + 17.579*N)/(K-100) := by
  have ht : 0 < T := by linarith only [peak.time.1]
  have g := c.paid path ht.le (show 0 < (2.44:ℝ) by norm_num)
  have pos := (path.modes T ⟨ht,le_rfl⟩).energy.nonneg (mass_nonneg _)
  have cap : a ≤ 1.362 := by linarith only [s.optimal,peak.coordinate.2]
  have work : I ≤ 36*0.6483 + 6*a*0.477064 := by
    linarith only [s.source,s.norm,peak.time.2,mul_le_mul_of_nonneg_right peak.coordinate.1.le s.norm]
  have paid : 2.44/2*((e 0-e T)/2) + 1/(2*2.44)*(D T-D 0) ≤ 17.579 := by
    linarith only [score,launch,spend,work,s.balance,s.sensor,s.start,pos,cap,
      sq_nonneg (a-1.362),sq_nonneg (Y-4.81)]
  refine g.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr c.gap.le)))
  have m : (e 0-e T)/2 ≤ 7.225 := by linarith only [launch,spend,pos]
  convert! add_le_add (mul_le_mul_of_nonneg_left m positive)
    (mul_le_mul_of_nonneg_left paid c.scalar) using 1 <;> ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite comparison is needed only at the optimizing scalar launch
of a possible violation. The launch and terminal tests refer to that
same scalar, with velocity means included in the spend. -/
structure Test (c : Response H) (T K M N : ℝ) where
  velocity : ℝ → Velocity
  energy : ℝ → ℝ
  gradient : ℝ → ℝ
  laplacian : ℝ → ℝ
  dissipation : ℝ → ℝ
  storage : ℝ → ℝ
  defect : ℝ → ℝ
  active : Finset Index
  path : Path velocity energy gradient laplacian T
  launch : energy 0 ≤ c.spend
  comparison : Correction velocity dissipation storage defect active 100 K M N T
  start : storage 0 + (defect T - defect 0) ≤
    1.677027 + 0.192*(c.spend + (‖c.passive‖ / 0.384)^2)
  terminal : c.forced + ‖c.passive‖^2 / 0.384 ≤ storage T
  scalar : ∃ x y I, Scalar dissipation T (‖c.passive‖ / 0.384)
    (c.forced + ‖c.passive‖^2 / 0.384) x y I

theorem supports {c : Response H} (diagonal : DiagonalPath c T) (peak : LinearPeak T)
    (positive : 0 ≤ M) (fit : (7.225*M + 17.579*N)/(K-100) ≤ 0.002973)
    (cover : 0.723 < c.roll → c.spend < 14.45 → Nonempty (Test c T K M N)) :
    c.Supports 1.68 0.192 := by
  apply (diagonal.core_iff peak).mpr
  intro roll spend
  by_contra bad
  obtain ⟨h⟩ := cover roll spend
  obtain ⟨x,y,I,s⟩ := h.scalar
  have score : 1.68 < c.forced + ‖c.passive‖^2 / 0.384 -
      0.192*(c.spend + (‖c.passive‖ / 0.384)^2) := by
    unfold Response.Reduced at bad
    norm_num [div_pow,div_eq_mul_inv]
    linarith only [lt_of_not_ge bad]
  have paid := h.comparison.competitive positive h.path peak s h.launch spend.le score
  linarith only [paid,fit,h.start,h.terminal,score]

end
end Navier.Shear.Nonlinear.Column.Reachable

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.Correction.competitive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.Correction.competitive

/-- info: 'Navier.Shear.Nonlinear.Column.Reachable.supports' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Reachable.supports
