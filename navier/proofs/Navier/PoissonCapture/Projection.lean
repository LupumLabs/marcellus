import Navier.PoissonCapture.Grid
import Navier.PoissonCapture.Inversion

/-! Real analysis and weighted synthesis on the tensor grid. The FFT's
implementation of these sums remains an executable boundary. -/

namespace Navier.PoissonCapture.Grid

open Finset Aeneas Aeneas.Std Result NavierPoissonCapture
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {d : ℕ} (g : Grid d)

/-- The coefficients stored before paired division have no synthesis factor. -/
def analyze (u : g.Site → ℝ) (k : g.Site) := ∑ x, u x * g.vector k x

def factor (k : g.Site) := ∏ i, multiplicity (g.walls i) (k i).val

theorem factor_dc : g.factor g.origin = 1 := by
  simp [factor, origin, multiplicity]

def synthesize (a : g.Site → ℝ) (x : g.Site) :=
  ∑ k, g.factor k * a k * g.vector k x

theorem complete (x y : g.Site) :
    ∑ k, g.factor k * g.vector k x * g.vector k y =
      if x = y then g.count else 0 := by
  simp only [factor, vector, component, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (k : Fin (g.n i)) =>
    multiplicity (g.walls i) k.val * basis (g.n i) (g.walls i) k.val (x i).val *
      basis (g.n i) (g.walls i) k.val (y i).val)]
  simp_rw [reconstruct_axis]
  split
  next h =>
    subst y
    simp [count, Site, Fintype.card_pi]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem recover (u : g.Site → ℝ) (x : g.Site) :
    g.synthesize (g.analyze u) x = g.count * u x := by
  simp only [synthesize, analyze, mul_sum, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ y, (∑ k, g.factor k * g.vector k x * g.vector k y) * u y := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [complete, ite_mul]

def pressure (a : g.Site → ℝ) (k : g.Site) : ℝ :=
  coefficient (decide (k = g.origin)) g.count (a k) (g.diagonal k)

/-- A paired call computes these pressure coefficients when the two
lines share the frequency along the transformed axis. -/
theorem pair_pressure (a : g.Site → ℝ) (axis : Fin d) (k l : g.Site)
    (share : k axis = l axis) (partner : l ≠ g.origin) (tiny : ℝ → Bool) :
    (do
      let s ← mode.scale byte neg div g.count
      mode.pair cp byte add mul div (BuiltinFn _ _) (decide (k = g.origin)) (a k, a l)
        (g.weight k axis)
        (∑ i ∈ univ.erase axis, g.weight k i, some (∑ i ∈ univ.erase axis, g.weight l i))
        s (fun x => ok (tiny x))) = ok (g.pressure a k, g.pressure a l) := by
  have step : g.weight k axis = g.weight l axis := by rw [weight, weight, share]
  rw [pair]
  simp only [pressure, Option.getD, add_sum_erase _ _ (mem_univ axis)]
  rw [step, add_sum_erase _ _ (mem_univ axis)]
  simp [coefficient, diagonal, partner]

theorem total (a : g.Site → ℝ) :
    ∑ x, g.synthesize a x = g.count * a g.origin := by
  unfold synthesize
  rw [sum_comm, sum_eq_single g.origin]
  · simp [dc, count, factor_dc]
  · intro k _ h
    rw [← mul_sum, ac g h, mul_zero]
  · simp

theorem zero_mean (a : g.Site → ℝ) :
    ∑ x, g.synthesize (g.pressure a) x = 0 := by
  rw [total]
  simp [pressure, coefficient]

theorem linear (a : g.Site → ℝ) (x : g.Site) :
    g.laplacian (g.synthesize a) x = ∑ k, g.factor k * a k * g.laplacian (g.vector k) x := by
  simp only [laplacian, synthesize, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem invert (a : g.Site → ℝ) (x k : g.Site) :
    g.count * (g.factor k * g.pressure a k * g.laplacian (g.vector k) x) =
      g.factor k * a k * g.vector k x - (if k = g.origin then a k else 0) := by
  rw [eigenvector]
  by_cases dcMode : k = g.origin
  · simp [pressure, coefficient, dcMode, dc, factor_dc]
  simp only [pressure, coefficient, decide_eq_true_eq, if_neg dcMode, sub_zero]
  have s := equation g.count_pos (a k) ((g.diagonal_zero k).not.mpr dcMode)
  calc
    _ = g.factor k * (-(g.count * g.diagonal k) * answer g.count (a k) (g.diagonal k)) *
        g.vector k x := by ring
    _ = _ := by rw [s]

/-- Applying the captured coefficient formula to the real transform
solves the stencil after removing the spatial mean. -/
theorem poisson (rhs : g.Site → ℝ) (x : g.Site) :
    g.laplacian (g.synthesize (g.pressure (g.analyze rhs))) x =
      rhs x - (∑ y, rhs y) / g.count := by
  have dcMode : g.analyze rhs g.origin = ∑ y, rhs y := by simp [analyze, dc]
  apply mul_left_cancel₀ g.count_pos.ne'
  rw [linear, mul_sum]
  simp_rw [invert]
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), dcMode,
    ← synthesize, recover, mul_sub, mul_div_cancel₀ _ g.count_pos.ne']

end
/-- info: 'Navier.PoissonCapture.Grid.pair_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_pressure

/-- info: 'Navier.PoissonCapture.Grid.zero_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_mean

/-- info: 'Navier.PoissonCapture.Grid.poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poisson

/-- info: 'Navier.PoissonCapture.Grid.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recover

end Navier.PoissonCapture.Grid
