import Navier.Analysis.ShearColumnCurvatureBound
import Navier.Analysis.ShearSchur

/-!
# Finite curvature certificate for arbitrary real coordinates

Use one coordinate for each real phase and two for the normalized
means. The decomposition and Parseval identities concern the resolved
launch only. Neither the velocity path nor the detector is truncated.
Integer Schur elimination handles the large signed couplings. The
remaining row test charges off-diagonal errors at both ends of each
edge and retains the sign of every diagonal.
-/

namespace Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

open BranchWork Navier.Shear.Joint.Schur
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}
  {M : ι → ι → ℝ} {x : ι → ℝ} {a : ℝ}

/-- Only the diagonal comparison is one-sided. -/
def charge (M : ι → ι → ℝ) (i k : ι) := if i = k then M i k else |M i k|

theorem row_bound (sym : ∀ i ∈ s, ∀ k ∈ s, M i k = M k i)
    (row : ∀ i ∈ s, ∑ k ∈ s, charge M i k ≤ a) (x : ι → ℝ) :
    ∑ i ∈ s, ∑ k ∈ s, M i k*x i*x k ≤ a * ∑ i ∈ s, (x i)^2 := by
  have edge (i : ι) (hi : i ∈ s) (k : ι) (hk : k ∈ s) :
      2*(M i k*x i*x k) ≤ charge M i k*(x i)^2 + charge M k i*(x k)^2 := by
    by_cases eq : i = k
    · subst k
      simp only [charge,if_true]
      exact le_of_eq (by ring)
    rw [charge,charge,if_neg eq,if_neg (Ne.symm eq),sym k hk i hi]
    rcases le_total 0 (M i k) with h | h
    · rw [abs_of_nonneg h]
      linarith only [mul_nonneg h (sq_nonneg (x i-x k))]
    rw [abs_of_nonpos h]
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x i+x k))]
  have bound := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (edge i hi)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at bound
  rw [Finset.sum_comm (f := fun i k => charge M k i*(x k)^2)] at bound
  have half : (∑ i ∈ s, ∑ k ∈ s, charge M i k*(x i)^2) ≤ a * ∑ i ∈ s, (x i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
  linarith only [half,bound]

variable {H V X W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace Jet

variable (j : Jet H V X W) (c : Trial H V X W) (u : ι → V)

def sym (i k : ι) := (j.form c (u i) (u k) + j.form c (u k) (u i))/2

omit [DecidableEq ι] in
theorem coordinates (s : Finset ι) (x : ι → ℝ) :
    let w := ∑ i ∈ s, x i • u i
    j.form c w w = ∑ i ∈ s, ∑ k ∈ s, j.sym c u i k*x i*x k := by
  intro w
  change j.bilinear c w w = _
  simp only [w,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have term (i k : ι) : j.sym c u i k*x i*x k =
      (x i*(x k*j.bilinear c (u i) (u k)) + x k*(x i*j.bilinear c (u k) (u i)))/2 := by
    change j.sym c u i k*x i*x k =
      (x i*(x k*j.form c (u i) (u k)) + x k*(x i*j.form c (u k) (u i)))/2
    unfold sym
    ring
  simp only [term,← Finset.sum_div,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i k => x k*(x i*j.bilinear c (u k) (u i)))]
  ring_nf
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Compare an integer matrix to the negative scaled symmetric trial form.
The row condition allows interval bounds on all matrix entries.
The basis may be reordered to improve the pivots. -/
theorem curvature {w : V} {scale γ : ℝ} (ids : List ι) (entry : ι → ι → ℤ)
    (pos : 0 < scale) (nd : ids.Nodup)
    (symmetric : ∀ i ∈ ids.toFinset, ∀ k ∈ ids.toFinset, entry i k = entry k i)
    (ok : check integerStep ids entry = true)
    (row : ∀ i ∈ ids.toFinset, ∑ k ∈ ids.toFinset,
      charge (fun a b => (entry a b : ℝ) + scale * j.sym c u a b) i k ≤ -scale*γ)
    (x : ι → ℝ) (assemble : w = ∑ i ∈ ids.toFinset, x i • u i)
    (mass : ‖w‖^2 = ∑ i ∈ ids.toFinset, (x i)^2) :
    j.form c w w ≤ -γ*‖w‖^2 := by
  have psd := check_sound integerStep_exact ids entry nd symmetric ok x
  have err := row_bound (M := fun a b => (entry a b : ℝ) + scale * j.sym c u a b)
    (by intro i hi k hk; rw [symmetric i hi k hk,sym,sym,add_comm (j.form c (u i) (u k))]) row x
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at err
  rw [mass,assemble,j.coordinates]
  apply le_of_mul_le_mul_left _ pos
  simp only [mul_assoc] at psd ⊢
  linarith only [psd,err]

end Jet

end
end Navier.Shear.Nonlinear.Column.LaunchTail.Curvature

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.row_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.row_bound

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.coordinates

/-- info: 'Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.curvature' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.curvature
