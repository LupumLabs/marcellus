import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChartDiff
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPhysical

/-! # From a scalar chart to the whole component

A forbidden height on either side traps the component between two
planes and the comparison sphere. The cut uses only connectedness of
the original component. Its intersection with the chart need not be
connected. A lower bound on any derivative of the reduced field now
bounds the number of actual equilibria in the full component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChart

open Electrostatics Conditioned Component BranchPhysical Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n k j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y e : Space} {R ε γ : ℝ} {f : ℝ → ℝ} {h : ℕ → ℝ → ℝ}

/-- Signed axial coordinate measured from the central root. -/
def height (x e y : Space) := ⟪e,y-x⟫

theorem norm_height (x y : Space) (unit : ‖e‖ = 1) : |height x e y| ≤ dist x y := by
  unfold height
  simpa only [unit,one_mul,← dist_eq_norm,dist_comm y x] using abs_real_inner_le_norm e (y-x)

/-- The local scalar reduction required at precision level `j`. -/
structure Reduced (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : ℕ)
    (R ε : ℝ) (f : ℝ → ℝ) : Prop where
  unit : ‖e‖ = 1
  radius : 0 < R
  close : ∀ y, dist x y ≤ R → y ∈ smallField p q (tau j) → |f (height x e y)| ≤ ε
  exit : ∀ y, dist x y = R → y ∈ smallField p q (tau j) → R/4 ≤ |height x e y|
  exact : ∀ y, dist x y ≤ R → Equilibrium p q y → f (height x e y) = 0
  inj : InjOn (height x e) {y | dist x y ≤ R ∧ Equilibrium p q y}

private theorem walls (chart : Reduced p q x e j R ε f)
    (small : x ∈ smallField p q (tau j)) {a b : ℝ}
    (left : a ∈ Icc (-(R/4)) 0) (right : b ∈ Icc 0 (R/4))
    (la : ε < |f a|) (lb : ε < |f b|)
    (hy : y ∈ connectedComponentIn (smallField p q (tau j)) x) :
    dist x y < R := by
  have atZero := chart.close x (by simpa using chart.radius.le) small
  simp only [height,sub_self,inner_zero_right] at atZero
  have an := left.2.lt_of_ne (by rintro rfl; exact la.not_ge atZero)
  have bp := right.1.lt_of_ne (by rintro rfl; exact lb.not_ge atZero)
  let barrier (z : Space) := max (dist x z - R) (max (height x e z - b) (a - height x e z))
  have cont : Continuous barrier := by
    unfold barrier height
    fun_prop
  have neg : barrier x < 0 := by
    simp [barrier,height,chart.radius,an,bp]
  by_contra! far
  have pos : 0 ≤ barrier y := le_max_of_le_left (sub_nonneg.mpr far)
  obtain ⟨z,hz,eq⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn small) hy cont.continuousOn (show (0:ℝ) ∈ Icc _ _ from
      ⟨neg.le,pos⟩)
  have sc := connectedComponentIn_subset _ _ hz
  unfold barrier at eq
  obtain ⟨dist',vals⟩ := max_le_iff.mp eq.le
  have near := sub_nonpos.mp dist'
  have close := chart.close z near sc
  obtain ⟨up,lo⟩ := max_le_iff.mp vals
  have u := (sub_nonpos.mp up).lt_of_ne (by intro eq; rw [eq] at close; exact lb.not_ge close)
  have l := (sub_nonpos.mp lo).lt_of_ne (by intro eq; rw [← eq] at close; exact la.not_ge close)
  have edge : dist x z = R := near.eq_or_lt.resolve_right fun lt =>
    eq.not_lt (max_lt (sub_neg.mpr lt) (max_lt (sub_neg.mpr u) (sub_neg.mpr l)))
  exact (chart.exit z edge sc).not_gt (abs_lt.mpr ⟨left.1.trans_lt l,u.trans_le right.2⟩)

/-- Lower derivative gain traps the full component, including approximate points. -/
theorem trapped (chart : Reduced p q x e j R ε (h 0))
    (small : x ∈ smallField p q (tau j)) (der : BranchChartDiff.Chain h (Icc (-R) R) k)
    (gain : ∀ t ∈ Icc (-R) R, γ ≤ |h k t|)
    (budget : BranchChartDiff.cost k * ε < γ * (R/4)^k)
    (hy : y ∈ connectedComponentIn (smallField p q (tau j)) x) :
    dist x y < R := by
  have rp := chart.radius
  obtain ⟨a,ha,la⟩ := BranchChartDiff.gap der gain
    (show -(R/4) < 0 by linarith) (Icc_subset_Icc (by linarith) rp.le)
    (by simpa only [zero_sub,neg_neg] using budget)
  obtain ⟨b,hb,lb⟩ := BranchChartDiff.gap der gain
    (show 0 < R/4 by linarith) (Icc_subset_Icc (by linarith) (by linarith))
    (by simpa only [sub_zero] using budget)
  exact walls chart small ha hb la lb hy

/-- Actual roots in the full component inject into at most `k` distinct scalar zeros. -/
theorem count (chart : Reduced p q x e j R ε (h 0))
    (small : x ∈ smallField p q (tau j)) (der : BranchChartDiff.Chain h (Icc (-R) R) k)
    (positive : 0 < γ) (gain : ∀ t ∈ Icc (-R) R, γ ≤ |h k t|)
    (budget : BranchChartDiff.cost k * ε < γ * (R/4)^k) :
    (cluster p q x j).encard ≤ k := by
  have inside {y} (hy : y ∈ cluster p q x j) := (trapped chart small der gain budget hy.1).le
  apply le_trans _ (BranchChartDiff.count ordConnected_Icc der
    (fun t ht => abs_pos.mp (positive.trans_le (gain t ht))))
  have sub : cluster p q x j ⊆ {y | dist x y ≤ R ∧ Equilibrium p q y} := by
    intro y hy
    exact ⟨inside hy,hy.2⟩
  refine encard_le_encard_of_injOn ?_ (chart.inj.mono sub)
  intro y hy
  exact ⟨abs_le.mp ((norm_height x y chart.unit).trans (inside hy)),
    chart.exact y (inside hy) hy.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchChart
