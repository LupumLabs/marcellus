import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCurvature
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchRank
import Max.Hypotheses.PolyMax.Scratch.Resolution.Barrier

/-! # Two roots per controlled transverse component

At precision 2^j ≥ 2L + 4W + 90, a component containing three distinct
equilibria has a weak direction at every one of them. Every such
direction fails at least one of two tests at the root itself. Either
transverse gain falls below 2^−L or the absolute normalized second
derivative along the axis falls below 2^−W. The latter has the exact
physical source formula in BranchMoment.axial.

These claims allow singular roots. The component bound counts actual
points independently of the tree, any branching fee and any terminal
separation assumption. The rank corollaries are for the occupied tree.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPhysical

open Electrostatics Conditioned Component BranchCount BranchCone BranchMoment Set

set_option autoImplicit false
noncomputable section

variable {n L W j D : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x e : Space} {A : Set Space} {active : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

/-- The root set of the full small-field component through x. -/
def cluster (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : ℕ) :=
  connectedComponentIn (smallField p q (tau j)) x ∩ roots p q

/-- The two pointwise tests at one weak axis. -/
def Test (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L W : ℕ) : Prop :=
  Transverse p q x e L ∧
    slope p q x ≤ (2:ℝ)^W * (SplitScale.gap p x * |moment p q x e e|)

private theorem positive (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (t : Transverse p q x e L) (w : Weak p q x e (L+2*W+31))
    (big : slope p q x ≤ (2:ℝ)^W * (SplitScale.gap p x * moment p q x e e))
    (fine : 2*L+4*W+86 ≤ 2^j) : (cluster p q x j).encard ≤ 2 := by
  have le : L+(W+11) ≤ L+2*W+31 := by omega
  have fold := BranchCurvature.fold root.1 w.1 big L
  have low := (BranchCurvature.budget root.1 q L W).le
  have h := (slope_pos live root.1).trans_le low
  have hk := pos_of_mul_pos_left (pos_of_mul_pos_right h (by positivity))
    (SplitScale.reach_pos root.1 _).le
  refine BranchFold.local_count live root.1 t (BranchTrap.weaken w le) (by omega) fold hk ?_
  intro y hy
  exact (BranchTrap.trapped live root t w (by omega) le fold low (by omega) hy).le

/-- One tested weak direction gives a direct constant bound on the population. -/
theorem component (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (w : Weak p q x e (L+2*W+31)) (test : Test p q x e L W)
    (fine : 2*L+4*W+86 ≤ 2^j) : (cluster p q x j).encard ≤ 2 := by
  obtain ⟨t,big⟩ := test
  rcases le_total 0 (moment p q x e e) with pos | neg
  · rw [abs_of_nonneg pos] at big
    exact positive live root t w big fine
  rw [abs_of_nonpos neg,← negate] at big
  exact positive live root (reverse t) (flip w) big fine

/-- If the component has a second root, at least one weak direction exists. -/
theorem weak (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (many : 1 < (cluster p q x j).encard) (fine : 2*L+4*W+90 ≤ 2^j) :
    ∃ e, Weak p q x e (L+2*W+31) := by
  apply BranchTrap.direction
  intro gain
  let m := L+2*W+31+2
  have f : tau j ≤ ((2:ℝ)^(2*m+17))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold m; omega))
  have resolved : SlopeResolved p q m x := ⟨root,gain⟩
  have sub : cluster p q x j ⊆ {x} := by
    rintro y ⟨hy,ry⟩
    exact Barrier.isolated resolved live (Component.positive _) f hy ry
  exact many.not_ge ((encard_le_encard sub).trans_eq (encard_singleton _))

/-- A pointwise alternative, sufficient even when there are no weak axes. -/
theorem two (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (fine : 2*L+4*W+90 ≤ 2^j)
    (test : ∀ e, Weak p q x e (L+2*W+31) → Test p q x e L W) :
    (cluster p q x j).encard ≤ 2 := by
  by_contra! high
  obtain ⟨e,w⟩ := weak live root ((by norm_num : (1:ℕ∞) < 2).trans high) fine
  exact high.not_ge (component live root w (test e w) (by omega))

/-- A heavy component must fail both the first-order barrier and every weak-axis test. -/
theorem excess (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (fine : 2*L+4*W+90 ≤ 2^j) (high : 2 < (cluster p q x j).encard) :
    (∃ e, Weak p q x e (L+2*W+31)) ∧
      ∀ e, Weak p q x e (L+2*W+31) → ¬ Test p q x e L W :=
  ⟨weak live root ((by norm_num : (1:ℕ∞) < 2).trans high) fine,
    fun _ w t => high.not_ge (component live root w t (by omega))⟩

theorem rank (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (hx : x ∈ A) (root : Equilibrium p q x) (fine : 2*L+4*W+90 ≤ 2^j)
    (test : ∀ e, Weak p q x e (L+2*W+31) → Test p q x e L W) (D : ℕ) :
    Tree.rank fee (children p active (roots p q)) D j A ≤ 1 := by
  apply BranchCount.two pay a
  rw [label p active (roots p q) a hx]
  exact two active root fine test

theorem obstruction (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (hx : x ∈ A) (root : Equilibrium p q x) (fine : 2*L+4*W+90 ≤ 2^j)
    (high : 1 < Tree.rank fee (children p active (roots p q)) D j A) :
    ∃ e, Weak p q x e (L+2*W+31) ∧
      (¬ Transverse p q x e L ∨
        (2:ℝ)^W * (SplitScale.gap p x * |moment p q x e e|) < slope p q x) := by
  by_contra! all
  exact high.not_ge (rank pay a hx root fine (fun e w => all e w) D)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPhysical
