import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallModel

/-! # Each protected name contributes one unit of absolute degree

The shared model is compared directly with the old field. The
gain and the radius may vary independently from one root to another.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallWindow

open Electrostatics Conditioned Resolution.SplitScale RayPruneReservoirWindow
  JointWallDegree RayPruneReservoirField JointWeakDeleteClaim Set Metric Index
set_option autoImplicit false
noncomputable section

variable {n N L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y c : Space} {η : ℝ}

theorem margin (active : ∃ i, q i ≠ 0) (root : Equilibrium p q x)
    (a : Fits p q c x N L η) (edge : dist x y = reach p x L) :
    ‖model p q c y N - field p q y‖ < ‖field p q y‖ := by
  have near : 4 * dist c y ≤ η * gap p c := by
    linarith only [dist_triangle c x y,edge,a.near]
  obtain ⟨pos,gap_le,slope_le⟩ := RayPruneReservoirWindow.compare a root.1
  have h := JointWeakDeleteGain.lower active root a.gain (y := y)
    (by linarith only [edge,reach_pos root.1 L])
  have gp := gap_pos root.1
  have sp := slope_pos active root.1
  have nn : 0 ≤ slope p q c := Finset.sum_nonneg fun _ _ => by positivity
  rw [edge,reach,← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  rw [norm_sub_rev]
  refine (RayPruneReservoirField.error a.center a.small near q N).trans_lt ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left gap_le (by positivity :
    (0:ℝ) ≤ 16 * η^(N+1))) slope_le nn (by positivity)).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^(2*L+19))
  have le := mul_le_mul_of_nonneg_right a.pays (mul_pos gp sp).le
  rw [pow_add,show 2*L = L+L by omega,pow_add]
  rw [pow_add,show 2*L = L+L by omega,pow_add] at le
  linarith only [le,h,mul_pos gp sp]

theorem wall (active : ∃ i, q i ≠ 0) (root : Nondegenerate p q x)
    (a : Fits p q c x N L η) :
    Wall (field p q) (fun y => model p q c y N) (ball x (reach p x L)) {x} := by
  have small (y) (hy : y ∈ closure (ball x (reach p x L))) : dist x y ≤ reach p x L :=
    (dist_comm x y).trans_le (mem_closedBall.mp (closure_ball_subset_closedBall hy))
  refine ⟨isOpen_ball,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall,?_,fun _ _ => (JointWallModel.smooth ..).contDiffAt,?_,
    RayPruneReservoirDegree.original active root.1 a.gain,?_⟩
  · intro y hy
    have off := off_near root.1.1 (y := y) (by
      linarith only [small y hy,reach_pos root.1.1 L] : dist x y ≤ 2 * reach p x L)
    exact (analyticAt_field off q).contDiffAt
  · intro y hy
    refine margin active root.1 a ((small y hy.1).antisymm (le_of_not_gt ?_))
    intro lt
    apply hy.2
    rw [isOpen_ball.interior_eq]
    exact mem_ball.mpr ((dist_comm y x).trans_lt lt)
  intro y hy
  rw [Finset.mem_singleton.mp hy]
  exact root.2

omit [NeZero n] in
theorem unit (root : Nondegenerate p q x) :
    |balance (field p q) {x}| = 1 := by
  rw [JointWallDegree.balance,Finset.sum_singleton]
  have nz := (det_ne_iff_bijective _).mpr root.2
  rcases nz.lt_or_gt with neg|pos
  · simp [orientation,neg,neg.not_gt]
  simp [orientation,pos,pos.not_gt]

theorem single {ι : Type*} [Fintype ι] {z : ι → Space}
    (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, ∃ L η, Fits p q c (z i) N L η) :
    Fintype.card ι ≤ 2*(N+1)^3 := by
  choose l u fits using ok
  have sep : Pairwise fun i j => Disjoint (ball (z i) (reach p (z i) (l i)))
      (ball (z j) (reach p (z j) (l j))) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun y hi hj => ne (inj (unique (reg i).1 (reg j).1
      (inside active (reg i).1 (fits i).gain ((dist_comm _ y).trans_le (mem_ball.mp hi).le))
      (inside active (reg j).1 (fits j).gain ((dist_comm _ y).trans_le (mem_ball.mp hj).le))))
  have cap := JointWallDegree.count sep (fun i => wall active (reg i) (fits i))
    (JointWallModel.fibers p q c N)
  simp only [fun i => unit (reg i),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at cap
  exact_mod_cast cap

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallWindow
