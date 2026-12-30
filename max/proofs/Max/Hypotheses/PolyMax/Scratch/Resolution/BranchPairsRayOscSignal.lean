import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscReal

/-! # Exact real and complex extrema on the same chart

The physical levels in the closed spatial ball form a nonempty
compact set. Their diameter tests all choices of two observations
at once. Failure forces the entire smaller real interval to have
small amplitude relative to an attained complex maximum.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscSignal

open Electrostatics SplitScale BranchPairsRayOscFrame BranchPairsRayOscLift
open BranchPairsRayOscGraph BranchPairsRayOscCount Metric Set
open BranchChartLine (radius)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x c : Space} {ρ : ℝ} {C : Frame p q x c L}

omit [NeZero n] in
theorem origin (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (rp : 0 < ρ) :
    observed p q x c ρ 0 :=
  ⟨x,by simpa using rp.le,by rw [sub_self,zero_smul]⟩

theorem compact (C : Frame p q x c L) (fit : ρ ≤ radius p x L) :
    IsCompact {t | observed p q x c ρ t} := by
  let H := fun y => field p q y - field p q x
  let v := fun w : Space => ⟪c,w⟫ / ‖c‖^2
  have hv : Continuous v := by unfold v; fun_prop
  have left (t : ℝ) : v (t • c) = t := by
    have hp := norm_pos_iff.mpr C.ray
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have ct : ContinuousOn H (closedBall x ρ) := by
    intro y hy
    have close : dist x y ≤ 2 * reach p x L := by
      rw [dist_comm]
      apply (mem_closedBall.mp hy).trans
      unfold radius at fit
      linarith [reach_pos C.off L]
    exact ((analyticAt_field (off_near C.off close) q).continuousAt.sub
      continuousAt_const).continuousWithinAt
  have eq : {t | observed p q x c ρ t} =
      v '' ((H '' closedBall x ρ) ∩ {w | w = v w • c}) := by
    ext t
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨t • c,⟨⟨y,mem_closedBall.mpr hy,e⟩,by simp [left]⟩,left t⟩
    rintro ⟨_,⟨⟨y,hy,rfl⟩,e⟩,rfl⟩
    exact ⟨y,mem_closedBall.mp hy,e⟩
  rw [eq]
  exact (((isCompact_closedBall x ρ).image_of_continuousOn ct).inter_right
    (isClosed_eq continuous_id (hv.smul continuous_const))).image hv

theorem span (C : Frame p q x c L) (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    ∃ s t, observed p q x c ρ s ∧ observed p q x c ρ t ∧
      ∀ a, observed p q x c ρ a → s ≤ a ∧ a ≤ t := by
  have h := compact C fit
  have occupied : {t | observed p q x c ρ t}.Nonempty := ⟨0,origin p q x c rp⟩
  obtain ⟨s,hs,lo⟩ := h.exists_isMinOn occupied continuous_id.continuousOn
  obtain ⟨t,ht,hi⟩ := h.exists_isMaxOn occupied continuous_id.continuousOn
  exact ⟨s,t,hs,ht,fun _ ha => ⟨lo ha,hi ha⟩⟩

/-- A flat chart also passes, but needs a separate reachability argument. -/
def Visible (D : Lift C) (ρ : ℝ) (J : ℕ) :=
  ∃ s t, observed p q x c ρ s ∧ observed p q x c ρ t ∧ Bound D ρ (2^J * |t-s|)

theorem extrema (D : Lift C) (rp : 0 < ρ) (fit : ρ ≤ radius p x L) :
    ∃ (s t : ℝ) (z : ℂ), observed p q x c ρ s ∧ observed p q x c ρ t ∧
      (∀ a, observed p q x c ρ a → s ≤ a ∧ a ≤ t) ∧ ‖z‖ ≤ 6*ρ ∧
      Bound D ρ ‖bias D z‖ ∧ ∀ j, Visible D ρ j ↔ ‖bias D z‖ ≤ 2^j * (t-s) := by
  obtain ⟨s,t,lo,hi,inside⟩ := span C rp fit
  obtain ⟨z,hz,mx⟩ := maximum D rp fit
  refine ⟨s,t,z,lo,hi,inside,hz,mx,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨u,v,hu,hv,cap⟩
    refine (cap z hz).trans (mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (by positivity))
    obtain ⟨a,b⟩ := inside u hu
    obtain ⟨d,e⟩ := inside v hv
    constructor <;> linarith
  intro h
  refine ⟨s,t,lo,hi,fun w hw => (mx w hw).trans ?_⟩
  rwa [abs_of_nonneg (sub_nonneg.mpr (inside t hi).1)]

theorem dim (D : Lift C) (rp : 0 < ρ) (fit : ρ ≤ radius p x L)
    (loss : ¬ Visible D ρ J) :
    ∃ z : ℂ, ‖z‖ ≤ 6*ρ ∧ Bound D ρ ‖bias D z‖ ∧
      ∀ t : ℝ, |t| ≤ ρ/4 → 2^J * ‖bias D t‖ < ‖bias D z‖ := by
  obtain ⟨z,hz,mx⟩ := maximum D rp fit
  refine ⟨z,hz,mx,fun t ht => ?_⟩
  obtain ⟨a,ha,e⟩ := BranchPairsRayOscReal.actual D fit ht
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  exact lt_of_not_ge fun h => loss ⟨0,a,origin p q x c rp,ha,
    fun w hw => (mx w hw).trans (by rwa [sub_zero])⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayOscSignal
