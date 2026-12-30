import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteHull

/-! # Unique physical time on the limiting component

Only a pole with vanishing final charge can meet a limiting
component. The physical time there extends continuously as one.
In particular keeping an equal-magnitude target of the same sign
does not give an additional exception.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClock

open Electrostatics Energy.Flux Filter Set Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteHull JointWeakDeleteTrace
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j k : Fin n} {x y : Space}

def clock (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :=
  if ∀ k, x ≠ p k then time (field p q x) (field p Q x) else 1

theorem start (h : Equilibrium p q x) (Q : Fin n → ℝ) : clock p q Q x = 0 := by
  simp [clock,h.1,time,h.2]

theorem end_time (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Fin n) :
    clock p q Q (p k) = 1 :=
  if_neg (fun h => h k rfl)

theorem unit (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) :
    clock p q Q x ∈ Icc (0:ℝ) 1 := by
  unfold clock
  split
  · exact JointWeakDeleteTrace.range _ _
  simp

theorem exact_limit {a b : ℝ} (h : ∀ u > 0, a ≤ (1+u)*b) : a ≤ b := by
  have ct : Continuous (fun u => (1+u)*b) := by fun_prop
  simpa using ge_of_tendsto ((ct.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).mono h)

theorem along (h : y ∈ hull p q Q x) (off : ∀ k, y ≠ p k) :
    travel (field p q y) (field p Q y) (clock p q Q y) = 0 := by
  rw [clock,if_pos off]
  exact converse (exact_limit fun _ big =>
    JointWeakDeleteChord.at_point off (inside h big))

theorem lost (hp : Function.Injective p) (active : ∀ k, q k ≠ 0)
    (dir : Directed q i j) (h : p k ∈ hull p q (merge q i j) x) :
    merge q i j k = 0 := by
  have e := exact_limit fun _ big => JointWeakDeleteChord.at_pole hp (inside h big)
  by_cases ki : k = i
  · subst k; exact zero q dir.ne
  by_cases kj : k = j
  · subst k
    rw [at_target q dir.ne,add_sub_cancel_left] at e
    exact abs_eq_zero.mp (by rw [at_target q dir.ne]; linarith [dir.le,abs_nonneg (q j + q i)])
  rw [unchanged q ki kj,sub_self,abs_zero] at e
  linarith [abs_pos.mpr (active k)]

theorem regular (off : ∀ k, y ≠ p k) (nz : field p Q y - field p q y ≠ 0) :
    ContinuousAt (clock p q Q) y := by
  have before := (analyticAt_field off q).continuousAt.norm
  have after := (analyticAt_field off Q).continuousAt.norm
  have pos : 0 < ‖field p q y‖ + ‖field p Q y‖ :=
    (norm_pos_iff.mpr nz).trans_le ((norm_sub_le _ _).trans_eq (add_comm ..))
  refine (before.div (before.add after) pos.ne').congr ?_
  exact (eventually_all.mpr fun k => eventually_ne_nhds (off k)).mono fun z hz =>
    (if_pos hz).symm

theorem terminal (hp : Function.Injective p) (old : q k ≠ 0) (new : Q k = 0) :
    ContinuousAt (clock p q Q) (p k) := by
  have nz : |q k| + |Q k| ≠ 0 := by simp [new,old]
  have lim := (pole_field hp q k).div
    ((pole_field hp q k).add (pole_field hp Q k)) nz
  rw [new,abs_zero,add_zero,div_self (abs_ne_zero.mpr old)] at lim
  have off : ∀ᶠ z in 𝓝[≠] (p k), ∀ l, z ≠ p l := by
    apply eventually_all.mpr
    intro l
    by_cases e : l = k
    · subst l; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (hp.ne (Ne.symm e))).filter_mono nhdsWithin_le_nhds
  have ends : Tendsto (clock p q Q) (𝓝[≠] (p k)) (𝓝 1) := by
    refine lim.congr' (off.mono fun z hz => ?_)
    rw [clock,if_pos hz,time,Pi.div_apply,← mul_add,mul_div_mul_left _ _
      (pow_ne_zero 2 (dist_ne_zero.mpr (hz k)))]
  intro S hS
  change ∀ᶠ z in 𝓝 (p k), clock p q Q z ∈ S
  filter_upwards [eventually_nhdsWithin_iff.mp (ends (by rwa [end_time] at hS))] with z good
  by_cases eq : z = p k
  · rw [eq]; exact mem_of_mem_nhds hS
  exact good eq

theorem on_hull (hp : Function.Injective p) (active : ∀ k, q k ≠ 0) (dir : Directed q i j)
    (x : Space) : ContinuousOn (clock p q (merge q i j)) (hull p q (merge q i j) x) := by
  intro y hy
  by_cases off : ∀ k, y ≠ p k
  · exact (regular off (live hp dir.ne (active i) off)).continuousWithinAt
  push Not at off
  obtain ⟨k,rfl⟩ := off
  exact (terminal hp (active k) (lost hp active dir hy)).continuousWithinAt

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteClock
