import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale

/-! # Simultaneous bypass of regular sections

On a single tiny set of physical positions, all centers and all
radii above the prescribed relative cutoff work simultaneously.
The initial and final positions may be chosen in either order.
An annulus whose inner half-ball contains a source is bypassed
regardless of its radius. This includes every annulus whose inner
signed mass is nonzero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusBypass

open BranchPairsRayFocusScale PolyMax.Resolution.SplitScale Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {U : Set Space} {σ r : ℝ} {D : ℕ}
  {x y c : Space}

theorem annulus (small : Small p U σ) (sp : 0 < σ) (sl : σ ≤ 1)
    (hx : x ∈ U) (hy : y ∈ U) (near : dist c x ≤ r) (fit : σ*gap p c ≤ r) :
    dist c y < 3*r := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist c (p i)
  change gap p c = _ at hi
  have h := (nearest p x i).trans (dist_triangle x c (p i))
  rw [dist_comm x c,← hi] at h
  have span := (relative small sp hx hy).trans_le (mul_le_mul_of_nonneg_left h sp.le)
  rw [mul_add] at span
  linarith only [span,near,fit,dist_triangle c x y,
    mul_le_of_le_one_left (dist_nonneg (x := c) (y := x)) sl]

def Suitable (p : Fin n → Space) (σ : ℝ) (D : ℕ) (c : Space) (r : ℝ) :=
  σ*gap p c ≤ r ∨ (∃ j ≤ D, r = reach p c j) ∨ (∃ i, 2*dist c (p i) ≤ r)

def Skips (p : Fin n → Space) (σ : ℝ) (D : ℕ) (x y : Space) :=
  dist x y < σ*gap p x ∧ ∀ c r, Suitable p σ D c r →
    (dist c x ≤ r → dist c y < 3*r) ∧
    (dist c x ≤ r/8 → dist c y < r/4 ∧ ∀ e : Space, ‖e‖ = 1 → |⟪e,y-c⟫| < r/4)

theorem pay (h : Suitable p σ D c r) : min σ (threshold D)*gap p c ≤ r := by
  have nn : 0 ≤ gap p c := Finset.le_inf' Finset.univ_nonempty _ (fun _ _ => dist_nonneg)
  rcases h with ok|⟨j,le,rfl⟩|⟨i,hi⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) nn).trans ok
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) nn).trans (fit le p c)
  refine (mul_le_of_le_one_left nn ((min_le_right ..).trans (bounded D))).trans ?_
  exact (nearest p c i).trans (by linarith only [hi,dist_nonneg (x := c) (y := p i)])

theorem all (sp : 0 < σ) (small : Small p U (min σ (threshold D)))
    (hx : x ∈ U) (hy : y ∈ U) : Skips p σ D x y := by
  have pp := lt_min sp (positive D)
  have le := (min_le_right σ _).trans (bounded D)
  refine ⟨(relative small pp hx hy).trans_le
    (mul_le_mul_of_nonneg_right (min_le_left ..) (le_trans (by norm_num) (small.clear x hx).le)),
    fun c r ok => ⟨fun near => annulus small pp le hx hy near (pay ok),fun near => ?_⟩⟩
  exact ⟨confined small pp le hx hy near (pay ok),
    fun _ he => pane small pp le hx hy near (pay ok) he⟩

theorem missed {q : Fin n → ℝ} (skip : Skips p σ D x y)
    (nz : (∑ j, if 2*dist c (p j) ≤ r then (q j : ℝ) else 0) ≠ 0)
    (near : dist x c < r) : dist y c < 4*r := by
  have occ : ∃ i, 2*dist c (p i) ≤ r := by
    by_contra! none
    exact nz (Finset.sum_eq_zero fun i _ => if_neg (none i).not_ge)
  have rp := dist_nonneg.trans_lt near
  rw [dist_comm x c] at near
  rw [dist_comm y c]
  exact ((skip.2 c r (.inr (.inr occ))).1 near.le).trans (by linarith)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusBypass
