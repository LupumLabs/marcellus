import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusRealize

/-! # Bypassing every section above a prescribed spatial scale

The center can be chosen after seeing the entire sample, direction
and terminal position. If a ball of radius at least λ times its
own nearest-site gap has a visit inside its eighth, then the whole
observation region stays inside its quarter. This simultaneously
rules out a far visit, either axial pane and the boundary sphere,
even at a limiting position.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale

open PolyMax.Resolution.SplitScale Metric Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {U : Set Space} {η σ R : ℝ}
  {c x y : Space} {d : ℕ}

structure Small (p : Fin n → Space) (U : Set Space) (σ : ℝ) : Prop where
  clear : ∀ x ∈ U, 1/2 < gap p x
  thin : ∀ x ∈ U, ∀ y ∈ U, dist x y < σ/64

theorem compact (hp : ∀ x ∈ U, ∀ i, 1/2 < dist x (p i)) (sub : U ⊆ closedBall 0 η)
    (low : η < σ/128) : Small p U σ := by
  constructor
  · intro x hx
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [gap,hi]
    exact hp _ hx i
  intro x hx y hy
  have left := mem_closedBall.mp (sub hx)
  have right := mem_closedBall.mp (sub hy)
  rw [dist_comm y 0] at right
  exact (dist_triangle x 0 y).trans_lt (by linarith only [low,left,right])

theorem relative (small : Small p U σ) (sp : 0 < σ)
    (hx : x ∈ U) (hy : y ∈ U) : dist x y < σ*gap p x := by
  exact (small.thin x hx y hy).trans (by nlinarith only [sp,small.clear x hx])

theorem confined (small : Small p U σ) (sp : 0 < σ) (sl : σ ≤ 1)
    (hx : x ∈ U) (hy : y ∈ U) (near : dist c x ≤ R/8) (fit : σ*gap p c ≤ R) :
    dist c y < R/4 := by
  have low : σ/4 ≤ R := by
    by_cases large : 1 ≤ R
    · linarith
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist c (p i)
    have tri := dist_triangle x c (p i)
    rw [dist_comm x c] at tri
    have step : 1/4 ≤ gap p c := by
      rw [gap,hi]
      linarith only [tri,near,large,(small.clear x hx).trans_le (nearest p x i)]
    linarith only [fit,mul_le_mul_of_nonneg_left step sp.le]
  exact (dist_triangle c x y).trans_lt (by linarith only [near,low,sp,small.thin x hx y hy])

theorem pane (small : Small p U σ) (sp : 0 < σ) (sl : σ ≤ 1)
    (hx : x ∈ U) (hy : y ∈ U) (near : dist c x ≤ R/8) (fit : σ*gap p c ≤ R)
    {e : Space} (he : ‖e‖ = 1) :
    |⟪e,y-c⟫| < R/4 := by
  have le := abs_real_inner_le_norm e (y-c)
  rw [he,one_mul,← dist_eq_norm,dist_comm] at le
  exact le.trans_lt (confined small sp sl hx hy near fit)

def threshold (d : ℕ) := 1/(262144*(2:ℝ)^d)

theorem positive (d : ℕ) : 0 < threshold d := by unfold threshold; positivity

theorem bounded (d : ℕ) : threshold d ≤ 1 := by
  unfold threshold
  apply div_le_self zero_le_one
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]

theorem fit {j : ℕ} (le : j ≤ d) (p : Fin n → Space) (c : Space) :
    threshold d * gap p c ≤ reach p c j := by
  rw [threshold,one_div,inv_mul_eq_div,reach]
  have nn : 0 ≤ gap p c := Finset.le_inf' Finset.univ_nonempty _ (fun _ _ => dist_nonneg)
  exact div_le_div_of_nonneg_left nn (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayFocusScale
