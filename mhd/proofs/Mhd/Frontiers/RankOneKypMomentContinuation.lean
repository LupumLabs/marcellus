import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mhd.Frontiers.RankOneKypMomentProfile
import Mhd.Frontiers.RankOneKypMomentQuadrature
import Mhd.Frontiers.RankOneKypMomentSplitSlope
import Mhd.Frontiers.RankOneKypMomentTrace
import Mhd.Frontiers.RankOneKypMomentWindow

/-! Transfer scalar lower bounds to normalized moments and physical windows.
The interval enclosures of the minimized quadratic remain separate obligations. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation

open RankOneKypCollisionBase RankOneKypCostSaturation RankOneKypMovingInverse
open RankOneKypCompetitor RankOneKypRotation Survivors Set
open scoped RealInnerProductSpace Topology

noncomputable section

def pivot (C ρ : ℝ) := 4 * (C / coefficient ρ) / 15

def ceiling : ℝ := 229268907503 / 10^9

/-- A lower bound after subtracting the retained penalty. No feasibility
conditions may be imposed on the seven real coordinates. -/
def Floor (c : Root) (ρ t C L : ℝ) : Prop :=
  ∀ x : Point ℝ, error (shift (pointMass x) (collision c)) / 8 + L ≤
    (pointMass x).residual (SplitSeed.anchor c) (pivot C ρ) ρ t

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Moments E} {c : Root} {ρ t C L : ℝ}

theorem pivot_anchor (c : Root) : pivot c.point.cost 1 = 4*c.W^2/15 := by
  change pivot (32*c.W^2*1*(7-5*1)) 1 = _
  unfold pivot coefficient
  ring

theorem floor_anchor (c : Root) : Floor c 1 (c.w/c.z) c.point.cost 0 := by
  intro x
  rw [add_zero, pivot_anchor]
  exact (pointMass x).anchor_lower c

private theorem error_nonneg (s : Moments E) (c : Root) : 0 ≤ error (shift s (collision c)) := by
  simp only [error, real_inner_self_eq_norm_sq]
  positivity

/-- At contact the profile inherits stationarity from the single anchor
atom. No differentiation of a minimizing vector is needed. -/
theorem axis {f g : ℝ → ℝ} {a k u : ℝ} (ha : 0 < a) (hu : u ∈ Icc (-a) a)
    (floor : ∀ x ∈ Icc (-a) a, Floor c 1 (c.w/c.z+x) c.point.cost (f x))
    (tight : ∀ L, Floor c 1 (c.w/c.z) c.point.cost L → L ≤ f 0)
    (df : ∀ x ∈ Icc (-a) a, HasDerivAt f (g x) x)
    (curvature : Profile.Slope g (-a) a (2*k)) : k*u^2 ≤ f u := by
  let R (x : ℝ) := (pointMass (collision c)).residual (SplitSeed.anchor c)
    (4*c.W^2/15) 1 (c.w/c.z+x)
  have hR : R 0 = 0 := by
    obtain ⟨_,_,he⟩ := Split.anchor_expansion c
    simp [R, he]
  have h₀ : (0 : ℝ) ∈ Icc (-a) a := ⟨neg_nonpos.mpr ha.le, ha.le⟩
  have upper (x : ℝ) (hx : x ∈ Icc (-a) a) : f x ≤ R x := by
    have h := floor x hx (collision c)
    rw [pivot_anchor] at h
    exact le_trans (le_add_of_nonneg_left (div_nonneg (error_nonneg _ _) (by norm_num))) h
  have he := le_antisymm ((upper 0 h₀).trans_eq hR) (tight 0 (floor_anchor c))
  have hmax : IsLocalMax (fun x => f x - R x) 0 := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr ha) ha] with x hx
    exact (sub_nonpos.mpr (upper x hx)).trans (by simp [hR, he])
  have dr : HasDerivAt R 0 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).const_add (c.w/c.z)
    have d := Split.anchor_stationary c
    rw [← add_zero (c.w/c.z)] at d
    simpa [R, Function.comp_def] using d.comp 0 h
  exact Profile.axis hu he (by simpa using hmax.hasDerivAt_eq_zero ((df 0 h₀).sub dr)) df curvature

theorem Floor.weaken {l : ℝ} (h : Floor c ρ t C L) (hl : l ≤ L) : Floor c ρ t C l :=
  fun x => (add_le_add le_rfl hl).trans (h x)

theorem Floor.transfer {ε : ℝ} (h : Floor c ρ t C L) (hw : (SplitSeed.anchor c).Valid t ε)
    (hb : 0 < pivot C ρ) (hs : s.Nine (pivot C ρ) ρ t) :
    error (shift s (collision c)) / 8 + L + ε*s.tau (pivot C ρ) t ≤ 0 := by
  have lower := s.lift_lower (SplitSeed.anchor c) (collision c) (pivot C ρ) ρ t L h
  linarith only [lower, hs.residual_le hb hw]

/-- The two profile estimates are scalar obligations on the corresponding rectangles. -/
def Large (c : Root) (ρ t C : ℝ) : Prop :=
  Floor c ρ t C (0.01*(ρ-1) + 0.40*(t-c.w/c.z)^2 - 0.014*(C-c.point.cost))

def Small (c : Root) (ρ t C : ℝ) : Prop :=
  Floor c ρ t C (0.08*(ρ-1) + 0.50*(t-c.w/c.z)^2 - 0.013*(C-c.point.cost))

theorem localize (h : Large c ρ t C) (ht : |t-c.w/c.z| ≤ 1/25)
    (hl : 1 ≤ ρ) (hc : C ≤ ceiling) (hb : 0 < pivot C ρ) (hs : s.Nine (pivot C ρ) ρ t) :
    ρ-1 ≤ 1/10000 ∧ |t-c.w/c.z| ≤ 1/1000 ∧ s.tau (pivot C ρ) t < cutoff := by
  have hh := Floor.transfer h (SplitSeed.anchor_large c ht) hb hs
  have hτ := hs.ratio_gap hb hl
  have hm := error_nonneg s c
  unfold ceiling at hc
  have hsq := sq_nonneg (t-c.w/c.z)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hh, hτ, hm, hl, hc, hsq, c.cost_bounds.1]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hh, hτ, hm, hl, hc, c.cost_bounds.1]
  · unfold cutoff
    linarith only [hh, hm, hl, hc, hsq, c.cost_bounds.1]

/-- The endpoint trace gap pays half the ratio penalty on the small patch. -/
theorem refine_bounds (h : Large c ρ t C)
    (small : ρ-1 ≤ 1/10000 → |t-c.w/c.z| ≤ 1/1000 → Small c ρ t C)
    (ht : |t-c.w/c.z| ≤ 1/25) (hl : 1 ≤ ρ) (hc : C ≤ ceiling)
    (hb : 0 < pivot C ρ) (hs : s.Nine (pivot C ρ) ρ t) :
    ρ-1 < 75/10^12 ∧ |t-c.w/c.z| < 5/10^6 ∧
      s.tau (pivot C ρ) t < 3/10^10 ∧ error (shift s (collision c)) < 95/10^12 := by
  obtain ⟨hr,hu,_⟩ := localize h ht hl hc hb hs
  have hh := Floor.transfer (small hr hu) (SplitSeed.anchor_small c hu) hb hs
  have hτ := hs.ratio_gap hb hl
  have hm := error_nonneg s c
  unfold ceiling at hc
  have hsq := sq_nonneg (t-c.w/c.z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hh, hτ, hm, hc, hsq, c.cost_bounds.1]
  · apply lt_of_mul_self_lt_mul_self₀ (by norm_num)
    rw [← sq, sq_abs]
    linarith only [hh, hτ, hm, hl, hc, c.cost_bounds.1]
  · linarith only [hh, hm, hl, hc, hsq, c.cost_bounds.1]
  · linarith only [hh, hτ, hl, hc, hsq, c.cost_bounds.1]

/-- Only the exact-price floor is needed to rule out all cheaper prices. -/
theorem rigidity (h : Large c ρ t c.point.cost) (ht : |t-c.w/c.z| ≤ 1/25)
    (hl : 1 ≤ ρ) (hu : ρ < 7/5) (hc : C ≤ c.point.cost)
    (hC : 0 < C) (hs : s.Nine (pivot C ρ) ρ t) :
    C = c.point.cost ∧ ρ = 1 ∧ t = c.w/c.z ∧ s.Evaluates (collision c) := by
  have hk := coefficient_pos hl hu
  have hb : 0 < pivot C ρ := by unfold pivot; positivity
  have hp : pivot C ρ ≤ pivot c.point.cost ρ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc hk.le) (by norm_num)) (by norm_num)
  have raised := hs.raise_pivot hb hp
  have hh := Floor.transfer h (SplitSeed.anchor_large c ht) (hb.trans_le hp) raised
  have hτ := raised.ratio_gap (hb.trans_le hp) hl
  have hm := error_nonneg s c
  have hr : ρ = 1 := by linarith only [hh, hτ, hl, hm, sq_nonneg (t-c.w/c.z)]
  have he : t = c.w/c.z := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith only [hh, hτ, hl, hm]) (sq_nonneg _)))
  subst ρ t
  rw [pivot_anchor] at hp
  rcases hs.collision_scale c hb le_rfl with hlt|⟨heq,_,eval⟩
  · exact (not_lt_of_ge hp hlt).elim
  refine ⟨?_, rfl, rfl, eval⟩
  rw [← pivot_anchor] at heq
  unfold pivot coefficient at heq
  linarith only [heq]

/-- At the rounded ceiling even the large-patch estimate suffices. -/
theorem no_remote {f : Fiber} (hf : f.Valid) (hl : 1 ≤ ρ) (hu : ρ < 7/5)
    (ht : |f.V/f.Z-c.w/c.z| ≤ 1/25) (h : Large c ρ (f.V/f.Z) ceiling)
    (hp : f.passes ρ (ceiling / coefficient ρ)) : ¬ Remote f (ceiling / coefficient ρ) := by
  have hq := div_pos (show 0 < ceiling by norm_num [ceiling]) (coefficient_pos hl hu)
  obtain ⟨X,H,K,h₁,h₂⟩ := window_nine hf (zero_lt_one.trans_le hl) hq rfl hp
  have hb : 0 < pivot ceiling ρ := by unfold pivot; positivity
  exact fun hr => (not_le_of_gt (localize h ht hl le_rfl hb h₁).2.2) (h₂.mp hr)

end
end Mhd.RankOneKypMomentRigidity.Continuation
