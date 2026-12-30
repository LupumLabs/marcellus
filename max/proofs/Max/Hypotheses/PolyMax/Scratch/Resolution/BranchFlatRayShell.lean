import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRay
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentShell

/-! # A capped family of annular charts

Choose a centre of least derivative norm in a small box. Every other
point has derivative gain at its own radial scale. In the innermost
ball the requested gain is exactly the imposed cutoff, up to slack.
The cost of fitting charts to L+1 different scales is linear in L+1.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayShell

open Electrostatics Conditioned SplitScale BranchCuspImplicit BranchCuspBounds
open BranchSpectrum BranchFlatRay

set_option autoImplicit false
noncomputable section

variable {n K M D L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y : Space} {C : ℝ}

omit [NeZero n] in
theorem strong_mono (lo : ¬ Flat p q x K) (le : K ≤ L) : ¬ Flat p q x L := by
  exact fun h => lo ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg _)).trans h)

/-- A minimizer can replace the central flatness hypothesis. -/
theorem outer (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (ctrl : Control p q x M C) (scale : 4 * 2^K * C ≤ 2^M)
    (gain : SecondGain p q x K) (hy : dist x y ≤ reach p x M)
    (least : ‖J p q x‖ ≤ ‖J p q y‖) (out : gap p x ≤ 2^D * dist x y) :
    ¬ Flat p q y (K+D+5) := by
  intro b
  have rp := reach_pos off M
  have close : dist x y ≤ 2 * reach p x M := by linarith
  have s := slope_ratio (q := q) off close (centre off M)
  have small : Flat p q x (K+D+3) := by
    change 2^(K+D+5) * ‖J p q y‖ ≤ 2 * slope p q y at b
    change 2^(K+D+3) * ‖J p q x‖ ≤ 2 * slope p q x
    rw [pow_add _ _ 5] at b
    rw [pow_add _ _ 3]
    linarith only [s,b,mul_le_mul_of_nonneg_left least (by positivity : (0:ℝ) ≤ 2^(K+D)),
      slope_pos live off]
  exact strong_mono (annulus live off ctrl scale gain small hy out) (by omega) b

/-- Radius used in the box cover at depth D. -/
def shell (p : Fin n → Space) (x : Space) (D : ℕ) :=
  gap p x / (2:ℝ)^(D+1)

private theorem fit (off : ∀ i, x ≠ p i) (hy : dist x y ≤ reach p x M)
    (small : 2^D * dist x y < gap p x) :
    0 < shell p x D ∧ dist y x < 2 * shell p x D ∧
      (2:ℝ)^D * shell p x D ≤ gap p y := by
  have rp := reach_pos off M
  have gp := gap_pos off
  have close : dist x y ≤ 2 * reach p x M := by linarith
  have low := gap_ratio off (centre off M) close
  rw [shell,pow_succ,dist_comm y]
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    linarith only [small]
  field_simp
  linarith only [low]

theorem select (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (ctrl : Control p q x M C) (scale : 4 * 2^K * C ≤ 2^M)
    (gain : SecondGain p q x K) (hy : dist x y ≤ reach p x M)
    (least : ‖J p q x‖ ≤ ‖J p q y‖) (strong : ¬ Flat p q y L) :
    ∃ d : Fin (L+1), 0 < shell p x d.val ∧ dist y x < 2 * shell p x d.val ∧
      2^d.val * shell p x d.val ≤ gap p y ∧ ¬ Flat p q y (K+7+d.val) := by
  by_cases tiny : 2^L * dist x y < gap p x
  · obtain ⟨a,b,c⟩ := fit off hy tiny
    exact ⟨⟨L,by omega⟩,a,b,c,strong_mono strong (by simp)⟩
  have gp := gap_pos off
  have pos : 0 < dist x y := by
    by_contra! bad
    exact tiny ((mul_nonpos_of_nonneg_of_nonpos (by positivity) bad).trans_lt gp)
  have lo : 1 ≤ gap p x / (2 * dist x y) :=
    (one_le_div (by positivity)).mpr (by linarith [tight off M,reach_pos off M])
  obtain ⟨d,low,high⟩ := exists_nat_pow_near lo (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ (by positivity)] at low
  rw [div_lt_iff₀ (by positivity),pow_succ] at high
  have small : 2^d * dist x y < gap p x := by linarith only [low,gp]
  have hd : d < L+1 := by
    by_contra! ge
    exact tiny ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show L ≤ d by omega)) pos.le).trans_lt small)
  have out : gap p x ≤ 2^(d+2) * dist x y := by
    rw [pow_add]
    linarith only [high]
  obtain ⟨a,b,c⟩ := fit off hy small
  refine ⟨⟨d,hd⟩,a,b,c,?_⟩
  rw [show K+7+d = K+(d+2)+5 by omega]
  exact outer live off ctrl scale gain hy least out

open LiftInteger

variable {ι : Type} [Fintype ι] {h b r g j : ℕ}
variable {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {T : Finset Space}

/-- Each assigned point lies near a centre of at most its derivative norm. -/
def Cover (p : Fin n → Space) (q : Fin n → ℝ) (M : ℕ)
    (T : Finset Space) (c : ι → Space) : Prop :=
  ∀ y ∈ T, ∃ i, c i ∈ T ∧ dist (c i) y ≤ reach p (c i) M ∧ ‖J p q (c i)‖ ≤ ‖J p q y‖

/-- One common determinant budget over all centres and all shell depths. -/
theorem count (data : HeightData.Data a u h) (active : ∃ i, u i ≠ 0)
    (reg : ∀ y ∈ T, Nondegenerate (sites a) (charges u) y)
    (ctrl : ∀ x ∈ T, Control (sites a) (charges u) x M C)
    (scale : 4 * 2^K * C ≤ 2^M)
    (gain : ∀ x ∈ T, SecondGain (sites a) (charges u) x K)
    (strong : ∀ y ∈ T, ¬ Flat (sites a) (charges u) y L)
    (c : ι → Space) (cover : Cover (sites a) (charges u) M T c)
    (many : Fintype.card ι * (L+1) * 2^(3*(K+7+g+23)) ≤ 2^b)
    (fine : 2^j ≤ g) (price : n + Nat.clog 2 h + b ≤ 2*r+j) :
    T.card ≤ (18*n+87)*2^b + 2^(r+2*Nat.clog 2 n+17) := by
  apply HeightMomentShell.indexed data active reg
    (fun i : ι × Fin (L+1) => c i.1)
    (fun i => shell (sites a) (c i.1) i.2.val) (fun i => i.2.val) _
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using many) fine price
  intro y hy
  obtain ⟨i,hi,dist,le⟩ := cover y hy
  obtain ⟨d,bnd⟩ := select (HeightFloor.active active) (reg _ hi).1.1 (ctrl _ hi) scale
    (gain _ hi) dist le (strong y hy)
  exact ⟨(i,d),bnd⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRayShell
