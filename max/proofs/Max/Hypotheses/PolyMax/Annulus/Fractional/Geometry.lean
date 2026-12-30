import Max.Hypotheses.PolyMax.Annulus.Fractional.Change
import Max.Hypotheses.PolyMax.Annulus.Fractional.Scale
import Max.Hypotheses.PolyMax.Annulus.Ordering
import Max.Hypotheses.PolyMax.Annulus.Restriction
import Max.Hypotheses.PolyMax.Annulus.Distance.Geometry

/-! # Separate costs for geometry and charge spread -/

namespace Max.Hypotheses.PolyMax.Annulus.Fractional

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Distance

variable {m n k : ℕ} {p : Fin m → Space} {M D : ℝ}

/-- Only the sites on the chosen path enter this scale. -/
structure Geometry (p : Fin m → Space) (M : ℝ) : Prop where
  two : 2 ≤ M
  size : (m:ℝ) ≤ M
  sites : ∀ i, ‖p i‖ ≤ M
  margin : Margin p M

namespace Geometry

theorem restrict (h : Geometry p M) {u : Fin n → Fin m} (inj : Function.Injective u) :
    Geometry (p ∘ u) M where
  two := h.two
  size := le_trans (by exact_mod_cast (show n ≤ m by simpa using Fintype.card_le_of_injective u inj))
    h.size
  sites i := h.sites _
  margin := h.margin.restrict inj

theorem nearby (h : Geometry p M) : ∀ᶠ w in 𝓝 p, Geometry w (M^2) := by
  have big : 2*M ≤ M^2 := by nlinarith [h.two]
  have grow : M < M^2 := by linarith [h.two]
  have site : ∀ᶠ w in 𝓝 p, ∀ i, ‖w i‖ ≤ M^2 := eventually_all.mpr fun i =>
    ((show Continuous (fun z : Fin m → Space => z i) from continuous_apply i).norm.continuousAt.eventually
      (gt_mem_nhds ((h.sites i).trans_lt grow))).mono fun _ e => le_of_lt e
  filter_upwards [site,h.margin.eventually h.two] with w radius margin
  exact ⟨h.two.trans grow.le,h.size.trans grow.le,radius,margin.mono big⟩

/-- At most three vertices pay the full logarithmic range. The remaining
terms only use the quartic crossing count and the geometry scale. -/
theorem oscillation (h : Geometry p M) (hm : 0 < m) {e : Equiv.Perm (Fin m)}
    (ord : QuarticOrder p e k) {x : Fin 3 → ℂ} {r : Fin m → ℂ}
    (sq : ∀ i, r i ^ 2 = quad x (p (e i))) (nz : ∀ i, r i ≠ 0) :
    (∀ {D : ℝ}, 1 ≤ D → (∀ i j, ‖r i‖^2 ≤ D * ‖r j‖^2) →
      Path.variation r ≤ 100*k * Real.log M + 6*Real.log D) ∧
      change (fun i => r i^2) ≤ 808*k * Real.log M + 12 := by
  have mp : 0 < M := by linarith [h.two]
  obtain ⟨j,_,high⟩ := Finset.exists_max_image Finset.univ (fun i => ‖r i‖^2)
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  let B := ‖r j‖^2
  let b := B/M^100
  have pos : 0 < B := pow_pos (norm_pos_iff.mpr (nz j)) _
  have low : 0 < b := div_pos pos (by positivity)
  have le : b ≤ B := div_le_self pos.le (one_le_pow₀ (by linarith [h.two]))
  have hi (i) : ‖r i‖^2 ≤ B := high _ (Finset.mem_univ _)
  have small : (Finset.univ.filter fun i => ‖r i‖^2 ≤ b).card ≤ 3 := by
    have gp := h.restrict e.injective
    refine three_near (x := x) h.two h.size gp.sites gp.margin j _ (fun i hi => ?_)
    change M^100 * ‖quad x (p (e i))‖ ≤ ‖quad x (p (e j))‖
    rw [← sq,← sq,norm_pow,norm_pow,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (Finset.mem_filter.mp hi).2
  have range : B/b = M^100 := by unfold b; field_simp
  constructor
  · intro D wide spread
    have levels : Levels (fun i => ‖r i‖^2) k := by
      intro t
      simp_rw [← norm_pow,sq]
      exact ord _ (Cuts.test p _ ⟨x,t,rfl⟩)
    refine (variation_le low le wide nz hi spread small levels).trans_eq ?_
    rw [range,Real.log_pow]; push_cast; ring
  have obs (a c : ℝ) : Levels (fun i => a * (r i ^ 2).re + c * (r i ^ 2).im) k := by
    intro t
    simp_rw [sq]
    exact ord _ (Cuts.linear x p a c t)
  have cmp := change_le low le (z := fun i => r i^2) (fun i => by rw [norm_pow]; exact hi i)
    (by simpa only [norm_pow] using small) obs
  rw [mul_div_assoc,range,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at cmp
  push_cast at cmp
  linarith only [cmp,mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h.two)
    (Nat.cast_nonneg (α := ℝ) k)]

theorem costs (h : Geometry p M) (hm : 0 < m) {e : Equiv.Perm (Fin m)}
    (ord : QuarticOrder p e k) {x : Fin 3 → ℂ} {r : Fin m → ℂ}
    (sq : ∀ i, r i ^ 2 = quad x (p (e i))) (nz : ∀ i, r i ≠ 0)
    (wide : 1 ≤ D) (spread : ∀ i j, ‖r i‖^2 ≤ D * ‖r j‖^2) :
    Path.variation r ≤ 100*k * Real.log M + 6*Real.log D ∧
      change (fun i => r i^2) ≤ 808*k * Real.log M + 12 := by
  obtain ⟨v,c⟩ := h.oscillation hm ord sq nz
  exact ⟨v wide spread,c⟩

end Geometry

end
end Max.Hypotheses.PolyMax.Annulus.Fractional
