import Max.Hypotheses.PolyMax.Realization.Unit.Layout
import Max.Hypotheses.PolyMax.Realization.TwoCircles
import Max.Hypotheses.PolyMax.Realization.Normalized
import Max.Hypotheses.PolyMax.Realization.Pair

/-! # Matching both circles with the same scale and fixed unit signs -/

namespace Max.Hypotheses.PolyMax.Realization.UnitCharges

open Electrostatics Modes Inversion Weighted Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {D N L M : ℕ} {a c : ℝ} (σ : Split N L M)

private theorem join_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℝ → Fin (2*L) → X} {v : ℝ → Fin (2*M) → X}
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) :
    ContDiffAt ℝ 2 (fun s => join σ (u s) (v s)) 0 := by
  refine contDiffAt_pi.mpr fun i => ?_
  simp only [join, Function.comp_apply]
  cases σ i with
  | inl i => exact (contDiffAt_apply ℝ X i _).comp _ hu
  | inr i => exact (contDiffAt_apply ℝ X i _).comp _ hv

private theorem join_moment (u : Fin (2*L) → Space) (v : Fin (2*M) → Space)
    (w : Fin (2*L) → ℝ) (z : Fin (2*M) → ℝ) (x : Space) (k : ℕ) :
    ∑ i, join σ w z i * ⟪x,join σ u v i⟫^k =
      (∑ i, w i * ⟪x,u i⟫^k) + ∑ i, z i * ⟪x,v i⟫^k := by
  rw [← sum_join σ (fun i => w i * ⟪x,u i⟫^k) (fun i => z i * ⟪x,v i⟫^k)]
  refine sum_congr rfl fun i _ => ?_
  simp only [join, Function.comp_apply]
  cases σ i <;> rfl

/-- A uniform gap from the axis is useful when a chart approaches
its pole. The choice c = 0 imposes no extra geometric constraint. -/
def Fitted (D L : ℕ) (a c : ℝ) := Realizable D L a (fun z => c ≤ |z.im|)

theorem Fitted.weaken {b : ℝ} (fit : Fitted D L a c) (h : b ≤ c) : Fitted D L a b := by
  obtain ⟨p, unit, good⟩ := fit
  refine ⟨p, unit, ?_⟩
  filter_upwards [good] with z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.1, fun i => h.trans (hz.2.2.2.1 i), hz.2.2.2.2⟩

theorem fitted_zero (h : D+1 < L) : ∀ᶠ a in 𝓝[>] (0:ℝ), Fitted D L a 0 := by
  filter_upwards [realizable_zero h] with a ha
  obtain ⟨p, unit, good⟩ := ha
  refine ⟨p, unit, ?_⟩
  filter_upwards [good] with z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.1, fun _ => abs_nonneg _, hz.2.2.2.2⟩

def virtualWeights (a : ℝ) (p : Fin N → Space) (i : Fin N) :=
  signs σ i * hJ a (J a (p i))

private theorem assemble (t : ℝ) (ha : 0 < a) (h1 : a < 1)
    (first : Fitted D L a c) (second : Fitted D M a c) :
    ∃ p : ℝ → Fin N → Space, ContDiffAt ℝ 2 p 0 ∧ (∀ s i, ‖p s i‖ = 1) ∧
      (∀ᶠ s in 𝓝 0, Placement σ (p s) ∧ ∀ i, c ≤ |p s i (side σ i)|) ∧
      ∃ F : LimitProfile D t (fun s => Kelvin.potential (p s) (virtualWeights σ a (p s))),
        F.mass = 0 := by
  obtain ⟨_, F, U, V, zero, sum⟩ := two_circles D t
  have left := rule_of_realizable ha h1 first (by decide : (1 : Fin 3) ≠ 0) U.unit U.flat U.smooth
  have right := rule_of_realizable ha h1 second (by decide : (1 : Fin 3) ≠ 2) V.unit V.flat V.smooth
  obtain ⟨δ, ⟨⟨u, eu, fu, du, wu, hu⟩, ⟨v, ev, fv, dv, wv, hv⟩⟩, pos⟩ :=
    ((left.and right).and self_mem_nhdsWithin).exists
  let p s := join σ (u s) (v s)
  have unit (s) := join_unit σ (eu s) (ev s)
  have weights (s) : virtualWeights σ a (p s) =
      join σ (virtual a (u s)) (virtual a (v s)) := by
    ext i
    simp only [virtualWeights, signs, p, join, Function.comp_apply]
    cases σ i <;> rfl
  refine ⟨p, join_smooth σ du dv, unit, ?_, ?_⟩
  · filter_upwards [hu,hv] with s ⟨iu, au, gu, _⟩ ⟨iv, av, gv, _⟩
    refine ⟨join_placement σ (eu s) (ev s) (fu s) (fv s) iu iv au av, fun i => ?_⟩
    simp only [p, side, join, Function.comp_apply]
    cases σ i with
    | inl i => simpa [coord] using gu i
    | inr i => simpa [coord] using gv i
  · have smooth : ContDiffAt ℝ 2 (fun s => virtualWeights σ a (p s)) 0 := by
      simp_rw [weights]
      exact join_smooth σ wu wv
    have moments : ∀ᶠ s in 𝓝 0, ∀ x : Space, ∀ k ≤ D,
        ∑ i, virtualWeights σ a (p s) i * ⟪x,p s i⟫^k =
          δ * ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k := by
      filter_upwards [hu,hv] with s ⟨_, _, _, h⟩ ⟨_, _, _, g⟩ x k hk
      rw [weights, show p s = join σ (u s) (v s) from rfl, join_moment, h x k hk, g x k hk, ← mul_add, sum]
    obtain ⟨data, mass⟩ := F.normalized (show 0 < δ from pos) (join_smooth σ du dv) smooth
      (Eventually.of_forall unit) moments
    exact ⟨data, mass.trans zero⟩

/-- The auxiliary weights disappear on inverting the sphere. Both
regions see exactly the same placement and the same alternating signs. -/
theorem pair (ha : 0 < a) (h1 : a < 1)
    (first : Fitted D L a c) (second : Fitted D M a c)
    {U V : Set Space} (hu : U ∈ 𝓝 (a • e)) (hv : V ∈ 𝓝 (a⁻¹ • e)) :
    ∃ p, Placement σ p ∧ (∀ i, c ≤ |J a (p i) (side σ i)|) ∧
      Cluster p (signs σ) D U ∧ Cluster p (signs σ) D V := by
  obtain ⟨t, realize⟩ := pair_clusters D
  obtain ⟨u, smooth, unit, placed, F, mass⟩ := assemble σ t ha h1 first second
  let p (s : ℝ) := J a ∘ u s
  have cont : ContinuousAt p 0 := continuousAt_pi.mpr fun i =>
    (continuous_J ha h1 (unit 0 i)).comp (f := fun s => u s i)
      ((continuous_apply i).continuousAt.comp smooth.continuousAt)
  have un (s i) : ‖p s i‖ = 1 := J_unit ha h1 (unit s i)
  have sites (s) : u s = J a ∘ p s := funext fun i => (J_involutive ha h1 (u s i)).symm
  have hit := realize ha h1 (p := p) (u := u) cont (Eventually.of_forall un) F
    (Eventually.of_forall sites) mass hu hv
  obtain ⟨s, ⟨h, gap⟩, left, right⟩ := ((placed.filter_mono nhdsWithin_le_nhds).and hit).exists
  have cancel : weights a (p s) (virtualWeights σ a (u s)) = signs σ := by
    ext i
    exact mul_div_cancel_right₀ _ (hJ_pos ha h1 (un s i)).ne'
  rw [cancel] at left right
  exact ⟨p s, h.invert ha h1, fun i => by
    rw [show J a (p s i) = u s i from J_involutive ha h1 (u s i)]
    exact gap i, left, right⟩

end
end Max.Hypotheses.PolyMax.Realization.UnitCharges
