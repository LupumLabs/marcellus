import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Poles
import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Exterior

/-! # All equilibria outside the shrinking region are old branches -/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Filter Topology Set
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {i : Fin n} {e x : Space} {δ t : ℝ}

private theorem motion (p : Fin n → Space) (i : Fin n) (e x : Space) :
    Tendsto (fun z : ℝ × Space => (shift p i e z.1,z.2)) (𝓝 (0,x)) (𝓝 (duplicate p i,x)) :=
  ((shift_tendsto p i e).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto

private theorem branch (reg : Nondegenerate p q x)
    (pair : Pair δ (duplicate p i) (split q i t) x 0 i.succ) (e : Space) :
    ∃ g : ℝ → Space, g 0 = x ∧ ContinuousAt g 0 ∧
      (∀ᶠ s in 𝓝 0, Nondegenerate (shift p i e s) (split q i t) (g s) ∧
        Pair δ (shift p i e s) (split q i t) (g s) 0 i.succ) ∧
      ∀ᶠ z : ℝ × Space in 𝓝 (0,x),
        Equilibrium (shift p i e z.1) (split q i t) z.2 → g z.1 = z.2 := by
  have init := regular reg i t
  obtain ⟨f,hf,hc,good,uniq⟩ := JetPersistence.persistence_unique_at
    (F := fun a => field a (split q i t)) (contDiffAt_site_field _ init.1.1) init.1.2 init.2
  let g (s : ℝ) := f (shift p i e s)
  have base : g 0 = x := by simpa [g,shift,duplicate] using hf
  have lim : Tendsto g (𝓝 0) (𝓝 x) := hf ▸ hc.tendsto.comp (shift_tendsto p i e)
  refine ⟨g,base, by rw [ContinuousAt, base]; exact lim, ?_, ?_⟩
  · have off : ∀ᶠ s in 𝓝 0, ∀ k, g s ≠ shift p i e s k := by
      refine eventually_all.mpr fun k => ?_
      have h := (lim.sub (tendsto_pi_nhds.mp (shift_tendsto p i e) k)).eventually_ne
        (sub_ne_zero.mpr (init.1.1 k))
      exact h.mono fun _ hs => sub_ne_zero.mp hs
    filter_upwards [off,(shift_tendsto p i e).eventually good,
      pair.stable init.1.1 (shift_tendsto p i e) tendsto_const_nhds lim] with s hs hg hp
    exact ⟨⟨⟨hs,hg.1⟩,hg.2⟩,hp⟩
  · filter_upwards [(motion p i e x).eventually uniq] with z hz h using hz.mp h.2

private theorem cover (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (ht : 0 < t) {g : {x | Equilibrium p q x} → ℝ → Space}
    (uniq : ∀ a, ∀ᶠ z : ℝ × Space in 𝓝 (0,(a : Space)),
        Equilibrium (shift p i e z.1) (split q i t) z.2 → g a z.1 = z.2) :
    ∃ R : ℝ, ∀ᶠ s in 𝓝 0, ∀ x, Equilibrium (shift p i e s) (split q i t) x →
      x ∈ range (fun a => g a s) ∨ ‖x - p i‖ ≤ R * |s| := by
  obtain ⟨R,zoom⟩ := bounded_at_split hp (hq i) e ht
  obtain ⟨B,outer⟩ := split_outer mass i e t
  have localize : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : Space) B,
      Equilibrium (shift p i e s) (split q i t) x →
        x ∈ range (fun a => g a s) ∨ ‖x - p i‖ ≤ R * |s| := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    by_cases pole : ∃ j, x = p j
    · obtain ⟨j,rfl⟩ := pole
      rcases eq_or_ne j i with rfl|ne
      · exact zoom.mono fun _ h root => Or.inr (h root)
      exact (away_from_unsplit hp (hq j) ne e t).mono fun _ h root => (h root).elim
    have off : ∀ j, x ≠ p j := not_exists.mp pole
    by_cases zero : field p q x = 0
    · let a : {x | Equilibrium p q x} := ⟨x,off,zero⟩
      exact (uniq a).mono fun _ h root => Or.inl ⟨a,h root⟩
    have nonzero : field (duplicate p i) (split q i t) x ≠ 0 := by rw [same]; exact zero
    have hc := (contDiffAt_site_field (split q i t) (duplicate_off off i)).continuousAt
    exact ((motion p i e x).eventually (hc.eventually_ne nonzero)).mono
      fun _ h root => (h root.2).elim
  refine ⟨R,?_⟩
  filter_upwards [localize,outer] with s h bound x root
  exact h x (by simpa using bound x root) root

/-- The old regular roots move on distinct branches with the same dominant
pair. Every equilibrium off these branches is at bounded rescaled radius. -/
theorem old_branches (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (e : Space) (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∃ (g : ℝ → {x | Equilibrium p q x} → Space) (R : ℝ),
      (∀ a, Tendsto (fun s => g s a) (𝓝 0) (𝓝 (a : Space))) ∧
      ∀ᶠ s in 𝓝 0, Function.Injective (g s) ∧
        (∀ a, Nondegenerate (shift p i e s) (split q i t) (g s a) ∧
          Pair δ (shift p i e s) (split q i t) (g s a) 0 i.succ) ∧
        ∀ x, Equilibrium (shift p i e s) (split q i t) x →
          x ∈ range (g s) ∨ ‖x - p i‖ ≤ R * |s| := by
  letI : Finite {x | Equilibrium p q x} := finite_coe_iff.mpr (old_finite hp hq mass reg i)
  have pairs := eventually_all.mpr fun a : {x | Equilibrium p q x} =>
    large_pair a.property.1 hδ i q
  filter_upwards [pairs,eventually_gt_atTop (0 : ℝ)] with t ht pos
  choose g base cont good uniq using fun a : {x | Equilibrium p q x} =>
    branch (reg a a.property) (ht a) e
  obtain ⟨R,all⟩ := cover hp hq mass pos uniq
  have inj := ExteriorStability.separate cont (by
    intro a b h
    simp only [base] at h
    exact Subtype.ext h)
  refine ⟨fun s a => g a s,R,fun a => ?_,?_⟩
  · rw [← base a]
    exact (cont a).tendsto
  filter_upwards [inj,eventually_all.mpr good,all] with s hi hg ha using ⟨hi,hg,ha⟩

end
end Max.Hypotheses.PolyMax.Challenge.Record
