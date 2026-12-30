import Max.Hypotheses.PolyMax.Splitting.Planar.Translated.Boxes
import Max.Hypotheses.PolyMax.Splitting.Planar.Shear
import Max.Hypotheses.PolyMax.Splitting.Planar.Stencil
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ

/-! # Simultaneous lower bounds on a finite family of in-plane neighborhoods

Each chart has its own vertical scale. Positions move at the common
horizontal scale t. After fixing t, every sufficiently small change of
the translated strengths preserves the total number of strict hits.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : Space}

open Rectangle Germ Stencil
open scoped Classical

variable {J : Type*} [Fintype J] {x : J → Space} {D : Set Space}

private theorem disjoint_regions (inj : Function.Injective x) (near : ∀ i, D ∈ 𝓝 (x i)) :
    ∃ U : J → Set Space, Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, U i ∈ 𝓝 (x i)) ∧ ⋃ i, U i ⊆ D := by
  obtain ⟨V,hV,sep⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝 (x i))
    (fun _ _ ne => disjoint_nhds_nhds.mpr (inj.ne ne))
  exact ⟨fun i => V i ∩ D,fun _ _ ne => (sep ne).mono inter_subset_left inter_subset_left,
    fun i => inter_mem (hV i) (near i),iUnion_subset fun _ => inter_subset_right⟩

private theorem chart_count (hv : v ∈ vectorSpan ℝ (range p))
    {C : ∀ i, Chart (vectorSpan ℝ (range p)) (x i) v} {k : J → ℕ}
    (P : ∀ i, Profile (k i) K)
    {t : ℝ} (ht : 0 < t) {r : Fin (n*(K+1)) → ℝ}
    (mem : ∀ i, x i ∈ affineSpan ℝ (range p)) (hk : ∀ i, 0 < k i)
    {U : J → Set Space} (sep : Pairwise (fun i j => Disjoint (U i) (U j)))
    (safe : ∀ i, ∀ z ∈ Icc (-radius K (k i)) (radius K (k i)) ×ˢ Icc (-1:ℝ) 1,
      (C i).point (zoom (P i) t z) ∈ U i ∧
        (C i).safe (sites p K t v) (zoom (P i) t z))
    {wins : J → Bool → Bool → Prop}
    (card : Fintype.card J ≤ Fintype.card {a : J × Bool × Bool // wins a.1 a.2.1 a.2.2})
    (opp : ∀ i ε η, wins i ε η →
      Opposite (radius K (k i-1)) (radius K (k i)) (fun z =>
        (C i).value (field (sites p K t v) r) (zoom (P i) t (turn ε η z)))) :
    ∀ᶠ s in 𝓝 r, ∃ y : J → Space, Function.Injective y ∧ ∀ i,
      (Equilibrium (sites p K t v) s (y i) ∧ y i ∈ affineSpan ℝ (range p)) ∧ y i ∈ ⋃ j, U j := by
  refine Rectangle.count (fun s z =>
    Equilibrium (sites p K t v) s z ∧ z ∈ affineSpan ℝ (range p)) wins
    (a := fun i => radius K (k i-1)) (b := fun i => radius K (k i))
    (chart := fun i z => (C i).point (zoom (P i) t z))
    (fun _ => (radius_pos K _).le) sep (fun i z hz => (safe i z hz).1)
    (fun i => ((C i).injective.comp (zoom_injective (P i) ht)).injOn) card ?_
  intro i ε η win
  have lt := radius_strictMono K (Nat.sub_lt (hk i) (by decide : 0 < 1))
  exact (C i).hit (mem i) (direction_affineSpan ..).symm (site_mem hv K t)
    ((continuous_zoom (P i) t).comp (continuous_turn ε η)) lt
    (fun z hz => (safe i _ (turn_maps (radius_pos K _).le ε η hz)).2) (opp i ε η win)

/-- A single set of K+1 translates handles all orders through K. The
last strength change occurs at fixed sites and can be arbitrarily small. -/
theorem translated (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (dim : Module.finrank ℝ (vectorSpan ℝ (range p)) = 2)
    (inj : Function.Injective x) (hit : ∀ i, Equilibrium p q (x i))
    (mem : ∀ i, x i ∈ affineSpan ℝ (range p))
    (iso : ∀ i, ∀ᶠ y in 𝓝 (x i), Equilibrium p q y → y ∈ affineSpan ℝ (range p) → y = x i)
    (bound : ∀ i, ∃ j ≤ K, iteratedFDeriv ℝ j (field p q) (x i) ≠ 0)
    (near : ∀ i, D ∈ 𝓝 (x i)) :
    ∃ (v : Space) (w : Fin (K+1) → ℝ) (e : Fin n → ℝ) (m : ℝ),
      v ≠ 0 ∧ v ∈ vectorSpan ℝ (range p) ∧ (∑ j, w j) = 1 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝 (strengths q e w m t),
        ∃ y : J → Space, Function.Injective y ∧ ∀ i,
          Equilibrium (sites p K t v) r (y i) ∧ y i ∈ affineSpan ℝ (range p) ∧ y i ∈ D := by
  obtain ⟨U,sep,nb,sub⟩ := disjoint_regions inj near
  obtain ⟨v,C,k,e,nv,hv,germs⟩ := prepare hp active dim hit mem iso bound
  have hk (i) := (germs i).1.pos
  choose P lim using fun i => (germs i).1.profile
  obtain ⟨w,m,wins,total,card,faces⟩ := Stencil.select P hk
    (D := fun i => (C i).second (field p e) 0) (fun i => (germs i).2)
  refine ⟨v,w,e,m,nv,hv,total,?_⟩
  have good := eventually_all.mpr fun i =>
    (C i).safe_near (hit i).1 (P i) (nb i) (radius K (k i))
  have opp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ε η, wins i ε η →
      Opposite (radius K (k i-1)) (radius K (k i)) (fun z =>
        (C i).value (field (sites p K t v) (strengths q e w m t))
          (zoom (P i) t (turn ε η z))) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun ε =>
      eventually_all.mpr fun η => ?_
    by_cases success : wins i ε η
    · have an := analyticAt_field (hit i).1 e
      obtain ⟨first,second⟩ := faces i ε η success
      have h := limit_signs (lim i) w m ((C i).analytic_first an).continuousAt
        ((C i).analytic_second an).continuousAt ε η first second
      filter_upwards [h] with t ht _
      simp_rw [Chart.value_family]
      exact ht
    exact Eventually.of_forall fun _ h => (success h).elim
  filter_upwards [self_mem_nhdsWithin,good,opp] with t ht safe signs
  filter_upwards [chart_count hv (C := C) P ht mem hk sep safe card signs] with r hr
  obtain ⟨y,inj',roots⟩ := hr
  exact ⟨y,inj',fun i => ⟨(roots i).1.1,(roots i).1.2,sub (roots i).2⟩⟩

end
end Max.Hypotheses.PolyMax.Shear
