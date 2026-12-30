import Max.Hypotheses.PolyMax.Parametric
import Max.Hypotheses.PolyMax.Realization.AngularApproximation
import Max.Hypotheses.PolyMax.Realization.AngularRank
import Max.Hypotheses.PolyMax.Realization.Arcs
import Max.Hypotheses.PolyMax.Realization.Regular
import Max.Hypotheses.PolyMax.Realization.Unit.Regions

/-! # Regular rational sites without changing any strength

Independent motion along the two circles suffices for generic regularity.
For neutral systems the nonzero dipole then permits rational approximation
while retaining the complete finite regular locus.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology MeasureTheory

set_option autoImplicit false
noncomputable section

variable {D N L M : ℕ}

namespace AngularRank

theorem ae_regular {j : Fin N → Fin 3} {q : Fin N → ℝ}
    (hj : ∀ i, j i ≠ 1) (h0 : 5 ≤ Fintype.card {i // j i = 0})
    (h2 : 5 ≤ Fintype.card {i // j i = 2}) (hq : ∀ i, q i ≠ 0) :
    ∀ᵐ t : Fin N → ℝ, Function.Injective (sites j t) →
      ∀ x, Equilibrium (sites j t) q x → Nondegenerate (sites j t) q x := by
  let F (z : (Fin N → ℝ) × Space) := field (sites j z.1) q z.2
  let U := {z : (Fin N → ℝ) × Space | Function.Injective (sites j z.1) ∧
    ∀ i, z.2 ≠ sites j z.1 i}
  have smooth : ∀ z ∈ U, ContDiffAt ℝ 1 F z := by
    intro z hz
    have sm : ContDiff ℝ 1 (fun v : (Fin N → ℝ) × Space => (sites j v.1,v.2)) :=
      ((sites_smooth j).comp contDiff_fst).prodMk contDiff_snd
    have h := (contDiffAt_site_field q hz.2).comp z (sm.contDiffAt (x := z))
    exact h
  filter_upwards [Parametric.ae_regular volume smooth
    (fun _ hz _ => surjective hj h0 h2 hz.1 hq hz.2)] with t ht inj x hx
  exact ⟨hx, ht x ⟨inj, hx.1⟩ hx.2⟩

end AngularRank

namespace UnitCharges

open AngularRank Inversion

variable {σ : Split N L M} {p : Fin N → Space} {a b : ℝ} {U V : Set Space}

theorem Placement.span (hp : Placement σ p) (hl : 3 ≤ L) (hm : 3 ≤ M) :
    ¬ Coplanar ℝ (Set.range p) := by
  intro plane
  obtain ⟨g, hg, c, level⟩ := Planar.normal plane
  have part (k : Fin 3) (ne : k ≠ 1) (size : 3 ≤ Fintype.card {i // side σ i = k}) :
      g 1 = 0 ∧ g k = 0 := by
    refine circle_normal_zero (p := fun i : {i // side σ i = k} => p i.val) ne.symm
      (hp.inj.comp Subtype.val_injective) (fun i => hp.unit i) (fun i => ?_) size
      (b := c) (fun i => level _ (Set.mem_range_self i.val))
    simpa only [i.property] using hp.plane i.val
  obtain ⟨g1, g0⟩ := part 0 (by decide) (le_trans (by omega) (first_count σ))
  obtain ⟨_, g2⟩ := part 2 (by decide) (le_trans (by omega) (second_count σ))
  have zero : g = 0 := by ext k; fin_cases k <;> assumption
  simp [zero] at hg

/-- The signs and plane assignments depend only on the split. -/
structure RegularPlacement (σ : Split N L M) (p : Fin N → Space) : Prop
    extends Placement σ p where
  rational : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j
  dipole : (∑ i, signs σ i • p i) ≠ 0
  finite : {x | Equilibrium p (signs σ) x}.Finite
  regular : ∀ x, Equilibrium p (signs σ) x → Nondegenerate p (signs σ) x

theorem Placement.frequently_regular (hp : Placement σ p) (hl : 3 ≤ L) (hm : 3 ≤ M) :
    ∃ᶠ u in 𝓝 p, RegularPlacement σ u := by
  haveI : NeZero N := ⟨fun h => by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin, Fintype.card_sum] at this
    omega⟩
  choose t ht using fun i => exists_point (side_ne σ i).symm (hp.unit i) (hp.plane i) (hp.away i)
  have eq : sites (side σ) t = p := funext ht
  subst p
  have ae := ae_regular (side_ne σ) (le_trans (by omega) (first_count σ))
    (le_trans (by omega) (second_count σ)) (nonzero σ)
  have cont := (sites_smooth (n := 1) (side σ)).continuous
  have off : ∀ᶠ u in 𝓝 t, ∀ i, sites (side σ) u i (side σ i) ≠ 0 :=
    eventually_all.mpr fun i =>
      ((PiLp.continuous_apply _ _ (side σ i)).comp ((continuous_apply i).comp cont)).continuousAt.eventually_ne
        (hp.away i)
  apply Tendsto.frequently (cont.tendsto t)
  refine ((AngularRank.frequently_regular (side_ne σ) (nonzero σ) (neutral σ) hp.inj ae).and_eventually
    off).mono ?_
  rintro _ ⟨⟨⟨v, rfl⟩, inj, dipole, fin, reg⟩, away⟩
  exact ⟨⟨inj, sites_unit (side_ne σ) _, fun i => Modes.flat _ _ _, away⟩,
    sites_rational _ v, dipole, fin, reg⟩

theorem Paired.realize (h : Paired σ D a b) (hl : 3 ≤ L) (hm : 3 ≤ M)
    (hu : IsOpen U) (hv : IsOpen V) (u : a • e ∈ U) (v : a⁻¹ • e ∈ V) :
    ∃ p, RegularPlacement σ p ∧ (∀ i, b < p i 1) ∧
      Cluster p (signs σ) D U ∧ Cluster p (signs σ) D V := by
  obtain ⟨p, hp, cap, left, right⟩ := h U V (hu.mem_nhds u) (hv.mem_nhds v)
  have tall : ∀ᶠ w in 𝓝 p, ∀ i, b < w i 1 :=
    eventually_all.mpr fun i =>
      ((PiLp.continuous_apply _ _ 1).comp (continuous_apply i)).continuousAt.eventually
        (lt_mem_nhds (cap i))
  have cont : ContinuousAt (fun w => (w,signs σ)) p := continuousAt_id.prodMk continuousAt_const
  exact ((hp.frequently_regular hl hm).and_eventually
    (tall.and (cont.eventually ((left.persistent hu).and (right.persistent hv))))).exists

end UnitCharges
end
end Max.Hypotheses.PolyMax.Realization
