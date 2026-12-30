import Max.Hypotheses.PolyMax.Realization.Cluster
import Max.Hypotheses.PolyMax.Realization.Rational
import Max.Hypotheses.PolyMax.WeightGeneric.Signed
import Max.Hypotheses.PolyMax.Index

/-! # Regular rational examples on the unit sphere

The selected roots persist under small changes of sites and strengths.
Affine spanning permits the last approximation to vary only strengths,
even when the original field has other, singular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

variable {N D : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {U V : Set Space}

structure RationalSites (p : Fin N → Space) : Prop where
  inj : Function.Injective p
  unit : ∀ i, ‖p i‖ = 1
  span : ¬ Coplanar ℝ (Set.range p)
  rational : ∃ v : Fin N → Fin 3 → ℚ, ∀ i j, (v i j : ℝ) = p i j

structure RegularWeights (p : Fin N → Space) (q : Fin N → ℝ) : Prop where
  rational : ∃ w : Fin N → ℚ, (fun i => (w i : ℝ)) = q
  nonzero : ∀ i, q i ≠ 0
  mass : ∑ i, q i ≠ 0
  finite : {x | Equilibrium p q x}.Finite
  regular : ∀ x, Equilibrium p q x → Nondegenerate p q x

theorem Cluster.mono (h : Cluster p q D U) (sub : U ⊆ V) : Cluster p q D V := by
  obtain ⟨x, inj, good, signs⟩ := h
  exact ⟨x, inj, fun j => ⟨sub (good j).1, (good j).2⟩, signs⟩

theorem Cluster.pair_count (left : Cluster p q D U) (right : Cluster p q D V)
    (sep : Disjoint U V) (fin : {x | Equilibrium p q x}.Finite) :
    2 * clusterSize D ≤ {x | Equilibrium p q x}.ncard := by
  obtain ⟨x, xi, hx, _⟩ := left
  obtain ⟨y, yi, hy, _⟩ := right
  have disj : Disjoint (Set.range x) (Set.range y) :=
    sep.mono (Set.range_subset_iff.mpr fun j => (hx j).1)
      (Set.range_subset_iff.mpr fun j => (hy j).1)
  have h : Set.range x ∪ Set.range y ⊆ {u | Equilibrium p q u} :=
    Set.union_subset (Set.range_subset_iff.mpr fun j => (hx j).2.1)
      (Set.range_subset_iff.mpr fun j => (hy j).2.1)
  simpa only [Set.ncard_union_eq disj, Set.ncard_range_of_injective xi,
    Set.ncard_range_of_injective yi, Nat.card_fin, two_mul] using Set.ncard_le_ncard h fin

/-- A positive cluster forces additional equilibria by the global index. -/
theorem Cluster.positive_count [NeZero N] (cl : Cluster p q D U) (inj : Function.Injective p)
    (pos : ∀ i, 0 < q i) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    N - 1 + clusterSize D + HarmonicJet.δ D ≤ {x | Equilibrium p q x}.ncard := by
  obtain ⟨x, xi, good, signs⟩ := cl
  obtain ⟨s, all, count⟩ := Index.positive_count inj pos reg
  let plus (y) := 0 < (fderiv ℝ (field p q) y).det
  have bound : (univ.filter fun j => plus (x j)).card ≤ (s.filter plus).card := by
    refine card_le_card_of_injOn x (fun j hj => ?_) xi.injOn
    exact mem_filter.mpr ⟨(all _).mpr (good j).2.1, (mem_filter.mp hj).2⟩
  have eq : {y | Equilibrium p q y} = (s : Set Space) := Set.ext fun y => (all y).symm
  rw [eq, Set.ncard_coe_finset, count, add_assoc, ← signs, ← card_filter]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _

theorem RationalSites.signed_near [NeZero N] (sites : RationalSites p)
    (left : Cluster p q D U) (right : Cluster p q D V) (hu : IsOpen U) (hv : IsOpen V) :
    ∃ᶠ w in 𝓝 q, RegularWeights p w ∧ Cluster p w D U ∧ Cluster p w D V := by
  have near : ContinuousAt (fun w => (p,w)) q := continuousAt_const.prodMk continuousAt_id
  refine ((frequently_regular_signed_weights sites.span sites.inj q).and_eventually
    (near.eventually ((left.persistent hu).and (right.persistent hv)))).mono ?_
  rintro w ⟨⟨rat, nz, mass, fin, reg⟩, hl, hr⟩
  exact ⟨⟨rat, nz, mass, fin, reg⟩, hl, hr⟩

/-- The radius is chosen before rounding the sites. -/
theorem Cluster.positive_near (cl : Cluster p q D U) (hu : IsOpen U) (size : 4 ≤ N)
    (inj : Function.Injective p) (unit : ∀ i, ‖p i‖ = 1) (pos : ∀ i, 0 < q i) :
    ∃ (u : Fin N → Space) (w : Fin N → ℝ), RationalSites u ∧ RegularWeights u w ∧
      (∀ i, 0 < w i) ∧ Cluster u w D U := by
  letI : NeZero N := ⟨by omega⟩
  have sep : ∀ᶠ u in 𝓝 p, Function.Injective u :=
    eventually_injective_family (g := fun (i : Fin N) (u : Fin N → Space) => u i)
      (fun i => (continuous_apply i).continuousAt) inj
  have near : ContinuousAt (fun u => (u,q)) p := continuousAt_id.prodMk continuousAt_const
  obtain ⟨u, ⟨unit', span, rat⟩, inj', cl'⟩ :=
    ((rational_near_of_four p unit size).and_eventually
      (sep.and (near.eventually (cl.persistent hu)))).exists
  have vary : ContinuousAt (fun w => (u,w)) q := continuousAt_const.prodMk continuousAt_id
  obtain ⟨w, ⟨rw, pw, fin, reg⟩, good⟩ :=
    ((frequently_regular_rational_weights span inj' pos).and_eventually
      (vary.eventually (cl'.persistent hu))).exists
  have mass : 0 < ∑ i, w i := sum_pos (fun i _ => pw i) univ_nonempty
  exact ⟨u, w, ⟨inj', unit', span, rat⟩,
    ⟨rw, fun i => (pw i).ne', mass.ne', fin, reg⟩, pw, good⟩

end
end Max.Hypotheses.PolyMax.Realization
