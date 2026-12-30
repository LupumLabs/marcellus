import Max.Hypotheses.PolyMax.Challenge.Planar.Finite
import Max.Hypotheses.PolyMax.Splitting.Planar.CircleSites
import Max.Hypotheses.PolyMax.Splitting.Planar.RankOne

/-! # Retaining in-plane counts at fixed sites

A nonzero spatial derivative suffices at each selected point. On a
circle no rank condition is needed. One arbitrarily small rational
strength change works for the total in the prescribed open set.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S D : Set Space}

/-- Even an array with zero strengths admits generic tests nearby. -/
theorem Test.frequently [NeZero n] (h : ℕ) (nc : ¬ Collinear ℝ (range p))
    (hp : Function.Injective p) (q : Fin n → ℝ) :
    ∃ᶠ r in 𝓝 q, Test h p r := by
  rw [← frequently_frequently_nhds]
  refine (mem_closure_iff_frequently.mp (Measure.dense_of_ae ae_nonzero_weights q)).mono ?_
  exact fun _ hr => (transfer h (NeZero.pos n) nc hp hr.1).mono fun _ hs => hs.1

private theorem paired (nc : ¬ Collinear ℝ (range p)) (low : affineSpan ℝ (range p) ≠ ⊤)
    (hp : Function.Injective p) (active : ∃ i, q i ≠ 0) {x : Space}
    (hit : x ∈ equilibria q p ∩ plane p)
    (condition : fderiv ℝ (field p q) x ≠ 0 ∨ Concyclic (range p)) :
    ∀ᵐ e ∂volume, ∀ U ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      OneSite.Opposite.Pair (fun h z => Equilibrium p (q + h) z ∧ z ∈ plane p) U e t := by
  have eq := mem_iff.mp hit.1
  have dim := Strength.site_dimension nc low
  by_cases nz : fderiv ℝ (field p q) x ≠ 0
  · exact Strength.ae_paired_in_plane eq hit.2 (isolated_in_plane hp active nc low x)
      dim (Strength.exists_planar_derivative eq.1 dim nz)
  exact Strength.ae_paired_in_plane_circle hp active eq hit.2 dim
    (condition.resolve_left nz) (not_not.mp nz)

/-- The injection witnesses a lower bound on the total. It need not
match a new equilibrium to its own initial neighborhood. -/
theorem transfer_in [NeZero n] (h : ℕ) (nc : ¬ Collinear ℝ (range p))
    (low : affineSpan ℝ (range p) ≠ ⊤) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (sub : S ⊆ equilibria q p ∩ plane p)
    (condition : ∀ x ∈ S, fderiv ℝ (field p q) x ≠ 0 ∨ Concyclic (range p))
    (u : IsOpen D) (inside : S ⊆ D) :
    ∃ᶠ r in 𝓝 q, Test h p r ∧ (∀ i, 0 < r i * q i) ∧
      ∃ y : S → Space, Function.Injective y ∧ ∀ a, y a ∈ (equilibria r p ∩ plane p) ∩ D := by
  have active : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  have fin := (finite hp active nc low).subset sub
  haveI : Finite S := fin
  have ae := (quasiMeasurePreserving_add_left volume q).ae (ae_regular_weights_of_noncollinear nc)
  have tend : Tendsto (fun e => q + e) (𝓝 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add (tendsto_id (x := (𝓝 0)))
  have signs : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i * q i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (hq i)))
  intro bad
  obtain ⟨e,_,small,reg,y,inj,hit⟩ := OneSite.Opposite.select
    (root := fun e z => Equilibrium p (q + e) z ∧ z ∈ plane p) fin
    (fun _ hx => u.mem_nhds (inside hx)) ae (tend.eventually (bad.and signs).eventually_nhds)
    (fun x hx U hU => (paired nc low hp active (sub hx) (condition x hx)).mono
      fun _ good => good U hU)
  have keep := retain_in inj (fun a => reg _ (hit a).2.1)
    (fun a => u.mem_nhds (hit a).1) (affineSpan ℝ (range p))
  obtain ⟨r,test,⟨fail,same⟩,hr⟩ :=
    ((Test.frequently h nc hp (q+e)).and_eventually
      (small.and ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually keep))).exists
  obtain ⟨z,inj',mem⟩ := hr fun i => mem_affineSpan ℝ (mem_range_self i)
  exact fail ⟨test,same,z,inj',fun a =>
    ⟨⟨mem_iff.mpr (mem a).1.1,(mem a).2.1.mpr (hit a).2.2⟩,(mem a).2.2⟩⟩

/-- A single sign or a common circle allows the whole in-plane count
at fixed sites. No isolation in the ambient space is assumed. -/
theorem transfer_all_in [NeZero n] (h : ℕ) (nc : ¬ Collinear ℝ (range p))
    (low : affineSpan ℝ (range p) ≠ ⊤) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0)
    (array : ((∀ i, 0 < q i) ∨ (∀ i, q i < 0)) ∨ Concyclic (range p))
    (u : IsOpen D) (inside : equilibria q p ∩ plane p ⊆ D) :
    ∃ᶠ r in 𝓝 q, Test h p r ∧ (∀ i, 0 < r i * q i) ∧
      ∃ y : ↥(equilibria q p ∩ plane p) → Space, Function.Injective y ∧
        ∀ a, y a ∈ (equilibria r p ∩ plane p) ∩ D := by
  refine transfer_in h nc low hp hq (Subset.refl _) (fun x hx => ?_) u inside
  exact array.imp_left (Strength.fderiv_ne_of_same_sign (mem_iff.mp hx.1).1 hx.2
    (Strength.site_dimension nc low))

open Region

variable {B : ℕ → ℕ}

def rankLocus (p : Fin n → Space) (q : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria q p ∩ plane p | fderiv ℝ (field p q) x ≠ 0 ∨ Concyclic (range p)}

def RankBound (B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
    (rankLocus p q).encard ≤ B n

theorem bound_iff_rank (B : ℕ → ℕ) : Bound onPlane B ↔ RankBound B := by
  constructor
  · intro bound n hn q p hp hq nc low
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨r,test,_,y,inj,hit⟩ := (transfer_in 0 nc low hp hq
      (S := rankLocus p q) (fun _ hx => hx.1) (fun _ hx => hx.2)
      isOpen_univ (subset_univ _)).exists
    exact (encard_of_injection inj (fun a => (hit a).1)).trans
      (bound.test 0 n hn r p hp test nc low)
  intro bound n hn q p hp hq reg nc low
  refine le_trans (encard_mono ?_) (bound n hn q p hp hq nc low)
  intro x hx
  have nd := mem_nondegenerate_iff.mp ⟨hx.1,reg _ hx.1⟩
  refine ⟨hx,Or.inl fun eq => ?_⟩
  obtain ⟨v,hv⟩ := exists_ne (0 : Space)
  exact hv (nd.2.1 (by rw [eq]; rfl))

end
end Max.Hypotheses.PolyMax.Challenge.Planar
