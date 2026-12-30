import Max.Hypotheses.PolyMax.Challenge.Planar.Rank
import Max.Hypotheses.PolyMax.Splitting.Planar.Translated
import Max.Hypotheses.PolyMax.Planar

/-! # Removing all regularity assumptions in the site plane

The full in-plane locus is finite for signed charges. A common
translation stencil and rational strength perturbation recover at
least its cardinality with at most n ⌈n/2⌉ sites. The new array is
regular everywhere in space, including outside the plane.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set Shear Region

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {D : Set Space}

/-- K bounds the order of each field zero in the initial plane.
For each original site the sum of the new strengths can be required
to lie arbitrarily close to its old strength. -/
theorem translated_in [NeZero n] (h : ℕ) (nc : ¬ Collinear ℝ (range p))
    (low : affineSpan ℝ (range p) ≠ ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (bound : ∀ x ∈ equilibria q p ∩ plane p, ∃ j ≤ K, iteratedFDeriv ℝ j (field p q) x ≠ 0)
    (near : ∀ x ∈ equilibria q p ∩ plane p, D ∈ 𝓝 x) :
    ∃ v ≠ (0 : Space), v ∈ vectorSpan ℝ (range p) ∧
      ∀ W ∈ 𝓝 q, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Function.Injective (Shear.sites p K t v) ∧
        affineSpan ℝ (range (Shear.sites p K t v)) = affineSpan ℝ (range p) ∧
        ∃ r, Test h (Shear.sites p K t v) r ∧ cluster r ∈ W ∧
          (equilibria q p ∩ plane p).encard ≤
            ((equilibria r (Shear.sites p K t v) ∩ plane p) ∩ D).encard := by
  let S := equilibria q p ∩ plane p
  have active : ∃ i, q i ≠ 0 := ⟨0,hq 0⟩
  letI : Fintype S := (finite hp active nc low).fintype
  have dim := Strength.site_dimension nc low
  obtain ⟨v,w,e,m,nv,hv,total,keep⟩ := translated hp active dim
    (Subtype.val_injective : Function.Injective (Subtype.val : S → Space))
    (fun i => mem_iff.mp i.property.1) (fun i => i.property.2)
    (fun i => isolated_in_plane hp active nc low i.val) (fun i => bound _ i.property)
    (fun i => near _ i.property)
  refine ⟨v,nv,hv,fun W hw => ?_⟩
  have close := (cluster_limit total q e m).eventually (eventually_mem_nhds_iff.mpr hw)
  filter_upwards [sites_injective hp K nv,keep,close] with t inj hits cl
  have span := span_sites hv K t
  have nct : ¬ Collinear ℝ (range (Shear.sites p K t v)) := by
    rwa [collinear_iff_finrank_le_one,← direction_affineSpan,span,direction_affineSpan,
      ← collinear_iff_finrank_le_one]
  have small : ∀ᶠ r in 𝓝 (Shear.strengths q e w m t), cluster r ∈ W :=
    cluster_continuous.continuousAt.tendsto cl
  obtain ⟨r,test,hr,y,hy,roots⟩ :=
    ((Test.frequently h nct inj (Shear.strengths q e w m t)).and_eventually (small.and hits)).exists
  exact ⟨inj,span,r,test,hr,encard_of_injection hy fun i =>
    ⟨⟨mem_iff.mpr (roots i).1,(roots i).2.1⟩,(roots i).2.2⟩⟩

theorem order_bound (nc : ¬ Collinear ℝ (range p))
    (low : affineSpan ℝ (range p) ≠ ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (circ : ¬ Concyclic (range p)) {x : Space} (off : ∀ i, x ≠ p i) :
    ∃ j ≤ (n+1)/2 - 1, iteratedFDeriv ℝ j (field p q) x ≠ 0 := by
  have planar := coplanar_iff_finrank_le_two.mpr (Strength.site_dimension nc low).le
  obtain ⟨j,lt,ne,_⟩ := exists_planar_jet hp hq off planar
    (fun h => nc (h.subset (subset_insert _ _)))
    (fun _ h => circ (h.subset (subset_insert _ _)))
  refine ⟨j,?_,ne⟩
  unfold PolyMax.Planar.count at lt
  split at lt <;> omega

/-- The sites still span the same plane. Only the aggregate count
is retained in D, with global regularity of the new array. -/
theorem transfer_cost (h : ℕ) (hn : 0 < n) (nc : ¬ Collinear ℝ (range p))
    (low : affineSpan ℝ (range p) ≠ ⊤) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (u : IsOpen D) (inside : equilibria q p ∩ plane p ⊆ D) :
    ∃ (N : ℕ) (b : Fin N → Space) (r : Fin N → ℝ), 0 < N ∧ N ≤ n * ((n+1)/2) ∧
      Function.Injective b ∧ affineSpan ℝ (range b) = affineSpan ℝ (range p) ∧ Test h b r ∧
      (equilibria q p ∩ plane p).encard ≤ ((equilibria r b ∩ plane p) ∩ D).encard := by
  letI : NeZero n := ⟨hn.ne'⟩
  by_cases circ : Concyclic (range p)
  · obtain ⟨r,test,_,y,inj,hit⟩ := (transfer_all_in h nc low hp hq (Or.inr circ) u inside).exists
    exact ⟨n,p,r,hn,Nat.le_mul_of_pos_right n (by omega),hp,rfl,test,encard_of_injection inj hit⟩
  have bound (x) (hx : x ∈ equilibria q p ∩ plane p) :=
    order_bound nc low hp hq circ (mem_iff.mp hx.1).1
  obtain ⟨v,_,_,keep⟩ := translated_in h nc low hp hq bound (fun _ hx => u.mem_nhds (inside hx))
  obtain ⟨t,inj,span,r,test,_,count⟩ := (keep univ univ_mem).exists
  refine ⟨_,_,r,Nat.mul_pos hn (Nat.succ_pos _),?_,inj,span,test,count⟩
  exact Nat.mul_le_mul_left _ (by omega)

/-- Count every in-plane equilibrium, including those on spatial
equilibrium curves. -/
def AllBound (B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
    Function.Injective p → (∀ j, q j ≠ 0) →
    ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
    (equilibria q p ∩ plane p).encard ≤ B n

theorem AllBound.bound {B : ℕ → ℕ} (h : AllBound B) : Bound onPlane B :=
  fun n hn q p hp hq _ => h n hn q p hp hq

theorem Bound.allBound {B : ℕ → ℕ} (h : Bound onPlane B) (mono : Monotone B) :
    AllBound (fun n => B (n * ((n+1)/2))) := by
  intro n hn q p hp hq nc low
  obtain ⟨N,b,r,pos,le,inj,span,test,count⟩ :=
    transfer_cost 0 hn nc low hp hq isOpen_univ (subset_univ _)
  have good : ¬ Collinear ℝ (range b) := by
    rwa [collinear_iff_finrank_le_one,← direction_affineSpan,span,direction_affineSpan,
      ← collinear_iff_finrank_le_one]
  have eq : plane p = plane b := congrArg SetLike.coe span.symm
  rw [inter_univ,eq] at count
  rw [eq]
  refine count.trans ((h.test 0 N pos r b inj test good (span.trans_ne low)).trans ?_)
  exact_mod_cast mono le

theorem h1_iff_all : H1 ↔ ∃ C d : ℕ, AllBound (fun n => C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    have all := h.allBound (fun _ _ le => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))
    refine ⟨C,2*d,fun n hn q p hp hq nc low => (all n hn q p hp hq nc low).trans ?_⟩
    change (↑(C * (n * ((n+1)/2))^d) : ℕ∞) ≤ ↑(C * n^(2*d))
    rw [pow_mul,sq]
    exact_mod_cast Nat.mul_le_mul_left C (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left n (show (n+1)/2 ≤ n by omega)) d)
  rintro ⟨C,d,h⟩
  exact ⟨C,d,h.bound⟩

end
end Max.Hypotheses.PolyMax.Challenge.Planar
