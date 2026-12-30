import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceClosed
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceSlab
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Count a whole slab at the cost of a single slice

For a regular slab or a single instant, each component projects onto
the time interval. Inject the components into the spatial components
at any one of those times, paying only for the spatial variables.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceFreeze

open Set Topology MvPolynomial JointSliceClosed JointSliceRefuge JointSliceSlab
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Lift (σ : Type*) := Option σ → ℝ

variable {σ : Type*} {K : Set (Lift σ)} {J : Set ℝ}
  {p : MvPolynomial (Option σ) ℝ} {D : ℕ}

def atTime (t : ℝ) (x : σ → ℝ) : Lift σ := fun i => i.elim t x

theorem continuous_atTime (t : ℝ) : Continuous (atTime (σ := σ) t) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_const
  | some j => exact continuous_apply j

theorem freeze (R : MvPolynomial (Option σ) ℝ) (t : ℝ) :
    ∃ Q : MvPolynomial σ ℝ, Q.totalDegree ≤ R.totalDegree ∧
      ∀ z, eval z Q = eval (atTime t z) R := by
  let f : Option σ → MvPolynomial σ ℝ := fun i => i.elim (C t) X
  have deg (i : Option σ) : (f i).totalDegree ≤ 1 := by
    cases i <;> simp [f]
  refine ⟨bind₁ f R,?_,?_⟩
  · conv_lhs => rw [R.as_sum,map_sum]
    apply totalDegree_finsetSum_le
    intro i hi
    rw [bind₁_monomial]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hi))
    exact Finset.sum_le_sum fun j _ => (totalDegree_pow ..).trans
      ((Nat.mul_le_mul_left _ (deg j)).trans_eq (Nat.mul_one _))
  intro z
  have eq (i : Option σ) : eval z (f i) = atTime t z i := by
    cases i <;> simp [f,atTime]
  rw [R.as_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bind₁_monomial,monomial_eq]
  simp only [map_mul,eval_C,map_prod,map_pow,eq,Finsupp.prod,eval_X]

theorem compact_component {X : Type*} [TopologicalSpace X] {A : Set X} (cp : IsCompact A)
    {x : X} (hx : x ∈ A) : IsCompact (connectedComponentIn A x) := by
  haveI := isCompact_iff_compactSpace.mp cp
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem frozen (cp : IsCompact K) (t : ℝ) :
    IsCompact (atTime t ⁻¹' K) := by
  let z (x : Lift σ) := x ∘ some
  have c : Continuous z := continuous_pi fun i => continuous_apply (some i)
  have eq : atTime t ⁻¹' K = z '' slice none K t := by
    ext x
    constructor
    · exact fun hx => ⟨atTime t x,⟨hx,rfl⟩,rfl⟩
    rintro ⟨y,⟨hy,ey⟩,rfl⟩
    have data : atTime t (z y) = y := by
      funext j
      cases j
      · exact Eq.symm ey
      rfl
    exact show atTime t (z y) ∈ K from data.symm ▸ hy
  rw [eq]
  exact (cp.inter_right (isClosed_eq (continuous_apply _) continuous_const)).image c

variable [Fintype σ]

def Stable (K : Set (Lift σ)) (J : Set ℝ) : Prop :=
  IsClosed J ∧ Convex ℝ J ∧ (J.Subsingleton ∨ ∀ x ∈ slab none K J, Rise none K x)

theorem connected (cp : IsCompact K) (good : Stable K J) {x : Lift σ}
    (hx : x ∈ slab none K J) {t : ℝ} (ht : t ∈ J) :
    IsConnected (slice none (connectedComponentIn (slab none K J) x) t) := by
  rcases good with ⟨cl,iv,one|reg⟩
  · have eq : slice none (connectedComponentIn (slab none K J) x) t =
        connectedComponentIn (slab none K J) x :=
      inter_eq_self_of_subset_left fun _ h => one (connectedComponentIn_subset _ _ h).2 ht
    rw [eq]
    exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  exact regular cp cl iv reg hx ht

theorem inventory (cp : IsCompact K) (inside : localSet K p ⊆ interior K)
    (hd : 0 < D) (deg : p.totalDegree ≤ D)
    (good : Stable (localSet K p) J) (non : J.Nonempty) :
    ∃ F : Finset (Set (Lift σ)), F.card ≤ D ^ Fintype.card σ ∧
      (F : Set _) = parts (slab none (localSet K p) J) := by
  obtain ⟨t,ht⟩ := non
  obtain ⟨Q,dq,ev⟩ := freeze p t
  let A := localSet K p
  let L := slab none A J
  let f := atTime (σ := σ) t
  let E := f ⁻¹' K
  let q : Unit → MvPolynomial σ ℝ := fun _ => Q
  have ct : Continuous f := continuous_atTime t
  have eq : feasible E q = f ⁻¹' A := by
    ext z
    simp [feasible,q,ev,A,localSet,E,f]
  have inc : feasible E q ⊆ interior E := by
    rw [eq]
    exact fun z hz => mem_interior_iff_mem_nhds.mpr <|
      ct.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (inside hz))
  have sub : f '' feasible E q ⊆ L := by
    rw [eq]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz,ht⟩
  have ca : IsCompact A := cp.inter_right (isClosed_le continuous_const p.continuous_eval)
  apply JointSlicePenalty.enumerate
  intro F mem
  have one (C : F) : ∃ z ∈ feasible E q, connectedComponentIn L (f z) = C.val := by
    obtain ⟨x,hx,h⟩ := mem C.property
    obtain ⟨y,hy,ey⟩ := (connected ca good hx ht).nonempty
    let z := y ∘ some
    have e : f z = y := by
      funext j
      cases j
      · exact Eq.symm ey
      rfl
    exact ⟨z,by rw [eq,mem_preimage,e]; exact (connectedComponentIn_subset _ _ hy).1,
      by rw [e,← connectedComponentIn_eq hy]; exact h⟩
  choose z hz rep using one
  rw [← Fintype.card_coe]
  refine separated (frozen cp t) inc hd (by simpa [q] using dq.trans deg) hz ?_
  intro C C' h
  have hy : z C' ∈ connectedComponentIn (feasible E q) (z C) := by
    rw [show connectedComponentIn (feasible E q) (z C) = _ from h]
    exact mem_connectedComponentIn (hz C')
  have same := connectedComponentIn_mono _ sub (ct.mapsTo_connectedComponentIn (hz C) hy)
  exact Subtype.ext ((rep C).symm.trans ((connectedComponentIn_eq same).trans (rep C')))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceFreeze
