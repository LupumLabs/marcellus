import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSupport

/-! # Joint transfer to regular arrays in planar general position

When there is any isolated off-span root we can retain the entire
isolated off-span count and the entire regular in-plane count in
one arbitrarily small perturbation. All sites remain in the original
support plane, no three are collinear and the array is nonconcyclic.
The charges are rational and avoid all nontrivial integer relations
up to any one prescribed height. Neither original regularity nor
original site injectivity is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTransfer

open Electrostatics Set Filter Topology AffineSubspace EuclideanGeometry
open BranchCircleGeneric BranchCircleBound BranchCircleSupport

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}

structure Test (h : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  plane : Coplanar ℝ (range p)
  line : ¬Collinear ℝ (range p)
  circle : ¬Concyclic (range p)
  injective : Function.Injective p
  triples : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬Collinear ℝ {p i,p j,p k}
  data : Challenge.Planar.Test h p q

theorem transfer (h : ℕ) (occupied : (outer p q).Nonempty) :
    ∃ᶠ a in 𝓝 (p,q), Test h a.1 a.2 ∧
      affineSpan ℝ (range a.1) = affineSpan ℝ (range p) ∧
      (interior p q).encard ≤ (interior a.1 a.2).encard ∧
      (outer p q).encard ≤ (outer a.1 a.2).encard := by
  obtain ⟨x,hx⟩ := occupied
  have cop := BranchCircleOutside.plane hx.1.2.1
  have nc : ¬Collinear ℝ (range p) :=
    fun line => hx.1.2.1 (Axial.isolated_on_span line hx.2)
  rw [frequently_iff]
  intro W w
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp (inter_mem w (keep p q))
  obtain ⟨r,rv,_,reg,y,inj,roots⟩ := frequently_iff.mp
    (regularize (p := p) (q := q) ⟨x,hx⟩) ((show ∀ᶠ r in 𝓝 q, r ∈ V from v).eventually_nhds)
  let A := affineSpan ℝ (range p)
  have sites (i) : p i ∈ A := mem_affineSpan ℝ (mem_range_self i)
  letI : Nonempty A := ⟨p 0,sites 0⟩
  have ret := Challenge.Planar.retain (S := range y) (p := p) (q := r)
    (fun a h => reg a (Challenge.mem_iff.mp (roots h).1)) A
  obtain ⟨U',u',V',v',rect⟩ := mem_nhds_prod_iff.mp ret
  obtain ⟨z,⟨zu,zu'⟩,zA,triples⟩ := frequently_iff.mp (full nc sites) (inter_mem u u')
  obtain ⟨y',_,at_y⟩ := rect (a := (z,r)) ⟨zu',mem_of_mem_nhds v'⟩ zA
  let j : range y := ⟨y ⟨x,hx⟩,mem_range_self _⟩
  have off (a : range y) : a.val ∉ A := (roots a.property).2.1
  obtain ⟨ncz,no,eq⟩ := support cop zA (at_y j).1 (fun k => off j ((at_y j).2.mp k))
  have hz := distinct ncz triples
  obtain ⟨s,⟨sv,sv'⟩,test⟩ := frequently_iff.mp
    (Challenge.Planar.Test.frequently h ncz hz r) (inter_mem rv v')
  obtain ⟨Y,I,good⟩ := rect (a := (z,s)) ⟨zu',sv'⟩ zA
  obtain ⟨inside,le⟩ := sub (a := (z,s)) ⟨zu,sv⟩
  have plane : Coplanar ℝ (range z) := by
    rw [Coplanar,← direction_affineSpan,eq,direction_affineSpan]
    exact cop
  refine ⟨(z,s),inside,⟨plane,ncz,no,hz,triples,test⟩,eq,le eq,inj.encard_range.trans ?_⟩
  apply Challenge.encard_of_injection I
  intro a
  have hit := (good a).1
  have out : Y a ∉ affineSpan ℝ (range z) := by
    rw [eq]
    exact fun k => off a ((good a).2.mp k)
  rw [outer,Challenge.outside_eq]
  exact ⟨⟨hit.1,out⟩,hit.1,hit.isolated.mono fun _ u e => u e.2⟩

/-- No count is lost in restricting the isolated off-span problem to
regular planar general position with rational charges. -/
theorem iff_tests (n h : ℕ) [NeZero n] (m : ℕ∞) :
    (∀ (p : Fin n → Space) (q : Fin n → ℝ), (outer p q).encard ≤ m) ↔
      ∀ (z : Fin n → Space) (r : Fin n → ℝ), Test h z r → (Challenge.outside r z).encard ≤ m := by
  constructor
  · intro universal z r test
    refine le_trans (encard_mono ?_) (universal z r)
    intro x hit
    have good := Challenge.mem_nondegenerate_iff.mp ⟨hit.1,test.data.regular x hit.1⟩
    exact ⟨hit,good.1,good.isolated.mono fun _ h eq => h eq.2⟩
  intro generic p q
  rcases eq_empty_or_nonempty (outer p q) with empty|ne
  · simp [empty]
  obtain ⟨a,test,_,_,le⟩ := (transfer h ne).exists
  exact le.trans ((encard_mono inter_subset_left).trans (generic _ _ test))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleTransfer
