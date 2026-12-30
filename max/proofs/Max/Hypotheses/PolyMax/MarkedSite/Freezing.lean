import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Cover
import Max.Hypotheses.Electrostatics.TripleLocus
import Max.Hypotheses.Electrostatics.CircleProfiles
import Mathlib.Topology.Separation.Connected

/-! # When a spatial array forces whole lines and circles

The results apply without a spanning or cospherical hypothesis. On the
zero potential level an infinite set forces a fractional exact cover by
charge-compatible lines and circles of sites. If one site has at most
one such section, the equilibria on this level are a finite union of
whole lines and circles with finitely many extra points.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics Set

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}

private theorem circle_zero {T : Set Space} (circle : IsCircle T)
    (ex : ∀ x ∈ T, Exceptional p q x)
    (many : {x | x ∈ T ∧ Kelvin.potential p q x = 0}.Infinite) :
    ∀ x ∈ T, Kelvin.potential p q x = 0 := by
  obtain ⟨a,ha,za⟩ := many.nonempty
  obtain ⟨o,u,v,_,_,_,_,_,_,eq⟩ := circle.chart ha
  let f (t : ℝ) := o + (((1 - t ^ 2) / (1 + t ^ 2)) • u + ((2 * t) / (1 + t ^ 2)) • v)
  have hf : Continuous f := by
    have pos (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
    unfold f
    fun_prop (disch := exact pos _)
  have sub : range f ⊆ T := eq.symm ▸ subset_insert _ _
  have cont : ContinuousOn (Kelvin.potential p q) (range f) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (continuous_id.dist continuous_const).continuousOn
      (fun x hx => dist_ne_zero.mpr ((ex x (sub hx)).1.1 i))
  have fin : (Kelvin.potential p q '' range f).Finite :=
    (finite_critical_values p q).subset (image_mono fun x hx => (ex x (sub hx)).1)
  have small := Set.not_nontrivial_iff.mp fun big =>
    ((isPreconnected_range hf).image _ cont).infinite_of_nontrivial big fin
  obtain ⟨b,⟨hb,zb⟩,ne⟩ := (many.sdiff (finite_singleton a)).nonempty
  have old : b ∈ range f := (eq ▸ hb : b ∈ insert a (range f)).resolve_left ne
  intro x hx
  rcases (eq ▸ hx : x ∈ insert a (range f)) with rfl|h
  · exact za
  exact (small (mem_image_of_mem _ h) (mem_image_of_mem _ old)).trans zb

private theorem capture (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {S : Set Space} (many : S.Infinite) (ex : ∀ x ∈ S, Exceptional p q x)
    (zero : ∀ x ∈ S, Kelvin.potential p q x = 0) {a b : ℝ}
    (fa : ∀ x ∈ S, dist x (p j) ^ 2 / dist x (p i) ^ 2 = a)
    (fb : ∀ x ∈ S, dist x (p k) ^ 2 / dist x (p i) ^ 2 = b) :
    ∃ T, S ⊆ T ∧ (IsLine T ∨ IsCircle T) ∧
      ∀ x ∈ T, Exceptional p q x ∧ Kelvin.potential p q x = 0 := by
  have nz (x) (hx : x ∈ S) := pow_ne_zero 2 (dist_ne_zero.mpr ((ex x hx).1.1 i))
  obtain ⟨T,sub,shape⟩ := triple_locus (V := Space) (by simp [Space])
    (hp.ne ij) (hp.ne ik) (hp.ne jk) many (fun x hx => (div_eq_iff (nz x hx)).mp (fa x hx))
    (fun x hx => (div_eq_iff (nz x hx)).mp (fb x hx))
  refine ⟨T,sub,shape,?_⟩
  have hits : {x | x ∈ T ∧ Exceptional p q x}.Infinite :=
    many.mono fun x hx => ⟨sub hx,ex x hx⟩
  rcases shape with line|circle
  · exact line.whole hp hq hits
  have all := circle.whole hp hq hits
  have z := circle_zero circle all (many.mono fun x hx => ⟨sub hx,zero x hx⟩)
  exact fun x hx => ⟨all x hx,z x hx⟩

/-- At most one compatible section through one site suffices. The
whole curves in this cover are contained in the zero level. -/
theorem cover_zero (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : ι)
    (few : ∀ A B, ChargedRound p q A → ChargedRound p q B → i ∈ A → i ∈ B → A = B) :
    ∃ F : Set (Set Space), F.Finite ∧ (∀ T ∈ F, (IsLine T ∨ IsCircle T) ∧
        ∀ x ∈ T, Exceptional p q x ∧ Kelvin.potential p q x = 0) ∧
      ({x | Equilibrium p q x ∧ Kelvin.potential p q x = 0} \ ⋃₀ F).Finite := by
  classical
  let E := {x | Equilibrium p q x ∧ Kelvin.potential p q x = 0}
  by_cases inf : E.Infinite
  swap
  · exact ⟨∅,finite_empty,by simp,by simpa [E] using inf⟩
  obtain ⟨A,good,hi⟩ := charged_round hp hq inf i
  obtain ⟨j,hj,k,hk,jk⟩ := Finset.one_lt_card.mp (show 1 < (A.erase i).card by
    have := good.four
    rw [Finset.card_erase_of_mem hi]
    omega)
  obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨ki,hk⟩ := Finset.mem_erase.mp hk
  let X := {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}
  let f (x) := (dist x (p j) ^ 2 / dist x (p i) ^ 2,dist x (p k) ^ 2 / dist x (p i) ^ 2)
  have fixes {l} (hl : l ∈ A) (B) (hB : ChargedRound p q B) (mem : i ∈ B) : l ∈ B :=
    (few A B good hB hi mem) ▸ hl
  have fin : (f '' X).Finite := ((finite_ratio hp hq (fixes hj)).prod
    (finite_ratio hp hq (fixes hk))).subset <| by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  let B (u) := X ∩ f ⁻¹' {u}
  let U := {u ∈ f '' X | (B u).Infinite}
  have each (u) (hu : u ∈ U) := capture hp hq ji.symm ki.symm jk hu.2
    (fun _ h => h.1.1) (fun _ h => h.1.2) (a := u.1) (b := u.2)
    (fun x h => congrArg Prod.fst (show f x = u from h.2))
    (fun x h => congrArg Prod.snd (show f x = u from h.2))
  choose! T sub shape all using each
  let F := T '' U
  refine ⟨F,(fin.subset fun _ h => h.1).image T,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨shape u hu,all u hu⟩
  have small : (X \ ⋃₀ F).Finite := by
    apply Set.Finite.of_finite_fibers f (fin.subset (Set.image_mono Set.sdiff_subset))
    rintro _ ⟨x,⟨hx,out⟩,rfl⟩
    have bound : (B (f x)).Finite := by
      by_contra large
      have hit : f x ∈ U := ⟨mem_image_of_mem f hx,large⟩
      exact out (mem_sUnion.mpr ⟨_,mem_image_of_mem T hit,sub _ hit ⟨hx,rfl⟩⟩)
    exact bound.subset fun _ h => ⟨h.1.1,h.2⟩
  refine (small.union (finite_nonexceptional hp hq)).subset ?_
  rintro x ⟨⟨hx,hz⟩,out⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inr ⟨hx,nz⟩
  exact .inl ⟨⟨⟨hx,not_ne_iff.mp nz⟩,hz⟩,out⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
