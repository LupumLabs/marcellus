import Max.Hypotheses.PolyMax.MarkedSite.Resonance.Distance
import Max.Hypotheses.Electrostatics.TripleLocus
import Max.Hypotheses.Electrostatics.CircleProfiles

/-! # Geometry of finite distance data

An infinite fiber of the distances to two distinct sites lies on a
circle. More generally, all sites with finite distance image on an
infinite set must be collinear.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Resonance

open Electrostatics EuclideanGeometry Set Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ}
  {s : Set Space} {i j : ι}

private theorem parallel {x y a b : Space}
    (left : dist x a ^ 2 = dist y a ^ 2) (right : dist x b ^ 2 = dist y b ^ 2) :
    ⟪x-y,b-a⟫ = 0 := by
  simp only [dist_eq_norm,norm_sub_sq_real] at left right
  simp only [inner_sub_left,inner_sub_right]
  linarith

private theorem small_fiber {U : Set Space} (rank : ¬Collinear ℝ U)
    (fixed : ∀ x ∈ s, ∀ y ∈ s, ∀ a ∈ U, dist x a ^ 2 = dist y a ^ 2) : s.Finite := by
  by_contra inf
  obtain ⟨x,hx⟩ := Set.Infinite.nonempty inf
  obtain ⟨a,ha⟩ := U.eq_empty_or_nonempty.resolve_left fun eq => rank
    (eq.symm ▸ collinear_empty ℝ Space)
  let V := vectorSpan ℝ U
  have low : 2 ≤ finrank ℝ V := Nat.lt_of_not_ge fun h => rank (collinear_iff_finrank_le_one.mpr h)
  have high := V.finrank_add_finrank_orthogonal
  rw [show finrank ℝ Space = 3 by simp [Space]] at high
  have sub : vectorSpan ℝ s ≤ Vᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx,Submodule.span_le]
    rintro _ ⟨y,hy,rfl⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro v hv
    change v ∈ vectorSpan ℝ U at hv
    rw [vectorSpan_eq_span_vsub_set_right ℝ ha] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b,hb,rfl⟩ := hv
      exact parallel (fixed y hy x hx a ha) (fixed y hy x hx b hb)
    | zero => exact inner_zero_right _
    | add _ _ _ _ h k => rw [inner_add_right,h,k,zero_add]
    | smul _ _ _ h => rw [real_inner_smul_right,h,mul_zero]
  have line : Collinear ℝ s := collinear_iff_finrank_le_one.mpr
    ((Submodule.finrank_mono sub).trans (by omega))
  have sphere : Cospherical s := ⟨a,dist x a,fun y hy =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (fixed y hy x hx a ha)⟩
  obtain ⟨y,hy,yx⟩ := Set.Infinite.exists_notMem_finite inf (finite_singleton x)
  obtain ⟨z,hz,miss⟩ := Set.Infinite.exists_notMem_finite inf ((finite_singleton x).insert y)
  have zy : z ≠ y := fun h => miss (.inl h)
  have zx : z ≠ x := fun h => miss (.inr h)
  have ai := sphere.affineIndependent_of_mem_of_ne hz hy hx zy zx yx
  exact affineIndependent_iff_not_collinear_set.mp ai
    (line.subset (by simp [insert_subset_iff,hx,hy,hz]))

/-- Finite distance images to finitely many noncollinear centers
force the set itself to be finite. -/
theorem finite_of_distances {S : Set ι} (rank : ¬Collinear ℝ (p '' S))
    (each : ∀ i ∈ S, ((fun x => dist x (p i)^2) '' s).Finite) : s.Finite := by
  classical
  let f (x : Space) (i : S) := dist x (p i)^2
  have fin : (f '' s).Finite := (Set.Finite.pi' fun i : S => each i i.property).subset <| by
    rintro _ ⟨x,hx,rfl⟩ i
    exact ⟨x,hx,rfl⟩
  refine Set.Finite.of_finite_fibers f fin fun u _ => small_fiber rank ?_
  rintro x ⟨_,hx⟩ y ⟨_,hy⟩ _ ⟨i,hi,rfl⟩
  exact congrFun ((show f x = u from hx).trans (show f y = u from hy).symm) ⟨i,hi⟩

/-- Infinite fibers of the distances to two distinct centers lie on circles. -/
theorem two_centers {a b : Space} (ab : a ≠ b) (inf : s.Infinite)
    (fixed : ∀ x ∈ s, ∀ y ∈ s,
      dist x a ^ 2 = dist y a ^ 2 ∧ dist x b ^ 2 = dist y b ^ 2) :
    ∃ T, s ⊆ T ∧ IsCircle T := by
  obtain ⟨x,hx⟩ := inf.nonempty
  let n := b-a
  have ne : n ≠ 0 := sub_ne_zero.mpr ab.symm
  let t := ⟪x-a,n⟫ / ‖n‖^2
  let o := a + t • n
  have dot (y) (hy : y ∈ s) : ⟪y-a,n⟫ = ⟪x-a,n⟫ := by
    obtain ⟨u,v⟩ := fixed y hy x hx
    rw [← sub_eq_zero,← inner_sub_left,sub_sub_sub_cancel_right]
    exact parallel u v
  apply TripleLocus.section_circle (o := o) (by simp [Space]) inf ne
  · intro y hy
    have eq : t * ‖n‖^2 = ⟪x-a,n⟫ :=
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))
    rw [show y-o = y-a-t • n by unfold o; abel,inner_sub_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,eq,dot y hy,sub_self]
  intro y hy z hz
  have base : ‖y-a‖^2 = ‖z-a‖^2 := by simpa only [dist_eq_norm] using (fixed y hy z hz).1
  rw [show y-o = y-a-t • n by unfold o; abel,show z-o = z-a-t • n by unfold o; abel,
    norm_sub_sq_real,norm_sub_sq_real (z-a),real_inner_smul_right,real_inner_smul_right,
    base,dot y hy,dot z hz]

/-- Two distinct sites on no compatible circle suffice to classify
the entire positive-dimensional part, at all potential levels. -/
theorem cover_circles (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (ij : i ≠ j) (hi : Outside p q i) (hj : Outside p q j) :
    ∃ F : Set (Set Space), F.Finite ∧
      (∀ T ∈ F, IsCircle T ∧ ∀ x ∈ T, Exceptional p q x) ∧
      ({x | Equilibrium p q x} \ ⋃₀ F).Finite := by
  classical
  let E := {x | Exceptional p q x}
  let f (x) := (dist x (p i)^2,dist x (p j)^2)
  have fin : (f '' E).Finite := ((finite_distance hp hq hi).prod
    (finite_distance hp hq hj)).subset <| by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.1,rfl⟩⟩
  let B (u) := E ∩ f ⁻¹' {u}
  let U := {u ∈ f '' E | (B u).Infinite}
  have each (u) (hu : u ∈ U) : ∃ T, B u ⊆ T ∧ IsCircle T ∧ ∀ x ∈ T, Exceptional p q x := by
    obtain ⟨T,sub,shape⟩ := two_centers (hp.ne ij) hu.2 (fun x hx y hy =>
      Prod.mk.inj ((show f x = u from hx.2).trans (show f y = u from hy.2).symm))
    exact ⟨T,sub,shape,shape.whole hp hq (hu.2.mono fun x hx => ⟨sub hx,hx.1⟩)⟩
  choose! T sub shape all using each
  let F := T '' U
  refine ⟨F,(fin.subset fun _ h => h.1).image T,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨shape u hu,all u hu⟩
  have small : (E \ ⋃₀ F).Finite := by
    apply Set.Finite.of_finite_fibers f (fin.subset (image_mono sdiff_subset))
    rintro _ ⟨x,⟨hx,out⟩,rfl⟩
    have bound : (B (f x)).Finite := by
      by_contra large
      have hit : f x ∈ U := ⟨mem_image_of_mem f hx,large⟩
      exact out (mem_sUnion.mpr ⟨_,mem_image_of_mem T hit,sub _ hit ⟨hx,rfl⟩⟩)
    exact bound.subset fun _ h => ⟨h.1.1,h.2⟩
  refine (small.union (finite_nonexceptional hp hq)).subset ?_
  rintro x ⟨hx,out⟩
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inr ⟨hx,nz⟩
  exact .inl ⟨⟨hx,not_ne_iff.mp nz⟩,out⟩

end
end Max.Hypotheses.PolyMax.MarkedSite.Resonance
