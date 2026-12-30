import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Weights
import Max.Hypotheses.PolyMax.MarkedSite.Level
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Inverting a section away from the marked point

A maximal section omitting the marked point pulls back to a genuine
circle. For a circular section the transformed plane equation may
already give the required sphere. If the plane contains the center,
use the transformed sphere equation instead.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open EuclideanGeometry Set Electrostatics.Kelvin
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

namespace Resonance

variable {c : Space} {s : Set Space}

private theorem offset (x c : Space) :
    Planar.invSite c x = c - inversion c 1 x := by
  simp only [Planar.invSite,inversion,vsub_eq_sub,vadd_eq_add,dist_zero_right,sub_zero,
    add_zero]
  rw [← dist_eq_norm,dist_comm c x,← neg_sub x c,smul_neg]
  abel

private theorem line_image (line : Collinear ℝ (insert c s)) :
    Collinear ℝ (insert c (inversion c 1 '' s)) := by
  have sub : affineSpan ℝ (insert c (inversion c 1 '' s)) ≤ affineSpan ℝ (insert c s) := by
    rw [affineSpan_le]
    rintro _ (rfl | ⟨x,hx,rfl⟩)
    · exact subset_affineSpan _ _ (mem_insert _ _)
    exact mapsTo_inversion_affineSubspace_of_mem (subset_affineSpan _ _ (mem_insert _ _))
      (subset_affineSpan _ _ (mem_insert_of_mem _ hx))
  have le := AffineSubspace.direction_le sub
  rw [direction_affineSpan,direction_affineSpan] at le
  exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono le).trans line.finrank_le_one)

/-- Inverting a line away from the center yields a circle through it. -/
theorem line_off_center (off : c ∉ s) (line : Collinear ℝ (inversion c 1 '' s))
    (miss : ¬Collinear ℝ (insert c (inversion c 1 '' s))) : Concyclic (insert c s) := by
  let f (x : s) := x.val
  have set : range f = s := Subtype.range_coe
  have flat : Collinear ℝ (range (Planar.invSite c ∘ f)) := by
    obtain ⟨a,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp line
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c-a,v,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨r,hr⟩ := h _ (mem_image_of_mem (inversion c 1) x.property)
    refine ⟨-r,?_⟩
    simp only [Function.comp_apply,f,offset,hr,vadd_eq_add,neg_smul]
    abel
  have result := Planar.circle_of_line (x := c) (p := f)
    (fun x eq => off (eq.symm ▸ x.property))
    (by rw [set]; exact fun h => miss (line_image h)) flat
  rwa [set] at result

theorem line_off (off : c ∉ s) (line : Collinear ℝ (inversion c 1 '' s))
    (miss : ¬Collinear ℝ (insert c (inversion c 1 '' s))) : Concyclic s :=
  (line_off_center off line miss).subset (subset_insert _ _)

private theorem sphere {a t : ℝ} {v : Space} (ne : t ≠ 0)
    (eq : ∀ x ∈ s, t * ‖x-c‖^2 + a - 2 * ⟪v,x-c⟫ = 0) : Cospherical s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact cospherical_empty
  let b := t⁻¹ • v
  have rad (y) (hy : y ∈ s) : dist y (b+c) ^ 2 = ‖b‖^2 - a/t := by
    rw [dist_comm,dist_eq_norm,show b+c-y=b-(y-c) by abel,norm_sub_sq_real,
      show ⟪b,y-c⟫ = t⁻¹ * ⟪v,y-c⟫ from real_inner_smul_left ..]
    field_simp
    linear_combination eq y hy
  exact ⟨b+c,dist x (b+c),fun y hy =>
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((rad y hy).trans (rad x hx).symm)⟩

private theorem invert_eq {x : Space} (ne : x ≠ c) {a t : ℝ} {v : Space}
    (eq : a * ‖inversion c 1 x - c‖^2 + t - 2 * ⟪v,inversion c 1 x - c⟫ = 0) :
    t * ‖x-c‖^2 + a - 2 * ⟪v,x-c⟫ = 0 := by
  have nz := dist_ne_zero.mpr ne
  rw [← dist_eq_norm,dist_inversion_center,
    show inversion c 1 x - c = (1 / dist x c)^2 • (x-c) from inversion_vsub_center c 1 x,
    real_inner_smul_right,one_pow] at eq
  rw [← dist_eq_norm]
  field_simp at eq
  linarith

theorem circle_off (off : c ∉ s) (circle : Concyclic (inversion c 1 '' s))
    (miss : ¬Concyclic (insert c (inversion c 1 '' s))) : Concyclic s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · exact concyclic_empty
  obtain ⟨⟨z,R,hs⟩,hc⟩ := circle
  obtain ⟨v,hv,b,level⟩ := Planar.normal hc
  let H := 2 * (b - ⟪v,c⟫)
  let T := ‖z-c‖^2 - R^2
  have pl (x) (hx : x ∈ s) : H * ‖x-c‖^2 + 0 - 2 * ⟪v,x-c⟫ = 0 := by
    apply invert_eq (show x ≠ c from fun h => off (h ▸ hx))
    rw [inner_sub_right,level _ (mem_image_of_mem _ hx)]
    unfold H
    ring
  have sp (x) (hx : x ∈ s) : T * ‖x-c‖^2 + 1 - 2 * ⟪z-c,x-c⟫ = 0 := by
    apply invert_eq (show x ≠ c from fun h => off (h ▸ hx))
    have eq := hs _ (mem_image_of_mem (inversion c 1) hx)
    rw [dist_comm,dist_eq_norm,show z-inversion c 1 x=z-c-(inversion c 1 x-c) by abel] at eq
    unfold T
    rw [← eq,norm_sub_sq_real (z-c) (inversion c 1 x-c)]
    ring
  by_cases hH : H = 0
  · have center : ⟪v,c⟫ = b := by unfold H at hH; linarith
    have hT : T ≠ 0 := by
      intro hT
      have hr : 0 ≤ R := (hs _ (mem_image_of_mem _ hy)) ▸ dist_nonneg
      apply miss
      constructor
      · refine ⟨z,R,?_⟩
        rintro x (rfl|hx)
        · rw [dist_comm,dist_eq_norm]
          exact (sq_eq_sq₀ (norm_nonneg _) hr).mp (sub_eq_zero.mp hT)
        exact hs _ hx
      · exact Planar.coplanar_of_level hv (b := b) (by
          rintro x (rfl|hx)
          · exact center
          exact level _ hx)
    refine ⟨sphere hT sp,Planar.coplanar_of_level hv (b := b) ?_⟩
    intro x hx
    have e := pl x hx
    rw [hH,inner_sub_right,center] at e
    linarith
  let u := H • (z-c) - T • v
  have eq (x) (hx : x ∈ s) : ⟪u,x-c⟫ = H/2 := by
    unfold u
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    linear_combination T/2 * pl x hx - H/2 * sp x hx
  have hu : u ≠ 0 := by
    intro he
    have e := eq y hy
    rw [he,inner_zero_left] at e
    exact hH (by linarith)
  refine ⟨sphere hH pl,Planar.coplanar_of_level (NormedSpace.norm_normalize hu)
    (b := ‖u‖⁻¹ * (H/2 + ⟪u,c⟫)) ?_⟩
  intro x hx
  have e := eq x hx
  rw [inner_sub_right] at e
  rw [NormedSpace.normalize,real_inner_smul_left,sub_eq_iff_eq_add.mp e]

end Resonance

variable {ι : Type*} [Fintype ι] {p : Option ι → Space} {q : Option ι → ℝ}
  {A : Finset (Option ι)}

/-- Omitting the inversion center in a maximal section forces a
genuine concyclic family of original sites. -/
theorem ChargedRound.pullback (h : ChargedRound (correctedSites p) q A)
    (hp : Function.Injective p) (out : none ∉ A) :
    Concyclic (p '' (A : Set (Option ι))) := by
  classical
  have off : p none ∉ p '' (A : Set (Option ι)) := by
    rintro ⟨i,hi,eq⟩
    exact out (hp eq ▸ hi)
  have miss : ¬Round (correctedSites p) (insert none A) := fun r =>
    out ((h.maximal _ (Finset.subset_insert ..) r) ▸ Finset.mem_insert_self ..)
  unfold Round at miss
  rw [Finset.coe_insert,image_insert_eq,show correctedSites p none = p none by simp [correctedSites]]
    at miss
  have eq : inversion (p none) 1 '' (p '' (A : Set (Option ι))) = correctedSites p '' A :=
    image_image _ _ _
  rcases h.round with line|circle
  · exact Resonance.line_off off (by rw [eq]; exact line) (by rw [eq]; exact fun t => miss (.inl t))
  exact Resonance.circle_off off (by rw [eq]; exact circle)
    (by rw [eq]; exact fun t => miss (.inr t))

end
end Max.Hypotheses.PolyMax.MarkedSite
