import Max.Hypotheses.PolyMax.Index.Degree
import Max.Hypotheses.PolyMax.Index.Signed.Exterior
import Max.Hypotheses.PolyMax.Meridian.Suspension
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Exact regular count in a meridian plane

Each pole has index +1 in two dimensions, including a negative pole.
All physical zeros have index −1. Nonzero total charge fixes the
exterior index at +1.
-/

namespace Max.Hypotheses.PolyMax.Meridian

open Index Electrostatics Filter Topology Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {a q : Fin n → ℝ}

private theorem signed_partition {F : Space → Space} {p : Fin n → Space}
    {Z : Space → Prop} (hp : Function.Injective p) (smooth : ContDiff ℝ 2 F)
    {R : ℝ} (pos : 0 < R) (out : ∀ z, R ≤ ‖z‖ → 0 < ⟪z, F z⟫)
    (zeros : ∀ z, F z = 0 ↔ z ∈ Set.range p ∨ Z z)
    (poles : ∀ i, 0 < (fderiv ℝ F (p i)).det)
    (physical : ∀ z, Z z → (fderiv ℝ F z).det < 0) :
    ∃ B : Finset Space, (∀ z, z ∈ B ↔ Z z) ∧ B.card + 1 = n := by
  classical
  obtain ⟨g, hg, hc, he, germ⟩ := compactify_outward smooth pos out
  have reg (z) (h : g z = 0) : Function.Bijective (fderiv ℝ g z) := by
    have hz := (he z).mp h
    rw [← det_ne_iff_bijective, (germ _ hz).fderiv_eq]
    rcases (zeros z).mp hz with ⟨i,rfl⟩ | hZ
    · exact (poles i).ne'
    · exact (physical z hZ).ne
  have fin := finite_regular_zeros hg (by
    refine ⟨R, fun z hz => ?_⟩
    by_contra! gt
    have h := out z gt.le
    simp [(he z).mp hz] at h) reg
  let s := fin.toFinset
  have mem (z) : z ∈ s ↔ g z = 0 := fin.mem_toFinset
  have cnt := balance hg hc s mem (fun z hz => reg _ ((mem z).mp hz))
  have plus : (s.filter fun z => 0 < (fderiv ℝ g z).det) = univ.image p := by
    ext z
    rw [mem_filter, mem, he, mem_image]
    constructor
    · rintro ⟨hz,b⟩
      rw [(germ z hz).fderiv_eq] at b
      rcases (zeros z).mp hz with ⟨i,rfl⟩ | hZ
      · exact ⟨i, mem_univ _, rfl⟩
      · exact (not_lt_of_ge b.le (physical z hZ)).elim
    · rintro ⟨i,_,rfl⟩
      have hz := (zeros _).mpr (Or.inl (Set.mem_range_self i))
      refine ⟨hz, ?_⟩
      rw [(germ _ hz).fderiv_eq]
      exact poles i
  rw [plus, card_image_of_injective _ hp, card_univ, Fintype.card_fin] at cnt
  refine ⟨_, ?_, cnt⟩
  intro z
  rw [mem_filter, mem, he]
  constructor
  · rintro ⟨hz,b⟩
    rw [(germ z hz).fderiv_eq] at b
    rcases (zeros z).mp hz with ⟨i,rfl⟩ | hZ
    · exact (not_lt_of_ge b.le (poles i)).elim
    · exact hZ
  · intro hZ
    have hz := (zeros _).mpr (Or.inr hZ)
    refine ⟨hz, ?_⟩
    rw [(germ _ hz).fderiv_eq]
    exact physical z hZ

private theorem cleared_flat (a q : Fin n → ℝ) (x : ℝ × ℝ) :
    cleared (axis ∘ a) q (plane x) 2 = 0 := by
  simp [cleared, axis, plane]

/-- Both intersections of each equilibrium circle with the plane
are counted, as is each axial equilibrium. -/
theorem regular_count (ha : Function.Injective a) (nz : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i ≠ 0) (reg : Regular a q) :
    ∃ T : Finset (ℝ × ℝ), (∀ x, x ∈ T ↔ Equilibrium (axis ∘ a) q (plane x)) ∧
      T.card + 1 = n := by
  classical
  let p := axis ∘ a
  let M := ∑ i, q i
  let F := M • cleared p q
  have hp : Function.Injective p := injective_axis.comp ha
  have smooth : ContDiff ℝ 2 F := (contDiff_cleared p q).const_smul M
  have flat (x) : F (plane x) 2 = 0 := by
    change M * cleared p q (plane x) 2 = 0
    rw [cleared_flat, mul_zero]
  obtain ⟨R, pos, out⟩ := radial_exterior p mass
  obtain ⟨S, hs, far⟩ := suspend_outward smooth.continuous flat pos out
  let Z (z : Space) := z 2 = 0 ∧ Equilibrium p q z
  have zeros (z) : suspend F z = 0 ↔ z ∈ Set.range p ∨ Z z := by
    rw [suspend_zero flat, show F z = M • cleared p q z by rfl,
      smul_eq_zero, or_iff_right mass, cleared_zero_iff, and_or_left]
    have h : z ∈ Set.range p → z 2 = 0 := by rintro ⟨i,rfl⟩; rfl
    exact or_congr (and_iff_right_of_imp h) Iff.rfl
  have poles (i) : 0 < (fderiv ℝ (suspend F) (p i)).det := by
    have hf : 0 < factor p (univ.erase i) (p i) :=
      prod_pos fun j hj => pow_pos (dist_pos.mpr (hp.ne (mem_erase.mp hj).1.symm)) _
    rw [show p i = plane (a i,0) by rfl, suspend_det smooth]
    change 0 < minor (fderiv ℝ (M • cleared p q) (p i))
    rw [fderiv_const_smul (contDiff_cleared p q |>.differentiable (by decide) _),
      cleared_deriv_site, minor_smul, minor_smul, minor_id]
    exact mul_pos (sq_pos_of_ne_zero mass)
      (mul_pos (sq_pos_of_ne_zero (mul_ne_zero hf.ne' (nz i))) one_pos)
  have roots (z) (hz : Z z) : (fderiv ℝ (suspend F) z).det < 0 := by
    rw [← plane_project hz.1, suspend_det smooth]
    have he : Equilibrium p q (plane (project z)) := by rw [plane_project hz.1]; exact hz.2
    unfold F
    rw [fderiv_const_smul (contDiff_cleared p q |>.differentiable (by decide) _),
      cleared_deriv he, minor_smul, minor_smul]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero mass)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (factor_pos he.1)) (minor_negative reg he))
  obtain ⟨B, mem, card⟩ := signed_partition hp (suspend_smooth smooth) hs far zeros poles roots
  refine ⟨B.image project, fun x => ?_, ?_⟩
  · rw [mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have h := (mem z).mp hz
      rw [plane_project h.1]
      exact h.2
    · exact fun h => ⟨plane x, (mem _).mpr ⟨rfl,h⟩, rfl⟩
  · rw [card_image_iff.mpr, card]
    intro z hz y hy eq
    exact (plane_project ((mem z).mp hz).1).symm.trans
      ((congrArg plane eq).trans (plane_project ((mem y).mp hy).1))

end
end Max.Hypotheses.PolyMax.Meridian
