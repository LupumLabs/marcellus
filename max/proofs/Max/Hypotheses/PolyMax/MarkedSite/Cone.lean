import Max.Hypotheses.PolyMax.MarkedSite.Compact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Real sites on a complex isotropic cone

On the affine chart a complex center has a real part and an imaginary
part. The zero-distance sites are on a sphere about the real part,
in the plane normal to the imaginary part. At infinity the two real
parts of the complex direction give independent plane normals.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Module EuclideanGeometry Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ Space)

/-- Projective closure of the relation between the center and its
squared norm, using the complex bilinear extension. -/
def Null (r : Key κ → ℂ) : Prop :=
  r none * r (some none) = ∑ s, r (some (some s))^2

private def part (r : Key κ → ℂ) (f : ℂ → ℝ) :=
  ∑ s, f (r (some (some s))) • e s

private theorem part_inner (r : Key κ → ℂ) (f g : ℂ → ℝ) :
    ⟪part e r f,part e r g⟫ =
      ∑ s, f (r (some (some s))) * g (r (some (some s))) := by
  classical
  simp [part,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal,mul_comm]

variable {r : Key κ → ℂ}

private theorem decompose (hn : Null r) :
    (r none * r (some none)).re = ‖part e r Complex.re‖^2 - ‖part e r Complex.im‖^2 ∧
    (r none * r (some none)).im = 2 * ⟪part e r Complex.re,part e r Complex.im⟫ := by
  unfold Null at hn
  rw [hn,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    part_inner,part_inner,part_inner,Complex.re_sum,Complex.im_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · exact Finset.sum_congr rfl fun _ _ => by rw [sq,Complex.mul_re]
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [sq,Complex.mul_im]
    ring

private theorem components {x : Space} (h : gap e r x = 0) :
    (r none).re * ‖x‖^2 + (r (some none)).re - 2 * ⟪part e r Complex.re,x⟫ = 0 ∧
    (r none).im * ‖x‖^2 + (r (some none)).im - 2 * ⟪part e r Complex.im,x⟫ = 0 := by
  constructor
  · simpa [gap,part,sum_inner,real_inner_smul_left,Complex.re_sum,-Complex.ofReal_pow]
      using congrArg Complex.re h
  · simpa [gap,part,sum_inner,real_inner_smul_left,Complex.im_sum,-Complex.ofReal_pow]
      using congrArg Complex.im h

private theorem normal_mem {s : Set Space} {v : Space} {a : ℝ}
    (h : ∀ x ∈ s, ⟪v,x⟫ = a) : v ∈ (vectorSpan ℝ s)ᗮ := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro w hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    simp only [vsub_eq_sub,inner_sub_right,h z hz,h x hx,sub_self]
  | zero => exact inner_zero_right _
  | add a b _ _ ha hb => rw [inner_add_right,ha,hb,zero_add]
  | smul t y _ ih => rw [real_inner_smul_right,ih,mul_zero]

private theorem circle_of_unit (hn : Null r) (ha : r none = 1)
    {s : Set Space} (zero : ∀ x ∈ s, gap e r x = 0) : Concyclic s := by
  let v := part e r Complex.im
  let c := part e r Complex.re
  have real : (r (some none)).re = ‖c‖^2 - ‖v‖^2 := by
    simpa only [ha,one_mul] using (decompose e hn).1
  have sphere (x) (hx : x ∈ s) : dist x c = ‖v‖ := by
    have eq := (components e (zero x hx)).1
    rw [ha,Complex.one_re,real] at eq
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [dist_comm,dist_eq_norm,norm_sub_sq_real]
    change 1 * ‖x‖^2 + (‖c‖^2 - ‖v‖^2) - 2 * ⟪c,x⟫ = 0 at eq
    linarith
  refine ⟨⟨c,‖v‖,sphere⟩,?_⟩
  by_cases hv : v = 0
  · have sub : s ⊆ {c} := fun x hx => dist_eq_zero.mp (by simpa [hv] using sphere x hx)
    exact (coplanar_singleton ℝ c).subset sub
  have mem : v ∈ (vectorSpan ℝ s)ᗮ := by
    apply normal_mem (a := (r (some none)).im / 2)
    intro x hx
    have eq := (components e (zero x hx)).2
    rw [ha,Complex.one_im] at eq
    unfold v
    linarith
  have nz : finrank ℝ (vectorSpan ℝ s)ᗮ ≠ 0 :=
    fun h => hv (by simpa [Submodule.finrank_eq_zero.mp h] using mem)
  have sum := (vectorSpan ℝ s).finrank_add_finrank_orthogonal
  rw [show finrank ℝ Space = 3 by simp [Space]] at sum
  exact coplanar_iff_finrank_le_two.mpr (by omega)

/-- A finite complex center has all zero-distance sites on one circle. -/
theorem Null.concyclic (hn : Null r) (ha : r none ≠ 0)
    {s : Set Space} (zero : ∀ x ∈ s, gap e r x = 0) : Concyclic s := by
  apply circle_of_unit e (r := (r none)⁻¹ • r)
  · unfold Null at *
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← hn]
    ring
  · exact inv_mul_cancel₀ ha
  · exact fun x hx => by rw [gap_smul,zero x hx,mul_zero]

private theorem collinear_of_normals {s : Set Space} {v w : Space}
    (hv : v ≠ 0) (hw : w ≠ 0) (orth : ⟪v,w⟫ = 0)
    (m₁ : v ∈ (vectorSpan ℝ s)ᗮ) (m₂ : w ∈ (vectorSpan ℝ s)ᗮ) :
    Collinear ℝ s := by
  let U := vectorSpan ℝ s
  have sum := U.finrank_add_finrank_orthogonal
  rw [show finrank ℝ Space = 3 by simp [Space]] at sum
  rw [collinear_iff_finrank_le_one]
  change finrank ℝ U ≤ 1
  by_contra high
  have nz : finrank ℝ Uᗮ ≠ 0 := by
    intro h
    change v ∈ Uᗮ at m₁
    exact hv (by simpa [Submodule.finrank_eq_zero.mp h] using m₁)
  let v' : Uᗮ := ⟨v,m₁⟩
  have hv' : v' ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) v' hv').mp (by omega) ⟨w,m₂⟩
  have eq : a • v = w := congrArg Subtype.val ha
  rw [← eq,real_inner_smul_right] at orth
  have za := (mul_eq_zero.mp orth).resolve_right (mt inner_self_eq_zero.mp hv)
  exact hw (by rw [← eq,za,zero_smul])

/-- At infinity the sites lie on a line. -/
theorem Null.collinear (hn : Null r) (nr : r ≠ 0) (ha : r none = 0)
    {s : Set Space} (zero : ∀ x ∈ s, gap e r x = 0) : Collinear ℝ s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact collinear_empty _ _
  let v := part e r Complex.re
  let w := part e r Complex.im
  obtain ⟨eq,orth⟩ := decompose e hn
  rw [ha,zero_mul,Complex.zero_re] at eq
  rw [ha,zero_mul,Complex.zero_im] at orth
  have norm : ‖v‖ = ‖w‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_eq_zero.mp eq.symm)
  have nv : v ≠ 0 := by
    intro hv
    have hw : w = 0 := norm_eq_zero.mp (norm.symm.trans (norm_eq_zero.mpr hv))
    apply nr
    have coeff (j : κ) : r (some (some j)) = 0 := by
      apply Complex.ext
      · simpa [v,part,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal]
          using congrArg (fun z => ⟪z,e j⟫) hv
      · simpa [w,part,sum_inner,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal]
          using congrArg (fun z => ⟪z,e j⟫) hw
    funext k
    rcases k with _|(_|j)
    · exact ha
    · simpa [gap,ha,coeff] using zero x hx
    · exact coeff j
  have nw : w ≠ 0 := fun h => nv (norm_eq_zero.mp (norm.trans (norm_eq_zero.mpr h)))
  apply collinear_of_normals nv nw ((mul_eq_zero.mp orth.symm).resolve_left (by norm_num))
  · apply normal_mem (a := (r (some none)).re / 2)
    intro y hy
    have eq := (components e (zero y hy)).1
    rw [ha,Complex.zero_re] at eq
    unfold v
    linarith
  · apply normal_mem (a := (r (some none)).im / 2)
    intro y hy
    have eq := (components e (zero y hy)).2
    rw [ha,Complex.zero_im] at eq
    unfold w
    linarith

end
end Max.Hypotheses.PolyMax.MarkedSite
