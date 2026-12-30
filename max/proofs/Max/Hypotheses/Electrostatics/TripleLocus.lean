import Max.Hypotheses.Electrostatics.LineProfiles
import Max.Hypotheses.Electrostatics.CircleChart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Common distance ratios to three sites

For three distinct sites in dimension three the two consistent Apollonius
equations are independent even when the sites are collinear.
If both ratios are one, their intersection is a line. Otherwise elimination
leaves a sphere and a plane. Infinitude excludes an empty or tangent section.
-/

namespace Max.Hypotheses.Electrostatics

open Module

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {a b c : V} {s : Set V} {u v : ℝ}

namespace TripleLocus

private theorem ratio_eq {x : V} (h : dist x b ^ 2 = u * dist x a ^ 2) :
    2 * inner ℝ (x - a) (b - a) = (1 - u) * ‖x - a‖ ^ 2 + ‖b - a‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right x b a, norm_sub_sq_real] at h
  linear_combination -h

private theorem difference {x y : V} (hx : dist x b ^ 2 = u * dist x a ^ 2)
    (hy : dist y b ^ 2 = u * dist y a ^ 2) :
    2 * inner ℝ (x - y) (b - a) = (1 - u) * (‖x - a‖ ^ 2 - ‖y - a‖ ^ 2) := by
  rw [← sub_sub_sub_cancel_right x y a, inner_sub_left]
  linear_combination ratio_eq hx - ratio_eq hy

/-- Proportional displacement vectors and proportional quadratic coefficients
would force t² = t by the squared-norm terms. -/
private theorem independent {x : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hu : dist x b ^ 2 = u * dist x a ^ 2) (hv : dist x c ^ 2 = v * dist x a ^ 2)
    {t : ℝ} (ht : 1 - v = t * (1 - u)) : t • (b - a) ≠ c - a := by
  intro h
  have h' := ratio_eq hv
  rw [← h, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ht] at h'
  have he : t * (t - 1) * ‖b - a‖ ^ 2 = 0 := by
    linear_combination t * ratio_eq hu - h'
  have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ne) with h₀ | h₁
  · rw [h₀, zero_smul] at h
    exact ac (sub_eq_zero.mp h.symm).symm
  · rw [sub_eq_zero.mp h₁, one_smul] at h
    exact bc (sub_left_inj.mp h)

variable [FiniteDimensional ℝ V]

private theorem line (dim : finrank ℝ V = 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (inf : s.Infinite) (hu : ∀ x ∈ s, dist x b ^ 2 = 1 * dist x a ^ 2)
    (hv : ∀ x ∈ s, dist x c ^ 2 = 1 * dist x a ^ 2) :
    ∃ S, s ⊆ S ∧ IsLine S := by
  obtain ⟨o, ho⟩ := inf.nonempty
  let K := Submodule.span ℝ (Set.range ![b - a, c - a])
  have li : LinearIndependent ℝ ![b - a, c - a] :=
    (LinearIndependent.pair_iff' (sub_ne_zero.mpr ab.symm)).mpr
      fun t => independent ab ac bc (hu o ho) (hv o ho) (by ring)
  have hk : finrank ℝ K = 2 := (finrank_span_eq_card li).trans (Fintype.card_fin 2)
  have hd : finrank ℝ Kᗮ = 1 := by
    have he := K.finrank_add_finrank_orthogonal
    omega
  obtain ⟨e, he, all⟩ := finrank_eq_one_iff'.mp hd
  refine ⟨_, ?_, IsLine.range o (v := e.val) (fun h => he (Subtype.ext h))⟩
  intro x hx
  have hb : inner ℝ (x - o) (b - a) = 0 := by
    linear_combination difference (hu x hx) (hu o ho) / 2
  have hc : inner ℝ (x - o) (c - a) = 0 := by
    linear_combination difference (hv x hx) (hv o ho) / 2
  have hm : x - o ∈ Kᗮ := by
    apply (K.mem_orthogonal' _).mpr
    intro w hw
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    rw [← hr, Fin.sum_univ_two, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp [hb, hc]
  obtain ⟨t, ht⟩ := all ⟨x - o, hm⟩
  refine ⟨t, ?_⟩
  change o + t • e.val = x
  rw [show t • e.val = x - o from congrArg Subtype.val ht, add_sub_cancel]

/-- Infinitely many points of a plane at the same distance from
a point of the plane lie on a circle of positive radius. -/
theorem section_circle (dim : finrank ℝ V = 3)
    (inf : s.Infinite) {o n : V} (hn : n ≠ 0)
    (plane : ∀ x ∈ s, inner ℝ (x - o) n = 0)
    (radius : ∀ x ∈ s, ∀ y ∈ s, ‖x - o‖ ^ 2 = ‖y - o‖ ^ 2) :
    ∃ S, s ⊆ S ∧ IsCircle S := by
  obtain ⟨p, hp, hp'⟩ := inf.exists_notMem_finite (Set.finite_singleton o)
  have hr : 0 < ‖p - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp')
  let K := (ℝ ∙ n)ᗮ
  haveI : Fact (finrank ℝ V = 2 + 1) := ⟨dim⟩
  have hd : finrank ℝ K = 2 := Submodule.finrank_orthogonal_span_singleton hn
  let B := (stdOrthonormalBasis ℝ K).reindex (finCongr hd)
  refine ⟨_, ?_, (show IsCircle (circle o (B 0).val (B 1).val ‖p - o‖) from
    ⟨o, _, _, _, hr, B.orthonormal.norm_eq_one 0, B.orthonormal.norm_eq_one 1,
      B.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1), rfl⟩)⟩
  intro x hx
  let w : K := ⟨x - o, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (plane x hx)⟩
  refine ⟨B.repr w 0, B.repr w 1, ?_, ?_⟩
  · have he : ‖B.repr w‖ ^ 2 = ‖p - o‖ ^ 2 := by
      rw [B.repr.norm_map]
      exact radius x hx p hp
    simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using he
  · have he := B.sum_repr w
    rw [Fin.sum_univ_two] at he
    have he' : (B.repr w 0) • (B 0).val + (B.repr w 1) • (B 1).val = x - o :=
      congrArg Subtype.val he
    rw [he', add_sub_cancel]

/-- Eliminate the common quadratic term, then project the Apollonius
sphere center onto the resulting plane. -/
private theorem circular (dim : finrank ℝ V = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (inf : s.Infinite)
    (hu : ∀ x ∈ s, dist x b ^ 2 = u * dist x a ^ 2)
    (hv : ∀ x ∈ s, dist x c ^ 2 = v * dist x a ^ 2) (hne : u ≠ 1) :
    ∃ S, s ⊆ S ∧ IsCircle S := by
  obtain ⟨p, hp⟩ := inf.nonempty
  have hnz := sub_ne_zero.mpr hne.symm
  let t := (1 - v) / (1 - u)
  have ht : 1 - v = t * (1 - u) := (div_mul_cancel₀ _ hnz).symm
  let n := (c - a) - t • (b - a)
  have hn : n ≠ 0 := sub_ne_zero.mpr (independent ab ac bc (hu p hp) (hv p hp) ht).symm
  have normal (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ s) :
      inner ℝ (x - y) n = 0 := by
    have he := difference (hv x hx) (hv y hy)
    rw [ht] at he
    unfold n
    rw [inner_sub_right, real_inner_smul_right]
    linear_combination (he - t * difference (hu x hx) (hu y hy)) / 2
  let q := (1 - u)⁻¹
  let z := a + q • (b - a)
  let r := inner ℝ (p - z) n / ‖n‖ ^ 2
  let o := z + r • n
  apply section_circle dim inf (o := o) hn
  · intro x hx
    have hr : r * ‖n‖ ^ 2 = inner ℝ (p - z) n :=
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
    rw [show x - o = x - p + (p - z) - r • n by unfold o; module,
      inner_sub_left, inner_add_left, normal x hx p hp, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hr, zero_add, sub_self]
  · intro x hx y hy
    have hq : q * (1 - u) = 1 := inv_mul_cancel₀ hnz
    have he : 2 * inner ℝ (x - y) (o - a) = ‖x - a‖ ^ 2 - ‖y - a‖ ^ 2 := by
      rw [show o - a = q • (b - a) + r • n by unfold o z; module,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, normal x hx y hy]
      linear_combination q * difference (hu x hx) (hu y hy) +
        (‖x - a‖ ^ 2 - ‖y - a‖ ^ 2) * hq
    rw [← sub_sub_sub_cancel_right x y a, inner_sub_left] at he
    rw [← sub_sub_sub_cancel_right x o a, ← sub_sub_sub_cancel_right y o a,
      norm_sub_sq_real, norm_sub_sq_real (y - a)]
    linear_combination -he

end TripleLocus

/-- Two fixed squared-distance ratios to three distinct sites confine an
infinite set to an affine line or a positive-radius circle in dimension three.
No noncollinearity of the sites is required. -/
theorem triple_locus [FiniteDimensional ℝ V] (dim : Module.finrank ℝ V = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (inf : s.Infinite) {u v : ℝ}
    (hu : ∀ x ∈ s, dist x b ^ 2 = u * dist x a ^ 2)
    (hv : ∀ x ∈ s, dist x c ^ 2 = v * dist x a ^ 2) :
    ∃ S, s ⊆ S ∧ (IsLine S ∨ IsCircle S) := by
  by_cases h : u = 1
  · by_cases h' : v = 1
    · subst u v
      obtain ⟨S, sub, line⟩ := TripleLocus.line dim ab ac bc inf hu hv
      exact ⟨S, sub, .inl line⟩
    obtain ⟨S, sub, circ⟩ := TripleLocus.circular dim ac ab bc.symm inf hv hu h'
    exact ⟨S, sub, .inr circ⟩
  obtain ⟨S, sub, circ⟩ := TripleLocus.circular dim ab ac bc inf hu hv h
  exact ⟨S, sub, .inr circ⟩

end Max.Hypotheses.Electrostatics
