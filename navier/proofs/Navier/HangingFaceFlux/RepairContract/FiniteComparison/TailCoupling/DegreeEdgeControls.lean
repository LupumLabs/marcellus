import Mathlib.Analysis.InnerProductSpace.PiL2
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTransport

/-! Two finite Hilbert models testing the degree-band and native-spreading terms. These operators use
orthogonal projections in the Euclidean metric; a physical patch realization is a separate issue. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeControls

open Submodule DegreeEdgeTransport

noncomputable section

abbrev H := EuclideanSpace ℝ (Fin 3)
def vec (a b c : ℝ) : H := !₂[a,b,c]
abbrev line (v : H) := ℝ ∙ v
abbrev e := vec 1 0 0
abbrev y := vec 0 1 0
abbrev z := vec 0 0 1

private theorem vec_coordinates (x : H) : vec (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

private theorem vadd (a b c d f g : ℝ) : vec a b c + vec d f g = vec (a+d) (b+f) (c+g) := by
  ext i; fin_cases i <;> rfl

private theorem vsub (a b c d f g : ℝ) : vec a b c - vec d f g = vec (a-d) (b-f) (c-g) := by
  ext i; fin_cases i <;> rfl

private theorem vsmul (r a b c : ℝ) : r • vec a b c = vec (r*a) (r*b) (r*c) := by
  ext i; fin_cases i <;> rfl

private theorem vinner (a b c : ℝ) (x : H) : inner ℝ (vec a b c) x = a*x 0 + b*x 1 + c*x 2 := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

private theorem vvinner (a b c d f g : ℝ) :
    inner ℝ (vec a b c) (vec d f g) = a*d + b*f + c*g := by rw [vinner]; rfl

private theorem vnorm (a b c : ℝ) : ‖vec a b c‖ ^ 2 = a^2 + b^2 + c^2 := by
  rw [← real_inner_self_eq_norm_sq, vinner]
  change a*a + b*b + c*c = _
  ring

private theorem line_vec (a b c d f g : ℝ) :
    (line (vec a b c)).starProjection (vec d f g) =
      ((a*d + b*f + c*g)/(a^2+b^2+c^2)) • vec a b c := by
  rw [Submodule.starProjection_singleton, vnorm, vinner]
  rfl

namespace OuterBand

abbrev I := line e
abbrev V := (line z)ᗮ
abbrev N := line (vec 12 0 (-5))
abbrev W := Nᗮ
abbrev J := line (vec 5 13 12)

/-- Both summands are positive. The tilted lines J and N are orthogonal. -/
def M : H →L[ℝ] H := (1/2 : ℝ) • J.starProjection + (1/4 : ℝ) • N.starProjection

private theorem JV : J ≤ W := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  norm_num only [vvinner]

private theorem pv (a b c : ℝ) : V.starProjection (vec a b c) = vec a b 0 := by
  rw [Submodule.starProjection_orthogonal_val, line_vec, vsmul, vsub]
  norm_num

private theorem native_eq : V ⊓ Wᗮ = ⊥ := by
  simp only [W, Submodule.orthogonal_orthogonal]
  apply (Submodule.eq_bot_iff _).mpr
  rintro _ ⟨hv, hn⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
  rw [real_inner_smul_right, vvinner] at h
  norm_num at h
  rw [h, zero_smul]

private theorem tplane (a b : ℝ) : compress V W.starProjection (vec a b 0) = vec (25/169*a) b 0 := by
  change V.starProjection (Nᗮ.starProjection (V.starProjection (vec a b 0))) = _
  rw [pv, N.starProjection_orthogonal_val (vec a b 0), line_vec, vsmul, vsub, pv]
  congr 1 <;> ring

private theorem m_e : M e = vec (1/4) (5/52) 0 := by
  change (1/2 : ℝ) • (J.starProjection e) + (1/4 : ℝ) • (N.starProjection e) = _
  rw [line_vec, line_vec, vsmul, vsmul, vsmul, vsmul, vadd]
  norm_num

/-- The abstract cutoff satisfies the same positivity, contraction and degree inclusions as a
bounded physical window, and its ambient commutator vanishes on the entire space. -/
theorem cutoff_data :
    M.toLinearMap.IsSymmetric ∧ ‖M‖ ≤ 1 ∧ (∀ x, 0 ≤ inner ℝ (M x) x) ∧
    (∀ x ∈ I, M x ∈ V) ∧ (∀ x ∈ V, M x ∈ (⊤ : Submodule ℝ H)) ∧ comm W.starProjection M = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ => Submodule.mem_top, ?_⟩
  · exact (J.starProjection_isSymmetric.smul (c := (1/2 : ℝ)) rfl).add
      (N.starProjection_isSymmetric.smul (c := (1/4 : ℝ)) rfl)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have h := norm_add_le ((1/2 : ℝ) • J.starProjection x) ((1/4 : ℝ) • N.starProjection x)
    norm_num only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)] at h
    change ‖(1/2 : ℝ) • J.starProjection x + (1/4 : ℝ) • N.starProjection x‖ ≤ _
    linarith [J.norm_starProjection_apply_le x, N.norm_starProjection_apply_le x, norm_nonneg x]
  · intro x
    change 0 ≤ inner ℝ ((1/2 : ℝ) • J.starProjection x + (1/4 : ℝ) • N.starProjection x) x
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← inner_projection_projection J x x,
      ← inner_projection_projection N x x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, m_e]
    apply V.smul_mem
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    norm_num only [vvinner]
  · ext1 x
    change W.starProjection ((1/2 : ℝ) • J.starProjection x + (1/4 : ℝ) • N.starProjection x) -
      ((1/2 : ℝ) • J.starProjection (W.starProjection x) + (1/4 : ℝ) • N.starProjection (W.starProjection x)) = 0
    have nest : J.starProjection (W.starProjection x) = J.starProjection x :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le JV) x
    rw [map_add, map_smul, map_smul, W.starProjection_eq_self_iff.mpr (JV (J.starProjection_apply_mem _)),
      N.starProjection_orthogonal_apply_eq_zero (N.starProjection_apply_mem _), nest,
      N.starProjection_apply_eq_zero_iff.mpr (W.starProjection_apply_mem _), sub_self]

/-- The selected line contains the entire strict subthreshold spectrum. Its orthogonal
complement in the quotient has eigenvalue one. -/
theorem selected_data :
    V ⊓ Wᗮ = ⊥ ∧ (0 : ℝ) < 25/169 ∧ (25/169 : ℝ) < 23/100 ∧ ‖e‖ = 1 ∧
    (∀ x ∈ I, compress V W.starProjection x = (25/169 : ℝ) • x) ∧
    ∀ x ∈ V ⊓ Iᗮ, compress V W.starProjection x = x := by
  refine ⟨native_eq, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h := vnorm 1 0 0
    nlinarith only [h, norm_nonneg e]
  · rintro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, tplane, smul_comm (25/169 : ℝ) a, vsmul (25/169 : ℝ)]
    norm_num
  · intro x hx
    have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.2
    have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.1
    rw [vinner] at h0 h2
    norm_num at h0 h2
    have h : x = vec 0 (x 1) 0 := by simpa only [h0, h2] using (vec_coordinates x).symm
    rw [h, tplane]; norm_num

/-- On this positive unit eigenvector the inner guard and continuum commutator vanish.
The outer weak band and the signed combined commutator have the indicated nonzero coordinates. -/
theorem zero_inner_guard_fails_transport :
    ((band I V).comp I.starProjection = 0) ∧
    band V ⊤ (W.starProjection e) = vec 0 0 (60/169) ∧
    comm (compress V W.starProjection) (compress V M) e = vec 0 (180/2197) 0 := by
  have hI : I ≤ V := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    norm_num only [vvinner]
  refine ⟨?_, ?_, ?_⟩
  · ext1 x
    change V.starProjection (I.starProjection x) - I.starProjection (I.starProjection x) = 0
    rw [V.starProjection_eq_self_iff.mpr (hI (I.starProjection_apply_mem x)),
      I.starProjection_eq_self_iff.mpr (I.starProjection_apply_mem x), sub_self]
  · change (⊤ : Submodule ℝ H).starProjection (Nᗮ.starProjection e) - V.starProjection (Nᗮ.starProjection e) = _
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply, N.starProjection_orthogonal_val e,
      line_vec, vsmul, vsub, pv, vsub]
    norm_num
  · have hl : compress V M e = vec (1/4) (5/52) 0 := by
      change V.starProjection (M (V.starProjection e)) = _
      rw [pv, m_e, pv]
    change compress V W.starProjection (compress V M e) - compress V M (compress V W.starProjection e) = _
    rw [hl, tplane, selected_data.2.2.2.2.1 _ (Submodule.mem_span_singleton_self e), map_smul, hl, vsmul, vsub]
    norm_num

end OuterBand

namespace VanishingEigenvalue

abbrev W := line z
abbrev Z := line y
abbrev V (t : ℝ) := (line (vec (-t) 0 1))ᗮ
abbrev U (t : ℝ) := quotient (V t) Z
abbrev base (t : ℝ) := vec 1 0 t
def unit (t : ℝ) := ‖base t‖⁻¹ • base t
def value (t : ℝ) := t^2 / (1+t^2)
abbrev cutoffLine := line (vec 1 1 0)
abbrev M := cutoffLine.starProjection

private theorem z_le (t : ℝ) : Z ≤ V t := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [vvinner]; ring

private theorem z_weak_perp : Z ≤ Wᗮ := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  norm_num only [vvinner]

/-- For every positive tilt the kernel is exactly the fixed y-axis. -/
theorem native_exact {t : ℝ} (ht : 0 < t) : V t ⊓ Wᗮ = Z := by
  refine le_antisymm ?_ (le_inf (z_le t) z_weak_perp)
  intro x hx
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.2
  have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx.1
  rw [vinner] at h2 h0
  norm_num at h2
  have hprod : (-t) * x 0 = 0 := by linarith
  have hx0 := (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr ht.ne')
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x 1, ?_⟩
  rw [vsmul]
  calc
    _ = vec (x 0) (x 1) (x 2) := by simp [hx0, h2]
    _ = x := vec_coordinates x

private theorem base_mem (t : ℝ) : base t ∈ U t := by
  constructor <;> apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <;>
    rw [vvinner] <;> ring

private theorem base_norm (t : ℝ) : ‖base t‖ ^ 2 = 1 + t^2 := by rw [vnorm]; ring

private theorem weak_base (t : ℝ) : W.starProjection (base t) = t • z := by
  rw [line_vec]
  norm_num

private theorem cutoff_base (t : ℝ) : M (base t) = vec (1/2) (1/2) 0 := by
  rw [line_vec, vsmul]
  norm_num

private theorem projected_weak (t : ℝ) :
    (V t).starProjection (W.starProjection (base t)) = value t • base t := by
  rw [weak_base, vsmul, Submodule.starProjection_orthogonal_val, line_vec, vsmul, vsub, vsmul]
  unfold value
  congr 1 <;> field_simp <;> ring

private theorem projected_cutoff (t : ℝ) :
    (U t).starProjection (M (base t)) = (1/(2*(1+t^2)) : ℝ) • base t := by
  rw [quotient_projection (V t) Z (z_le t), cutoff_base, Submodule.starProjection_orthogonal_val,
    line_vec, line_vec, vsmul, vsmul, vsub, vsub, vsmul]
  congr 1 <;> field_simp <;> ring

private theorem base_eigen (t : ℝ) :
    compress (U t) W.starProjection (base t) = value t • base t := by
  change (U t).starProjection (W.starProjection ((U t).starProjection (base t))) = _
  rw [(U t).starProjection_eq_self_iff.mpr (base_mem t),
    quotient_detect (V t) Z W (z_le t) z_weak_perp]
  exact projected_weak t

private theorem native_cutoff (t : ℝ) : Z.starProjection (M (base t)) = (1/2 : ℝ) • y := by
  rw [cutoff_base, line_vec]
  norm_num

/-- The fixed cutoff and weak detector are orthogonal line projections. Their commutator
vanishes for all fields. The compressed commutator also vanishes on the positive eigenbranch. -/
theorem exact_transport (t : ℝ) :
    comm W.starProjection M = 0 ∧ comm (compress (U t) W.starProjection) (compress (U t) M) (unit t) = 0 := by
  constructor
  · have h : cutoffLine ≤ Wᗮ := by
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      norm_num only [vvinner]
    ext1 x
    change W.starProjection (M x) - M (W.starProjection x) = 0
    rw [W.starProjection_apply_eq_zero_iff.mpr (h (cutoffLine.starProjection_apply_mem _)),
      cutoffLine.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_iff_le_orthogonal.mp h (W.starProjection_apply_mem _)), sub_self]
  · have hl : compress (U t) M (base t) = (1/(2*(1+t^2)) : ℝ) • base t := by
      change (U t).starProjection (M ((U t).starProjection (base t))) = _
      rw [(U t).starProjection_eq_self_iff.mpr (base_mem t), projected_cutoff]
    have hc : comm (compress (U t) W.starProjection) (compress (U t) M) (base t) = 0 := by
      change compress (U t) W.starProjection (compress (U t) M (base t)) -
        compress (U t) M (compress (U t) W.starProjection (base t)) = 0
      rw [hl, base_eigen, map_smul, map_smul, base_eigen, hl, smul_comm, sub_self]
    rw [unit, map_smul, hc, smul_zero]

/-- With t decreasing to zero, unit eigenvectors have positive eigenvalues bounded by t² and
outer weak-band norms bounded by t. The native component of the cutoff has norm at least 1/4.
Thus vanishing unscaled observations cannot control native spreading down to eigenvalue zero. -/
theorem native_spread_at_small_positive_eigenvalues {t : ℝ} (ht : 0 < t) (hsmall : t ≤ 1/4) :
    unit t ∈ U t ∧ ‖unit t‖ = 1 ∧ 0 < value t ∧ value t ≤ t^2 ∧ value t < 23/100 ∧
    compress (U t) W.starProjection (unit t) = value t • unit t ∧
    ‖band (V t) ⊤ (W.starProjection (unit t))‖ ≤ t ∧ 1/4 ≤ ‖Z.starProjection (M (unit t))‖ := by
  have h1 : 1 ≤ ‖base t‖ := by nlinarith [base_norm t, norm_nonneg (base t), sq_nonneg t]
  have h2 : ‖base t‖ ≤ 2 := by nlinarith [base_norm t, mul_nonneg ht.le (sub_nonneg.mpr hsmall)]
  have hn : 0 < ‖base t‖ := zero_lt_one.trans_le h1
  have hpos : 0 < 1 + t^2 := by positivity
  have hv : value t ≤ t^2 := by
    rw [value, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (t^2)]
  refine ⟨(U t).smul_mem _ (base_mem t), ?_, div_pos (sq_pos_of_pos ht) hpos, hv, ?_, ?_, ?_, ?_⟩
  · simp [unit, norm_smul, hn.ne']
  · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hsmall)]
  · rw [unit, map_smul, base_eigen, smul_comm]
  · have hband (w : H) : band (V t) ⊤ w = (V t)ᗮ.starProjection w := by
      change (⊤ : Submodule ℝ H).starProjection w - (V t).starProjection w = _
      rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply, (V t).starProjection_orthogonal_val w]
    rw [hband]
    refine ((V t)ᗮ.norm_starProjection_apply_le _).trans ?_
    rw [unit, map_smul, weak_base, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      Real.norm_of_nonneg ht.le]
    have hz : ‖z‖ = 1 := by nlinarith only [vnorm 0 0 1, norm_nonneg z]
    rw [hz, mul_one, ← div_eq_inv_mul, div_le_iff₀ hn]
    exact le_mul_of_one_le_right ht.le h1
  · rw [unit, map_smul, map_smul, native_cutoff, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hn.le), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hy : ‖y‖ = 1 := by nlinarith only [vnorm 0 1 0, norm_nonneg y]
    rw [hy, mul_one, ← div_eq_inv_mul, le_div_iff₀ hn]
    linarith

end VanishingEigenvalue

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeControls
