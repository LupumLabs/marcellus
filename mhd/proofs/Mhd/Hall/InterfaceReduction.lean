import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Two-sided material masks and a trace correction

All norms are physical or trace Euclidean norms. The off-trace premise compares
the physical and homogeneous rows before any inverses are applied.
-/

namespace Mhd.InterfaceReduction

open scoped RealInnerProductSpace

noncomputable section

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Work identity for the physical and homogeneous systems. -/
def UnitWork (A : Module.End ℝ V) : Prop := ∀ x, ⟪x, A x⟫ = ‖x‖ ^ 2

theorem unitWork_of_skew (S : Module.End ℝ V)
    (hs : ∀ x y, ⟪x, S y⟫ = -⟪S x, y⟫) : UnitWork (LinearMap.id + S) := by
  intro x
  have h := hs x x
  rw [real_inner_comm x (S x)] at h
  rw [LinearMap.add_apply, LinearMap.id_apply, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

variable {A R : Module.End ℝ V}

omit [InnerProductSpace ℝ V] in
private theorem norm_le_of_sq_le {x : V} {c : ℝ} (hc : 0 ≤ c)
    (h : ‖x‖ ^ 2 ≤ ‖x‖ * c) : ‖x‖ ≤ c := by
  by_cases hx : x = 0
  · simpa [hx] using hc
  rw [sq] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hx)

theorem UnitWork.expansive (ha : UnitWork A) (x : V) : ‖x‖ ≤ ‖A x‖ :=
  norm_le_of_sq_le (norm_nonneg _) ((ha x).symm.trans_le (real_inner_le_norm _ _))

variable [FiniteDimensional ℝ V]

theorem UnitWork.bijective (ha : UnitWork A) : Function.Bijective A := by
  suffices hi : Function.Injective A from ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  intro x y h
  have he := ha.expansive (x - y)
  rw [map_sub, h, sub_self, norm_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

def resolvent (ha : UnitWork A) : Module.End ℝ V :=
  (LinearEquiv.ofBijective A ha.bijective).symm.toLinearMap

theorem resolvent_spec (ha : UnitWork A) (x : V) : A (resolvent ha x) = x :=
  (LinearEquiv.ofBijective A ha.bijective).apply_symm_apply x

theorem resolvent_work (ha : UnitWork A) (x : V) :
    ⟪x, resolvent ha x⟫ = ‖resolvent ha x‖ ^ 2 := by
  have h := ha (resolvent ha x)
  rw [resolvent_spec, real_inner_comm] at h
  exact h

variable {ι : Type*} [Fintype ι]

/-- Orthogonal projections resolving the identity and whole-domain systems. -/
structure Materials (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  P : ι → Module.End ℝ V
  symmetric : ∀ i x y, ⟪x, P i y⟫ = ⟪P i x, y⟫
  idem : ∀ i x, P i (P i x) = P i x
  total : ∀ x, ∑ i, P i x = x
  B : ι → Module.End ℝ V
  work : ∀ i, UnitWork (B i)

namespace Materials

variable (m : Materials ι V)

def cut : Module.End ℝ V :=
  ∑ i, (m.P i).comp ((resolvent (m.work i)).comp (m.P i))

theorem cut_apply (x : V) :
    m.cut x = ∑ i, m.P i (resolvent (m.work i) (m.P i x)) := by
  simp only [cut, LinearMap.sum_apply, LinearMap.comp_apply]

theorem cut_inner (x y : V) :
    ⟪x, m.cut y⟫ = ∑ i, ⟪m.P i x, resolvent (m.work i) (m.P i y)⟫ := by
  simp only [cut_apply, inner_sum, m.symmetric]

theorem cut_work (x : V) :
    ⟪x, m.cut x⟫ = ∑ i, ‖resolvent (m.work i) (m.P i x)‖ ^ 2 := by
  simp only [cut_inner, resolvent_work]

theorem cut_bijective : Function.Bijective m.cut := by
  suffices hi : Function.Injective m.cut from ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  intro x y h
  have hzero := m.cut_work (x - y)
  rw [map_sub, h, sub_self, inner_zero_right] at hzero
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hzero.symm
  have hp (i : ι) : m.P i (x - y) = 0 := by
    have hi := norm_eq_zero.mp (sq_eq_zero_iff.mp (he i (Finset.mem_univ i)))
    rw [← resolvent_spec (m.work i) (m.P i (x - y)), hi, map_zero]
  apply sub_eq_zero.mp
  rw [← m.total (x - y)]
  exact Finset.sum_eq_zero fun i _ => hp i

omit [FiniteDimensional ℝ V] in
theorem norm_sq_sum (x : V) : ∑ i, ‖m.P i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, ← m.symmetric, m.idem, ← inner_sum, m.total]

/-- A compression of the direct sum of resolvents remains firmly nonexpansive. -/
theorem cut_firm (x : V) : ‖m.cut x‖ ^ 2 ≤ ⟪x, m.cut x⟫ := by
  have h : 0 ≤ ∑ i, ‖m.P i (m.cut x) - resolvent (m.work i) (m.P i x)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, m.norm_sq_sum, ← m.cut_work, ← m.cut_inner,
    real_inner_self_eq_norm_sq] at h
  linarith

theorem cut_contract (x : V) : ‖m.cut x‖ ≤ ‖x‖ := by
  apply norm_le_of_sq_le (norm_nonneg _)
  have h := m.cut_firm x
  rw [real_inner_comm] at h
  exact h.trans (real_inner_le_norm _ _)

/-- The loss in this estimate depends only on an upper norm bound for the
homogeneous operators, with no lower bound on material magnitudes. -/
theorem cut_inverse_bound {M : ℝ} (hb : ∀ i v, ‖m.B i v‖ ≤ M * ‖v‖) (x : V) :
    ‖x‖ ≤ M ^ 2 * ‖m.cut x‖ := by
  have hc : ‖x‖ ^ 2 ≤ M ^ 2 * ⟪x, m.cut x⟫ := by
    rw [← m.norm_sq_sum x, m.cut_work, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hb i (resolvent (m.work i) (m.P i x))
    rw [resolvent_spec] at hi
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  apply norm_le_of_sq_le (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  rw [mul_left_comm ‖x‖]
  exact hc.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg _))

end Materials

variable {E : U →ₗᵢ[ℝ] V}

/-- The defect vanishes off the trace. -/
def RowSupported (A R : Module.End ℝ V) (E : U →ₗᵢ[ℝ] V) : Prop :=
  ∀ x, A (R x) - x ∈ LinearMap.range E.toLinearMap

/-- Off the trace, the physical row agrees with its local material system
and uses only input faces of that material. -/
def HomogeneousRows (m : Materials ι V) (A : Module.End ℝ V) (E : U →ₗᵢ[ℝ] V) : Prop :=
  ∀ i x, A (m.P i x) - m.P i (m.B i x) ∈ LinearMap.range E.toLinearMap

variable {m : Materials ι V}

theorem HomogeneousRows.support (h : HomogeneousRows m A E) : RowSupported A m.cut E := by
  intro x
  have hs := Submodule.sum_mem (LinearMap.range E.toLinearMap)
    (t := Finset.univ) (fun i _ => h i (resolvent (m.work i) (m.P i x)))
  simpa only [Finset.sum_sub_distrib, resolvent_spec, m.idem, m.total, Materials.cut_apply,
    map_sum] using hs

variable [FiniteDimensional ℝ U]

def defect (A R : Module.End ℝ V) (E : U →ₗᵢ[ℝ] V) : V →ₗ[ℝ] U :=
  E.adjoint.comp (A.comp R - LinearMap.id)

def trace (A R : Module.End ℝ V) (E : U →ₗᵢ[ℝ] V) : Module.End ℝ U :=
  LinearMap.id + (defect A R E).comp E.toLinearMap

private theorem restrict_inject (E : U →ₗᵢ[ℝ] V) (y : U) : E.adjoint (E y) = y :=
  LinearMap.congr_fun E.adjoint_comp_self' y

theorem trace_compression (A R : Module.End ℝ V) (E : U →ₗᵢ[ℝ] V) (y : U) :
    trace A R E y = E.adjoint (A (R (E y))) := by
  change y + E.adjoint (A (R (E y)) - E y) = _
  rw [map_sub, restrict_inject, add_sub_cancel]

namespace RowSupported

theorem factor (h : RowSupported A R E) (x : V) : A (R x) - x = E (defect A R E x) := by
  change _ = E (E.adjoint (A (R x) - x))
  obtain ⟨y, hy⟩ := h x
  change E y = _ at hy
  rw [← hy, restrict_inject]

theorem intertwine (h : RowSupported A R E) (y : U) : A (R (E y)) = E (trace A R E y) := by
  change _ = E (y + defect A R E (E y))
  rw [map_add, ← h.factor, add_sub_cancel]

theorem residual (h : RowSupported A R E) (f : V) (y : U) :
    f - A (R (f - E y)) = -E (defect A R E f - trace A R E y) := by
  rw [map_sub, map_sub, h.intertwine, map_sub, ← h.factor]
  abel

theorem residual_norm (h : RowSupported A R E) (f : V) (y : U) :
    ‖f - A (R (f - E y))‖ = ‖defect A R E f - trace A R E y‖ := by
  rw [h.residual, norm_neg, E.norm_map]

theorem physical_error (h : RowSupported A R E) (ha : UnitWork A) (f : V) (y : U) :
    ‖R (f - E y) - resolvent ha f‖ ≤ ‖defect A R E f - trace A R E y‖ := by
  rw [norm_sub_rev]
  refine (ha.expansive _).trans_eq ?_
  rw [map_sub, resolvent_spec, h.residual_norm]

theorem exact_iff (h : RowSupported A R E) (f : V) (y : U) :
    A (R (f - E y)) = f ↔ trace A R E y = defect A R E f := by
  rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero, h.residual_norm, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Even for a singular reference map, attainable loads have exact trace solutions. -/
theorem attainable_iff (h : RowSupported A R E) (ha : UnitWork A) (f : V) :
    (∃ y, trace A R E y = defect A R E f) ↔ resolvent ha f ∈ LinearMap.range R := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨f - E y, ha.bijective.1 ?_⟩
    rw [resolvent_spec, (h.exact_iff _ _).mpr hy]
  · rintro ⟨x, hx⟩
    refine ⟨defect A R E x, (h.exact_iff _ _).mp ?_⟩
    rw [← h.factor, hx, resolvent_spec, sub_sub_cancel, hx, resolvent_spec]

theorem trace_bijective_iff (h : RowSupported A R E) (ha : UnitWork A) :
    Function.Bijective (trace A R E) ↔ Function.Bijective R := by
  constructor
  · intro ht
    suffices hr : Function.Surjective R from ⟨LinearMap.injective_iff_surjective.mpr hr, hr⟩
    intro x
    obtain ⟨y, hy⟩ := ht.2 (defect A R E (A x))
    exact ⟨A x - E y, ha.bijective.1 ((h.exact_iff _ _).mpr hy)⟩
  · intro hr
    suffices ht : Function.Injective (trace A R E) from
      ⟨ht, LinearMap.injective_iff_surjective.mp ht⟩
    intro x y hxy
    apply E.injective
    apply hr.1
    apply ha.bijective.1
    rw [h.intertwine, h.intertwine, hxy]

end RowSupported

namespace HomogeneousRows

theorem trace_bijective (h : HomogeneousRows m A E) (ha : UnitWork A) :
    Function.Bijective (trace A m.cut E) :=
  (h.support.trace_bijective_iff ha).mpr m.cut_bijective

theorem solve (h : HomogeneousRows m A E) (ha : UnitWork A) (f : V) :
    ∃! y, trace A m.cut E y = defect A m.cut E f ∧ m.cut (f - E y) = resolvent ha f := by
  obtain ⟨y, hy⟩ := (h.trace_bijective ha).2 (defect A m.cut E f)
  refine ⟨y, ⟨hy, ha.bijective.1 ?_⟩, fun z hz => (h.trace_bijective ha).1 (hz.1.trans hy.symm)⟩
  rw [resolvent_spec, (h.support.exact_iff _ _).mpr hy]

theorem trace_bound (h : HomogeneousRows m A E) {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ x, ‖A x‖ ≤ M * ‖x‖) (y : U) :
    ‖trace A m.cut E y‖ ≤ M * ‖y‖ := by
  rw [← E.norm_map (trace A m.cut E y), ← h.support.intertwine]
  refine (ha _).trans (mul_le_mul_of_nonneg_left ?_ hm)
  exact (m.cut_contract _).trans_eq (E.norm_map _)

theorem trace_inverse_bound (h : HomogeneousRows m A E) (ha : UnitWork A)
    {M : ℝ} (hb : ∀ i v, ‖m.B i v‖ ≤ M * ‖v‖) (y : U) :
    ‖y‖ ≤ M ^ 2 * ‖trace A m.cut E y‖ := by
  rw [← E.norm_map y, ← E.norm_map (trace A m.cut E y), ← h.support.intertwine]
  exact (m.cut_inverse_bound hb _).trans (mul_le_mul_of_nonneg_left (ha.expansive _) (sq_nonneg _))

theorem amplitudes (h : HomogeneousRows m A E) (ha : UnitWork A)
    {M : ℝ} (hb : ∀ i v, ‖m.B i v‖ ≤ M * ‖v‖) {f : V} {y : U}
    (hy : trace A m.cut E y = defect A m.cut E f) :
    ‖f - E y‖ ≤ M ^ 2 * ‖f‖ ∧ ‖y‖ ≤ (1 + M ^ 2) * ‖f‖ := by
  have hr := ha.expansive (m.cut (f - E y))
  rw [(h.support.exact_iff _ _).mpr hy] at hr
  have hx := (m.cut_inverse_bound hb _).trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  refine ⟨hx, ?_⟩
  rw [← E.norm_map y, ← sub_sub_cancel f (E y), add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hx)

end HomogeneousRows

end

end Mhd.InterfaceReduction
