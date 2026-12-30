import Max.Hypotheses.PolyMax.MarkedSite.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Real distance profiles with balanced weights

The free constant t normally equals the squared norm of a point
whose projection onto the space of the sites is x. The statement
below imposes no such constraint. It also allows any positive rational
power of the squared distance.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι κ V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def profile (p : ι → V) (z : V × ℝ) (i : ι) : ℝ :=
  ‖p i‖^2 + z.2 - 2 * ⟪z.1,p i⟫

section Coordinates

variable [Fintype κ] (e : OrthonormalBasis κ ℝ V)

/-- Affine coordinates on the profile chart. -/
def encode (z : V × ℝ) : Key κ → ℂ
  | none => 1
  | some none => z.2
  | some (some s) => ⟪z.1,e s⟫

theorem encode_injective : Function.Injective (encode e) := by
  intro z w eq
  have h (s) : ⟪e s,z.1⟫ = ⟪e s,w.1⟫ := by
    rw [real_inner_comm z.1,real_inner_comm w.1]
    exact Complex.ofReal_injective (congrFun eq (some (some s)))
  exact Prod.ext ((e.sum_repr' z.1).symm.trans (by simp_rw [h]; exact e.sum_repr' _))
    (Complex.ofReal_injective (congrFun eq (some none)))

omit [Fintype ι] in
theorem gap_encode (p : ι → V) (z : V × ℝ) (i : ι) :
    gap e (encode e z) (p i) = (profile p z i : ℂ) := by
  simp only [gap,encode,one_mul,profile,← Complex.ofReal_mul,← Complex.ofReal_sum,
    e.sum_inner_mul_inner]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat]

/-- A balanced real profile solves the complex polynomial equations
and keeps every imposed homogeneous constraint. -/
theorem lift_of_profile {p : ι → V} {q w : ι → ℝ} {z : V × ℝ}
    {k l : ℕ} {cone level : Prop} (rel : Relation p w)
    (pow : ∀ i, w i ^ k * (profile p z i)^l = q i)
    (hc : cone → z.2 = ‖z.1‖^2) (hz : level → ∑ i, w i * ‖p i‖^2 = 0) :
    Lift e p (fun i => (q i : ℂ)) k l (encode e z) (fun i => (w i : ℂ)) ∧
      Cuts p cone level (encode e z) (fun i => (w i : ℂ)) := by
  obtain ⟨sum,mom⟩ := rel
  refine ⟨⟨rfl,⟨?_,fun y => ?_⟩,fun i => ?_⟩,fun h => ?_,fun h => ?_⟩
  · rw [← Complex.ofReal_sum,sum,Complex.ofReal_zero]
  · have eq := congrArg (fun v => ⟪y,v⟫) mom
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at eq
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using
      congrArg Complex.ofReal eq
  · rw [gap_encode]
    simpa only [Complex.ofReal_pow,Complex.ofReal_mul] using congrArg Complex.ofReal (pow i)
  · simp only [encode,hc h,one_mul]
    rw [← e.sum_sq_norm_inner_right z.1]
    simp [real_inner_comm z.1,Real.norm_eq_abs]
  · simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] using
      congrArg Complex.ofReal (hz h)

end Coordinates

variable {p : ι → V} {q : ι → ℝ} {j : ι} {k l : ℕ} [FiniteDimensional ℝ V]

/-- Real profiles subject to the optional cone and second moment equations. -/
theorem finite_powers_of_avoids {cone level : Prop}
    (safe : Avoids (stdOrthonormalBasis ℝ V) p (fun i => (q i : ℂ)) k l j cone level)
    (active : q j ≠ 0) (hk : 0 < k) (hl : 0 < l) :
    {z : V × ℝ | ∃ w : ι → ℝ, Relation p w ∧
      (∀ i, w i ^ k * (profile p z i)^l = q i) ∧
      (cone → z.2 = ‖z.1‖^2) ∧ (level → ∑ i, w i * ‖p i‖^2 = 0)}.Finite := by
  let e := stdOrthonormalBasis ℝ V
  refine Set.Finite.of_injOn (f := encode e) ?_ (encode_injective e).injOn
    (finite_parameters_of_avoids e safe (Complex.ofReal_ne_zero.mpr active) hk hl)
  rintro z ⟨w,rel,pow,hc,hz⟩
  exact ⟨_,lift_of_profile e rel pow hc hz⟩

/-- A single finite parameter set contains every simultaneous choice
of real roots of the power equations. -/
theorem finite_powers (h : General p j) (active : q j ≠ 0) (hk : 0 < k) (hl : 0 < l) :
    {z : V × ℝ | ∃ w : ι → ℝ, Relation p w ∧
      ∀ i, w i ^ k * (profile p z i)^l = q i}.Finite := by
  have safe := general_avoids (stdOrthonormalBasis ℝ V) h
    (c := fun i => (q i : ℂ)) (Complex.ofReal_ne_zero.mpr active) k hl
  simpa only [IsEmpty.forall_iff,and_self,and_true] using
    finite_powers_of_avoids safe active hk hl

/-- For the inverse cube, every distance profile with balanced
weights is covered, simultaneously for all charge signs. -/
theorem finite_coulomb (h : General p j) (active : q j ≠ 0) :
    {z : V × ℝ | ∃ w : ι → ℝ, Relation p w ∧
      ∀ i, w i ^ 2 * (profile p z i)^3 = q i ^ 2}.Finite :=
  finite_powers h (q := fun i => q i ^ 2) (pow_ne_zero 2 active) (by decide) (by decide)

theorem finite_profiles (h : General p j) (active : q j ≠ 0) (r : ℚ) (hr : 0 < r) :
    {z : V × ℝ | (∀ i, 0 < profile p z i) ∧
      Relation p (fun i => q i / (profile p z i)^(r:ℝ))}.Finite := by
  have hn := Rat.num_pos.mpr hr
  have he : (r:ℝ) * r.den = r.num.natAbs := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by positivity : (r.den:ℝ) ≠ 0)]
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hn]
  apply (finite_powers h (q := fun i => q i ^ r.den) (pow_ne_zero _ active) r.den_pos
    (by omega : 0 < r.num.natAbs)).subset
  rintro z ⟨pos,rel⟩
  refine ⟨_,rel,fun i => ?_⟩
  rw [div_pow,← Real.rpow_mul_natCast (pos i).le,he,Real.rpow_natCast,
    div_mul_cancel₀ _ (pow_pos (pos i) _).ne']

end
end Max.Hypotheses.PolyMax.MarkedSite
