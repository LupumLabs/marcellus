import Max.Hypotheses.PolyMax.Offplane.Three.Covering
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Sheet
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The triangle of three like charges: one sheet from the caustic

Three sites s of space, not on one line. Write qᵢ for the charges of a
parameter (`Triangle.charge`) and σ = q₀ + q₁ + q₂. The normalised
charges (`Triangle.normal`) are (q₁/σ, q₂/σ), a map of the plane of
parameters to itself.

On the closure of the region the power is positive and the weights λᵢ
are nonnegative, so the charges are nonnegative and σ is positive: with
rᵢ the distances of the point from the sites, if σ were 0, every λᵢrᵢ³
and hence every λᵢrᵢ² would vanish, and with it the power. So the
normalised charges are continuous on the closure
(`Triangle.normal_continuousOn`) and take values with nonnegative entries
of sum at most 1 (`Triangle.normal_mem`). Charges of positive sums are
positive multiples of each other exactly when their normalised charges
agree, so the region is one sheet if and only if the normalised charges
are injective on it (`Triangle.sheet_iff`).

Near each parameter of the region the normalised charges are an open
partial homeomorphism (`Triangle.normal_local`), by the inverse function
theorem. The vector of the charges has a strict derivative Q there
(`Triangle.charge_smooth`), and the normalised charges one by the
quotient rule. If the latter kills a, then Q a is a multiple of the
charges, so a = 0 by `Triangle.charge_radial`, whose nondegeneracy
hypothesis follows from `Triangle.hessian_pos`. An injective linear map
of the plane is invertible.

The region is one sheet if it is preconnected and the image of its
frontier, the caustic, bounds a simply connected inside
(`Triangle.sheet_of_caustic`): a preconnected set C misses the caustic,
holds a point outside the image of the closure of the region, has the
caustic in its closure, and the complement of the closure of C is
simply connected. This is `Covering.injOn_of_frontier`. A point of C
with negative first entry is outside the image of the closure
(`Triangle.sheet_of_caustic'`). That the region is preconnected and that
such a C exists are hypotheses here. The first is proved in
`Disc/Onto.lean` (`Disc.region_connected`) and removed in
`Triangle/Outside.lean`. The second is proved for no triangle.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Triangle

open Electrostatics Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {s : Fin 3 → Space} {v : Space} {b : ℝ} {x y : ℝ × ℝ}

/-- The entries 1 and 2 of the charges of the point divided by the sum of the charges. -/
def normal (s : Fin 3 → Space) (x : ℝ × ℝ) : ℝ × ℝ :=
  (charge s x 1 / ∑ i, charge s x i, charge s x 2 / ∑ i, charge s x i)

/-- The weights are nonnegative on the closure of the region. -/
private theorem weights_nonneg (hx : x ∈ closure (region s)) (i : Fin 3) : 0 ≤ weights x i :=
  closure_minimal (fun _ h => (h.1 i).le) (isClosed_le continuous_const (cont_weights i)) hx

/-- The charges are nonnegative on the closure of the region. -/
private theorem charge_nonneg (line : ¬Collinear ℝ (Set.range s))
    (hx : x ∈ closure (region s)) (i : Fin 3) : 0 ≤ charge s x i :=
  div_nonneg (mul_nonneg (weights_nonneg hx i) (pow_nonneg dist_nonneg 3)) (power_pos line hx).le

/-- The sum of the charges is positive on the closure of the region. -/
private theorem total_pos (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ closure (region s)) :
    0 < ∑ i, charge s x i := by
  have hP := power_pos line hx
  refine lt_of_le_of_ne (sum_nonneg fun i _ => charge_nonneg line hx i) fun zero => ?_
  have z (i : Fin 3) : weights x i * dist (point s x) (s i) ^ 2 = 0 := by
    have h := (sum_eq_zero_iff_of_nonneg fun i _ => charge_nonneg line hx i).mp zero.symm i
      (mem_univ i)
    rcases div_eq_zero_iff.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rw [h,zero_mul]
      · rw [pow_eq_zero_iff three_ne_zero] at h
        rw [h,zero_pow two_ne_zero,mul_zero]
    · exact absurd h hP.ne'
  exact hP.ne' (sum_eq_zero fun i _ => z i)

/-- Charges that are a nonzero multiple of each other have the same normalised charges. -/
private theorem normal_smul {k : ℝ} (hk : k ≠ 0) (e : charge s x = k • charge s y) :
    normal s x = normal s y := by
  have hs : ∑ i, charge s x i = k * ∑ i, charge s y i := by
    rw [e,mul_sum]
    rfl
  rw [normal,normal,hs,e]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_div_mul_left _ _ hk,mul_div_mul_left _ _ hk]

/-- Charges of nonzero sums with the same normalised charges are multiples of each other, by
the ratio of the sums. -/
private theorem smul_of_normal (hx : ∑ i, charge s x i ≠ 0) (hy : ∑ i, charge s y i ≠ 0)
    (e : normal s x = normal s y) :
    charge s x = ((∑ i, charge s x i) / ∑ i, charge s y i) • charge s y := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [normal] at e1 e2
  rw [div_eq_div_iff hx hy] at e1 e2
  simp only [Fin.sum_univ_three] at hx hy e1 e2 ⊢
  funext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hy]
  fin_cases i
  · simp only [Fin.zero_eta,Fin.isValue]
    linear_combination -e1 - e2
  · simp only [Fin.mk_one,Fin.isValue]
    linear_combination e1
  · simp only [Fin.reduceFinMk,Fin.isValue]
    linear_combination e2

/-- For sites not on one line the region is one sheet if and only if the normalised charges
are injective on the region. -/
theorem sheet_iff (line : ¬Collinear ℝ (Set.range s)) :
    Sheet s ↔ Set.InjOn (normal s) (region s) := by
  have ne (y : ℝ × ℝ) (hy : y ∈ region s) := (total_pos line (subset_closure hy)).ne'
  constructor
  · intro sheet x hx y hy e
    exact sheet x hx y hy _ (div_pos (total_pos line (subset_closure hx))
      (total_pos line (subset_closure hy))) (smul_of_normal (ne x hx) (ne y hy) e)
  · intro inj x hx y hy k hk e
    exact inj hx hy (normal_smul hk.ne' e)

/-- For sites not on one line the normalised charges are continuous on the closure of the
region. -/
theorem normal_continuousOn (line : ¬Collinear ℝ (Set.range s)) :
    ContinuousOn (normal s) (closure (region s)) := by
  have c := cont_charge (s := s) (S := closure (region s)) fun _ hx => (power_pos line hx).ne'
  have σ : ContinuousOn (fun x => ∑ i, charge s x i) (closure (region s)) :=
    continuousOn_finsetSum _ fun i _ => c i
  exact ((c 1).div σ fun _ hx => (total_pos line hx).ne').prodMk
    ((c 2).div σ fun _ hx => (total_pos line hx).ne')

/-- For sites not on one line, on the closure of the region the normalised charges are
nonnegative and of sum at most 1. -/
theorem normal_mem (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ closure (region s)) :
    0 ≤ (normal s x).1 ∧ 0 ≤ (normal s x).2 ∧ (normal s x).1 + (normal s x).2 ≤ 1 := by
  have hσ := total_pos line hx
  have c := charge_nonneg line hx
  refine ⟨div_nonneg (c 1) hσ.le,div_nonneg (c 2) hσ.le,?_⟩
  rw [normal,← add_div,div_le_one hσ,Fin.sum_univ_three]
  linarith [c 0]

/-- For sites not on one line, the direction of nonzero parameters is not zero. -/
private theorem dir_zero (line : ¬Collinear ℝ (Set.range s)) {α : ℝ × ℝ} (h : dir s α = 0) :
    α = 0 := by
  have e : point s α = s 0 + dir s α := by
    simp only [point,dir,weights,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,sub_smul,smul_sub,one_smul]
    abel
  have z : point s 0 = s 0 := by
    simp [point,weights,Fin.sum_univ_three]
  exact point_injective line (by rw [e,h,add_zero,z])

/-- The directions are orthogonal to the normal of each plane through the sites. -/
private theorem dir_perp (level : ∀ i, ⟪v, s i⟫ = b) (α : ℝ × ℝ) : ⟪v, dir s α⟫ = 0 := by
  simp only [dir,inner_add_right,real_inner_smul_right,inner_sub_right,level]
  ring

/-- For sites not on one line and a parameter of the region, the normalised charges are the
map of an open partial homeomorphism whose source holds the parameter. -/
theorem normal_local (line : ¬Collinear ℝ (Set.range s)) (hx : x ∈ region s) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), x ∈ φ.source ∧
      (φ : ℝ × ℝ → ℝ × ℝ) = normal s := by
  obtain ⟨v,hv,b,level⟩ := three_level s
  have ax := away line hx.1
  set Q := fderiv ℝ (fun w => WithLp.toLp 2 (charge s w)) x with hQ
  have hq : HasStrictFDerivAt (fun w => WithLp.toLp 2 (charge s w)) Q x :=
    (charge_smooth hx.1 ax).hasStrictFDerivAt (by norm_num)
  have hc (i : Fin 3) :
      HasStrictFDerivAt (fun w => charge s w i) ((EuclideanSpace.proj i).comp Q) x :=
    (EuclideanSpace.proj i).hasStrictFDerivAt.comp x hq
  set S := ∑ i, charge s x i with hS
  have S0 : S ≠ 0 := (total_pos line (subset_closure hx)).ne'
  set D := ∑ i, (EuclideanSpace.proj i).comp Q with hD
  have hσ : HasStrictFDerivAt (fun w => ∑ i, charge s w i) D x :=
    HasStrictFDerivAt.fun_sum fun i _ => hc i
  set I := (ContinuousLinearMap.toSpanSingleton ℝ (-(S ^ 2)⁻¹)).comp D with hI
  have hinv : HasStrictFDerivAt (fun w => (∑ i, charge s w i)⁻¹) I x :=
    (hasStrictFDerivAt_inv S0).comp x hσ
  have hn (k : Fin 3) : HasStrictFDerivAt (fun w => charge s w k / ∑ i, charge s w i)
      (charge s x k • I + S⁻¹ • (EuclideanSpace.proj k).comp Q) x := by
    simp only [div_eq_mul_inv]
    exact (hc k).fun_mul hinv
  have hN := (hn 1).prodMk (hn 2)
  set L := (charge s x 1 • I + S⁻¹ • (EuclideanSpace.proj (1 : Fin 3)).comp Q).prod
    (charge s x 2 • I + S⁻¹ • (EuclideanSpace.proj (2 : Fin 3)).comp Q) with hL
  have regular : ∀ α : ℝ × ℝ, (∀ β : ℝ × ℝ, iteratedFDeriv ℝ 2
      (Kelvin.potential s (charge s x)) (point s x) ![dir s α, dir s β] = 0) → α = 0 := by
    intro α hα
    by_contra α0
    exact (hessian_pos hv level line hx (dir s α) (dir_perp level α)
      fun h => α0 (dir_zero line h)).ne' (hα α)
  have ker : (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun a ha => charge_radial hx.1 ax regular
      (μ := (∑ i, Q a i) / S) ?_
    have e1 := congrArg Prod.fst ha
    have e2 := congrArg Prod.snd ha
    simp [hL,hI,hD] at e1 e2
    rw [← hQ]
    simp only [Fin.sum_univ_three] at e1 e2 ⊢
    have f1 : (Q a).ofLp 1 * S = ((Q a).ofLp 0 + (Q a).ofLp 1 + (Q a).ofLp 2) * charge s x 1 := by
      field_simp at e1
      linear_combination e1
    have f2 : (Q a).ofLp 2 * S = ((Q a).ofLp 0 + (Q a).ofLp 1 + (Q a).ofLp 2) * charge s x 2 := by
      field_simp at e2
      linear_combination e2
    rw [hS,Fin.sum_univ_three] at f1 f2 S0
    refine PiLp.ext fun i => ?_
    rw [hS,Fin.sum_univ_three,PiLp.smul_apply,smul_eq_mul,PiLp.toLp_apply,div_mul_eq_mul_div,
      eq_div_iff S0]
    fin_cases i
    · simp only [Fin.zero_eta,Fin.isValue]
      linear_combination -f1 - f2
    · simp only [Fin.mk_one,Fin.isValue]
      linear_combination f1
    · simp only [Fin.reduceFinMk,Fin.isValue]
      linear_combination f2
  have surj := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker))
  have hN' : HasStrictFDerivAt (normal s)
      (ContinuousLinearEquiv.ofBijective L ker surj : ℝ × ℝ →L[ℝ] ℝ × ℝ) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hN
  exact ⟨hN'.toOpenPartialHomeomorph (normal s),hN'.mem_toOpenPartialHomeomorph_source,
    hN'.toOpenPartialHomeomorph_coe⟩

/-- Three sites not on one line with a preconnected region. Let C be a preconnected set of the
plane of parameters that misses the image under the normalised charges of the frontier of the
region, holds a point outside the image of the closure of the region, and has the image of the
frontier in its closure. If the complement of the closure of C is simply connected, the region
is one sheet. -/
theorem sheet_of_caustic (line : ¬Collinear ℝ (Set.range s))
    (connected : IsPreconnected (region s)) {C : Set (ℝ × ℝ)} (conn : IsPreconnected C)
    (miss : Disjoint C (normal s '' frontier (region s))) {c : ℝ × ℝ} (hc : c ∈ C)
    (out : c ∉ normal s '' closure (region s))
    (edge : normal s '' frontier (region s) ⊆ closure C)
    [SimplyConnectedSpace ↥(closure C)ᶜ] : Sheet s := by
  haveI : LocPathConnectedSpace ↥(closure C)ᶜ := isClosed_closure.isOpen_compl.locPathConnectedSpace
  refine (sheet_iff line).mpr (Covering.injOn_of_frontier (region_open line) (region_compact line)
    (normal_continuousOn line) (fun e he => ?_) conn miss hc out edge connected subset_rfl)
  obtain ⟨φ,hφ,eq⟩ := normal_local line he
  exact ⟨φ,hφ,fun z _ => congrFun eq z⟩

/-- Three sites not on one line with a preconnected region. Let C be a preconnected set of the
plane of parameters that misses the image under the normalised charges of the frontier of the
region, holds a point with negative first entry, and has the image of the frontier in its
closure. If the complement of the closure of C is simply connected, the region is one sheet. -/
theorem sheet_of_caustic' (line : ¬Collinear ℝ (Set.range s))
    (connected : IsPreconnected (region s)) {C : Set (ℝ × ℝ)} (conn : IsPreconnected C)
    (miss : Disjoint C (normal s '' frontier (region s))) {c : ℝ × ℝ} (hc : c ∈ C)
    (neg : c.1 < 0) (edge : normal s '' frontier (region s) ⊆ closure C)
    [SimplyConnectedSpace ↥(closure C)ᶜ] : Sheet s := by
  refine sheet_of_caustic line connected conn miss hc ?_ edge
  rintro ⟨y,hy,rfl⟩
  exact neg.not_ge (normal_mem line hy).1

end

end Max.Hypotheses.PolyMax.Offplane.Triangle
