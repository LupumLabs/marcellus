import Max.Hypotheses.PolyMax.Balance.Five.Geometry
import Max.Hypotheses.PolyMax.Balance.PowerKernel
import Mathlib.Tactic.FinCases

/-! # Normalizing a two-dimensional family of weights

Make one coordinate of every weight vector agree with the base point.
The resulting affine line parametrizes the squared-distance profiles
by the kernel of exponent two thirds. Every point along the line
still annihilates all the displacement matrices.
-/

namespace Max.Hypotheses.PolyMax.Balance.Five

open Electrostatics Module

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A fixed nonzero coordinate cuts a subspace of dimension at most
two in an affine line when a nonzero tangent direction is given. -/
theorem on_line {W : Submodule ℝ (ι → ℝ)} (dim : finrank ℝ W ≤ 2)
    {b v : ι → ℝ} (hb : b ∈ W) (hv : v ∈ W) (ne : v ≠ 0)
    {j : ι} (nz : b j ≠ 0) (vz : v j = 0)
    {w : ι → ℝ} (hw : w ∈ W) (h : w j = b j) :
    ∃ t : ℝ, w = b + t • v := by
  let r : Fin 2 → ι → ℝ := ![b, v]
  have coeff (c : Fin 2 → ℝ) : ∑ i, c i • r i = c 0 • b + c 1 • v := by
    rw [Fin.sum_univ_two]
    rfl
  have ind : LinearIndependent ℝ r := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    rw [coeff] at eq
    have e := congrFun eq j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vz, mul_zero, add_zero, Pi.zero_apply] at e
    have h₀ := (mul_eq_zero.mp e).resolve_right nz
    rw [h₀, zero_smul, zero_add] at eq
    have h₁ := (smul_eq_zero.mp eq).resolve_right ne
    intro i
    fin_cases i
    · exact h₀
    exact h₁
  have sub : Submodule.span ℝ (Set.range r) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hb
    exact hv
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_eq_card ind, Fintype.card_fin]; exact dim)
  rw [← eq] at hw
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  rw [coeff] at e
  have hj := congrFun e j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vz, mul_zero, add_zero, h] at hj
  have h₀ : c 0 = 1 := mul_right_cancel₀ nz (by rw [hj, one_mul])
  rw [h₀, one_smul] at e
  exact ⟨_, e.symm⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {x y : V} {S : Set V}

private def factor (p : ι → V) (x : V) (j : ι) (y : V) :=
  dist y (p j) / dist x (p j)

omit [Fintype ι] [InnerProductSpace ℝ V] in
private theorem power {i j : ι} {a s : ℝ} (hq : q i ≠ 0)
    (hx : x ≠ p i) (hy : y ≠ p i) (hf : 0 < factor p x j y)
    (eq : factor p x j y ^ 3 * weight p q y i = weight p q x i * (1 + a * s)) :
    0 < 1 + a * s ∧ square p y i =
      factor p x j y ^ 2 * (square p x i * PowerKernel.value (2 / 3) a s) := by
  have dx := dist_pos.mpr hx
  have dy := dist_pos.mpr hy
  let k := factor p x j y * dist x (p i) / dist y (p i)
  have hk : 0 < k := by unfold k; positivity
  have e : 1 + a * s = k ^ 3 := by
    apply mul_left_cancel₀ (show weight p q x i ≠ 0 from
      div_ne_zero hq (pow_ne_zero _ dx.ne'))
    rw [← eq]
    unfold weight k
    field_simp
  refine ⟨e.symm ▸ pow_pos hk 3, ?_⟩
  rw [PowerKernel.value, e, ← Real.rpow_natCast_mul hk.le,
    show (↑(3 : ℕ) : ℝ) * -(2 / 3) = -2 by norm_num,
    Real.rpow_neg hk.le, Real.rpow_two]
  unfold square k
  field_simp

/-- The normalized weights either coincide or lie on a nonconstant
line of affine relations. The distinguished slope is zero. -/
theorem parameters (hq : ∀ i, q i ≠ 0) (j : ι)
    (ex : ∀ y ∈ S, Exceptional p q y) (mem : x ∈ S)
    (rank : finrank ℝ (Submodule.span ℝ (weight p q '' S)) ≤ 2) :
    ∃ (s : ι → ℝ) (t : V → ℝ) (d : V → ℝ),
      (∀ y ∈ S, ∀ i, 0 < 1 + t y * s i) ∧
      (∀ y ∈ S, d y ≠ 0) ∧
      (∀ y ∈ S, square p y = d y • PowerKernel.row (2 / 3) (square p x) s (t y)) ∧
      ((∀ y ∈ S, t y = 0) ∨
        (s j = 0 ∧ s ≠ 0 ∧ ∀ y, combine p y (fun i => weight p q x i * s i) = 0)) := by
  classical
  let W := Submodule.span ℝ (weight p q '' S)
  let b := weight p q x
  let B (y : V) := (factor p x j y ^ 3) • weight p q y
  have fx (y : V) (hy : y ∈ S) : 0 < factor p x j y :=
    div_pos (dist_pos.mpr ((ex _ hy).1.1 _)) (dist_pos.mpr ((ex x mem).1.1 _))
  have nz (i : ι) : b i ≠ 0 :=
    div_ne_zero (hq i) (pow_ne_zero _ (dist_ne_zero.mpr ((ex x mem).1.1 i)))
  have hb : b ∈ W := Submodule.subset_span ⟨x, mem, rfl⟩
  have hB (y : V) (hy : y ∈ S) : B y ∈ W :=
    W.smul_mem _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  have fixed (y : V) (hy : y ∈ S) : B y j = b j := by
    change factor p x j y ^ 3 * weight p q y j = weight p q x j
    have dx := dist_pos.mpr ((ex x mem).1.1 j)
    have dy := dist_pos.mpr ((ex _ hy).1.1 j)
    unfold factor weight
    field_simp
  have param : ∃ (s : ι → ℝ) (t : V → ℝ),
      (∀ y ∈ S, ∀ i, B y i = b i * (1 + t y * s i)) ∧
      ((∀ y ∈ S, t y = 0) ∨
        (s j = 0 ∧ s ≠ 0 ∧ ∀ y, combine p y (fun i => weight p q x i * s i) = 0)) := by
    by_cases same : ∀ y ∈ S, B y = b
    · exact ⟨fun _ => 0, fun _ => 0, fun y hy i => by simp [same y hy], .inl (by simp)⟩
    push Not at same
    obtain ⟨z, hz, ne⟩ := same
    let v := B z - b
    let s (i : ι) := v i / b i
    have hv : v ∈ W := W.sub_mem (hB z hz) hb
    have nv : v ≠ 0 := sub_ne_zero.mpr ne
    have vj : v j = 0 := sub_eq_zero.mpr (fixed z hz)
    have rep (y : V) : ∃ t : ℝ, y ∈ S → B y = b + t • v := by
      by_cases hy : y ∈ S
      · obtain ⟨t, e⟩ := on_line rank hb hv nv (nz j) vj (hB y hy) (fixed y hy)
        exact ⟨t, fun _ => e⟩
      exact ⟨0, fun h => (hy h).elim⟩
    choose t ht using rep
    have prod (i : ι) : b i * s i = v i := by unfold s; rw [mul_div_cancel₀ _ (nz i)]
    refine ⟨s, t, ?_, .inr ?_⟩
    · intro y hy i
      rw [ht y hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(t y) * prod i
    refine ⟨by simp [s, vj], ?_, ?_⟩
    · intro h
      apply nv
      funext i
      rw [← prod, h, Pi.zero_apply, mul_zero]
    intro y
    rw [show (fun i => weight p q x i * s i) = v from funext prod]
    unfold v B b
    rw [map_sub, map_smul, combine_zero (ex _ hz), combine_zero (ex _ mem), smul_zero, sub_zero]
  obtain ⟨s, t, eq, alt⟩ := param
  have formula (y : V) (hy : y ∈ S) (i : ι) :=
    power (hq i) ((ex x mem).1.1 i) ((ex _ hy).1.1 i) (fx y hy) (eq y hy i)
  exact ⟨s, t, fun y => factor p x j y ^ 2,
    fun y hy i => (formula y hy i).1, fun y hy => (sq_pos_of_pos (fx y hy)).ne',
    fun y hy => funext fun i => (formula y hy i).2, alt⟩

end
end Max.Hypotheses.PolyMax.Balance.Five
