import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic.FunProp

/-! Rational feasibility of a finite system of rational affine rows. A rational-linear
map on the real numbers preserves exact zeros. Its values on a basis can be chosen
rational while retaining positivity on a prescribed finite list. Normalizing its
value at one then fixes all rational affine constants. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Rational

noncomputable section

open Module

/-- One rational-linear retraction can keep every entry of a given finite positive
set strictly positive. Its values on other real numbers have no order restriction. -/
theorem positive_retraction (s : Finset ℝ) (positive : ∀ x ∈ s, 0 < x) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 ∧ ∀ x ∈ s, 0 < p x := by
  classical
  let I := Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let U : Set (I → ℝ) := ⋂ x ∈ insert 1 s, {v | 0 < b.constr ℚ v x}
  have continuousAtRow (x : ℝ) : Continuous (fun v : I → ℝ => b.constr ℚ v x) := by
    simp only [Basis.constr_apply, Finsupp.sum, Algebra.smul_def]
    fun_prop
  have op : IsOpen U :=
    isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (continuousAtRow x)
  have identity : b.constr ℚ (fun i => b i) = (LinearMap.id : ℝ →ₗ[ℚ] ℝ) :=
    b.constr_eq ℚ (fun _ => rfl)
  have inside : (fun i => b i) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, identity, LinearMap.id_apply]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hs
    · exact zero_lt_one
    · exact positive _ hs
  have dense : DenseRange (fun q : I → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ : I => Rat.denseRange_cast)
  obtain ⟨v, hv⟩ := dense.exists_mem_open op ⟨_, inside⟩
  let f := b.constr ℚ v
  have castRow (x : ℝ) : (f x : ℝ) = b.constr ℚ (fun i => (v i : ℝ)) x := by
    simp [f, Basis.constr_apply, Finsupp.sum, Algebra.smul_def]
  have hf (x : ℝ) (hx : x ∈ insert 1 s) : 0 < f x := by
    have h : 0 < b.constr ℚ (fun i => (v i : ℝ)) x := (Set.mem_iInter₂.mp hv) x hx
    rw [← castRow] at h
    exact_mod_cast h
  have hone := hf 1 (Finset.mem_insert_self 1 s)
  refine ⟨(f 1)⁻¹ • f, ?_, fun x hx => ?_⟩
  · change (f 1)⁻¹ * f 1 = 1
    exact inv_mul_cancel₀ hone.ne'
  · exact mul_pos (inv_pos.mpr hone) (hf x (Finset.mem_insert_of_mem hx))

/-- The same retraction preserves all three possible signs on a finite row list,
as well as all zero relations imposed by rational linearity. -/
theorem retraction_of_finite_signs {Row : Type*} [Fintype Row] (r : Row → ℝ) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 1 ∧ ∀ i,
      (p (r i) = 0 ↔ r i = 0) ∧ (0 ≤ p (r i) ↔ 0 ≤ r i) ∧ (0 < p (r i) ↔ 0 < r i) := by
  classical
  let s := (Finset.univ.image (fun i => |r i|)).filter (0 < ·)
  obtain ⟨p, one, pos⟩ := positive_retraction s (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨p, one, fun i => ?_⟩
  have kept (hn : r i ≠ 0) : 0 < p |r i| := pos _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, abs_pos.mpr hn⟩)
  rcases lt_trichotomy (r i) 0 with h | h | h
  · have hr := kept h.ne
    rw [abs_of_neg h, map_neg, neg_pos] at hr
    simp [h.ne, hr.ne, not_le.mpr h, not_le.mpr hr, not_lt.mpr h.le, not_lt.mpr hr.le]
  · simp [h]
  · have hr := kept h.ne'
    rw [abs_of_pos h] at hr
    simp [h.ne', hr.ne', h.le, hr.le, h, hr]

/-- A rational affine row evaluated at rational or real unknowns. -/
def rowValue {Var K : Type*} [Fintype Var] [Field K] (constant : ℚ) (coef : Var → ℚ) (x : Var → K) : K :=
  (constant : K) + ∑ j, (coef j : K) * x j

/-- Any finite rational affine system has a rational assignment with the same equal,
nonstrict, and strict tests against zero as the given real assignment. -/
theorem rational_assignment_of_real {Row Var : Type*} [Fintype Row] [Fintype Var]
    (constant : Row → ℚ) (coef : Row → Var → ℚ) (x : Var → ℝ) :
    ∃ y : Var → ℚ, ∀ i,
      let realValue := rowValue (constant i) (coef i) x
      let rationalValue := rowValue (constant i) (coef i) y
      (rationalValue = 0 ↔ realValue = 0) ∧
      (0 ≤ rationalValue ↔ 0 ≤ realValue) ∧ (0 < rationalValue ↔ 0 < realValue) := by
  obtain ⟨p, one, signs⟩ := retraction_of_finite_signs (fun i => rowValue (constant i) (coef i) x)
  have fixes (q : ℚ) : p (q : ℝ) = q := by
    rw [← Rat.smul_one_eq_cast, map_smul, one]
    simp
  have products (a : ℚ) (v : ℝ) : p ((a : ℝ) * v) = a * p v := by
    simpa [Algebra.smul_def] using p.map_smul a v
  refine ⟨fun j => p (x j), fun i => ?_⟩
  have common : p (rowValue (constant i) (coef i) x) = rowValue (constant i) (coef i) (fun j => p (x j)) := by
    simp [rowValue, fixes, products]
  simpa only [← common] using signs i

/-- The three affine tests used to encode one fixed ledger branch. -/
inductive RowTest where
  | equalZero
  | nonnegative
  | positive

def RowTest.Holds {K : Type*} [Zero K] [LE K] [LT K] (test : RowTest) (v : K) : Prop :=
  match test with
  | .equalZero => v = 0
  | .nonnegative => 0 ≤ v
  | .positive => 0 < v

/-- A finite tagged rational affine row system is feasible over the reals exactly
when it is feasible over the rationals. The theorem is existential. -/
theorem mixed_feasibility_iff {Row Var : Type*} [Fintype Row] [Fintype Var]
    (test : Row → RowTest) (constant : Row → ℚ) (coef : Row → Var → ℚ) :
    (∃ x : Var → ℝ, ∀ i, (test i).Holds (rowValue (constant i) (coef i) x)) ↔
      ∃ y : Var → ℚ, ∀ i, (test i).Holds (rowValue (constant i) (coef i) y) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := rational_assignment_of_real constant coef x
    refine ⟨y, fun i => ?_⟩
    have row := hx i
    cases h : test i <;> rw [h] at row
    · exact (hy i).1.mpr row
    · exact (hy i).2.1.mpr row
    · exact (hy i).2.2.mpr row
  · rintro ⟨y, hy⟩
    refine ⟨fun j => (y j : ℝ), fun i => ?_⟩
    have castRow : rowValue (constant i) (coef i) (fun j => (y j : ℝ)) =
        ((rowValue (constant i) (coef i) y : ℚ) : ℝ) := by simp [rowValue]
    rw [castRow]
    have row := hy i
    cases h : test i <;> rw [h] at row <;> simp only [RowTest.Holds] at row ⊢ <;> exact_mod_cast row

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.WetStates.Rational
