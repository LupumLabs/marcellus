import Max.Hypotheses.Electrostatics.DiameterCount
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Two very different exceptional sets on the same cube

Five vertices suffice for a sharp two-point example. With all eight,
unit charges of alternating sign on each horizontal square give an
entire line, despite full affine span and a unique sphere.
-/

namespace Max.Hypotheses.Electrostatics.Cube

open EuclideanGeometry

set_option autoImplicit false
noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev Point := EuclideanSpace ℝ (Fin 3)

def axis (t : ℝ) : Point := !₂[0, 0, t]

/-- One corner and its three neighbors. -/
def frame : Fin 4 → Point :=
  ![!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1]]

theorem independent : AffineIndependent ℝ frame := by
  apply (affineIndependent_iff_of_fintype ..).mpr
  intro w hs hw i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hs (0 : Point),
    Finset.weightedVSubOfPoint_apply] at hw
  simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_four] at hs hw
  have h (j : Fin 3) := congrArg (fun v : Point => v j) hw
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [frame] at h0 h1 h2
  fin_cases i <;> simp <;> linarith

private theorem spans {ι : Type*} (f : ι → Point) :
    affineSpan ℝ (Set.range (Sum.elim frame f)) = ⊤ := by
  have h := independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← h]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨Sum.inl i, rfl⟩

def vertices : Fin 4 ⊕ Fin 4 → Point := Sum.elim frame (-frame)

theorem distinct : Function.Injective vertices := by
  have disj (i j : Fin 4) : frame i ≠ -frame j := by
    fin_cases i <;> fin_cases j <;>
      norm_num [frame, PiLp.ext_iff, Fin.forall_fin_succ]
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (independent.injective he)
  · exact (disj i j he).elim
  · exact (disj j i he.symm).elim
  · exact congrArg Sum.inr (independent.injective (neg_injective he))

private theorem axis_dist (t : ℝ) (i : Fin 4 ⊕ Fin 4) :
    dist (axis t) (vertices i) ^ 2 = 2 + (t - vertices i 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  rcases i with i|i <;> fin_cases i <;>
    norm_num [vertices, frame, axis, Real.dist_eq, sq_abs]

private theorem away (t : ℝ) (i : Fin 4 ⊕ Fin 4) : axis t ≠ vertices i := by
  have h := axis_dist t i
  intro he
  rw [he, dist_self] at h
  nlinarith [sq_nonneg (t - vertices i 2)]

private theorem radius (i : Fin 4 ⊕ Fin 4) : dist (0 : Point) (vertices i) ^ 2 = 3 := by
  rw [dist_zero_left, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rcases i with i|i <;> fin_cases i <;> norm_num [vertices, frame]

def five : Fin 4 ⊕ Unit → Point := Sum.elim frame (fun _ => -frame 0)

def coeff : Fin 4 ⊕ Unit → ℝ := Sum.elim ![2, -1, -1, -1] (fun _ => 1)

def charge (i : Fin 4 ⊕ Unit) : ℝ := coeff i * dist (axis 1) (five i) ^ 3

private def includeFive : Fin 4 ⊕ Unit ↪ Fin 4 ⊕ Fin 4 where
  toFun := Sum.map id (fun _ => 0)
  inj' := by rintro (i|⟨⟩) (j|⟨⟩) <;> simp

private theorem embed (i : Fin 4 ⊕ Unit) : five i = vertices (includeFive i) := by
  cases i <;> rfl

private theorem balance : Relation five coeff := by
  constructor
  · norm_num [Fintype.sum_sum_type, Fin.sum_univ_four, coeff]
  · rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fintype.sum_unique]
    ext j
    fin_cases j <;> norm_num [five, frame, coeff]

theorem five_exact :
    {x | Exceptional five charge x} = {axis 1, axis 3} ∧ axis 1 ≠ axis 3 := by
  have ax (i) : axis 1 ≠ five i := by rw [embed]; exact away _ _
  have hp : Function.Injective five := by
    intro i j
    rw [embed i, embed j]
    exact fun h => includeFive.injective (distinct h)
  have hq (i) : charge i ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (dist_ne_zero.mpr (ax i)))
    rcases i with i|u
    · fin_cases i <;> norm_num [coeff]
    · simp [coeff]
  have he : Exceptional five charge (axis 1) := by
    apply (exceptional_iff ..).mpr
    refine ⟨ax, ?_⟩
    have hw : weight five charge (axis 1) = coeff :=
      funext fun i => mul_div_cancel_right₀ _ (pow_ne_zero _ (dist_ne_zero.mpr (ax i)))
    rw [hw]
    exact balance
  have r (i) : dist (0 : Point) (five i) ^ 2 = 3 := by rw [embed]; exact radius _
  have hc : Center five 0 :=
    fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((r i).trans (r j).symm)
  have h1 : dist (axis 1) 0 ^ 2 = 1 := by
    rw [dist_zero_right, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [axis]
  letI : Nontrivial (Fin 4 ⊕ Unit) := ⟨.inl 0, .inr (), by simp⟩
  obtain ⟨a, ind⟩ := exists_independent_deletion hp (spans _) (by simp)
  have h := he.eq_pair hp hq ind (spans _) hc
  have hi : inversion (0 : Point) (dist (0 : Point) (five a)) (axis 1) = axis 3 := by
    rw [inversion, div_pow, r, h1, div_one, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    ext i
    fin_cases i <;> norm_num [axis]
  rw [hi] at h
  exact ⟨h, by norm_num [axis, PiLp.ext_iff, Fin.forall_fin_succ]⟩

def signs : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim ![1, -1, -1, 1] ![1, -1, -1, 1]

theorem axis_exceptional (t : ℝ) : Exceptional vertices signs (axis t) := by
  apply (exceptional_iff ..).mpr
  refine ⟨away t, ?_⟩
  let scale (z : ℝ) := (Real.sqrt (2 + (t - z) ^ 2)) ^ 3
  have hw (i) : weight vertices signs (axis t) i = signs i / scale (vertices i 2) := by
    rw [weight]
    unfold scale
    rw [← axis_dist t i, Real.sqrt_sq dist_nonneg]
  constructor
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hw]
    norm_num [signs, vertices, frame]
    ring
  · simp only [Fintype.sum_sum_type, Fin.sum_univ_four, hw]
    ext i
    fin_cases i <;> norm_num [signs, vertices, frame]
    ring

private theorem axis_injective : Function.Injective axis :=
  fun _ _ h => congrArg (fun v : Point => v 2) h

theorem spanning_infinite :
    affineSpan ℝ (Set.range vertices) = ⊤ ∧ Center vertices 0 ∧
    (∀ i, |signs i| = 1) ∧ Set.Infinite {x | Exceptional vertices signs x} := by
  refine ⟨spans _, fun i j => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    ((radius i).trans (radius j).symm), ?_, ?_⟩
  · rintro (i|i) <;> fin_cases i <;> norm_num [signs]
  · apply (Set.infinite_range_of_injective axis_injective).mono
    rintro _ ⟨t, rfl⟩
    exact axis_exceptional t

private def shell {ι : Type*} (p : ι → Point) (r : ∀ i, dist (0 : Point) (p i) ^ 2 = 3) :
    Diameter.Shell ι Point where
  p := p
  e := axis 1
  R := √3
  unit := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [axis]
  radius i := by
    rw [← dist_zero_left, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), r,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem axis_eq (t : ℝ) : axis t = t • axis 1 := by
  ext i
  fin_cases i <;> norm_num [axis]

def fiveShell := shell five (fun i => by rw [embed]; exact radius _)

/-- The full-line bound is attained at two distinct heights of the sites. -/
theorem two_levels_sharp :
    fiveShell.levels.card = 2 ∧
    (fiveShell.axisZeros charge).encard = 2 * ((fiveShell.levels.card - 1 : ℕ) : ℕ∞) := by
  have levels : fiveShell.levels = {1, -1} := by
    ext h
    simp [Diameter.Shell.levels, Diameter.Shell.height, fiveShell, shell,
      Sum.exists, Fin.exists_fin_succ, five, frame, axis, PiLp.inner_apply,
      Fin.sum_univ_three, eq_comm]
  have count : fiveShell.levels.card = 2 := by
    rw [levels, Finset.card_pair (by norm_num : (1 : ℝ) ≠ -1)]
  have zeros : fiveShell.axisZeros charge = {axis 1, axis 3} := by
    ext x
    change ((∃ t : ℝ, x = t • axis 1) ∧ x ∈ {x | Exceptional five charge x}) ↔ _
    rw [five_exact.1]
    refine and_iff_right_of_imp ?_
    rintro (rfl | h)
    · exact ⟨1, axis_eq 1⟩
    · exact ⟨3, (Set.mem_singleton_iff.mp h).trans (axis_eq 3)⟩
  exact ⟨count, by rw [zeros, Set.encard_pair five_exact.2, count]; norm_num⟩

def fullShell := shell vertices radius

theorem eight_sharp :
    Fintype.card (Fin 4 ⊕ Fin 4) = 8 ∧
    affineSpan ℝ (Set.range fullShell.p) = ⊤ ∧ (fullShell.axisZeros signs).Infinite := by
  refine ⟨by simp, spanning_infinite.1, ?_⟩
  apply (Set.infinite_range_of_injective axis_injective).mono
  rintro _ ⟨t, rfl⟩
  exact ⟨⟨t, axis_eq t⟩, axis_exceptional t⟩

end
end Max.Hypotheses.Electrostatics.Cube
