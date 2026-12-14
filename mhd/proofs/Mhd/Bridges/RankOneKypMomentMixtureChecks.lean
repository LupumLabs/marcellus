import Mhd.Bridges.RankOneKypMomentMixture

/-! Two mixtures at the speed shared by the three closed rectangles. -/

namespace Mhd.RankOneKypMomentCover.Mixture

open RankOneKypMomentRigidity Continuation Moments

def endpoints : List Atom :=
  [⟨47563680000, 8, -7, -7, -4, -6, -2, -2, 8⟩,
   ⟨47563680000, 5864, 1045, 2166, 3596, 1540, 1794, -675, -204⟩,
   ⟨110981920000, -15, 3, -4, 6, 14, 19, -12, -7⟩,
   ⟨110981920000, -108, 193, 181, -103, -29, -61, -43, -25⟩,
   ⟨110981920000, -4476, -2312, -2167, -2655, -1143, -1332, 679, 219⟩]

def widened : List Atom :=
  [⟨68967336000, 973, 192, 540, 164, 63, -3926, 1351, -109⟩,
   ⟨68967336000, 1641338, 470668, 658039, 1000586, 431575, 500251, -206063, -69277⟩,
   ⟨92749176000, 3707, -6445, -6404, 2965, 45, 883, 1940, 1501⟩,
   ⟨92749176000, 1481153, 608708, 644889, 891874, 382692, 445968, -201879, -68105⟩]

theorem endpoints_verified : Verified endpoints 113119390641918564864000000 := by
  constructor
  · simp [endpoints]
  · decide +kernel
  · decide +kernel
  · intro a; cases a <;> decide +kernel
  · decide +kernel
  · intro a; cases a <;> decide +kernel

theorem widened_verified : Verified widened 509018375988514362628794240000 := by
  constructor
  · simp [widened]
  · decide +kernel
  · decide +kernel
  · intro a; cases a <;> decide +kernel
  · decide +kernel
  · intro a; cases a <;> decide +kernel

variable {ι : Type*} [Fintype ι] {w : ι → ℝ}

theorem endpoints_bound (hw : ∀ i, 0 ≤ w i) (tests : ι → Dual.Test) :
    ∃ t, (t = 1/5 ∨ t = 7/15) ∧ ∃ p : Point ℝ,
      1/50000 * sizeSq p * (∑ i, w i * weight (tests i)) ≤
        Dual.sum w tests (pointMass p) (pivot ceiling speed) speed t := by
  have hm : (113119390641918564864000000 : ℝ) = 1/50000 * (endpoints.map mass).sum := by
    rw [show (endpoints.map mass).sum = 113119390641918564864000000 * 50000 by decide +kernel]
    norm_num
  obtain ⟨q,hq,h⟩ := endpoints_verified.obstruction (by simp [endpoints]) (δ := 1/50000)
    (by simpa only [Int.cast_ofNat] using hm) hw tests
  refine ⟨q.t, ?_, q.point, h⟩
  simp only [endpoints, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num [Atom.t, D]

theorem widened_bound (hw : ∀ i, 0 ≤ w i) (tests : ι → Dual.Test) :
    ∃ t, (t = 29/100 ∨ t = 39/100) ∧ ∃ p : Point ℝ,
      1/1000000 * sizeSq p * (∑ i, w i * weight (tests i)) ≤
        Dual.sum w tests (pointMass p) (pivot ceiling speed) speed t := by
  have hm : (509018375988514362628794240000 : ℝ) = 1/1000000 * (widened.map mass).sum := by
    rw [show (widened.map mass).sum = 509018375988514362628794240000 * 1000000 by decide +kernel]
    norm_num
  obtain ⟨q,hq,h⟩ := widened_verified.obstruction (by simp [widened]) (δ := 1/1000000)
    (by simpa only [Int.cast_ofNat] using hm) hw tests
  refine ⟨q.t, ?_, q.point, h⟩
  simp only [widened, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num [Atom.t, D]

def InFast (ρ t : ℝ) : Prop := 503/500 ≤ ρ ∧ ρ ≤ 11/10 ∧ 1/5 ≤ t ∧ t ≤ 7/15

def InLow (ρ t : ℝ) : Prop := 1 ≤ ρ ∧ ρ ≤ 503/500 ∧ 1/5 ≤ t ∧ t ≤ 3/10

def InHigh (ρ t : ℝ) : Prop := 1 ≤ ρ ∧ ρ ≤ 503/500 ∧ 379/1000 ≤ t ∧ t ≤ 7/15

theorem weight_nonneg (r : Dual.Test) : 0 ≤ weight r := by
  cases r <;> simp only [weight] <;> positivity

/-- The same counterexample works on the fast rectangle and on the union of the
two slow rectangles. The field can choose any finite family at each speed. -/
theorem speed_only_failure {I : ℝ → Type*} [∀ ρ, Fintype (I ρ)]
    {weights : ∀ ρ, I ρ → ℝ} (hw : ∀ ρ i, 0 ≤ weights ρ i)
    (tests : ∀ ρ, I ρ → Dual.Test) :
    ∃ ρ t, InFast ρ t ∧ (InLow ρ t ∨ InHigh ρ t) ∧ ∃ p : Point ℝ,
      0 ≤ Dual.sum (weights ρ) (tests ρ) (pointMass p) (pivot ceiling ρ) ρ t := by
  obtain ⟨t,ht,p,h⟩ := endpoints_bound (hw speed) (tests speed)
  refine ⟨speed, t, ?_, ?_, p, le_trans ?_ h⟩
  · rcases ht with rfl | rfl <;> norm_num [InFast, speed]
  · rcases ht with rfl | rfl <;> norm_num [InLow, InHigh, speed]
  · exact mul_nonneg (by unfold sizeSq; positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw _ i) (weight_nonneg _))

/-- In the integral representation the failure already occurs with constant coordinate one. -/
theorem homogeneous_bound (hw : ∀ i, 0 ≤ w i) (rs : ι → Contraction) :
    ∃ t, (t = 1/5 ∨ t = 7/15) ∧ ∃ x : Fin 8 → ℝ, x 0 = 1 ∧
      1/50000 * (∑ j, x j ^ 2) * (∑ i, w i * weight (rs i).test) ≤
        ∑ i, w i * Contraction.homogeneous speed t x (rs i) := by
  obtain ⟨t,ht,p,h⟩ := endpoints_bound hw fun i => (rs i).test
  refine ⟨t,ht,p.vec,rfl,?_⟩
  have hn : (∑ j, p.vec j ^ 2) = sizeSq p := by
    simp [Point.vec, Fin.sum_univ_succ, sizeSq, add_assoc]
  have he (r : Contraction) : Contraction.homogeneous speed t p.vec r =
      r.test.eval (pointMass p) (pivot ceiling speed) speed t := by
    exact mul_left_cancel₀ (by norm_num : (50 : ℝ) ≠ 0)
      ((r.eval_homogeneous speed t p.vec).symm.trans (r.eval_form speed t p))
  simp only [hn, he]
  exact h

end Mhd.RankOneKypMomentCover.Mixture
