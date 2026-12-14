import Mhd.Kyp.Hall.Locality.RateClassification
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Four scalar unknowns for the finite threshold

Sign averaging retains four entries. Each of the resulting two real
quadratic forms needs both diagonal tests and a determinant test,
including when a diagonal vanishes at the weak endpoint.
-/

namespace Mhd.Kyp.Hall.Model.Cycle
noncomputable section

open Real Matrix Modal

namespace FirstMode

def NonnegPair (a b c : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c

theorem pair_iff {a b c : ℝ} :
    (∀ x y, 0 ≤ pair a b c x y) ↔ NonnegPair a b c := by
  unfold NonnegPair pair
  constructor
  · intro h
    have hd := discrim_le_zero (a := a) (b := 2*b) (c := c) fun x => by
      simpa [sq] using h x 1
    unfold discrim at hd
    exact ⟨by simpa using h 1 0,by simpa using h 0 1,by linarith only [hd]⟩
  rintro ⟨ha,hc,hd⟩ x y
  rcases ha.eq_or_lt with h|h
  · subst a
    have : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hd) (sq_nonneg _))
    rw [this]
    simpa using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [sq_nonneg (a*x+b*y),mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

/-- Entries are ordered 01, 02, 13, 23 in the unscaled storage. -/
def Feasible (s l u p w v : ℝ) : Prop :=
  NonnegPair (4*l*(p*s^2-s*u)-15*p^2/4-1)
    (2*l*(p*s+s^2*v-s*w)-15*p*v/4) (7/5+4*l*s*v-15*v^2/4) ∧
  NonnegPair (4*l*s*u-15*w^2/4-1)
    (2*l*(p*s-s^2*u-s*w)-15*v*w/4) (7/5-4*l*(p*s^2+s*v)-15*v^2/4)

private theorem split_iff {a b c d e f : ℝ} :
    (∀ x : Fin 4 → ℝ, 0 ≤ pair a b c (x 0) (x 3) + pair d e f (x 1) (x 2)) ↔
      NonnegPair a b c ∧ NonnegPair d e f := by
  rw [← pair_iff,← pair_iff]
  constructor
  · intro h
    constructor
    · intro x y
      simpa [pair,Matrix.cons_val] using h ![x,0,0,y]
    · intro x y
      simpa [pair,Matrix.cons_val] using h ![0,x,y,0]
  exact fun ⟨h,k⟩ x => add_nonneg (h _ _) (k _ _)

theorem feasible_iff {s l u p w v : ℝ} :
    Feasible s l u p w v ↔ ∀ x, 0 ≤ modePerformance s l (Recovery.block u p w v) x := by
  rw [Feasible,← split_iff]
  apply forall_congr'
  intro x
  apply Iff.of_eq
  congr 1
  simp [modePerformance,Recovery.block,modeG,mulVec,dotProduct,Fin.sum_univ_four,
    Matrix.cons_val,pair]
  ring

end FirstMode

theorem weak_iff_scalars {m : ℕ} (hm : 3 ≤ m) {l : ℝ} (hl : 0 < l) :
    l ∈ weakRates m ↔ ∃ u p w v, FirstMode.Feasible (sin (π/m)) l u p w v := by
  rw [weak_iff_first hm hl]
  constructor
  · rintro ⟨U,hs,h⟩
    exact ⟨_,_,_,_,FirstMode.feasible_iff.mpr (Recovery.project hs h)⟩
  rintro ⟨u,p,w,v,h⟩
  exact ⟨_,Recovery.block_symmetric u p w v,FirstMode.feasible_iff.mp h⟩

end
end Mhd.Kyp.Hall.Model.Cycle
