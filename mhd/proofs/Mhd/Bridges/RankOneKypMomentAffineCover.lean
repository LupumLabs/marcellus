import Mhd.Bridges.RankOneKypMomentSeparator
import Mhd.Bridges.RankOneKypMomentSparseCheck
import Mhd.Bridges.RankOneKypMomentDecision

/-! The global affine weights stay nonnegative on every strip. -/

namespace Mhd.RankOneKypMomentCover.Affine

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open RankOneKypMomentRigidity Continuation Moments
open Mhd.Certificates.PositiveDefinite

def domain (c : Cell) : Bool :=
  decide (0 < c.rho.lo.val ∧ 5 * c.rho.hi.val < 7 * 192000 ∧
    38400 ≤ c.t.lo.val ∧ c.t.hi.val ≤ 89600 ∧
    c.rho.lo.val < c.rho.hi.val ∧ c.t.lo.val < c.t.hi.val)

theorem bounds {c : Cell} {ρ t : ℝ} (h : domain c = true) (hi : Inside c ρ t) :
    0 < 120*ρ*(7-5*ρ) ∧ 0 ≤ 7-15*t ∧ 0 ≤ 15*t-3 := by
  simp only [domain, decide_eq_true_eq] at h
  obtain ⟨hl, hu, hmin, hmax, _⟩ := h
  have hlo : 0 < (c.rho.lo.val : ℝ) := by exact_mod_cast hl
  have hhi : 5 * (c.rho.hi.val : ℝ) < 7 * 192000 := by exact_mod_cast hu
  have tl : (38400 : ℝ) ≤ c.t.lo.val := by exact_mod_cast hmin
  have tu : (c.t.hi.val : ℝ) ≤ 89600 := by exact_mod_cast hmax
  refine ⟨mul_pos (mul_pos (by norm_num) ?_) ?_, ?_, ?_⟩ <;>
    linarith only [hi.1.1, hi.1.2, hi.2.1, hi.2.2, hlo, hhi, tl, tu]

/-- Combine whole controls at the evaluation point, before lifting to moments. -/
theorem excludes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : Cell} {a b : List Row} {m : ℕ} (hm : 0 < m) (hc : domain c = true)
    (checks : ∀ i j, check (coeff c (Sparse.shifted a m) (Sparse.shifted b m) i j) = true) :
    Excludes E c := by
  intro ρ t hi s
  obtain ⟨hd, hl, hr⟩ := bounds hc hi
  simp only [domain, decide_eq_true_eq] at hc
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply Dual.exclude
    (w := Sum.elim (fun i => (7-15*t) * ((a.get i).weight : ℝ))
      (fun i => (15*t-3) * ((b.get i).weight : ℝ)))
    (tests := Sum.elim (fun i => (a.get i).direction.test) (fun i => (b.get i).direction.test))
    (ε := 4 * (m : ℝ)) s _ (by positivity)
  · intro p
    have hp := checked_nonneg hc.2.2.2.2 hi hd checks p.vec
    rw [Sparse.shifted_eval, Sparse.shifted_eval, Replay.shifted_eval, Replay.shifted_eval] at hp
    have hs : 1 ≤ sizeSq p := by unfold sizeSq; exact le_add_of_nonneg_right (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hs hm'.le
    simp only [Dual.sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_assoc,
      ← Finset.mul_sum] at hp ⊢
    linarith only [hp, hmul]
  · rintro (i|i)
    · exact mul_nonneg hl (Nat.cast_nonneg _)
    · exact mul_nonneg hr (Nat.cast_nonneg _)

end Mhd.RankOneKypMomentCover.Affine

namespace Mhd.RankOneKypMomentCover.Separator

open Aeneas Aeneas.Std
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite

def fastTree : List (Traversal.Node (Fin 11)) :=
  [.split .Transverse,
    .split .Transverse, .split .Transverse, .leaf 0, .leaf 1,
      .split .Transverse, .leaf 2, .leaf 3,
    .split .Transverse, .split .Transverse, .leaf 4, .leaf 5,
      .split .Transverse, .leaf 6, .leaf 7]

def lowTree : List (Traversal.Node (Fin 11)) := [.split .Transverse, .leaf 8, .leaf 9]
def highTree : List (Traversal.Node (Fin 11)) := [.leaf 10]

theorem domains : ∀ n, Affine.domain (boxes n) = true := by decide +kernel

/-- All three trees share one pair of controls, including the disconnected wings. -/
theorem outer_of_checks (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (checks : ∀ n i j, check (Affine.coeff (boxes n) first last i j) = true) : Outer E := by
  have leaves (n : Fin 11) : Excludes E (boxes n) :=
    Affine.excludes (a := leftRows) (b := rightRows) (m := margin)
      (by decide +kernel) (domains n) (checks n)
  exact ⟨Sparse.indexed (nodes := fastTree) (by decide +kernel) leaves,
    Sparse.indexed (nodes := lowTree) (by decide +kernel) leaves,
    Sparse.indexed (nodes := highTree) (by decide +kernel) leaves⟩

-- Outside the global interval one blending weight is negative.
example : Affine.domain { boxes 0 with t := ⟨38399#u32, 44800#u32⟩ } = false := by
  decide +kernel

example : Affine.domain { boxes 10 with t := ⟨72768#u32, 89601#u32⟩ } = false := by
  decide +kernel

end Mhd.RankOneKypMomentCover.Separator
