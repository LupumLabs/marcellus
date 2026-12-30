import Navier.ExactSumCapture.RateAlignment
import Navier.ExactSumCapture.WorkerBounds

/-! Classification and sign of the entire three-term sum. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open kulisch (Rate StageSum)

namespace Stage

theorem Holds.unit_le {r : Window × Storage} {p : I32} {x : ℝ} {n : ℕ}
    (h : Holds r p x n) (nz : x ≠ 0) : spacing p ≤ |x| := by
  obtain ⟨z, _, _, real⟩ := h.exact
  have ne : z ≠ 0 := fun zero => nz (by rw [real, zero]; simp)
  have one : (1 : ℝ) ≤ |(z : ℝ)| := by
    have positive : 0 < |z| := abs_pos.mpr ne
    exact_mod_cast (show (1 : ℤ) ≤ |z| by omega)
  rw [real, abs_mul, abs_of_pos (spacing_pos p)]
  exact le_mul_of_one_le_left (spacing_pos _).le one

theorem Group.observations {total : ℝ} {r : Window × Storage} {p : I32} {t : I8}
    (g : Group total r p t) :
    kulisch.Window.is_empty r.1 = ok (decide (total = 0)) ∧
    Worker.neg r.1 = decide (total < 0) := by
  obtain ⟨x, e, n, h, _, tiny, restart, eq⟩ := g.split
  obtain ⟨s, call, bit⟩ := spec_imp_exists h.sign
  have result : Tracks s total := by
    rw [eq]
    by_cases zero : x = 0
    · rwa [restart zero, add_zero]
    · apply bit.add
      exact lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _)
        (by norm_num : (1 : ℝ) ≤ 2^235)) (tiny.trans_le (h.unit_le zero))
  refine ⟨by simp only [h.is_empty, ← bit.zero, result.zero], ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [Worker.neg, bne_iff_ne, ← negative_iff h.good.1, decide_eq_true_eq, ← result.negative]
  have sign := sign_spec _ _ h.good.1
  rw [call, spec_ok] at sign
  change _ ↔ s.val < (0 : ℤ)
  rw [sign]
  exact Int.sign_neg_iff.symm

def total (x y z : Rate) : ℝ := weighted x + weighted y + weighted z

def totalSign (x y z : Rate) : Bool :=
  if total x y z = 0 then zeroSign x y z else decide (total x y z < 0)

structure Live (sum : ℝ) (w : Window) (xs : Storage) (shift : I32) (t : I8) : Prop where
  nonzero : sum ≠ 0
  active : w.lo.val ≤ w.hi.val
  sign : Worker.neg w = decide (sum < 0)
  grouped : ∃ p, Group sum (w, xs) p t ∧ shift.val = p.val - 52

def Reduced (x y z : Rate) (out : StageSum × Storage) : Prop :=
  match out.1 with
  | .Zero neg => total x y z = 0 ∧ neg = zeroSign x y z
  | .Live w shift t => Live (total x y z) w out.2 shift t

/-- The captured dispatch returns Zero exactly for a zero real sum.
The live case has the sign of the entire sum, including its tail. -/
theorem stage_sum_spec (x y z : Rate) (hx : Normal x) (hy : Normal y) (hz : Normal z) :
    kulisch.stage_sum zeroWords x y z ⦃ out => Reduced x y z out ⦄ := by
  obtain ⟨u, v, r, high, low, j, a, b, c, one, two, first, three, second, third, sorted, eq⟩ :=
    prepare x y z hx hy hz
  obtain ⟨⟨⟨w, p, t⟩, xs⟩, call, g⟩ := spec_imp_exists (aligned_spec sorted)
  rw [eq] at g
  change Group (total x y z) (w, xs) p t at g
  obtain ⟨check, bit⟩ := g.observations
  dsimp only at check bit
  simp! only [kulisch.stage_sum, one, two, first, three, second, third, call, bind_tc_ok, check]
  by_cases zero : total x y z = 0
  · simp! only [decide_eq_true zero, ↓reduceIte, zero_sign, bind_tc_ok, spec_ok]
    exact ⟨zero, trivial⟩
  · have range := g.band
    obtain ⟨shift, sub, diff⟩ := spec_imp_exists
      (I32.sub_spec (x := p) (y := 52#i32) (by scalar_tac) (by scalar_tac))
    have active : w.lo.val ≤ w.hi.val := by
      simp only [kulisch.Window.is_empty, Result.ok.injEq, decide_eq_false zero,
        decide_eq_false_iff_not] at check
      scalar_tac
    simp! only [decide_eq_false zero, Bool.false_eq_true, ↓reduceIte, sub, bind_tc_ok, spec_ok]
    exact ⟨zero, active, bit, p, g, diff⟩

end Stage

/-- info: 'Navier.ExactSumCapture.Stage.Group.observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.Group.observations

/-- info: 'Navier.ExactSumCapture.Stage.stage_sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Stage.stage_sum_spec

end
end Navier.ExactSumCapture
