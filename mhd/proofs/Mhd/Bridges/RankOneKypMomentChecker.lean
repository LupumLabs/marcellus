import Mhd.Bridges.RankOneKypMomentRows
import Mhd.Bridges.RankOneKypMomentBernstein
import Mhd.Bridges.RankOneKypMomentTraversal

/-! Independent exact replay from integral contractions. Shifts and
weights have the same implicit denominator, so it cancels in the exclusion. -/

namespace Mhd.RankOneKypMomentCover

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open RankOneKypMomentRigidity Continuation Moments
open Mhd.Certificates.PositiveDefinite Bernstein

structure Row where
  weight : ℕ
  direction : Contraction

namespace Replay

/-- The constant coordinate is included in the subtracted margin. -/
private def normForm : Form := ∑ i : Fin 8, product (atom 0 i) (atom 0 i)

def shifted (rows : List Row) (margin : ℕ) : Form :=
  (-(25 * margin) : ℤ) • normForm -
    ∑ i : Fin rows.length, ((rows.get i).weight : ℤ) • (rows.get i).direction.form

private theorem norm_eval (ρ t : ℝ) (p : Point ℝ) :
    eval normForm ρ t p.vec = 2 * sizeSq p := by
  simp only [normForm, eval_sum, eval_product, value_atom]
  simp [Bernstein.scalar, Point.vec, Fin.sum_univ_succ, sizeSq]
  ring

theorem shifted_eval (rows : List Row) (margin : ℕ) (ρ t : ℝ) (p : Point ℝ) :
    eval (shifted rows margin) ρ t p.vec =
      50 * (-Dual.sum (fun i => (rows.get i).weight) (fun i => (rows.get i).direction.test)
        (pointMass p) (pivot ceiling ρ) ρ t - margin * sizeSq p) := by
  simp only [shifted, eval_sub, eval_smul, norm_eval, eval_sum, Contraction.eval_form, Dual.sum]
  push_cast
  rw [mul_sub, mul_neg, Finset.mul_sum]
  have he (a b : ℝ) : a * (50 * b) = 50 * (a * b) := by ring
  simp only [he]
  ring

/-- Materialize integer entries once per leaf. The coefficient
and Schur recurrences both read the same entries many times. -/
private def matrix (a : Fin 8 → Fin 8 → ℤ) :=
  Vector.ofFn fun i => Vector.ofFn (a i)

private def positive (a : Fin 8 → Fin 8 → ℤ) :=
  let m := matrix a
  check (fun i j => m[i.val][j.val])

private def allPositive (c : Cell) (a : Form) : Bool :=
  let data := Vector.ofFn fun k => Vector.ofFn fun l => matrix (a k l)
  let form : Form := fun k l i j => data[k.val][l.val][i.val][j.val]
  decide (∀ i j, positive (coeff c form i j) = true)

private theorem allPositive_iff (c : Cell) (a : Form) :
    allPositive c a = true ↔ ∀ i j, check (coeff c a i j) = true := by
  simp [allPositive, matrix, positive]

/-- Nondegenerate speed and transverse spans and a positive clearing denominator. -/
private def admissible (c : Cell) : Prop :=
  0 < c.rho.lo.val ∧ 5 * c.rho.hi.val < 7 * 192000 ∧
  c.rho.lo.val < c.rho.hi.val ∧ c.t.lo.val < c.t.hi.val

private instance (c : Cell) : Decidable (admissible c) := by unfold admissible; infer_instance

def accept (margin : ℕ) (c : Cell) (rows : List Row) : Bool :=
  decide (0 < margin ∧ 0 < rows.length ∧ rows.length ≤ 32 ∧ admissible c) &&
    allPositive c (shifted rows margin)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A table may be computed or supplied. In either case the original
weighted sum, including the shift, fixes its required interpretation. -/
theorem excludes {c : Cell} {rows : List Row} {margin : ℕ} {a : Form}
    (hm : 0 < margin) (hl : 0 < c.rho.lo.val) (hu : 5 * c.rho.hi.val < 7 * 192000)
    (hbox : c.rho.lo.val < c.rho.hi.val ∧ c.t.lo.val < c.t.hi.val)
    (he : ∀ ρ t x, eval a ρ t x = eval (shifted rows margin) ρ t x)
    (hmats : ∀ i j, check (coeff c a i j) = true) : Excludes E c := by
  intro ρ t hi s
  have hd : 0 < 120*ρ*(7-5*ρ) := by
    have hmin : 0 < (c.rho.lo.val : ℝ) := by exact_mod_cast hl
    have hmax : 5 * (c.rho.hi.val : ℝ) < 7 * 192000 := by exact_mod_cast hu
    have lo : 0 < ρ := by linarith only [hi.1.1, hmin]
    have gap : 0 < 7-5*ρ := by linarith only [hi.1.2, hmax]
    positivity
  apply Dual.exclude (w := fun i => ((rows.get i).weight : ℝ))
    (tests := fun i => (rows.get i).direction.test) (ε := (margin : ℝ))
    s (fun _ => Nat.cast_nonneg _) (by exact_mod_cast hm)
  intro p
  have hp := checked_nonneg hbox hi hd hmats p.vec
  rw [he, shifted_eval] at hp
  have hs : 1 ≤ sizeSq p := by unfold sizeSq; exact le_add_of_nonneg_right (by positivity)
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg margin) hs) (by linarith only [hp])

theorem leaf {c : Cell} {rows : List Row} {margin : ℕ}
    (h : accept margin c rows = true) : Excludes E c := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, admissible, allPositive_iff] at h
  obtain ⟨⟨hm, _, _, hl, hu, hbox⟩, hmats⟩ := h
  exact excludes hm hl hu hbox (fun _ _ _ => rfl) hmats

abbrev Cover := List (Traversal.Node (List Row))

/-- The singleton has a separate split-dual proof. This checker requires positive widths. -/
def verify (region : Region) (nodes : Cover) : Bool :=
  let margin := match region with
    | .Pilot => 10^17
    | .Slice => 10^19
    | _ => 10^16
  Traversal.check (accept margin) region nodes

theorem sound {region : Region} {nodes : Cover} (h : verify region nodes = true) :
    Covered E region :=
  Traversal.sound (fun _ _ h => leaf h) h

end Replay
end Mhd.RankOneKypMomentCover
