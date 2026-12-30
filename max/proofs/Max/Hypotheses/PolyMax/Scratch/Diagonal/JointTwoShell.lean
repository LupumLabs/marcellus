import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoCount
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSignalGap

/-! # Get the two-site approximation from a remote no-signal row

Count sites inside the nearest leading sender, not inside
a predetermined radius. Outside that shell the charge bound
allows growth of order distance to the five halves. No bound
on their total force is required.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoShell

open Electrostatics Conditioned SignSpread.EventModel Resolution.SplitScale
open JointWeakDeleteGeneric JointMixedStar JointMixedNetwork JointMixedMate
open JointMixedColumns JointMixedGroup JointMixedGroupPrice JointOrderStar
open JointOrderReuse JointDoseUncovered JointDoseNet JointBatchNet JointBatchRemainder
open JointMixedRegularTest (tol)
open JointThreeExclude JointTwoCore JointTwoCount Finset
open JointSignalFocus (slopeAbs)
open JointSignalSelect (fee)
open JointSignalRank (leading)
open JointSignalGap (Far)
open JointSignalSource (share)
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m R h H A b W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j i : Fin n} {T U V X : Finset Space} {F : Finset (Edge n)}
  {x y : Space} {k : Axis} {l : Fin n} {ι : Fin 2 ↪ Fin n}

def Outer (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (l : Fin n) :=
  ∃ a ∈ leading p q j x, dist x (p a.val) ≤ dist x (p l)

def Shell (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) (b : ℕ) :=
  ∃ ι : Fin 2 ↪ Fin n, ∀ l ∉ Set.range ι, Outer p q j x l ∧
    |q l|^2 ≤ 2^b*slope p q x^2*gap p x*dist x (p l)^5

def Allow (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (b W : ℕ) :=
  (n:ℝ)^2 * 2^b * fee p q x < tol (W+1)^2*slopeAbs p q x

theorem positive (sp : 0 < slope p q x) : 0 < fee p q x := by
  rw [JointSignalSelect.fee]
  have := JointMixedRegularTest.pos (n+1)
  have := NeZero.pos n
  positivity

theorem above (sp : 0 < slope p q x) (room : Allow p q x b W) :
    fee p q x < slopeAbs p q x := by
  have le : tol (W+1) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have low : 1 ≤ (n:ℝ)^2*2^b := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast NeZero.one_le)) (one_le_pow₀ (by norm_num))
  exact lt_of_le_of_lt (le_mul_of_one_le_left (positive sp).le low)
    (lt_of_lt_of_le room (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (JointMixedRegularTest.pos _).le le)))

theorem radius (sp : 0 < slope p q x) (far : Far p q j x i) (outer : Outer p q j x l) :
    slopeAbs p q x*gap p x ≤ fee p q x*dist x (p l) := by
  obtain ⟨a,ha,le⟩ := outer
  exact (mul_le_mul_of_nonneg_left (nearest p x i) (abs_nonneg _)).trans
    ((far a ha).1.trans (mul_le_mul_of_nonneg_left le (positive sp).le))

theorem small (off : ∀ i, x ≠ p i) (sp : 0 < slope p q x) (far : Far p q j x i)
    (outer : Outer p q j x l)
    (growth : |q l|^2 ≤ 2^b*slope p q x^2*gap p x*dist x (p l)^5)
    (room : Allow p q x b W) :
    share p q x l ≤ tol (W+1)*slope p q x/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have t := JointMixedRegularTest.pos (W+1)
  have a := (positive sp).trans (above sp room)
  have d := dist_pos.mpr (off l)
  rw [JointSignalSource.share,le_div_iff₀ hp]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ a
  have f := mul_le_mul_of_nonneg_left growth (show 0 ≤ slopeAbs p q x * (n:ℝ)^2 by positivity)
  have g := mul_le_mul_of_nonneg_left (radius sp far outer)
    (show 0 ≤ (n:ℝ)^2*2^b*slope p q x^2*dist x (p l)^5 by positivity)
  have c := mul_le_mul_of_nonneg_right (le_of_lt room)
    (show 0 ≤ slope p q x^2*dist x (p l)^6 by positivity)
  linarith only [f,g,c]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTwoShell
