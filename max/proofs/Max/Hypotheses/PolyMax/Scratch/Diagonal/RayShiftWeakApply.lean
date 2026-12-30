import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakRows
import Max.Hypotheses.PolyMax.Conditioned.Barrier

/-! # A strict upper threshold on the whole equilibrium set

The tolerance precedes the array. Either endpoint may be nearer at
different roots. Both orientations use the same pair of charges.
The strict inequality is accompanied by a genuinely positive shifted
pivot at each cone for active injective arrays.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakApply

open Electrostatics Challenge.Record RayShiftWeakBalance RayShiftWeakRows RayRationalFrame
open Set Resolution.SplitScale
open Conditioned (slope)
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {ε δ τ : ℝ} {i j : Fin n} {z : Fin m → Space}

def Enough (n : ℕ) (δ ε : ℝ) :=
  0 < δ ∧ δ ≤ 1/2 ∧ 907875 * ((2*n+4:ℝ)*δ) < ε

theorem choice (n : ℕ) (he : 0 < ε) :
    ∃ d : ℝ, Enough n d ε := by
  have pos : 0 < (907875 * (2*n+4:ℝ)) := by positivity
  refine ⟨min (1/2) (ε / (907875 * (2*n+4:ℝ)) / 2),by positivity,min_le_left ..,?_⟩
  rw [← mul_assoc,← lt_div_iff₀' pos]
  exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))

theorem fixed (cut : Enough n δ ε) (root : Equilibrium p q x)
    (pair : Pair δ p q x i j) (tiny : RayShiftWeakBalance.Small δ q i j)
    (near : dist x (p i) ≤ dist x (p j)) :
    Tiny p q x (ε * (gap p x * slope p q x)) := by
  have ne : i ≠ j := by
    rintro rfl
    exact pair.opposite.not_ge (mul_self_nonneg _)
  have act : q i ≠ 0 := fun e => by simpa [e] using pair.opposite
  have sp := Conditioned.slope_pos ⟨i,act⟩ root.1
  apply RayShiftWeakRows.all root (add_eq q ne)
  have pay := RayShiftWeakEdge.relative cut.1 cut.2.1 pair tiny root near
  exact (mul_le_mul_of_nonneg_left pay (by norm_num : (0:ℝ) ≤ 907875)).trans_lt
    (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right cut.2.2 sp)

theorem whole (cut : Enough n δ ε) (h : Exhaustive δ τ p q i j z)
    (a : RayShiftWeakBalance.Small δ q i j) (b : RayShiftWeakBalance.Small δ q j i) :
    ∀ x, Equilibrium p q x → Tiny p q x (ε * (gap p x * slope p q x)) := by
  intro x root
  obtain ⟨k,rfl⟩ := h.all.ge (show x ∈ {y | Equilibrium p q y} from root)
  have pair := h.pairs k
  rcases le_total (dist (z k) (p i)) (dist (z k) (p j)) with d|d
  · exact fixed cut root pair a d
  exact fixed cut root ⟨by rw [mul_comm]; exact pair.opposite,pair.right,pair.left⟩ b d

theorem live (inj : Function.Injective p) (act : ∀ i, q i ≠ 0)
    (small : Tiny p q x (ε * (gap p x * slope p q x))) {f : Chart n} (fit : Fits p f x) :
    ∃ a, RayShiftPivot.Ready p q a x ∧ a.1 = f ∧
      RayShiftChoice.Chosen p f x (RayShiftPivot.shift a) ∧
      0 < RayShiftPivot.pivot p q a x ∧
      RayShiftPivot.pivot p q a x < ε * (gap p x * slope p q x) := by
  obtain ⟨a,h,e,s⟩ := RayShiftPivot.select fit (RayShiftPivot.injective inj ⟨f.1,act f.1⟩)
  exact ⟨a,h,e,s,h.pos,(le_abs_self _).trans_lt (shifted small a h.cone)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftWeakApply
