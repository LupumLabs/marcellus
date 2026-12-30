import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakFirst
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGain

/-! # Explicit target height in a regular inverse ball

Start at a regular zero with gain 2^L. On bearings of norm at most
2·2^M choose target height 2048 times the unsigned scale divided by
2^d. For d ≥ 2L+32+M the full target is smaller than every boundary
field, while the first coordinate times 2^d beats every fitted shifted
entry on the terminal slice. The estimate includes the continuous
shift interval and all coordinate anchors.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossScale

open Electrostatics Conditioned Resolution.SplitScale RayRationalFrame RayShiftPivot
open JointWeak JointWeakFloor

set_option autoImplicit false
noncomputable section

variable {n d L M : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {τ β : ℝ} {f : Chart n}

def size (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  gap p x * slope p q x

def heightAt (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (d : ℕ) :=
  2048 * size p q x / 2^d

theorem active (floor : Floor p q τ) : ∃ i, q i ≠ 0 := by
  obtain ⟨i,live⟩ := floor.live
  by_contra! vanish
  exact live (Finset.sum_eq_zero fun j _ => vanish j)

theorem pos (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) : 0 < size p q x :=
  mul_pos (gap_pos off) (slope_pos act off)

theorem positive (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (d : ℕ) :
    0 < heightAt p q x d :=
  div_pos (mul_pos (by norm_num) (pos act off)) (by positivity)

theorem nearby (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (close : dist x y ≤ reach p x L) :
    size p q y ≤ 6 * size p q x := by
  have near : dist x y ≤ 2 * reach p x L := by linarith [reach_pos off L]
  exact (mul_le_mul (gap_ratio off near (centre off L))
    (slope_ratio (q := q) off near (centre off L)) (slope_pos act (off_near off near)).le
      (mul_nonneg (by norm_num) (gap_pos off).le)).trans_eq (by unfold size; ring)

theorem price (act : ∃ i, q i ≠ 0) (fit : Fits p f y) (sm : RayShiftFrame.Small β)
    (r : Label n) : |entry p q f β r y| ≤ ‖field p q y‖ + 225 * size p q y := by
  cases r with
  | inl k =>
    have le := RayShiftSigned.fixed fit q k
    rw [RayShiftSigned.loss] at le
    have cmp : |field p q y k| ≤ ‖field p q y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (field p q y) k
    have sp := pos act (fun i => (dist_pos.mp (RayShiftNodes.rpos fit i)))
    rw [entry]
    rw [size] at sp ⊢
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp cmp).1,(abs_le.mp cmp).2,
      (abs_le.mp le).1,(abs_le.mp le).2,sp]
  | inr r =>
    rw [entry,size]
    linarith only [RayShiftTransport.absolute fit sm q r,norm_nonneg (field p q y)]

theorem short (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (hd : 2*L+32+M ≤ d)
    {c : Space} (small : ‖c‖ ≤ heightAt p q x d * (2 * 2^M)) :
    2 * 2^L * ‖c‖ < slope p q x * reach p x L := by
  have sp := pos act off
  have h := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ 2 * 2^L by positivity)
  refine h.trans_lt ?_
  have cap : (2:ℝ)^L * 2^L * 2^32 * 2^M ≤ 2^d := by
    rw [← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have cmp := mul_le_mul_of_nonneg_right cap sp.le
  unfold heightAt reach
  unfold size at sp cmp ⊢
  field_simp
  linarith only [cmp,mul_pos (show 0 < (2:ℝ)^L * 2^L * 2^M by positivity) sp]

theorem endpoint (act : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i) (tp : 0 < τ)
    (close : dist x y ≤ reach p x L) (low : ‖field p q y‖ ≤ size p q x)
    (level : field p q y 0 = heightAt p q x d) (fit : Fits p f y)
    (sm : RayShiftFrame.Small β) (r : Label n) :
    |entry p q f β r y| < threshold p q τ d f y := by
  have hi := nearby act off close
  have paid := mul_pos tp (RayRationalField.positive act fit.pos)
  refine (price act fit sm r).trans_lt ?_
  rw [threshold,level,heightAt,mul_div_cancel₀ _ (by positivity)]
  linarith only [paid,hi,low,pos act off]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftCrossScale
