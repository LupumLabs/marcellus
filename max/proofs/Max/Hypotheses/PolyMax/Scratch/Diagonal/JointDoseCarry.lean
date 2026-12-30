import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDosePower
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseTube

/-! # Visibility transfers to the other original root

In a common comparison ball control the normalization of the time
column as well as its determinant. The same axis is visible at
every spatial point in the ball at a cost of 26 bits.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCarry

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointWeakDeleteSpine JointMixedLinear JointMixedSliceMap JointMixedSliceGain
open JointMixedRegularTest JointOrderScale JointOrderSpread
open JointDosePower JointDoseSecant JointDoseTube
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q b Q : Fin n → ℝ}
  {x y : Space} {k : Axis}

theorem positive (off : ∀ i, x ≠ p i) (act : ∃ i, b i ≠ 0) :
    0 < magnitude p b x :=
  (mul_pos (gap_pos off) (slope_pos act off)).trans_le (le_max_left ..)

theorem nearby (off : ∀ i, x ≠ p i) (hy : y ∈ disk p x m) (b : Fin n → ℝ) :
    magnitude p b y ≤ 256 * magnitude p b x := by
  have st := step off hy b b
  have gp := gap_pos off
  have nn := slope_nonneg p b x
  have gy : gap p y ≤ 2 * gap p x := by
    obtain ⟨k,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k => dist x (p k)
    have e : gap p x = dist x (p k) := eq
    exact (nearest p y k).trans (by linarith [st.close,dist_triangle y x (p k),dist_comm x y])
  have lo : gap p x * slope p b x ≤ magnitude p b x := le_max_left ..
  have pos := (mul_nonneg gp.le nn).trans lo
  apply max_le
  · have le := mul_le_mul gy (st.nearby b) (slope_nonneg ..) (by positivity)
    linarith only [le,lo,pos]
  have drift := (norm_sub_norm_le ..).trans ((JointMixedImpulse.change st).trans
    (mul_le_mul_of_nonneg_left st.close (by positivity)))
  have hi : ‖field p b x‖ ≤ magnitude p b x := le_max_right ..
  linarith only [drift,lo,hi,pos]

theorem normalized (off : ∀ i, x ≠ p i) (live : ∃ i, q i ≠ 0)
    (act : ∃ i, (Q-q) i ≠ 0) (k : Axis) (c : ℝ) :
    c * slope p q x ^ 3 ≤ |minor p q Q k x| ↔
      c * slope p q x ^ 2 * magnitude p (Q-q) x ≤ |column p (Q-q) (J p q x) k x| := by
  have safe := safety off live act
  rw [minor,physical off,scaled,← read_eq,abs_mul,abs_of_pos safe.pos]
  change _ ≤ slope p q x / magnitude p (Q-q) x * |column p (Q-q) (J p q x) k x| ↔ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (positive off act),
    show c * slope p q x ^ 3 * magnitude p (Q-q) x =
      slope p q x * (c * slope p q x ^ 2 * magnitude p (Q-q) x) by ring,
    mul_le_mul_iff_right₀ (slope_pos live off)]

theorem visible (live : ∃ i, q i ≠ 0) (act : ∃ i, (Q-q) i ≠ 0)
    (hx : x ∈ zone p q Q k m) (hy : y ∈ disk p x m) :
    Visible p q Q k (m+26) y := by
  have st := step hx.1.1 hy q (Q-q)
  have lo := (normalized hx.1.1 live act k _).mp hx.2.le
  have ratio := relative live act hx (rows x q hy) hy
  have cmp : |column p (Q-q) (J p q x) k x| ≤ 2 * |column p (Q-q) (J p q y) k y| := by
    have e := abs_sub_abs_le_abs_sub (column p (Q-q) (J p q x) k x)
      (column p (Q-q) (J p q y) k y)
    rw [abs_sub_comm] at e
    linarith only [ratio,e,abs_nonneg (column p (Q-q) (J p q x) k x)]
  apply (normalized st.clear live act k _).mpr
  have nn := slope_nonneg p q x
  have pos := positive hx.1.1 act
  calc
    _ ≤ tol (m+26) * (8*slope p q x)^2 * (256*magnitude p (Q-q) x) := by
      have high := JointMixedRegularTest.pos (m+26)
      have good := positive st.clear act
      have low := slope_nonneg p q y
      gcongr
      · exact st.nearby q
      exact nearby hx.1.1 hy _
    _ = (tol (m+1) / 1024 * slope p q x^2 * magnitude p (Q-q) x) / 2 := by
      unfold tol
      rw [pow_add,pow_add]
      ring
    _ ≤ _ := by linarith only [lo,cmp]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointDoseCarry
