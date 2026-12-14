import Navier.Analysis.ShearFourierConvection
import Navier.Analysis.ShearFourierResolvent

/-!
# A four-mode escape from every finite rectangular cutoff

The roll at (1,1) advects the streak at (0,n) into (1,n+1).
A streak cannot advect any streamwise-independent mode. The reflected
roll would require a partner with first coordinate two, which is absent.
Thus the ordered convolution has a single contribution at the escaping
frequency. The Leray projection leaves that streak unchanged.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- Vanishing outside the signed box with half-widths m and n. -/
def SupportedInBox {T : ℝ} (m n : ℤ) (x : Series T) : Prop :=
  ∀ k : K, m < |k.1| ∨ n < |k.2| → x k = 0

/-- Physical Fourier coefficients of the roll and streak, with both signs. -/
def escapeMode (n : ℤ) (k : K) : Vec :=
  if k = (1, 1) ∨ k = (-1, -1) then !₂[0, -1, 1] else
  if k = (0, n) ∨ k = (0, -n) then !₂[1, 0, 0] else 0

namespace Escape

private def modes (n : ℤ) : Finset K := {(1, 1), (-1, -1), (0, n), (0, -n)}

private theorem off (n : ℤ) (k : K) (hk : k ∉ modes n) : escapeMode n k = 0 := by
  simp [modes] at hk
  simp [escapeMode, hk]

private theorem real (n : ℤ) (k : K) : reflect (escapeMode n k) = escapeMode n (-k) := by
  have he : escapeMode n (-k) = escapeMode n k := by
    simp [escapeMode, neg_eq_iff_eq_neg, or_comm]
  rw [he]
  unfold escapeMode
  split_ifs <;> ext i <;> fin_cases i <;> simp [reflect_apply]

private theorem solenoidal {n : ℤ} (hn : 1 ≤ n) (k : K) :
    proj k (escapeMode n k) = escapeMode n k := by
  have h : n ≠ 0 := by omega
  unfold escapeMode
  split
  · rename_i hk
    rcases hk with rfl | rfl <;> apply proj_eq_self <;>
      norm_num [Prod.ext_iff, freq, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  split
  · rename_i hk
    rcases hk with rfl | rfl <;> apply proj_eq_self <;>
      simp [h, Prod.ext_iff, freq, PiLp.inner_apply, Fin.sum_univ_three]
  exact map_zero _

private def field (T : ℝ) (n : ℤ) : Series T :=
  seriesOf (fun k => ContinuousMap.const _ (wt k • escapeMode n k)) (by
    apply summable_of_ne_finset_zero (s := modes n)
    intro k hk
    simp [off n k hk])

private theorem field_coeff (T : ℝ) (n : ℤ) (k : K) (t : Icc (0 : ℝ) T) :
    coeff k (field T n) t = escapeMode n k := by
  change (wt k)⁻¹ • wt k • escapeMode n k = _
  exact inv_smul_smul₀ (wt_pos k).ne' _

private theorem field_mem (T : ℝ) {n : ℤ} (hn : 1 ≤ n) : field T n ∈ domain T := by
  apply domain_of_coeff
  · intro k t
    rw [field_coeff, field_coeff, real]
  · intro k t
    rw [field_coeff, solenoidal hn]

private theorem inside (T : ℝ) {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SupportedInBox m n (field T n) := by
  intro k hk
  have ho : k ∉ modes n := by
    simp [modes]
    constructor
    · rintro rfl; simp at hk; omega
    constructor
    · rintro rfl; simp at hk; omega
    constructor
    · rintro rfl; simp [abs_of_pos (by omega : 0 < n)] at hk; omega
    · rintro rfl; simp [abs_of_pos (by omega : 0 < n)] at hk; omega
  change ContinuousMap.const _ (wt k • escapeMode n k) = (0 : Path T)
  simp [off n k ho]

private theorem other_inputs (n : ℤ) (l : K) (hl : l ≠ (1, 1)) :
    Bmode l ((1, n + 1) - l) (escapeMode n l) (escapeMode n ((1, n + 1) - l)) = 0 := by
  by_cases hm : l = (-1, -1)
  · subst l
    have h : (1, n + 1) - (-1, -1) ∉ modes n := by
      norm_num [modes, Prod.ext_iff]
    rw [off _ _ h, map_zero]
  have hzero (m : K) : pair (freq m) (escapeMode n l) = 0 := by
    simp only [escapeMode, hl, hm, or_self, if_false]
    split <;> simp [freq, pair, Fin.sum_univ_three]
  rw [Bmode_apply, hzero, mul_zero, zero_smul]

private theorem source (T : ℝ) (n : ℤ) (t : Icc (0 : ℝ) T) :
    pressure (B (field T n) (field T n)) (1, n + 1) t = !₂[-Complex.I * n, 0, 0] := by
  rw [pressure_apply, B_apply]
  simp only [field_coeff]
  rw [tsum_eq_single (1, 1) (other_inputs n),
    show ((1, n + 1) : K) - (1, 1) = (0, n) by ext <;> simp, Bmode_apply]
  have he : (-Complex.I * pair (freq (0, n)) (escapeMode n (1, 1))) •
      escapeMode n (0, n) = !₂[-Complex.I * n, 0, 0] := by
    ext i
    fin_cases i <;> simp [escapeMode, pair, freq, Fin.sum_univ_three, Prod.ext_iff]
  rw [he]
  apply proj_eq_self
  · simp [Prod.ext_iff]
  simp [freq, PiLp.inner_apply, Fin.sum_univ_three]

end Escape

/-- No finite rectangular box containing the unit modes is invariant under
the projected quadratic source, even on time-independent real inputs. -/
theorem box_escape (T : ℝ) (hT : 0 ≤ T) (m n : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ x : Trajectory T, SupportedInBox m n x.val ∧
      (∀ k t, coeff k x.val t = escapeMode n k) ∧
      (∀ t, pressure (B x.val x.val) (1, n + 1) t = !₂[-Complex.I * n, 0, 0] ∧
        pressure (B x.val x.val) (-1, -(n + 1)) t = !₂[Complex.I * n, 0, 0]) ∧
      ¬ SupportedInBox m n (pressure (B x.val x.val)) := by
  let x : Trajectory T := ⟨Escape.field T n, Escape.field_mem T hn⟩
  have hp (t) : pressure (B x.val x.val) (1, n + 1) t = !₂[-Complex.I * n, 0, 0] :=
    Escape.source T n t
  refine ⟨x, Escape.inside T hm hn, Escape.field_coeff T n, ?_, ?_⟩
  · intro t
    refine ⟨hp t, ?_⟩
    have hx : Hermitian x.val := x.property.1
    have hs : Hermitian (pressure (B x.val x.val)) := (pressure_mem (hx.B hx)).1
    rw [show ((-1, -(n + 1)) : K) = -(1, n + 1) from rfl, ← hs, hp]
    ext i
    fin_cases i <;> simp [reflect_apply]
  intro h
  have ho := h (1, n + 1) (Or.inr (show n < |n + 1| from
    (show n < n + 1 by omega).trans_le (le_abs_self _)))
  have he := hp ⟨0, le_rfl, hT⟩
  rw [ho, ContinuousMap.zero_apply] at he
  have hz := congrArg (fun v : Vec => v 0) he
  have hn' : n ≠ 0 := by omega
  simp [hn'] at hz

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.box_escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.box_escape
