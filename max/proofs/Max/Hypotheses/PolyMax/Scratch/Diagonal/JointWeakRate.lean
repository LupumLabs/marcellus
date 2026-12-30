import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDebit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent

/-! # A single tolerance for the initial and the entry budgets

At depth 2^floor(L/2), all entries charge at most a polynomial
times 2^(3L) in total area. The resulting personal loss is at most
2^(5L) rows eventually. This is uniform over all samples and over
the positive tolerance supplied for each array before any bearings.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid JointWeak JointWeakFloor
open JointWeakEntry JointWeakDebit JointExponent JointBitBudget SignSpread
open Set MeasureTheory Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {T : Finset Space}

theorem labels (hn : 0 < n) : Fintype.card (Tag n) ≤ 2048*n^4 := by
  have e : Fintype.card (Tag n) =
      6*n*(n+6 + (16*n^2+1)*((3+3*(2*n))*2)) := by
    unfold Tag Chart JointWeakWall.Index JointConeFace.Face JointWeakWall.Row
    unfold Label RayShiftMoment.Row
    rw [← Nat.card_eq_fintype_card]
    have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    simp only [Nat.card_prod,Nat.card_sum,Nat.card_fin,hb,width]
    ring
  rw [e]
  have h : 16*n^2+1 ≤ 17*n^2 := by nlinarith
  have s : n+6 ≤ 7*n^3 := by
    have : n ≤ n^3 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 3 from by decide)
    omega
  have r : 3+3*(2*n) ≤ 9*n := by omega
  calc
    _ ≤ 6*n*(7*n^3 + (17*n^2)*(9*n*2)) := by gcongr
    _ = (6*(7+17*9*2))*n^4 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem polynomial (hn : 0 < n) (L : ℕ) :
    JointWeakArea.budget n (cut L) ≤ 2^225 * n^49 * 2^(3*L) := by
  have s : cut L+1 ≤ 2*cut L := by
    have := Nat.one_le_two_pow (n := L/2)
    unfold cut
    omega
  have k := labels hn
  have t : (cut L+1)^6 ≤ 2^6 * 2^(3*L) := by
    apply (Nat.pow_le_pow_left s 6).trans
    rw [mul_pow,cut,← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  unfold JointWeakArea.budget JointWeakPrice.budget
  calc
    _ ≤ 2048*n^4 * (2^208*n^45*(2^6 * 2^(3*L))) := by gcongr
    _ = _ := by ring

def Affordable (n L : ℕ) := 2^L * JointWeakArea.budget n (cut L) ≤ 2^(5*L)

theorem afford (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, Affordable n (bits n d) := by
  filter_upwards [Rate.poly (2^225) (64*d*32) 49 (by omega),eventually_gt_atTop 0]
    with n pay pos
  rw [← show bits n d = n/(64*d*32) from Nat.div_div_eq_div_mul ..] at pay
  apply (Nat.mul_le_mul_left _ (polynomial pos (bits n d))).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pay)).trans_eq
  rw [← pow_add,← pow_add,show bits n d + (bits n d + 3*bits n d) = 5*bits n d by omega]

theorem eighth (pos : 1 ≤ L) (many : 2^(8*L) ≤ T.card) : 8 * 2^(5*L) ≤ T.card := by
  rw [show 8 = 2^3 from rfl,← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3+5*L ≤ 8*L by omega)).trans many

variable [NeZero n]

theorem expenses (hn : 2 ≤ n) (floor : Floor p q τ) (pay : Affordable n L)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    starts p q τ (cut L) T = T ∧
      2^L * ∑ x ∈ T, volume (exposed p q τ (cut L) x) ≤ (2:ℝ≥0∞)^(5*L) := by
  refine ⟨Finset.filter_true_of_mem fun x hx => initial floor (reg _ hx).1 _,?_⟩
  apply (mul_le_mul_right (JointWeakArea.all hn floor _ reg) _).trans
  unfold Affordable at pay
  exact_mod_cast pay

theorem retain (hn : 2 ≤ n) (floor : Floor p q τ) (pay : Affordable n L)
    (reg : ∀ x ∈ T, Nondegenerate p q x) :
    let U := keep p q τ (cut L) L T
    U ⊆ T ∧ T.card ≤ 2^(5*L) + U.card ∧
      ∀ x ∈ U, x ∉ weak p q τ (cut L) ∧ safe p q τ (cut L) L x := by
  obtain ⟨e,h⟩ := expenses hn floor pay reg
  have s := compose (r := 0) (s := 2^(5*L)) (L := L) (T := T) (p := p) (q := q) (τ := τ)
    (d := cut L) (by simp [e]) (by rw [e]; exact_mod_cast h)
  simpa only [zero_add] using s

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakRate
