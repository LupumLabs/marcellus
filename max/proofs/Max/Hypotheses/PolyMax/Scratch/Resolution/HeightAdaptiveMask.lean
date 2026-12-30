import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePool
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusSplit

/-! # A shared physical secant with a fixed list of exceptions

Drop one list E of labels, unchanged across all rows and anchors.
Every entry of the remaining exact physical secant is a single
multiplier on the joint direct and reciprocal moments. The exceptional
entries are exactly a sum over E. No other label is paid individually.
For the full array the spatial Jacobian is recovered on the diagonal
and the determinant vanishes on distinct equilibrium pairs. The
exceptional sum is separate from the multiplier estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMask

open HeightLaurentCost HeightLaurentPoint HeightLaurentChord HeightLaurentMatrix
open HeightLaurentWeight Electrostatics Conditioned Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c : Space}
  {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {E : Finset (Fin n)}

def Guard (p : Fin n → Space) (c : Space) (U T : ℝ) (E : Finset (Fin n)) : Prop :=
  ∀ l ∉ E, dist c (p l) ≤ U/1024 ∨ 128*T ≤ dist c (p l)

def keep (E : Finset (Fin n)) (q : Fin n → ℝ) := HeightAnnulusSplit.outside E q

def fee (p : Fin n → Space) (q : Fin n → ℝ) (c x : Space) (U : ℝ) :=
  4096 * interior p q c U + 56 * slope p q x

theorem restore (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (U T : ℝ)
    (v : ι → Space) (z : ι → ℝ) (E : Finset (Fin n)) (b i : ι) (j k : Fin 3) :
    mat p q c U T v z b i j k =
      mat p (keep E q) c U T v z b i j k + ∑ l ∈ E, q l * transfer c (p l) U T v z b i j k := by
  let f (l) := q l * transfer c (p l) U T v z b i j k
  have eq : ∑ l, (if l ∈ E then f l else 0) = ∑ l ∈ E, f l := by
    rw [← sum_filter]
    simp
  rw [show (∑ l ∈ E, q l * transfer c (p l) U T v z b i j k) = _ from eq.symm]
  simp only [mat,Matrix.of_apply,← sum_add_distrib]
  exact sum_congr rfl fun l _ => by by_cases h : l ∈ E <;>
    simp [keep,HeightAnnulusSplit.outside,h,f]

variable [Fintype ι]

theorem entries (h : Cone v z U T) (clear : Guard p c U T E)
    (q : Fin n → ℝ) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => mat p (keep E q) c U T v z b i j k)
      (fee p (keep E q) c (point c T v b) U) := by
  let w := keep E q
  have one (l : Fin n) :
      Multiplier v z (fun i => w l * transfer c (p l) U T v z b i j k)
        (4096*innerWeight c (p l) U (w l) + 56*(|w l| / dist (point c T v b) (p l)^3)) := by
    by_cases m : l ∈ E
    · have eq : w l = 0 := if_pos m
      simpa [eq,innerWeight] using literal v z 0
    exact single h ((clear l m).resolve_left ·) b (w l) j k
  have all := collect one
  rw [sum_add_distrib,← mul_sum,← mul_sum] at all
  exact all

theorem unmasked (h : Cone v z U T) (clear : Clear p c U T)
    (q : Fin n → ℝ) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => mat p q c U T v z b i j k)
      (fee p q c (point c T v b) U) := by
  have all := collect fun l => single h (clear l) b (q l) j k
  rw [sum_add_distrib,← mul_sum,← mul_sum] at all
  exact all

theorem light (h : Cone v z U T) (clear : Clear p c U T)
    (low : interior p q c U ≤ 64 * exterior p q c U) (b : ι) (j k : Fin 3) :
    Multiplier v z (fun i => mat p q c U T v z b i j k)
      (2^22 * slope p q (point c T v b)) := by
  apply (unmasked h clear q b j k).mono
  have pos : 0 ≤ slope p q (point c T v b) := by unfold Conditioned.slope; positivity
  unfold fee
  linarith only [low,compare h clear q b,pos]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveMask
