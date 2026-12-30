import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeak

/-! # The cost of the shifted comparison on any eligible surface

A smaller positive tolerance does not enter the price. Its
contribution at a weak point has already been absorbed using the
uniform joint floor. The signed models include the derivative and
all denominator tests of the rational observation argument.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPrice

open Electrostatics RayRationalFrame RayShiftPivot RayShiftGrid RayShiftModel JointWeak
open JointWeakFloor JointProbe RayAtlas RayIntegral RaySurface JointLimited
open Set MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S : Set Space} {τ : ℝ}

def budget (n d : ℕ) := 2^208*n^45*(d+1)^6

theorem degree_bound (pos : 0 < n) (d : ℕ) :
    n + degree n (d+3) ≤ 2^24*n^3*(d+1) := by
  have h : n+(d+3)+1 ≤ 6*n*(d+1) := by
    have l : d ≤ n*d := Nat.le_mul_of_pos_left d pos
    rw [mul_add,mul_one,mul_assoc]
    omega
  have f : n ≤ n^3*(d+1) := by
    refine le_trans (by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 3 from by decide)) ?_
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold RayShiftModel.degree
  refine (Nat.add_le_add f (Nat.mul_le_mul_left _ h)).trans ?_
  calc
    _ = (1+2^20*6) * n^3*(d+1) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem labels (pos : 0 < n) : Fintype.card (Key n) ≤ 2048*n^4 := by
  have l : 2*n+1 ≤ 3*n := by omega
  have r : 16*n^2+1 ≤ 17*n^2 := by nlinarith
  rw [choices]
  calc
    _ ≤ 36*n*(3*n)*(17*n^2) := by gcongr
    _ = (36*3*17)*n^4 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem price (pos : 0 < n) (d : ℕ) :
    JointTransfer.price n (degree n (d+3)) (Fintype.card (Key n)) (Fintype.card (Slot n)) ≤
      budget n d := by
  apply (JointPrices.model pos _ _ _).trans
  rw [probes]
  have k := labels pos
  have c : 3+8*n ≤ 16*n := by omega
  have r := degree_bound pos d
  calc
    _ ≤ 2^45*(2048*n^4)*(16*n)^2*n^21*(2^24*n^3*(d+1))^6 := by gcongr
    _ = (2^45*2048*16^2*2^144)*n^45*(d+1)^6 := by ring
    _ = _ := by unfold budget; norm_num

theorem over [NeZero n] (floor : Floor p q τ) (sub : S ⊆ Above p q) (A : Atlas S)
    (lim : Limited S n (degree n (d+3) + degree n (d+3))) (paid : S ⊆ weak p q τ d) :
    RayApart.charge p q S ≤ (budget n d : ℝ≥0∞) := by
  obtain ⟨M,low,models⟩ := RayShift.menu p q (d+3)
  have e := JointTransfer.over lim sub A M low (by positivity : (0:ℝ) < 1/2^(d+3)) (by
    intro x hx _
    obtain ⟨a,ha,hi⟩ := verify floor (paid hx)
    obtain ⟨E,fit,eq⟩ := models a x ha
    exact ⟨a,E,fit,by rwa [eq]⟩)
  exact e.trans (Nat.cast_le.mpr (price (NeZero.pos _) d))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakPrice
