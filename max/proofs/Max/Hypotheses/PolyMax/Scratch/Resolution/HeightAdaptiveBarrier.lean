import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePotential
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSectionRank

/-! # A sharp obstruction for the local moment and aggregate loss inequalities

The numerical hypotheses from three earlier steps alone cannot yield a bound
below 2^⌊n/2⌋, even with one common box, no individually charged labels and
a globally harmonic potential.

* The full signed-moment conclusion of HeightMomentIsolation.isolate holds
  with constant one, even as an operator acting on every monomial.
* BranchSectionRank.Reduced holds at width one. Every higher transverse
  monomial vanishes and both transverse derivatives have gain at least 3/4.
* The determinant loss bound of HeightCube.total holds on every subset, even
  with the 6n+12 allowance removed and h reduced to one.

The determinants in these tests are genuine spatial Jacobian determinants.
There is no representation by n point charges supplied here and no
identification of those determinants with the relative determinant of an
n-site array. The integer n indexes the permitted aggregate loss only.
A sharper count must use additional information beyond these hypotheses.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBarrier

open HeightAdaptiveNodes HeightAdaptiveProfile HeightAdaptiveField HeightAdaptivePotential
open BranchFlatCost BranchFlatMoment BranchSectionRank InnerProductSpace Finset

set_option autoImplicit false
noncomputable section

variable {n d : ℕ}

theorem reduced (d : ℕ) : Reduced (rows d) 1 := by
  intro a b
  refine ⟨0,by decide,0,by decide,(0:ℝ)^a * 0^b,?_⟩
  refine ((constant 0 (rows d)).mono (by norm_num : |(0:ℝ)| ≤ 1/2)).congr fun i => ?_
  rw [transverse i (by decide : (1:Fin 3) ≠ 0),transverse i (by decide : (2:Fin 3) ≠ 0)]
  ring

def jac (F : Space → Space) (x : Space) := (fderiv ℝ F x).det

theorem aggregate (hd : 0 < d) (room : d^2 ≤ 2^n) (t : Finset (Fin (d+1)))
    (k : Fin (d+1) → ℕ)
    (low : ∀ i ∈ t, (2:ℝ)^k i * |jac (force (sample d)) (rows d i)| ≤ 1) :
    ∑ i ∈ t, k i ≤ 2^HeightCube.scale n := by
  have each (i) (mem : i ∈ t) : k i ≤ 10*d + 1 := by
    have upper := low i mem
    rw [jac,HeightAdaptivePotential.determinant] at upper
    have lower := large hd i
    by_contra! bad
    have grow := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) bad
    have pos : 0 < |HeightAdaptiveProfile.determinant d i| :=
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one lower) (by positivity)
    exact (not_lt_of_ge (upper.trans lower)) (mul_lt_mul_of_pos_right grow pos)
  have card : t.card ≤ d+1 := by simpa using card_le_univ t
  apply (sum_le_sum each).trans
  rw [sum_const,smul_eq_mul]
  calc
    _ ≤ (d+1)*(10*d+1) := Nat.mul_le_mul_right _ card
    _ ≤ d^2*22 := by nlinarith
    _ ≤ 2^n*2^(4*Nat.clog 2 n+32) := by
      apply Nat.mul_le_mul room
      exact le_trans (by decide : 22 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [← pow_add,HeightCube.scale,Nat.add_assoc]

/-- Local data visible to interpolation and the aggregate height estimate.
The hypotheses are deliberately independent of a finite source formula. -/
structure Tests (n : ℕ) {m : ℕ} (v : Fin m → Space) (F : Space → Space) : Prop where
  potential : ∃ Φ : Space → ℝ, (∀ x, HarmonicAt Φ x) ∧ ∀ x, HasGradientAt Φ (F x) x
  distinct : Function.Injective v
  close : ∀ i, ‖v i‖ ≤ 1/4
  box : UnitBox v
  fit : Reduced v 1
  roots : ∀ i, F (v i) = 0
  transverse : ∀ i u j, j ≠ 0 → 3 * |u j| ≤ 4 * |fderiv ℝ F (v i) u j|
  regular : ∀ i, jac F (v i) ≠ 0
  atom : ∀ i, Cost v (fun j => if j = i then jac F (v i) else 0) 1
  isolate : ∀ u M, 0 ≤ M → Profile v u M → ∀ i, |u i| * |jac F (v i)| ≤ M
  total : ∀ (s : Finset (Fin m)) (k : Fin m → ℕ),
    (∀ i ∈ s, (2:ℝ)^k i * |jac F (v i)| ≤ 1) → ∑ i ∈ s, k i ≤ 2^HeightCube.scale n

theorem tests (hd : 0 < d) (room : d^2 ≤ 2^n) :
    Tests n (rows d) (force (sample d)) := by
  refine ⟨realize d,injected hd,radius hd,unit hd,reduced d,root,
    fun i v _ hj => gain hd i v hj,?_,?_,?_,aggregate hd room⟩
  · intro i nz
    rw [jac,HeightAdaptivePotential.determinant] at nz
    have h := large hd i
    rw [nz,abs_zero,mul_zero] at h
    norm_num at h
  · intro i
    rw [jac,HeightAdaptivePotential.determinant]
    exact cost hd i
  intro u M mp all i
  rw [jac,HeightAdaptivePotential.determinant]
  exact isolate hd mp all i

theorem obstruction (n : ℕ) :
    ∃ (v : Fin (2^(n/2)+1) → Space) (F : Space → Space), Tests n v F := by
  refine ⟨rows _,force (sample _),tests (by positivity) ?_⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem floor (n b : ℕ) (claim : ∀ (m : ℕ) (v : Fin m → Space) (F : Space → Space),
    Tests n v F → m ≤ b) : 2^(n/2) < b := by
  obtain ⟨v,F,h⟩ := obstruction n
  exact claim _ v F h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBarrier
