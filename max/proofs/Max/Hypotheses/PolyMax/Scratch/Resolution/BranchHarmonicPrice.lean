import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicCover
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile

/-! # Determinant losses against the two derivative tests

Every root with a qualifying centre and a common determinant lower
bound costs one slot in the coarse cover. The remaining roots have
small enough relative determinant for the existing aggregate bit
budget. Balancing these terms yields a half exponent.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPrice

open Electrostatics LiftInteger LiftProject BranchHarmonicCover Finset

set_option autoImplicit false
noncomputable section

variable {n h K r : ℕ} {a : Fin n → Fin 3 → ℤ} {u : Fin n → ℤ} {T : Finset Space}

theorem tail (data : HeightData.Data a u h) (live : ∃ i, u i ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges u) x)
    (low : ∀ x ∈ T, (2:ℝ)^(2^r+6*n+12) * |relative (sites a) (charges u) x| ≤ 1) :
    T.card ≤ h*2^HeightCube.scale n / 2^r := by
  let s := HeightMomentCover.positive n
  let Y := Prod.mk s '' (T : Set Space)
  have norm : ∀ z ∈ Y, HeightLabels.Regular a u z := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [HeightLabels.Regular,s,HeightMomentCover.same] using reg x hx
  have hit (z) (hz : z ∈ Y) : 2^(2^r+6*n+12) * HeightDistortion.magnitude a u z ≤ 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    simpa only [HeightDistortion.magnitude,s,HeightMomentCover.same] using low x hx
  have bound := HeightCube.population data live norm hit
  have inj : Function.Injective (Prod.mk s : Space → HeightLabels.Label n) :=
    fun _ _ eq => congrArg Prod.snd eq
  rw [show Y = _ from rfl,inj.encard_image,Set.encard_coe_eq_coe_finsetCard,
    ← Nat.cast_mul,ENat.coe_le_coe] at bound
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr bound

def cut (n K : ℕ) := (n+1)/2 - 3*K

def price (n h K : ℕ) := (n+1)/2 + 3*K + 4*Nat.clog 2 n + Nat.clog 2 h + 382

theorem cell_size (hn : 0 < n) (r : ℕ) :
    localBound n (2^r+6*n+12) ≤ 2^(r + Nat.clog 2 n + 8) := by
  have le := Nat.le_pow_clog (by decide : 1 < 2) n
  have pos := Nat.two_pow_pos r
  rw [pow_add,pow_add]
  unfold localBound
  nlinarith

theorem balance (hn : 0 < n) (cost : 6*K ≤ n) (h : ℕ) :
    2^HeightMomentRate.width n h (depth K) * localBound n (2^cut n K+6*n+12) +
      h*2^HeightCube.scale n / 2^cut n K ≤ 2^price n h K := by
  let e := (n+1)/2 + 3*K + 4*Nat.clog 2 n + Nat.clog 2 h + 381
  have first : 2^HeightMomentRate.width n h (depth K) * localBound n (2^cut n K+6*n+12) ≤
      2^e := by
    apply (Nat.mul_le_mul_left _ (cell_size hn _)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (by unfold HeightMomentRate.width depth cut e; omega)
  have second : h*2^HeightCube.scale n / 2^cut n K ≤ 2^e := by
    apply Nat.div_le_of_le_mul
    apply (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold e cut HeightCube.scale; omega)
  refine (Nat.add_le_add first second).trans_eq ?_
  rw [← mul_two,← pow_succ]
  rfl

variable [NeZero n]

theorem count (data : HeightData.Data a u h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges u i ≠ 0) (nz : (∑ i, charges u i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges u) x)
    (good : ∀ x ∈ T, Good (sites a) (charges u) K x) (cost : 6*K ≤ n) :
    T.card ≤ 2^price n h K := by
  classical
  let keep (x : Space) :=
    1 ≤ (2:ℝ)^(2^cut n K+6*n+12) * |relative (sites a) (charges u) x|
  have live : ∃ i, u i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  have high := BranchHarmonicCover.count data inj all nz (T := T.filter keep)
    (fun x hx => reg x (mem_filter.mp hx).1) (fun x hx => good x (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have low := tail data live (r := cut n K) (T := T.filter fun x => ¬ keep x)
    (fun x hx => reg x (mem_filter.mp hx).1) (fun _ hx => le_of_not_ge (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := T) keep]
  exact (Nat.add_le_add high low).trans (balance (NeZero.pos n) cost h)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchHarmonicPrice
