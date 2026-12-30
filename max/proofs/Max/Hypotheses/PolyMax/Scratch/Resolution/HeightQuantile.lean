import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCube
import Max.Hypotheses.PolyMax.Scratch.Resolution.BarrierGain
import Max.Hypotheses.PolyMax.Conditioned

/-! # A three-quarter exponent on one arithmetic sheet

Split any selection of regular roots at L+6n+19 bits of relative
derivative loss. The conditioned population costs O(n(L+n)³).
The rest costs at most h·2^(n+4⌈log₂ n⌉+32)/L. Taking L=2^r with
4r ≥ n+⌈log₂ h⌉ gives a bound of 2^(3r+4⌈log₂ n⌉+70) on this sheet.
Here h is a bit count, the entries of the array being bounded by 2^h.
The unconditional upper bound on the least candidate's h is too large
to make this subexponential.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile

open Electrostatics Conditioned LiftInteger Set

set_option autoImplicit false
noncomputable section

variable {n h L r : ℕ} {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ} {S : Set Space}

theorem unresolved (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges q) x)
    (miss : ∀ x ∈ S, ¬ SlopeResolved (sites a) (charges q) (L+6*n+19) x) :
    S.encard * L ≤ ((h * 2 ^ HeightCube.scale n : ℕ) : ℕ∞) := by
  let s : Sheet.Signs n := fun _ => true
  have eq : Sheet.charges (charges q) s = charges q := by
    ext
    simp [s, Sheet.charges, Sheet.polarity]
  have inj : Function.Injective (Prod.mk s : Space → HeightLabels.Label n) :=
    fun _ _ e => congrArg Prod.snd e
  rw [← inj.encard_image S]
  apply HeightCube.population H live
  · rintro _ ⟨x,hx,rfl⟩
    simp only [HeightLabels.Regular, eq]
    exact reg x hx
  rintro _ ⟨x,hx,rfl⟩
  simp only [HeightDistortion.magnitude, eq]
  apply le_of_not_gt
  intro high
  exact miss x hx (BarrierGain.resolved (L := L+6*n+12) (reg x hx).1
    (HeightFloor.active live) high.le)

theorem split (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges q) x) (L : ℕ) :
    S.encard * L ≤ ((constant * n * (L+6*n+20)^3 * L + h * 2 ^ HeightCube.scale n : ℕ) : ℕ∞) := by
  let T := {x | SlopeResolved (sites a) (charges q) (L+6*n+19) x}
  have lo := unresolved H live (S := S \ T) (L := L) (fun x hx => reg x hx.1)
    (fun _ hx => hx.2)
  have hi : T.encard ≤ ((constant * n * (L+6*n+20)^3 : ℕ) : ℕ∞) :=
    (Conditioned.encard (HeightFloor.active live) (sites a) _).trans
      (Nat.cast_le.mpr (budget_le _ _))
  have sub : S ⊆ T ∪ (S \ T) := fun x hx => (em (x ∈ T)).elim Or.inl (fun h => .inr ⟨hx,h⟩)
  refine (mul_le_mul_left ((encard_le_encard sub).trans (encard_union_le ..)) _).trans ?_
  rw [add_mul, Nat.cast_add, Nat.cast_mul _ L]
  exact add_le_add (mul_le_mul_left hi _) lo

theorem quantile (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges q) x) (pos : 0 < L) :
    S.encard ≤ ((constant * n * (L+6*n+20)^3 + h * 2 ^ HeightCube.scale n / L : ℕ) : ℕ∞) := by
  have fin := HeightTail.finite reg
  have bound := split H live reg L
  rw [fin.encard_eq_coe_toFinset_card, ← Nat.cast_mul, ENat.coe_le_coe] at bound
  rw [fin.encard_eq_coe_toFinset_card, ENat.coe_le_coe]
  rw [← Nat.sub_le_iff_le_add', Nat.le_div_iff_mul_le pos, Nat.sub_mul]
  omega

private theorem arithmetic (hn : 0 < n) (hr : n+Nat.clog 2 h ≤ 4*r) :
    constant * n * (2^r+6*n+20)^3 + h * 2 ^ HeightCube.scale n / 2^r ≤
      2^(3*r+4*Nat.clog 2 n+70) := by
  let u : ℕ := 2 ^ Nat.clog 2 n
  have un : n ≤ u := Nat.le_pow_clog (by decide) _
  have up : 0 < u := hn.trans_le un
  have c : constant * 27^3 ≤ 2^69 := by decide +kernel
  have first : constant * n * (2^r+6*n+20)^3 ≤ 2^(3*r+4*Nat.clog 2 n+69) := by
    have s : 2^r+6*n+20 ≤ 27*u*2^r := by
      nlinarith [Nat.two_pow_pos r]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ un) (Nat.pow_le_pow_left s 3)).trans ?_
    calc
      _ = constant * 27^3 * (u^4 * (2^r)^3) := by ring
      _ ≤ 2^69 * (u^4 * (2^r)^3) := Nat.mul_le_mul_right _ c
      _ = _ := by
        unfold u
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  have tail : h * 2 ^ HeightCube.scale n / 2^r ≤ 2^(3*r+4*Nat.clog 2 n+69) := by
    refine Nat.div_le_of_le_mul ?_
    refine (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) h)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold HeightCube.scale
    omega
  refine (Nat.add_le_add first tail).trans_eq ?_
  rw [← mul_two, ← pow_succ]

theorem count (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges q) x) (hr : n+Nat.clog 2 h ≤ 4*r) :
    S.encard ≤ (2:ℕ∞)^(3*r+4*Nat.clog 2 n+70) := by
  have hn := Nat.zero_lt_of_lt live.choose.isLt
  have bound := (quantile H live reg (Nat.two_pow_pos r)).trans (Nat.cast_le.mpr
    (arithmetic hn hr))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound

/-- Losses selected separately on a fixed sheet can be summed. -/
theorem losses (H : HeightData.Data a q h) (live : ∃ i, q i ≠ 0)
    {T : Finset Space} {k : Space → ℕ}
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (miss : ∀ x ∈ T, ¬ SlopeResolved (sites a) (charges q) (k x+6*n+19) x) :
    ∑ x ∈ T, k x ≤ h * 2 ^ HeightCube.scale n := by
  classical
  let s : Sheet.Signs n := fun _ => true
  have eq : Sheet.charges (charges q) s = charges q := by
    ext
    simp [s, Sheet.charges, Sheet.polarity]
  have inj : Function.Injective (Prod.mk s : Space → HeightLabels.Label n) :=
    fun _ _ e => congrArg Prod.snd e
  let U := T.image (Prod.mk s)
  have same : ∑ x ∈ T, k x = ∑ z ∈ U, k z.2 := by
    unfold U
    rw [Finset.sum_image inj.injOn]
  rw [same]
  apply HeightCube.total H live (k := fun z => k z.2)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    simp only [HeightLabels.Regular, eq]
    exact reg x hx
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  simp only [HeightDistortion.magnitude, eq]
  exact le_of_not_gt fun high => miss x hx
    (BarrierGain.resolved (L := k x+6*n+12) (reg x hx).1 (HeightFloor.active live) high.le)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile
