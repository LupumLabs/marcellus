import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-! Exact cancellation in the Hall-CT energy gate, after fixing a common rational scale. -/

namespace Mhd.Hall.ExactEnergyBalance

/-- Each signed contribution is a rational with a positive denominator. -/
structure Term where
  numerator : ℤ
  denominator : ℕ
  denominator_pos : 0 < denominator

def Term.value (term : Term) : ℚ := (term.numerator : ℚ) / term.denominator

private def scaledSum {ι : Type*} [Fintype ι] (terms : ι → Term) (scale : ℕ) : ℤ :=
  ∑ i, (terms i).numerator * (scale / (terms i).denominator : ℕ)

private theorem scaledSum_cast {ι : Type*} [Fintype ι] (terms : ι → Term) (scale : ℕ)
    (hscale : ∀ i, (terms i).denominator ∣ scale) :
    (scaledSum terms scale : ℚ) = (scale : ℚ) * ∑ i, (terms i).value := by
  simp only [scaledSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpos : ((terms i).denominator : ℚ) ≠ 0 := by
    exact_mod_cast (terms i).denominator_pos.ne'
  have hclear : ((scale / (terms i).denominator : ℕ) : ℚ) * (terms i).denominator = scale := by
    exact_mod_cast Nat.div_mul_cancel (hscale i)
  simp only [Term.value]
  field_simp
  rw [mul_assoc, hclear, mul_comm]

private theorem scaledSum_cast_mod {ι : Type*} [Fintype ι] (terms : ι → Term)
    (scale modulus : ℕ) (hscale : ∀ i, (terms i).denominator ∣ scale)
    (residue : ι → ZMod modulus)
    (hresidue : ∀ i, (terms i).denominator * residue i = (terms i).numerator) :
    (scaledSum terms scale : ZMod modulus) = (scale : ZMod modulus) * ∑ i, residue i := by
  simp only [scaledSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hclear : ((scale / (terms i).denominator : ℕ) : ZMod modulus) *
      (terms i).denominator = scale := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hscale i)]
  rw [← hresidue i, ← hclear]
  ac_rfl

private theorem eq_zero_of_residue_checks (moduli : List ℕ) (total : ℤ)
    (hcoprime : moduli.Pairwise Nat.Coprime) (hbound : total.natAbs < moduli.prod)
    (hzero : ∀ modulus ∈ moduli, (total : ZMod modulus) = 0) : total = 0 := by
  have hdvd (modulus : ℕ) (hm : modulus ∈ moduli) : modulus ∣ total.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hzero _ hm))
  have hmod : total.natAbs ≡ 0 [MOD moduli.prod] := by
    apply (Nat.modEq_list_prod_iff hcoprime).2
    intro i
    exact Nat.modEq_zero_iff_dvd.mpr (hdvd _ (List.get_mem _ _))
  exact Int.natAbs_eq_zero.mp (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hbound] using hmod)

/-- The magnitude bound is on the signed residual after scaling, so a narrow enclosure can
justify small moduli even when the separate contributions are large. -/
theorem sum_eq_zero_of_residue_checks {ι : Type*} [Fintype ι] (terms : ι → Term)
    (scale : ℕ) (moduli : List ℕ) (hpositive : 0 < scale)
    (hscale : ∀ i, (terms i).denominator ∣ scale)
    (hcoprime : moduli.Pairwise Nat.Coprime)
    (hbound : (scale : ℚ) * |∑ i, (terms i).value| < moduli.prod)
    (hzero : ∀ modulus ∈ moduli, ∃ residue : ι → ZMod modulus,
      (∀ i, (terms i).denominator * residue i = (terms i).numerator) ∧ ∑ i, residue i = 0) :
    ∑ i, (terms i).value = 0 := by
  have hcast := scaledSum_cast terms scale hscale
  have hnat : (scaledSum terms scale).natAbs < moduli.prod := by
    have hnonneg : 0 ≤ (scale : ℚ) := Nat.cast_nonneg _
    have h := congrArg abs hcast
    rw [abs_mul, abs_of_nonneg hnonneg] at h
    rw [← h] at hbound
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hbound
    exact Nat.cast_lt.mp hbound
  have hexact := eq_zero_of_residue_checks moduli (scaledSum terms scale) hcoprime hnat
    (fun modulus hm => by
      obtain ⟨residue, hresidue, hsum⟩ := hzero modulus hm
      rw [scaledSum_cast_mod terms scale modulus hscale residue hresidue, hsum, mul_zero])
  rw [hexact, Int.cast_zero] at hcast
  exact (mul_eq_zero.mp hcast.symm).resolve_left (by exact_mod_cast hpositive.ne')

/-- Coprimality with the scale lets an exactly balanced sum replay at this modulus. -/
theorem residue_check_of_sum_eq_zero {ι : Type*} [Fintype ι] (terms : ι → Term)
    (scale modulus : ℕ) (hscale : ∀ i, (terms i).denominator ∣ scale)
    (hcoprime : scale.Coprime modulus) (hzero : (∑ i, (terms i).value) = 0) :
    ∃ residue : ι → ZMod modulus,
      (∀ i, (terms i).denominator * residue i = (terms i).numerator) ∧ ∑ i, residue i = 0 := by
  let unit (i : ι) := ZMod.unitOfCoprime (terms i).denominator
    (Nat.Coprime.coprime_dvd_left (hscale i) hcoprime)
  let residue (i : ι) : ZMod modulus := ↑(unit i)⁻¹ * (terms i).numerator
  have hresidue (i : ι) : (terms i).denominator * residue i = (terms i).numerator := by
    have hunit : (↑(unit i) : ZMod modulus) = (terms i).denominator := ZMod.coe_unitOfCoprime _ _
    rw [← hunit]
    dsimp only [residue]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hscaled : scaledSum terms scale = 0 := by
    have h := scaledSum_cast terms scale hscale
    rw [hzero, mul_zero] at h
    exact_mod_cast h
  have h := scaledSum_cast_mod terms scale modulus hscale residue hresidue
  rw [hscaled, Int.cast_zero] at h
  refine ⟨residue, hresidue, ((ZMod.isUnit_iff_coprime scale modulus).mpr hcoprime).mul_left_cancel ?_⟩
  rw [h.symm, mul_zero]

/-- A complete tolerance test using independent summaries must preserve every work value.
For any collision, moving the other channel to the tolerance boundary distinguishes its inputs. -/
theorem work_summary_injective {α β : Type*} (work : ℕ → α) (dissipation : ℕ → β)
    (accept : α → β → Bool) (tolerance : ℕ)
    (spec : ∀ w d : ℕ, accept (work w) (dissipation d) = true ↔
      |(w : ℤ) - d| ≤ (tolerance : ℤ)) : Function.Injective work := by
  have separates (low high : ℕ) (hlt : low < high) : work low ≠ work high := by
    intro heq
    let against := high + tolerance
    have hhit : accept (work high) (dissipation against) = true := (spec high against).mpr (by
      rw [abs_le]
      dsimp [against]
      omega)
    rw [← heq] at hhit
    have hout := (abs_le.mp ((spec low against).mp hhit)).1
    dsimp [against] at hout
    omega
  intro x y heq
  exact le_antisymm (le_of_not_gt (fun h => separates y x h heq.symm))
    (le_of_not_gt (fun h => separates x y h heq))

/-- The same completeness requirement also makes the dissipation summary injective. -/
theorem dissipation_summary_injective {α β : Type*} (work : ℕ → α) (dissipation : ℕ → β)
    (accept : α → β → Bool) (tolerance : ℕ)
    (spec : ∀ w d : ℕ, accept (work w) (dissipation d) = true ↔
      |(w : ℤ) - d| ≤ (tolerance : ℤ)) : Function.Injective dissipation := by
  apply work_summary_injective dissipation work (fun d w => accept w d) tolerance
  intro d w
  rw [spec, abs_sub_comm]

/-- Two tails fit the same truncated work summary and error radius, but only one cancels
the fixed dissipation. The base uses the two-scale value from the Hall-CT review. -/
theorem two_scale_summary_collision :
    let a : ℕ := 2 ^ 100 + 2 ^ 48
    let base := 8 * a ^ 2
    let quantum := 2 ^ 98
    let work : ℕ := base + 8
    let otherWork : ℕ := base + 16
    work / quantum = otherWork / quantum ∧ work % quantum ≤ 16 ∧
      otherWork % quantum ≤ 16 ∧ (work : ℤ) - otherWork = -8 := by
  decide

/-- A residual at the product boundary can pass every residue check. -/
theorem residue_boundary_collision :
    ([5, 7] : List ℕ).Pairwise Nat.Coprime ∧
      (35 : ℤ).natAbs = ([5, 7] : List ℕ).prod ∧
      (35 : ZMod 5) = 0 ∧ (35 : ZMod 7) = 0 := by
  decide

/-- Counting noncoprime moduli by their product can accept a smaller nonzero residual. -/
theorem noncoprime_residue_collision :
    (12 : ℤ).natAbs < ([4, 6] : List ℕ).prod ∧ (12 : ZMod 4) = 0 ∧ (12 : ZMod 6) = 0 := by
  decide

/-- A modulus dividing a term's denominator can prevent replay even on a balanced sum,
as with `1/2 - 1/2` modulo two. -/
theorem denominator_collision : ¬ ∃ r : ZMod 2, 2 * r = 1 := by
  decide

end Mhd.Hall.ExactEnergyBalance
