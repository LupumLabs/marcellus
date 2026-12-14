import Max.Fracture.FrozenPatchThreeDriveFamilies
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The rational image of the chosen nodal parameter interval -/

namespace Max.FrozenPatchThreeDrive.Nodal

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

private def homogeneous {R : Type*} [CommRing R] (num den u v : R) : R :=
  32 * den * u ^ 4 + 160 * den * u ^ 3 * v + 261 * den * u ^ 2 * v ^ 2 +
    (216 * num - 783 * den) * v ^ 4

private theorem num_eq_mul_den (r : ℚ) : (r.num : ℚ) = r * r.den :=
  (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp r.num_div_den

private theorem cleared {target t : ℚ} (h : targetAt t = target) :
    homogeneous target.num (target.den : ℤ) t.num t.den = 0 := by
  apply (Int.cast_injective (α := ℚ))
  unfold homogeneous
  push_cast
  rw [num_eq_mul_den target, num_eq_mul_den t]
  unfold targetAt at h
  linear_combination -216 * (target.den : ℚ) * (t.den : ℚ) ^ 4 * h

private theorem reduced_coprime (t : ℚ) : IsCoprime t.num (t.den : ℤ) := by
  exact Int.isCoprime_iff_nat_coprime.mpr t.reduced

/-- A root of the nodal heat polynomial has reduced denominator dividing its
leading coefficient after clearing the target's denominator. -/
theorem den_dvd_of_targetAt {target t : ℚ} (h : targetAt t = target) : t.den ∣ 32 * target.den := by
  let u := t.num
  let v : ℤ := t.den
  let d : ℤ := target.den
  let n := target.num
  have dv : v ∣ (32 * d) * u ^ 4 := by
    refine ⟨-(160 * d * u ^ 3 + 261 * d * u ^ 2 * v + (216 * n - 783 * d) * v ^ 3), ?_⟩
    have eq : homogeneous n d u v = 0 := cleared h
    unfold homogeneous at eq
    linear_combination eq
  have cop : IsCoprime v (u ^ 4) := (reduced_coprime t).symm.pow_right
  apply Int.natCast_dvd_natCast.mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using (cop.dvd_of_dvd_mul_right dv)

def InImage (target : ℚ) : Prop := ∃ t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7), targetAt t = target

/-- All possible parameters lie on the single grid with denominator
`32 * target.den`. -/
theorem inImage_iff_grid (target : ℚ) : InImage target ↔
    ∃ i ≤ 32 * target.den,
      let t := (i : ℚ) / ((32 * target.den : ℕ) : ℚ)
      t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7) ∧ targetAt t = target := by
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨k, hk⟩ := den_dvd_of_targetAt he
    let den := 32 * target.den
    let i := t.num.toNat * k
    have hn : 0 ≤ t.num := Rat.num_nonneg.mpr (by linarith only [ht.1])
    have nc : (t.num.toNat : ℚ) = (t.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    have hd : 0 < den := Nat.mul_pos (by decide) target.den_pos
    have hd' : (0 : ℚ) < den := by exact_mod_cast hd
    have hi : (i : ℚ) = t * den := by
      unfold i den
      rw [Nat.cast_mul, nc, num_eq_mul_den t, hk, Nat.cast_mul, mul_assoc]
    have hle : (i : ℚ) ≤ den := by
      rw [hi]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show t ≤ 1 by linarith only [ht.2]) hd'.le
    have heq : (i : ℚ) / (den : ℚ) = t := (div_eq_iff hd'.ne').mpr hi
    refine ⟨i, by exact_mod_cast hle, ?_⟩
    change (i : ℚ) / (den : ℚ) ∈ _ ∧ targetAt ((i : ℚ) / (den : ℚ)) = target
    rw [heq]
    exact ⟨ht, he⟩
  · rintro ⟨i, _, ht, he⟩
    exact ⟨(i : ℚ) / ((32 * target.den : ℕ) : ℚ), ht, he⟩

private def gridPoint (den i : ℕ) : ℚ := (i : ℚ) / (den : ℚ)

private theorem gridPoint_nonneg (den i : ℕ) : 0 ≤ gridPoint den i := by
  unfold gridPoint
  positivity

private theorem grid_strictAnti {den : ℕ} (hd : 0 < den) :
    StrictAnti (fun i => targetAt (gridPoint den i)) := by
  intro i j hij
  apply targetAt_strictAnti (gridPoint_nonneg den i) (gridPoint_nonneg den j)
  unfold gridPoint
  apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hd : (0 : ℚ) < den)).mpr
  exact_mod_cast hij

/-- Each probe discards the midpoint and keeps at most half of the current interval. -/
private def search (heatAt : ℕ → ℚ) (target : ℚ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, 0 => false
  | fuel + 1, start, count + 1 =>
    let half := (count + 1) / 2
    let mid := start + half
    let value := heatAt mid
    if value = target then true
    else if value < target then search heatAt target fuel start half
    else search heatAt target fuel (mid + 1) (count - half)

private theorem search_iff {heatAt : ℕ → ℚ} (anti : StrictAnti heatAt) (target : ℚ)
    (fuel start count : ℕ) (bound : count < 2 ^ fuel) :
    search heatAt target fuel start count = true ↔
      ∃ i, start ≤ i ∧ i < start + count ∧ heatAt i = target := by
  induction fuel generalizing start count with
  | zero =>
    have zero : count = 0 := by simpa using bound
    simp [search, zero]
    intro i hstart hstop
    omega
  | succ fuel ih =>
    cases count with
    | zero =>
      simp [search]
      intro i hstart hstop
      omega
    | succ count =>
      let half := (count + 1) / 2
      let mid := start + half
      have half_le : half ≤ count := by dsimp [half]; omega
      have left_bound : half < 2 ^ fuel := by
        have two : count + 1 < 2 ^ fuel * 2 := by simpa only [pow_succ] using bound
        dsimp [half]
        omega
      have right_bound : count - half < 2 ^ fuel := by
        have shrinks : count - half ≤ half := by dsimp [half]; omega
        exact shrinks.trans_lt left_bound
      change (if heatAt mid = target then true
        else if heatAt mid < target then search heatAt target fuel start half
        else search heatAt target fuel (mid + 1) (count - half)) = true ↔ _
      split_ifs with hit low
      · exact ⟨fun _ => ⟨mid, by dsimp [mid]; omega, by dsimp [mid]; omega, hit⟩, fun _ => rfl⟩
      · rw [ih start half left_bound]
        constructor
        · rintro ⟨i, hstart, hstop, hi⟩
          exact ⟨i, hstart, by omega, hi⟩
        · rintro ⟨i, hstart, _, hi⟩
          have hleft : i < mid := by
            by_contra! h
            exact (not_le_of_gt low) (hi ▸ anti.antitone h)
          exact ⟨i, hstart, hleft, hi⟩
      · rw [ih (mid + 1) (count - half) right_bound]
        have stop : mid + 1 + (count - half) = start + (count + 1) := by dsimp [mid]; omega
        rw [stop]
        have high : target < heatAt mid := lt_of_le_of_ne (le_of_not_gt low) (Ne.symm hit)
        constructor
        · rintro ⟨i, hstart, hstop, hi⟩
          exact ⟨i, by dsimp [mid] at hstart; omega, hstop, hi⟩
        · rintro ⟨i, _, hstop, hi⟩
          have hright : mid < i := by
            by_contra! h
            exact (not_le_of_gt high) (hi ▸ anti.antitone h)
          exact ⟨i, hright, hstop, hi⟩

private abbrev inHeatRange (target : ℚ) : Prop :=
  targetAt (5 / 7) ≤ target ∧ target ≤ targetAt (7 / 10)

private theorem heat_range_iff {t : ℚ} (ht : 0 ≤ t) :
    inHeatRange (targetAt t) ↔ t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7) := by
  have low : (7 / 10 : ℚ) ∈ Set.Ici 0 := by norm_num
  have high : (5 / 7 : ℚ) ∈ Set.Ici 0 := by norm_num
  simpa only [inHeatRange, targetAt_strictAnti.le_iff_ge high ht,
    targetAt_strictAnti.le_iff_ge ht low, Set.mem_Icc] using
      (and_comm : (t ≤ 5 / 7 ∧ 7 / 10 ≤ t) ↔ (7 / 10 ≤ t ∧ t ≤ 5 / 7))

/-- Reject outside the endpoint heats. Otherwise binary search the common grid
with at most `Nat.log2 (32 * target.den + 1) + 1` heat probes. -/
def checkTarget (target : ℚ) : Bool :=
  if inHeatRange target then
    let den := 32 * target.den
    search (fun i => targetAt (gridPoint den i)) target (Nat.log2 (den + 1) + 1) 0 (den + 1)
  else false

theorem checkTarget_iff (target : ℚ) : checkTarget target = true ↔ InImage target := by
  by_cases bounds : inHeatRange target
  · rw [checkTarget, if_pos bounds]
    let den := 32 * target.den
    have hd : 0 < den := Nat.mul_pos (by decide) target.den_pos
    have fuel_bound : den + 1 < 2 ^ (Nat.log2 (den + 1) + 1) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.lt_pow_succ_log_self (by decide) (den + 1)
    rw [search_iff (grid_strictAnti hd) target _ _ _ fuel_bound]
    constructor
    · rintro ⟨i, _, _, hi⟩
      change targetAt (gridPoint den i) = target at hi
      exact ⟨gridPoint den i, (heat_range_iff (gridPoint_nonneg den i)).mp (hi.symm ▸ bounds), hi⟩
    · intro h
      obtain ⟨i, hi, _, he⟩ := (inImage_iff_grid target).mp h
      exact ⟨i, Nat.zero_le i, by simpa [den] using Nat.lt_succ_of_le hi, he⟩
  · rw [checkTarget, if_neg bounds]
    constructor
    · simp
    · rintro ⟨t, ht, he⟩
      have ht₀ : 0 ≤ t := by linarith only [ht.1]
      exact (bounds (he ▸ (heat_range_iff ht₀).mpr ht)).elim

instance (target : ℚ) : Decidable (InImage target) :=
  decidable_of_iff _ (checkTarget_iff target)

theorem checkTarget_false_iff (target : ℚ) : checkTarget target = false ↔
    ∀ t ∈ Set.Icc (7 / 10 : ℚ) (5 / 7), targetAt t ≠ target := by
  rw [← Bool.not_eq_true, checkTarget_iff]
  simp [InImage]

theorem exists_checked_of_checkTarget {target : ℚ} (h : checkTarget target = true) :
    ∃ candidate : Fin 3 → Atom, check candidate target = true := by
  obtain ⟨t, ht, rfl⟩ := (checkTarget_iff target).mp h
  exact ⟨atoms t, checked_at ht⟩

private theorem ne_of_residues (target : ℚ) (p : ℕ) (hp : 1 < p)
    (residues : ∀ u v : ZMod p, homogeneous (target.num : ZMod p) (target.den : ZMod p) u v = 0 →
      u = 0 ∧ v = 0) (t : ℚ) : targetAt t ≠ target := by
  intro ht
  have rz : homogeneous (target.num : ZMod p) (target.den : ZMod p) (t.num : ZMod p) t.den = 0 := by
    have hz := congrArg (fun z : ℤ => (z : ZMod p)) (cleared ht)
    simpa only [homogeneous, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] using hz
  obtain ⟨u, v⟩ := residues _ _ rz
  have du := (ZMod.intCast_zmod_eq_zero_iff_dvd t.num p).mp u
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd (t.den : ℤ) p).mp (by simpa using v)
  obtain ⟨a, b, one⟩ := reduced_coprime t
  have d_one : (p : ℤ) ∣ 1 := one ▸
    dvd_add (dvd_mul_of_dvd_right du a) (dvd_mul_of_dvd_right dv b)
  exact hp.ne' (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp d_one))

/-- The nodal heat polynomial has no rational parameter at the lower test heat. -/
theorem targetAt_ne_nearLower (t : ℚ) : targetAt t ≠ 23271 / 10240 :=
  ne_of_residues _ 23 (by decide) (by decide +kernel) t

/-- The nodal heat polynomial has no rational parameter at the upper test heat. -/
theorem targetAt_ne_nearUpper (t : ℚ) : targetAt t ≠ 25838951 / 9216000 :=
  ne_of_residues _ 13 (by decide) (by decide +kernel) t

theorem checkTarget_nearLower : checkTarget (23271 / 10240) = false := by decide +kernel

theorem checkTarget_nearUpper : checkTarget (25838951 / 9216000) = false := by decide +kernel

theorem checkTarget_sample : checkTarget (6087341 / 2239488) = true := by decide +kernel

end Max.FrozenPatchThreeDrive.Nodal
