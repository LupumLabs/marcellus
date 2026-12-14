import Max.Arithmetic.DyadicNormalization
import Max.Arithmetic.DyadicThresholdCertificates

/-!. Transport the normalized determinant bounds to arbitrary shared natural units. -/

namespace Max.Arithmetic.DyadicTransport

open InterpolationJetRank DyadicThresholdCertificates

set_option autoImplicit false

variable {ι : Type*} {K L : ℕ}

def entry (A B C x y z : ℕ) (r : Row K L) : ℤ :=
  (x : ℤ) ^ r.2.1.val * (y : ℤ) ^ r.1.val *
    ((A : ℤ) ^ x * (B : ℤ) ^ y * (C : ℤ) ^ z) ^ r.2.2.val

/-- Replacing one variable by a linear form preserves the complete polynomial row space. -/
private lemma linear_mem {R : Type*} [CommRing R] (S : Submodule R (ι → R))
    (u v X w : ι → R) (a b : R) (hu : ∀ j, u j = a * X j + b * v j)
    (h : ∀ p q : ℕ, p + q < K → (fun j => X j ^ p * v j ^ q * w j) ∈ S)
    (p q : ℕ) (hpq : p + q < K) : (fun j => u j ^ p * v j ^ q * w j) ∈ S := by
  have aux (i m n : ℕ) (hlt : i + m + n < K) :
      (fun j => u j ^ i * X j ^ m * v j ^ n * w j) ∈ S := by
    induction i generalizing m n with
    | zero => simpa using h m n (by omega)
    | succ i ih =>
      have hs := S.add_mem (S.smul_mem a (ih (m + 1) n (by omega)))
        (S.smul_mem b (ih m (n + 1) (by omega)))
      convert hs using 1
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ, hu]
      ring
  simpa using aux p 0 q (by omega)

private lemma inverse_mem {T a b : ℕ} (ha : Odd a)
    (S : Submodule (ZMod (2 ^ T)) (ι → ZMod (2 ^ T)))
    (u v X : ι → ℕ) (w : ι → ZMod (2 ^ T)) (hx : ∀ j, X j = a * u j + b * v j)
    (h : ∀ p q : ℕ, p + q < K →
      (fun j => (X j : ZMod (2 ^ T)) ^ p * (v j : ZMod (2 ^ T)) ^ q * w j) ∈ S)
    (p q : ℕ) (hpq : p + q < K) :
    (fun j => (u j : ZMod (2 ^ T)) ^ p * (v j : ZMod (2 ^ T)) ^ q * w j) ∈ S := by
  have unit := (ZMod.isUnit_iff_coprime a (2 ^ T)).mpr
    ((Nat.coprime_two_right.mpr ha).pow_right T)
  obtain ⟨d, hd⟩ := unit.exists_left_inv
  refine linear_mem S (fun j => u j) (fun j => v j) (fun j => X j) w d (-(d * b)) ?_ h p q hpq
  intro j
  rw [hx]
  push_cast
  rw [mul_add, ← mul_assoc, hd]
  ring

variable [Fintype ι] [DecidableEq ι]

private lemma det_zero_of_rows {R : Type*} [CommRing R] (M N : Matrix ι ι R)
    (hm : M.det = 0) (h : ∀ i, N i ∈ Submodule.span R (Set.range M)) : N.det = 0 := by
  choose f hf using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (h i)
  have he : Matrix.of f * M = N := by
    ext i j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      using congrFun (hf i) j
  rw [← he, Matrix.det_mul, hm, mul_zero]

/-- Divisibility of an integer determinant is vanishing after reduction of its entries. -/
theorem dvd_iff {T : ℕ} (M : Matrix ι ι ℤ) :
    (2 : ℤ) ^ T ∣ M.det ↔ ((Int.castRingHom (ZMod (2 ^ T))).mapMatrix M).det = 0 := by
  rw [← RingHom.map_det]
  change _ ↔ (M.det : ZMod (2 ^ T)) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]

/-- The same normalized slope and the same invertible variable change are used for all
columns. The row order can be any complete enumeration of the total-degree basis. -/
theorem transfer_at {V T P A B C : ℕ} (hv : 3 ≤ V) (hp : V ≤ P) (ht : T ≤ P)
    (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ V])
    (rows : ι → Row K L) (hr : Function.Bijective rows)
    (hclass : ∀ (d : Fin (V - 3 + 1)) (x y z : ι → ℕ),
      (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
        DyadicEvaluation.entry (slope (V - 3) d) (perturbation (V - 3))
          (x j) (y j) (z j) (rows i)).det)
    (x y z : ι → ℕ) :
    (2 : ℤ) ^ T ∣ (Matrix.of fun i j => entry A B C (x j) (y j) (z j) (rows i)).det := by
  -- Normalize at a precision supporting the perturbation, then reduce to the target.
  obtain ⟨g, a, b, c, d, e, hg, hab, he⟩ :=
    DyadicNormalization.normalize hv hp hA hB hC
  obtain ⟨s, hs⟩ : ∃ s : Fin (V - 3 + 1), slope (V - 3) s = (g : ℤ) := by
    rcases hg with rfl | ⟨s, hlt, rfl⟩
    · exact ⟨⟨V - 3, by omega⟩, by simp [slope]⟩
    · exact ⟨⟨s, by omega⟩, by simp [slope, hlt.ne]⟩
  let X := fun j => a * x j + b * y j
  let Y := if Odd a then y else x
  let Z := fun j => c * x j + d * y j + e * z j
  let M := Matrix.of fun i j => DyadicEvaluation.entry (slope (V - 3) s)
    (perturbation (V - 3)) (X j) (Y j) (Z j) (rows i)
  let S := Submodule.span (ZMod (2 ^ T)) (Set.range ((Int.castRingHom (ZMod (2 ^ T))).mapMatrix M))
  have hn := (dvd_iff (T := T) M).mp (hclass s X Y Z)
  rw [dvd_iff]
  apply det_zero_of_rows _ _ hn
  intro i
  let w := fun j => ((A : ZMod (2 ^ T)) ^ x j * (B : ZMod (2 ^ T)) ^ y j *
    (C : ZMod (2 ^ T)) ^ z j) ^ (rows i).2.2.val
  have normalized (p q : ℕ) (hpq : p + q < K) :
      (fun j => (X j : ZMod (2 ^ T)) ^ p * (Y j : ZMod (2 ^ T)) ^ q * w j) ∈ S := by
    obtain ⟨r, hr'⟩ := hr.2 (DyadicEvaluation.row p q (rows i).2.2.val ⟨hpq, (rows i).2.2.isLt⟩)
    apply Submodule.subset_span
    refine ⟨r, ?_⟩
    funext j
    change ((DyadicEvaluation.entry (slope (V - 3) s) (perturbation (V - 3)) (X j)
      (Y j) (Z j) (rows r) : ℤ) : ZMod (2 ^ T)) = _
    have eq := (he (x j) (y j) (z j)).of_dvd (pow_dvd_pow 2 ht)
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
    push_cast at h
    rw [hr', hs]
    simp only [DyadicEvaluation.entry, DyadicEvaluation.row, perturbation, w,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, h, X, Z]
  have hlt : (rows i).2.1.val + (rows i).1.val < K := by
    have := (rows i).2.1.isLt
    omega
  change (fun j => (entry A B C (x j) (y j) (z j) (rows i) : ZMod (2 ^ T))) ∈ S
  simp only [entry, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  by_cases ha : Odd a
  · simp only [Y, if_pos ha] at normalized
    exact inverse_mem (b := b) ha S x y X w (fun _ => rfl) normalized _ _ hlt
  · simp only [Y, if_neg ha] at normalized
    have hx (j) : X j = b * y j + a * x j := add_comm _ _
    rw [add_comm] at hlt
    simpa only [mul_comm (_ ^ (rows i).1.val) (_ ^ (rows i).2.1.val), w] using
      inverse_mem (hab.resolve_left ha) S y x X w hx normalized _ _ hlt

/-- Normalize directly at the target precision when it covers the perturbation. -/
theorem transfer {V T A B C : ℕ} (hv : 3 ≤ V) (ht : V ≤ T)
    (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ V])
    (rows : ι → Row K L) (hr : Function.Bijective rows)
    (hclass : ∀ (d : Fin (V - 3 + 1)) (x y z : ι → ℕ),
      (2 : ℤ) ^ T ∣ (Matrix.of fun i j =>
        DyadicEvaluation.entry (slope (V - 3) d) (perturbation (V - 3))
          (x j) (y j) (z j) (rows i)).det)
    (x y z : ι → ℕ) :
    (2 : ℤ) ^ T ∣ (Matrix.of fun i j => entry A B C (x j) (y j) (z j) (rows i)).det :=
  transfer_at hv ht le_rfl hA hB hC rows hr hclass x y z

theorem perturbation_mod {V : ℕ} (hv : 3 ≤ V) :
    (9 : ℕ) ^ (2 ^ (V - 3) : ℕ) ≡ 1 [MOD 2 ^ V] := by
  obtain ⟨t, ht⟩ := DyadicNormalization.generator_step (V - 3)
  rw [Nat.sub_add_cancel hv] at ht
  rw [ht, Nat.modEq_iff_dvd]
  refine ⟨-(2 * (t : ℤ) + 1), ?_⟩
  push_cast
  ring

theorem nine {A B C : ℕ} (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ 11])
    (rows : Fin 9 → Row 2 3) (hr : Function.Bijective rows) (x y z : Fin 9 → ℕ) :
    (2 : ℤ) ^ 45 ∣ (Matrix.of fun i j => entry A B C (x j) (y j) (z j) (rows i)).det :=
  transfer (V := 11) (T := 45) (by decide) (by decide) hA hB hC rows hr
    (fun d => DyadicThresholdCertificates.nine d rows hr) x y z

theorem eighteen {A B C : ℕ} (hA : A ≡ 1 [MOD 8]) (hB : B ≡ 1 [MOD 8]) (hC : C ≡ 1 [MOD 2 ^ 15])
    (rows : Fin 18 → Row 3 3) (hr : Function.Bijective rows) (x y z : Fin 18 → ℕ) :
    (2 : ℤ) ^ 127 ∣ (Matrix.of fun i j => entry A B C (x j) (y j) (z j) (rows i)).det :=
  transfer (V := 15) (T := 127) (by decide) (by decide) hA hB hC rows hr
    (fun d => DyadicThresholdCertificates.eighteen d rows hr) x y z

end Max.Arithmetic.DyadicTransport
