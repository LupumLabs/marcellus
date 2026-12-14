import Max.Arithmetic.DyadicDeletionDifference
import Max.Arithmetic.DyadicDeletionDifferenceCoefficients
import Max.Arithmetic.DyadicDeletionPeriodic
import Max.Arithmetic.DyadicDeletionShear

/-! Comparison at the nonzero branches excludes early vanishing of the
linear shears through depth fourteen. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Polynomial

set_option autoImplicit false

noncomputable section

variable {n k V : ℕ}

private theorem cofactor {a : ℤ} (D R : ℤ[X]) (ha : 8 ∣ a)
    (h : C (8 : ℤ) ∣ (X - C a) ^ n * D + X ^ n * R) :
    (8 : ℤ) ∣ D.coeff 1 + R.coeff 1 := by
  have hs : C (8 : ℤ) ∣ X ^ n - (X - C a) ^ n :=
    dvd_trans (show C (8 : ℤ) ∣ X - (X - C a) by simpa using map_dvd C ha)
      (sub_dvd_pow_sub_pow _ _ n)
  have ht : C (8 : ℤ) ∣ X ^ n * (D + R) := by
    convert dvd_add h (dvd_mul_of_dvd_left hs D) using 1
    ring
  rw [C_dvd_iff_dvd_coeff] at ht
  simpa only [coeff_X_pow_mul, coeff_add] using ht (1 + n)

/-- The cofactor information used to exclude early vanishing. The two
branches retain separate coefficient congruences below order n. -/
def BranchTest (n k V : ℕ) (D E : ℤ[X]) : Prop :=
  (8 : ℤ) ∣ E.coeff 1 - D.coeff 1 ∧
  (∀ j < n, (2 : ℤ) ^ V ∣ ((X - C 8) ^ n * D).coeff j ∧
    (j ≠ k → (2 : ℤ) ^ (V + 1) ∣ ((X - C 8) ^ n * D).coeff j)) ∧
  ∀ j < n, ∃ z : ℤ, ((X - C 80) ^ n * E).coeff j =
    2 ^ (V + 1) * (X ^ k : ℤ[X]).coeff j + 2 ^ (V + 2) * z

/-- The common value polynomial identifies the linear cofactors modulo eight.
Below order n the shear prescribes one nonzero coefficient in each branch. -/
private theorem branches (hv : 4 ≤ V) (b : ℤ)
    (hz : (delta n (2 ^ V) ^ k) (alpha n (2 ^ V) + b • beta n (2 ^ V)) = 0) :
    ∃ D E : ℤ[X], BranchTest n k V D E := by
  obtain ⟨A, B, P, D, E, ⟨R, rfl⟩, hd, he⟩ :=
    equations (h := 2 ^ V) (n := n) (k := k) 1 b (by simpa using hz)
  simp only [map_one, one_mul] at hd he
  refine ⟨D, E, ?_, ?_, ?_⟩
  · have hc : (8 : ℤ) ∣ 2 ^ V := pow_dvd_pow _ (show 3 ≤ V by omega)
    have hD := cofactor (n := n) D R (by decide : (8 : ℤ) ∣ 8) (by
      rw [← hd, sub_add_cancel]
      exact dvd_mul_of_dvd_left (map_dvd C hc) _)
    have hE := cofactor (n := n) E R (by decide : (8 : ℤ) ∣ 80) (by
      rw [← he, sub_add_cancel]
      exact dvd_add (dvd_mul_of_dvd_left (map_dvd C (dvd_mul_of_dvd_right hc _)) _)
        (dvd_mul_of_dvd_left (map_dvd C (dvd_pow hc (by decide : 2 ≠ 0))) _))
    omega
  · intro j hj
    rw [← hd, coeff_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero, coeff_C_mul]
    refine ⟨dvd_mul_right _ _, fun h => ?_⟩
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C_mul, pow_succ]
    exact ⟨-A.coeff j, by ring⟩
  intro j hj
  refine ⟨2 ^ (V - 2) * (C b * X ^ k - C 2 * B).coeff j - A.coeff j, ?_⟩
  rw [← he, coeff_sub, coeff_X_pow_mul', if_neg (by omega), coeff_add, coeff_C_mul,
    coeff_C_mul, coeff_sub, coeff_C_mul]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ V by omega)
  rw [Nat.add_sub_cancel_left]
  ring

private theorem low_coefficient (E : ℤ[X]) (hk : k + 2 ≤ n) :
    (256 : ℤ) ∣ ((X - C 80) ^ n * E).coeff k := by
  obtain ⟨r, hr⟩ := near_top 80 E (show k ≤ n by omega)
  rw [hr]
  have hd (i : ℕ) (hi : 2 ≤ i) : (256 : ℤ) ∣ (-80) ^ i :=
    dvd_trans (by decide : (256 : ℤ) ∣ (-80) ^ 2) (pow_dvd_pow _ hi)
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd _ (by omega)) _) _)
    (dvd_mul_of_dvd_left (hd _ (by omega)) _)

/-- The constant cofactor at 80 gains a factor of sixteen after multiplication
by n. The same holds after multiplication by the third binomial coefficient. -/
private theorem lower_coefficient (E : ℤ[X]) (hk : k + 3 ≤ n)
    (ht : (256 : ℤ) ∣ ((X - C 80) ^ n * E).coeff (n - 1)) :
    (65536 : ℤ) ∣ ((X - C 80) ^ n * E).coeff k := by
  obtain ⟨r, hr⟩ := near_top 80 E (show k ≤ n by omega)
  have hd (i : ℕ) (hi : 4 ≤ i) : (65536 : ℤ) ∣ (-80) ^ i :=
    dvd_trans (by decide : (65536 : ℤ) ∣ (-80) ^ 4) (pow_dvd_pow _ hi)
  rw [hr]
  refine dvd_add ?_ (dvd_mul_of_dvd_left (hd _ (by omega)) _)
  by_cases hl : k + 4 ≤ n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hd _ (by omega)) _) _
  obtain ⟨s, hs⟩ := near_top 80 E (show n - 1 ≤ n by omega)
  rw [hs, show n - (n - 1) = 1 by omega, Nat.choose_symm (by omega : 1 ≤ n),
    Nat.choose_one_right] at ht
  norm_num [mul_assoc] at ht
  obtain ⟨u, hu⟩ : (16 : ℤ) ∣ n * E.coeff 0 := by omega
  have hc := congrArg Nat.cast (α := ℕ) (β := ℤ) (Nat.add_one_mul_choose_eq (n - 1) 2)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hc
  norm_num at hc
  have h : 3 * ((n.choose 3 : ℤ) * E.coeff 0) = 16 * ((n - 1).choose 2 * u) := by
    linear_combination (↑((n - 1).choose 2) : ℤ) * hu - E.coeff 0 * hc
  rw [show n - k = 3 by omega, show k = n - 3 by omega,
    Nat.choose_symm (by omega : 3 ≤ n), mul_assoc]
  norm_num
  omega

theorem exclude_branches (hv : 4 ≤ V) (hV : V ≤ 14)
    (hk : k + 2 ≤ n) (he : Even n → k + 3 ≤ n) :
    ¬∃ D E, BranchTest n k V D E := by
  rintro ⟨D, E, hc, hD, hE⟩
  obtain ⟨z, hz⟩ := hE k (by omega)
  rw [coeff_X_pow_self, mul_one] at hz
  have hd : (2 : ℤ) ^ (V + 2) ∣ ((X - C 80) ^ n * E).coeff k := by
    by_cases hl : V ≤ 6
    · exact (pow_dvd_pow 2 (show V + 2 ≤ 8 by omega)).trans (low_coefficient E hk)
    obtain ⟨w, hw⟩ := hE (n - 1) (by omega)
    rw [coeff_X_pow, if_neg (by omega), mul_zero, zero_add] at hw
    have ht : (2 : ℤ) ^ (V + 2) ∣ ((X - C 80) ^ n * E).coeff (n - 1) := ⟨w, hw⟩
    by_cases hk₃ : k + 3 ≤ n
    · apply (pow_dvd_pow 2 (show V + 2 ≤ 16 by omega)).trans
      exact lower_coefficient E hk₃ ((pow_dvd_pow 2 (show 8 ≤ V + 2 by omega)).trans ht)
    have ho := Nat.not_even_iff_odd.mp (mt he hk₃)
    have hn : 3 ≤ n := by obtain ⟨m, hm⟩ := ho; omega
    rw [show k = n - 2 by omega]
    exact transfer_two hn ho hV D E hc ((hD _ (by omega)).2 (by omega))
      (hD _ (by omega)).1 ((hD _ (by omega)).2 (by omega)) ht
  rw [hz, dvd_add_left (dvd_mul_right _ _), pow_succ _ (V + 1)] at hd
  have : (2 : ℤ) ∣ 1 := by
    apply (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (V + 1) ≠ 0)).mp
    rwa [mul_one]
  omega

theorem difference_survives (hv : 4 ≤ V) (hV : V ≤ 14)
    (hk : k + 2 ≤ n) (he : Even n → k + 3 ≤ n) (b : ℤ) :
    (delta n (2 ^ V) ^ k) (alpha n (2 ^ V) + b • beta n (2 ^ V)) ≠ 0 :=
  fun hz => exclude_branches hv hV hk he (branches hv b hz)

/-- The second difference kills the quadratic iterate by the first degree
where the two branches could permit a vanished shear. -/
theorem difference_dominates (hn : 1 ≤ n) (hv : 4 ≤ V) (hV : V ≤ 14) :
    Dominates n (2 ^ V) := by
  intro k b hz
  by_cases hm : period V ∣ n
  · have hd : 2 ^ (V - 2) ∣ n :=
      (pow_dvd_pow 2 (show V - 2 ≤ 2 * V - 5 by omega)).trans hm
    have hl := periodic_length hn (by omega : 3 ≤ V) hd b
    have hk := (length_le_iff _ _ ⟨_, hz⟩ k).mpr hz
    exact zero_of_le (kill_beta n (2 ^ V)) (hl ▸ hk)
  apply (length_le_iff _ _ ⟨_, kill_beta n (2 ^ V)⟩ _).mp
  change q n (2 ^ V) ≤ k
  by_contra! hk
  obtain ⟨hl, he⟩ := q_drop hv hm
  exact difference_survives hv hV (n := n) (k := k) (by omega)
    (fun h => by have := he h; omega) b hz

theorem difference_cost (hn : 1 ≤ n) (hv : 4 ≤ V) (hV : V ≤ 14) :
    simplified n (2 ^ V) = coupled n (2 ^ V) :=
  shear_cost (difference_dominates hn hv hV)

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
