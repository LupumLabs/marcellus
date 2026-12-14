import Navier.Semantics.UnitSign.OneCircle
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Leaf normalization (E3). The cleared leaf vector of `h : ℤ[X]` at formal degree `n` on the
dyadic cell `(D, a)` is the coefficient list of
`G(T) = ∑_{i ≤ n} h_i (a + (a + 1) T)^i (2^D (1 + T))^(n - i)`. For `natDegree h ≤ n` entry
`j` is `C(n, j) 2^(D n) b_j`, `b_j = restricted n h (a / 2^D) (1 / 2^D) j`
(`Normalization.cleared_eq`), the binomial multiple of the Bernstein coefficient of
`2^(D n) h((a + v) / 2^D)`, `v ∈ [0, 1]`.

At `T = -1` only `i = n` survives: `∑ (-1)^j c_j = (-1)^n h_n`, for every `n`. So every common
divisor `d` of the leaf vector divides `h_n`, on every cell; at the native degree (`h_n ≠ 0`)
dividing by it shrinks entries by `|d| ≤ |h_n|`, at most `⌈log2 |h_n|⌉` bits per entry. For
`natDegree h ≤ n`, `G(1) = ∑ c_j = 2^((D + 1) n) h(m)`, `m` the cell midpoint
(`Normalization.sum_cleared`); if also `h_n ≠ 0`, that is at the native degree, the divided
vector keeps an entry of size at least `2^((D + 1) n) |h(m)| / ((n + 1) |h_n|)` (`leaf_width`),
a lower bound that grows with `D` when `n ≥ 1` and `|h(m)|` stays bounded away from zero. The
inverse substitution gives `(-1)^n 2^(D n) h(X) = ∑ c_j (a - 2^D X)^j (2^D X - a - 1)^(n - j)`,
so a common divisor also divides `2^(D n) h_i` for every `i`; for primitive `h`, at the native
degree, it divides `2^(v2 h_n)`. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

namespace Normalization

/-- The cleared leaf polynomial `G`. -/
noncomputable def leafPoly (n D a : ℕ) (h : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (n + 1), C (h.coeff i) * (C (a : ℤ) + C ((a : ℤ) + 1) * X) ^ i *
    (C ((2 : ℤ) ^ D) * (1 + X)) ^ (n - i)

/-- Entry `j` of the cleared leaf vector. -/
noncomputable def cleared (n D a : ℕ) (h : ℤ[X]) (j : ℕ) : ℤ := (leafPoly n D a h).coeff j

theorem leafPoly_natDegree (n D a : ℕ) (h : ℤ[X]) : (leafPoly n D a h).natDegree ≤ n := by
  unfold leafPoly
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have h1 : (C (a : ℤ) + C ((a : ℤ) + 1) * X).natDegree ≤ 1 := by compute_degree
  have h2 : (C ((2 : ℤ) ^ D) * (1 + X)).natDegree ≤ 1 := by compute_degree
  have h3 : (C (h.coeff i) * (C (a : ℤ) + C ((a : ℤ) + 1) * X) ^ i).natDegree ≤ i :=
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i h1).trans (by omega))
  have h4 : ((C ((2 : ℤ) ^ D) * (1 + X)) ^ (n - i)).natDegree ≤ n - i :=
    (natDegree_pow_le_of_le (n - i) h2).trans (by omega)
  exact natDegree_mul_le.trans (by omega)

/-- `G` through the cast to `ℝ`, as a sum. -/
theorem leafPoly_eval_map (n D a : ℕ) (h : ℤ[X]) (T : ℝ) :
    ((leafPoly n D a h).map (Int.castRingHom ℝ)).eval T =
      ∑ i ∈ range (n + 1), (h.coeff i : ℝ) * (a + (a + 1) * T) ^ i *
        (2 ^ D * (1 + T)) ^ (n - i) := by
  rw [eval_map, leafPoly, eval₂_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X, eval₂_one, Int.coe_castRingHom,
    Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one]

/-- The value of `G` at `T = -1`. -/
theorem leafPoly_eval_neg_one (n D a : ℕ) (h : ℤ[X]) :
    (leafPoly n D a h).eval (-1) = (-1) ^ n * h.coeff n := by
  unfold leafPoly
  rw [eval_finsetSum, Finset.sum_eq_single n]
  · simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, Nat.sub_self, pow_zero, mul_one]
    ring
  · intro i hi hin
    have hi : i < n := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) hin
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, add_neg_cancel,
      mul_zero, zero_pow (Nat.sub_ne_zero_of_lt hi)]
  · intro hn
    exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Alternating sum of the cleared leaf vector: `∑ (-1)^j c_j = (-1)^n h_n`. -/
theorem alternating_sum (n D a : ℕ) (h : ℤ[X]) :
    ∑ j ∈ range (n + 1), (-1) ^ j * cleared n D a h j = (-1) ^ n * h.coeff n := by
  rw [← leafPoly_eval_neg_one, eval_eq_sum_range' (Nat.lt_succ_of_le (leafPoly_natDegree ..))]
  refine sum_congr rfl fun j _ => ?_
  rw [cleared, mul_comm]

/-- Every common divisor of the cleared leaf vector divides `h_n`. -/
theorem dvd_leading {n D a : ℕ} {h : ℤ[X]} {d : ℤ}
    (hd : ∀ j ≤ n, d ∣ cleared n D a h j) : d ∣ h.coeff n := by
  have hsum : d ∣ (-1) ^ n * h.coeff n := by
    rw [← alternating_sum]
    exact dvd_sum fun j hj => dvd_mul_of_dvd_right (hd j (Nat.le_of_lt_succ (mem_range.mp hj))) _
  have hu : IsUnit ((-1 : ℤ) ^ n) := (isUnit_neg_one (α := ℤ)).pow n
  exact (hu.dvd_mul_left).mp hsum

/-- The content of `h` divides every cleared entry. -/
theorem dvd_cleared_of_content {n D a : ℕ} {h : ℤ[X]} {d : ℤ} (hd : ∀ i, d ∣ h.coeff i)
    (j : ℕ) : d ∣ cleared n D a h j := by
  have hC : C d ∣ leafPoly n D a h := by
    unfold leafPoly
    refine dvd_sum fun i _ => ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (map_dvd C (hd i)) _) _
  exact (C_dvd_iff_dvd_coeff _ _).mp hC j

/-- `G` read through the cast to `ℝ`: for `T > 0`, `2^(D n) (1 + T)^n h(l + w T / (1 + T))`
with `l = a / 2^D`, `w = 1 / 2^D`. -/
theorem leafPoly_eval_real {n D a : ℕ} {h : ℤ[X]} (hn : h.natDegree ≤ n) {T : ℝ} (hT : 0 < T) :
    ((leafPoly n D a h).map (Int.castRingHom ℝ)).eval T =
      2 ^ (D * n) * ((1 + T) ^ n * (h.map (Int.castRingHom ℝ)).eval
        ((a : ℝ) / 2 ^ D + 1 / 2 ^ D * (T / (1 + T)))) := by
  have hn' : (h.map (Int.castRingHom ℝ)).natDegree ≤ n := (natDegree_map_le).trans hn
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn'), leafPoly_eval_map, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hT1 : (1 + T) ≠ 0 := by linarith
  have hs : (2 : ℝ) ^ D ≠ 0 := by positivity
  have hx : (a : ℝ) / 2 ^ D + 1 / 2 ^ D * (T / (1 + T)) =
      (a + (a + 1) * T) / (2 ^ D * (1 + T)) := by
    field_simp
    ring
  have hy : (2 : ℝ) ^ (D * n) * (1 + T) ^ n =
      (2 ^ D * (1 + T)) ^ i * (2 ^ D * (1 + T)) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi, mul_pow, pow_mul]
  rw [coeff_map, eq_intCast, hx, div_pow, ← mul_assoc, hy]
  field_simp

/-- Consistency with `restricted`: `c_j = C(n, j) 2^(D n) b_j`. -/
theorem cleared_eq {n D a : ℕ} {h : ℤ[X]} (hn : h.natDegree ≤ n) (j : Fin (n + 1)) :
    (cleared n D a h j : ℝ) = n.choose j * 2 ^ (D * n) *
      restricted n (h.map (Int.castRingHom ℝ)) ((a : ℝ) / 2 ^ D) (1 / 2 ^ D) j := by
  have hn' : (h.map (Int.castRingHom ℝ)).natDegree ≤ n := (natDegree_map_le).trans hn
  have hpos : (0 : ℝ) < 2 ^ (D * n) := by positivity
  have hray := OneCircle.ray_eq hn' (l := (a : ℝ) / 2 ^ D) (w := 1 / 2 ^ D)
    (G := C (1 / 2 ^ (D * n)) * (leafPoly n D a h).map (Int.castRingHom ℝ)) fun T hT => by
      rw [eval_mul, eval_C, leafPoly_eval_real hn hT]
      field_simp
  have hc := congrArg (fun q => q.coeff j) hray
  simp only [OneCircle.ray_coeff, coeff_C_mul, coeff_map, eq_intCast] at hc
  rw [cleared, mul_assoc, mul_comm (2 ^ (D * n) : ℝ), ← mul_assoc, hc]
  field_simp

/-- Inverse substitution: `(-1)^n 2^(D n) h(X) = ∑ c_j (a - 2^D X)^j (2^D X - a - 1)^(n - j)`. -/
theorem inverse_identity {n D a : ℕ} {h : ℤ[X]} (hn : h.natDegree ≤ n) :
    C ((-1) ^ n * 2 ^ (D * n)) * h = ∑ j ∈ range (n + 1), C (cleared n D a h j) *
      (C (a : ℤ) - C ((2 : ℤ) ^ D) * X) ^ j *
        (C ((2 : ℤ) ^ D) * X - C ((a : ℤ) + 1)) ^ (n - j) := by
  apply map_injective (Int.castRingHom ℝ) Int.cast_injective
  apply eq_of_infinite_eval_eq
  have hfin : {x : ℝ | (2 : ℝ) ^ D * x - (a + 1) = 0}.Finite := by
    refine Set.Subsingleton.finite fun x hx y hy => ?_
    simp only [Set.mem_setOf_eq] at hx hy
    have hs : (2 : ℝ) ^ D ≠ 0 := by positivity
    have := mul_left_cancel₀ hs (show (2 : ℝ) ^ D * x = 2 ^ D * y by linarith)
    exact this
  refine (Set.infinite_univ.sdiff hfin).mono fun x hx => ?_
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_setOf_eq, true_and] at hx
  simp only [Set.mem_setOf_eq]
  set s : ℝ := 2 ^ D with hs_def
  set u : ℝ := s * x - (a + 1) with hu_def
  have hs : s ≠ 0 := by positivity
  set T : ℝ := (a - s * x) / u with hT_def
  have hG : ((leafPoly n D a h).map (Int.castRingHom ℝ)).eval T =
      ∑ j ∈ range (n + 1), (cleared n D a h j : ℝ) * T ^ j := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_map_le).trans
      (leafPoly_natDegree n D a h)))]
    simp [cleared, coeff_map]
  -- the right side is `u^n G(T)`
  have hR : (∑ j ∈ range (n + 1), (cleared n D a h j : ℝ) * (a - s * x) ^ j * u ^ (n - j)) =
      u ^ n * ((leafPoly n D a h).map (Int.castRingHom ℝ)).eval T := by
    rw [hG, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hun : u ^ n = u ^ j * u ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [hT_def, div_pow, hun]
    field_simp
  -- and `u^n G(T) = (-1)^n s^n h(x)`
  have hL : u ^ n * ((leafPoly n D a h).map (Int.castRingHom ℝ)).eval T =
      (-1) ^ n * s ^ n * (h.map (Int.castRingHom ℝ)).eval x := by
    have hn' : (h.map (Int.castRingHom ℝ)).natDegree ≤ n := (natDegree_map_le).trans hn
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn'), leafPoly_eval_map, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have h1 : (a : ℝ) + (a + 1) * T = -(s * x) / u := by
      rw [hT_def]
      field_simp
      ring
    have h2 : (2 : ℝ) ^ D * (1 + T) = -s / u := by
      rw [← hs_def, hT_def]
      field_simp
      ring
    have hun : u ^ n = u ^ i * u ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    have hsn : s ^ n = s ^ i * s ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    have hm1 : (-1 : ℝ) ^ n = (-1) ^ i * (-1) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [coeff_map, eq_intCast, h1, h2, div_pow, div_pow, hun, hsn, hm1, neg_pow, neg_pow s,
      mul_pow]
    field_simp
  simp only [Polynomial.map_mul, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub,
    eval_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_natCast, Int.cast_add]
  rw [← hs_def]
  rw [show s * x - (a + 1) = u from rfl, hR, hL, hs_def, ← pow_mul]

/-- Every common divisor of the cleared leaf vector divides `2^(D n) h_i` for every `i`. -/
theorem dvd_scaled_coeff {n D a : ℕ} {h : ℤ[X]} (hn : h.natDegree ≤ n) {d : ℤ}
    (hd : ∀ j ≤ n, d ∣ cleared n D a h j) (i : ℕ) : d ∣ 2 ^ (D * n) * h.coeff i := by
  have hC : C d ∣ C ((-1) ^ n * 2 ^ (D * n)) * h := by
    rw [inverse_identity (a := a) hn]
    refine dvd_sum fun j hj => ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (map_dvd C (hd j (Nat.le_of_lt_succ (mem_range.mp hj)))) _) _
  have := (C_dvd_iff_dvd_coeff _ _).mp hC i
  rw [coeff_C_mul, mul_assoc] at this
  have hu : IsUnit ((-1 : ℤ) ^ n) := (isUnit_neg_one (α := ℤ)).pow n
  exact (hu.dvd_mul_left).mp this

/-- Sum of the cleared leaf vector: `∑ c_j = G(1) = 2^((D + 1) n) h((2a + 1) / 2^(D + 1))`, the
value at the cell midpoint. -/
theorem sum_cleared {n D a : ℕ} {h : ℤ[X]} (hn : h.natDegree ≤ n) :
    ((∑ j ∈ range (n + 1), cleared n D a h j : ℤ) : ℝ) =
      2 ^ ((D + 1) * n) * (h.map (Int.castRingHom ℝ)).eval ((2 * a + 1 : ℝ) / 2 ^ (D + 1)) := by
  have hn' : (h.map (Int.castRingHom ℝ)).natDegree ≤ n := (natDegree_map_le).trans hn
  have hG := leafPoly_eval_map n D a h 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_map_le).trans
    (leafPoly_natDegree n D a h)))] at hG
  push_cast
  simp only [coeff_map, eq_intCast, one_pow, mul_one] at hG
  simp only [cleared]
  rw [hG, eval_eq_sum_range' (Nat.lt_succ_of_le hn'), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hpow : (2 : ℝ) ^ ((D + 1) * n) = (2 ^ (D + 1)) ^ i * (2 ^ (D + 1)) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi, pow_mul]
  rw [coeff_map, eq_intCast, hpow, div_pow, pow_succ]
  field_simp
  ring

end Normalization

/-- E3, leading coefficient: every integer dividing the cleared leaf vector of `h` at formal
degree `n` on any dyadic cell divides `h_n`. -/
theorem leaf_dvd_leading {h : ℤ[X]} {n D a : ℕ} {d : ℤ}
    (hd : ∀ j ≤ n, d ∣ Normalization.cleared n D a h j) : d ∣ h.coeff n :=
  Normalization.dvd_leading hd

/-- E3, width: dividing by any common divisor leaves an entry of absolute value at least
`2^((D + 1) n) |h(mid)| / ((n + 1) |h_n|)`, `mid` the cell midpoint. -/
theorem leaf_width {h : ℤ[X]} {n D a : ℕ} (hn : h.natDegree ≤ n) (hlead : h.coeff n ≠ 0)
    {d : ℤ} (hd : ∀ j ≤ n, d ∣ Normalization.cleared n D a h j) :
    ∃ j ≤ n, (2 : ℝ) ^ ((D + 1) * n) *
        |(h.map (Int.castRingHom ℝ)).eval ((2 * a + 1 : ℝ) / 2 ^ (D + 1))| ≤
      (n + 1) * |(h.coeff n : ℝ)| * |((Normalization.cleared n D a h j / d : ℤ) : ℝ)| := by
  have hdn := Normalization.dvd_leading hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hlead (zero_dvd_iff.mp hdn)
  have hdle : |(d : ℝ)| ≤ |(h.coeff n : ℝ)| := by
    have := Int.natAbs_le_of_dvd_ne_zero hdn hlead
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  set S : ℝ := (2 : ℝ) ^ ((D + 1) * n) *
    |(h.map (Int.castRingHom ℝ)).eval ((2 * a + 1 : ℝ) / 2 ^ (D + 1))|
  have hS : S ≤ ∑ j ∈ range (n + 1), |(Normalization.cleared n D a h j : ℝ)| := by
    have := Normalization.sum_cleared (D := D) (a := a) hn
    simp only [S]
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((D + 1) * n)), ← abs_mul, ← this]
    push_cast
    exact abs_sum_le_sum_abs _ _
  have hne : (range (n + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨j, hj, hjle⟩ := exists_le_of_sum_le hne (f := fun _ => S / (n + 1))
    (g := fun j => |(Normalization.cleared n D a h j : ℝ)|) (by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
      exact hS)
  refine ⟨j, Nat.le_of_lt_succ (mem_range.mp hj), ?_⟩
  obtain ⟨q, hq⟩ := hd j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hqd : Normalization.cleared n D a h j / d = q := by
    rw [hq, Int.mul_ediv_cancel_left _ hd0]
  rw [hqd]
  rw [hq] at hjle
  push_cast at hjle
  rw [abs_mul] at hjle
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 : S ≤ (n + 1) * (|(d : ℝ)| * |(q : ℝ)|) := by
    rw [div_le_iff₀ hn1] at hjle
    linarith
  calc S ≤ (n + 1) * (|(d : ℝ)| * |(q : ℝ)|) := h1
    _ ≤ (n + 1) * (|(h.coeff n : ℝ)| * |(q : ℝ)|) := by gcongr
    _ = _ := by ring

/-- `3 X + 3` has odd leading coefficient and the common factor `3` on every leaf: primitivity
is needed in `leaf_unit_of_odd`. -/
theorem leaf_content_three (D a j : ℕ) :
    (3 : ℤ) ∣ Normalization.cleared 1 D a (C 3 * X + C 3) j :=
  Normalization.dvd_cleared_of_content (fun i => by
    rcases i with _ | _ | i <;> simp [coeff_X]) j

/-- E3, primitive `h`: a common divisor of a cleared leaf vector at the native degree divides
`2^(v2 h_n)`; dividing by the gcd removes at most `v2 h_n` bits. -/
theorem leaf_dvd_two_pow {h : ℤ[X]} (hprim : h.IsPrimitive) {D a : ℕ} {d : ℤ}
    (hd : ∀ j ≤ h.natDegree, d ∣ Normalization.cleared h.natDegree D a h j) :
    d ∣ 2 ^ padicValNat 2 h.leadingCoeff.natAbs := by
  have hc0 : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hprim.ne_zero
  have hlead : d ∣ h.leadingCoeff := Normalization.dvd_leading hd
  have hscaled := Normalization.dvd_scaled_coeff le_rfl hd
  set v := padicValNat 2 h.leadingCoeff.natAbs
  have hv : (2 : ℤ) ^ v ∣ h.leadingCoeff := by
    have : 2 ^ v ∣ h.leadingCoeff.natAbs := pow_padicValNat_dvd
    exact Int.natCast_dvd.mpr (by simpa using this)
  obtain ⟨m, hm⟩ := hv
  have hm2 : ¬ (2 : ℤ) ∣ m := by
    rintro ⟨k, rfl⟩
    have h2 : 2 ^ (v + 1) ∣ h.leadingCoeff.natAbs := by
      rw [hm]
      refine ⟨k.natAbs, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
      simp only [Int.reduceAbs, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hc0) h2
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hgd : (Int.gcd d m : ℤ) ∣ d := Int.gcd_dvd_left d m
    have hgm : (Int.gcd d m : ℤ) ∣ m := Int.gcd_dvd_right d m
    have hg2 : IsCoprime (2 : ℤ) (Int.gcd d m) :=
      (Int.prime_two.coprime_iff_not_dvd).mpr fun h2 => hm2 (h2.trans hgm)
    have hgpow : IsCoprime (Int.gcd d m : ℤ) (2 ^ (D * h.natDegree)) := hg2.symm.pow_right
    have hgh : ∀ i, (Int.gcd d m : ℤ) ∣ h.coeff i :=
      fun i => hgpow.dvd_of_dvd_mul_left (hgd.trans (hscaled i))
    have hu := hprim _ ((C_dvd_iff_dvd_coeff _ _).mpr hgh)
    rcases Int.isUnit_iff.mp hu with e | e <;> omega
  rw [hm] at hlead
  exact hcop.dvd_of_dvd_mul_right hlead

/-- Monic `h`: every cleared leaf vector at the native degree is primitive. -/
theorem leaf_unit_of_monic {h : ℤ[X]} (hm : h.Monic) {D a : ℕ} {d : ℤ}
    (hd : ∀ j ≤ h.natDegree, d ∣ Normalization.cleared h.natDegree D a h j) : IsUnit d := by
  have := Normalization.dvd_leading hd
  rw [coeff_natDegree, hm.leadingCoeff] at this
  exact isUnit_of_dvd_one this

/-- Primitive `h` with odd leading coefficient: every cleared leaf vector at the native degree is
primitive. Primitivity is needed: `3 X + 3` has the common factor `3` on every leaf
(`Normalization.dvd_cleared_of_content`). -/
theorem leaf_unit_of_odd {h : ℤ[X]} (hprim : h.IsPrimitive) (hodd : Odd h.leadingCoeff)
    {D a : ℕ} {d : ℤ}
    (hd : ∀ j ≤ h.natDegree, d ∣ Normalization.cleared h.natDegree D a h j) : IsUnit d := by
  have h2 := leaf_dvd_two_pow hprim hd
  have hv : padicValNat 2 h.leadingCoeff.natAbs = 0 := by
    refine padicValNat.eq_zero_of_not_dvd fun h2 => ?_
    have : (2 : ℤ) ∣ h.leadingCoeff := Int.natCast_dvd.mpr (by simpa using h2)
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)
  rw [hv, pow_zero] at h2
  exact isUnit_of_dvd_one h2

/-- The gcd of a finite family is `1` when every common divisor is a unit. -/
theorem gcd_eq_one_of_units {s : Finset ℕ} {f : ℕ → ℤ}
    (h : ∀ d : ℤ, (∀ j ∈ s, d ∣ f j) → IsUnit d) : s.gcd f = 1 := by
  have hu := h (s.gcd f) fun j hj => Finset.gcd_dvd hj
  rw [← Finset.normalize_gcd]
  exact normalize_eq_one.mpr hu

/-- E3 instance: for `X^m + (A X - 1)^2` with `m ≥ 3`, the gcd of the cleared leaf vector at the
native degree `m` is `1` on every dyadic cell. -/
theorem leaf_gcd_mignotte (A : ℤ) {m : ℕ} (hm : 3 ≤ m) (D a : ℕ) :
    (X ^ m + (C A * X - 1) ^ 2 : ℤ[X]).natDegree = m ∧
      (range (m + 1)).gcd (Normalization.cleared m D a (X ^ m + (C A * X - 1) ^ 2)) = 1 := by
  have hdeg2 : ((C A * X - 1) ^ 2 : ℤ[X]).natDegree < m := by
    have : ((C A * X - 1) ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree
    omega
  have hmonic : (X ^ m + (C A * X - 1) ^ 2 : ℤ[X]).Monic :=
    (monic_X_pow m).add_of_left (degree_lt_degree (by rwa [natDegree_X_pow]))
  have hnat : (X ^ m + (C A * X - 1) ^ 2 : ℤ[X]).natDegree = m := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  refine ⟨hnat, gcd_eq_one_of_units fun d hd => ?_⟩
  refine leaf_unit_of_monic hmonic (D := D) (a := a) fun j hj => ?_
  rw [hnat] at hj ⊢
  exact hd j (mem_range.mpr (Nat.lt_succ_of_le hj))

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.Normalization.alternating_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Normalization.alternating_sum

/-- info: 'Navier.Semantics.UnitSign.Normalization.cleared_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Normalization.cleared_eq

/-- info: 'Navier.Semantics.UnitSign.leaf_dvd_leading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_dvd_leading

/-- info: 'Navier.Semantics.UnitSign.leaf_dvd_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_dvd_two_pow

/-- info: 'Navier.Semantics.UnitSign.leaf_unit_of_monic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_unit_of_monic

/-- info: 'Navier.Semantics.UnitSign.leaf_unit_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_unit_of_odd

/-- info: 'Navier.Semantics.UnitSign.Normalization.sum_cleared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.Normalization.sum_cleared

/-- info: 'Navier.Semantics.UnitSign.leaf_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_width

/-- info: 'Navier.Semantics.UnitSign.leaf_content_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_content_three

/-- info: 'Navier.Semantics.UnitSign.leaf_gcd_mignotte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.leaf_gcd_mignotte
