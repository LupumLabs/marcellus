import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Separation and Zariski/Ray Obstruction (Benchmark B')

Mechanizes the parity positivity certificate and semialgebraic impossibility on
Benchmark B' (`R(u, v) = 2(10u - v)^2 - u^2 v^2`, `u = 3^(-a), v = 5^(-b)`):
strictly positive at all finite integer depths by one parity bit (`Odd (3^a)`),
strictly negative on `v = 10u`, excluding the dense family of preimage rays
`v/u = 10 * 5^j / 3^i`; combined with Zariski density of the orbit, no finite
union of equality-plus-open semialgebraic branches can be a safe inductive
invariant containing the orbit.
-/

namespace Max.Hypotheses.CoupledDynamics.ParityAndRayObstruction

open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-- Scalar amplitude `R(u, v) = 2(10u - v)^2 - u^2 v^2` of Benchmark B'. -/
def bprimeR (u v : ℝ) : ℝ := 2 * (10 * u - v) ^ 2 - u ^ 2 * v ^ 2

/-- Positive parity certificate for Benchmark B': `Odd (3^a)` forces
`(10 * 5^b - 3^a)^2 >= 1`, so `R(3^(-a), 5^(-b)) >= 3^(-2a) * 5^(-2b) > 0`
for all `a, b : ℕ`. -/
theorem bprime_all_depths_pos (a b : ℕ) :
    let u : ℝ := (3 : ℝ)⁻¹ ^ a
    let v : ℝ := (5 : ℝ)⁻¹ ^ b
    u ^ 2 * v ^ 2 ≤ bprimeR u v ∧ 0 < bprimeR u v := by
  intro u v
  have hodd : Odd ((3 : ℤ) ^ a) := (by decide : Odd (3 : ℤ)).pow
  have hne : (10 * (5 : ℤ) ^ b - (3 : ℤ) ^ a) ≠ 0 := by
    intro hzero
    have heven : Even ((3 : ℤ) ^ a) := by
      have : (3 : ℤ) ^ a = 10 * (5 : ℤ) ^ b := by linarith
      rw [this]
      exact ⟨5 * (5 : ℤ) ^ b, by ring⟩
    exact (Int.not_even_iff_odd.mpr hodd) heven
  have hsq_int : (1 : ℤ) ≤ (10 * (5 : ℤ) ^ b - (3 : ℤ) ^ a) ^ 2 := by
    have hpos : (0 : ℤ) < (10 * (5 : ℤ) ^ b - (3 : ℤ) ^ a) ^ 2 := sq_pos_of_ne_zero hne
    omega
  have hsq_real : (1 : ℝ) ≤ (10 * (5 : ℝ) ^ b - (3 : ℝ) ^ a) ^ 2 := by
    exact_mod_cast hsq_int
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ a := by positivity
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ b := by positivity
  have huv_pos : 0 < u ^ 2 * v ^ 2 := by positivity
  have hclear :
      bprimeR u v = u ^ 2 * v ^ 2 * (2 * (10 * (5 : ℝ) ^ b - (3 : ℝ) ^ a) ^ 2 - 1) := by
    unfold bprimeR
    dsimp only [u, v]
    have h3ne : ((3 : ℝ) ^ a) ≠ 0 := h3pos.ne'
    have h5ne : ((5 : ℝ) ^ b) ≠ 0 := h5pos.ne'
    rw [inv_pow, inv_pow]
    field_simp [h3ne, h5ne]
  have hlower : u ^ 2 * v ^ 2 ≤ bprimeR u v := by
    rw [hclear]
    nlinarith
  exact ⟨hlower, lt_of_lt_of_le huv_pos hlower⟩

/-- On the entire positive line `v = 10u`, `bprimeR` is strictly negative. -/
theorem bprime_negative_line {u : ℝ} (hu : 0 < u) :
    bprimeR u (10 * u) = -100 * u ^ 4 ∧ bprimeR u (10 * u) < 0 := by
  unfold bprimeR
  refine ⟨by ring, ?_⟩
  have : 0 < u ^ 4 := by positivity
  nlinarith

/-- Any invariant `E ⊆ ℝ × ℝ` avoiding `{R < 0}` and closed under both
`(u/3, v)` and `(u, v/5)` must avoid every preimage ray `v = 10 * 5^j / 3^i * u`. -/
theorem bprime_preimage_ray_exclusion {E : Set (ℝ × ℝ)}
    (hsafe : ∀ p ∈ E, 0 ≤ bprimeR p.1 p.2)
    (hF : ∀ u v, (u, v) ∈ E → (u / 3, v) ∈ E)
    (hJ : ∀ u v, (u, v) ∈ E → (u, v / 5) ∈ E)
    (i j : ℕ) {u : ℝ} (hu : 0 < u) :
    (u, 10 * (5 : ℝ) ^ j / (3 : ℝ) ^ i * u) ∉ E := by
  have hFpow : ∀ n u v, (u, v) ∈ E → (u / (3 : ℝ) ^ n, v) ∈ E := by
    intro n
    induction n with
    | zero => intro u v h; simpa using h
    | succ n ih =>
      intro u v h
      have h1 := hF _ _ (ih u v h)
      have heq : u / (3 : ℝ) ^ n / 3 = u / (3 : ℝ) ^ (n + 1) := by
        rw [div_div, pow_succ]
      rwa [← heq]
  have hJpow : ∀ m u v, (u, v) ∈ E → (u, v / (5 : ℝ) ^ m) ∈ E := by
    intro m
    induction m with
    | zero => intro u v h; simpa using h
    | succ m ih =>
      intro u v h
      have h1 := hJ _ _ (ih u v h)
      have heq : v / (5 : ℝ) ^ m / 5 = v / (5 : ℝ) ^ (m + 1) := by
        rw [div_div, pow_succ]
      rwa [← heq]
  intro hmem
  have h1 := hFpow i _ _ hmem
  have h2 := hJpow j _ _ h1
  have h5ne : ((5 : ℝ) ^ j) ≠ 0 := by positivity
  have h3ne : ((3 : ℝ) ^ i) ≠ 0 := by positivity
  have hsimp : 10 * (5 : ℝ) ^ j / (3 : ℝ) ^ i * u / (5 : ℝ) ^ j = 10 * (u / (3 : ℝ) ^ i) := by
    field_simp [h5ne, h3ne]
  rw [hsimp] at h2
  have hnonneg := hsafe _ h2
  have hneg := (bprime_negative_line (u := u / (3 : ℝ) ^ i) (by positivity)).2
  linarith

/-- Helper: a univariate real polynomial vanishing on all positive powers
`q^(n + 1)` (`0 < q < 1`) is identically zero. -/
private lemma poly_eq_zero_of_vanish_on_geom_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (P : Polynomial ℝ) (h : ∀ n : ℕ, P.eval (q ^ (n + 1)) = 0) : P = 0 := by
  have hinj : Function.Injective (fun n : ℕ => q ^ (n + 1)) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.succ_lt_succ hlt)) hab
    · exact ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.succ_lt_succ hgt)) hab.symm
  have hinf : (Set.range (fun n : ℕ => q ^ (n + 1))).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun n : ℕ => q ^ (n + 1)) ⊆ {x : ℝ | P.IsRoot x} := by
    rintro _ ⟨n, rfl⟩
    exact h n
  exact Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hsub)

/-- Zariski density of the B' orbit `{(3^(-a), 5^(-b)) : a, b >= 1}`: any
bivariate polynomial `P ∈ ℝ[X][Y]` vanishing on all `(3^(-a), 5^(-b))` (`a, b >= 1`)
is identically zero. -/
theorem bprime_orbit_zariski_dense (P : Polynomial (Polynomial ℝ))
    (h : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (P.eval (Polynomial.C ((3 : ℝ)⁻¹ ^ a))).eval ((5 : ℝ)⁻¹ ^ b) = 0) :
    P = 0 := by
  -- First show `P.eval (C (3^(-a))) = 0` for every `a >= 1` using `5^(-b)`.
  have hslice : ∀ a : ℕ, 1 ≤ a → P.eval (Polynomial.C ((3 : ℝ)⁻¹ ^ a)) = 0 := by
    intro a ha
    exact poly_eq_zero_of_vanish_on_geom_succ (q := (5 : ℝ)⁻¹) (by norm_num) (by norm_num) _
      fun n => h a (n + 1) ha (Nat.succ_le_succ (Nat.zero_le n))
  -- Every coefficient `j` of `P.eval (C u)` is a univariate polynomial `Rj` in `u`
  -- vanishing on `u = 3^(-a)` for all `a >= 1`.
  ext k j
  simp only [Polynomial.coeff_zero]
  let Rj : Polynomial ℝ := P.sum (fun i pi => Polynomial.monomial i (pi.coeff j))
  have hRj_eval : ∀ u : ℝ, Rj.eval u = (P.eval (Polynomial.C u)).coeff j := by
    intro u
    dsimp [Rj]
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, ← Polynomial.C_pow, Polynomial.coeff_mul_C]
  have hRj_zero : Rj = 0 := by
    refine poly_eq_zero_of_vanish_on_geom_succ (q := (3 : ℝ)⁻¹) (by norm_num) (by norm_num) Rj ?_
    intro n
    rw [hRj_eval, hslice (n + 1) (Nat.succ_le_succ (Nat.zero_le n)), Polynomial.coeff_zero]
  have hcoeff : Rj.coeff k = (P.coeff k).coeff j := by
    dsimp [Rj]
    rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
    by_cases hk : k ∈ P.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [Polynomial.coeff_monomial, hik]
      · intro hnot; exact absurd hk hnot
    · have hPk : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [hPk, Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [Polynomial.coeff_monomial, hik]
  rw [← hcoeff, hRj_zero, Polynomial.coeff_zero]

/-- Elementary divisibility fact: `3^q` is never a multiple of `5`. -/
private lemma pow3_mod5_ne_zero (q : ℕ) : (3 ^ q) % 5 ≠ 0 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ]
    omega

/-- `log 5 / log 3` is irrational: no positive natural `p` satisfies `p * log 5 = q * log 3`. -/
private lemma nat_mul_log5_ne_log3 {p q : ℕ} (hp : 0 < p) :
    (p : ℝ) * Real.log 5 ≠ (q : ℝ) * Real.log 3 := by
  intro heq
  have hexp : Real.exp ((p : ℝ) * Real.log 5) = Real.exp ((q : ℝ) * Real.log 3) :=
    congrArg Real.exp heq
  have h5 : Real.exp ((p : ℝ) * Real.log 5) = (5 : ℝ) ^ p := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h3 : Real.exp ((q : ℝ) * Real.log 3) = (3 : ℝ) ^ q := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h5, h3] at hexp
  have hnat : (5 : ℕ) ^ p = 3 ^ q := by exact_mod_cast hexp
  have h5mod : ((5 : ℕ) ^ p) % 5 = 0 := by
    cases p with
    | zero => omega
    | succ p' =>
      rw [pow_succ]
      omega
  rw [hnat] at h5mod
  exact pow3_mod5_ne_zero q h5mod

/-- Density of `{5^j / 3^i : i, j : ℕ}` in `(0, ∞)`. -/
theorem dense_pow5_div_pow3 {r1 r2 : ℝ} (hr1 : 0 < r1) (hr12 : r1 < r2) :
    ∃ i j : ℕ, r1 < (5 : ℝ) ^ j / (3 : ℝ) ^ i ∧ (5 : ℝ) ^ j / (3 : ℝ) ^ i < r2 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  set α : ℝ := Real.log 5 / Real.log 3
  have hα_pos : 0 < α := div_pos hlog5_pos hlog3_pos
  set L1 : ℝ := Real.log r1 / Real.log 3
  set L2 : ℝ := Real.log r2 / Real.log 3
  have hL12 : L1 < L2 := div_lt_div_of_pos_right (Real.log_lt_log hr1 hr12) hlog3_pos
  have hgap : 0 < L2 - L1 := sub_pos.mpr hL12
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (L2 - L1))
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hpos : (0 : ℝ) < 1 / (L2 - L1) := by positivity
    norm_num at hN
    linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinvN : (1 : ℝ) / (N : ℝ) < L2 - L1 := by
    rw [div_lt_iff₀ hN_real]
    have h1 := (div_lt_iff₀ hgap).mp hN
    linarith
  -- Map `k ∈ Fin (N + 1)` to its bucket `⌊N * fract (k * α)⌋ ∈ Fin N`.
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((k.val : ℝ) * α)), by
      have hf0 : 0 ≤ Int.fract ((k.val : ℝ) * α) := Int.fract_nonneg _
      have hf1 : Int.fract ((k.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul : (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hN_real.le hf0)).2 hmul⟩
  have hnot_inj : ¬ Function.Injective bucket := by
    intro hinj
    have hcard := Fintype.card_le_of_injective bucket hinj
    simp at hcard
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨k1, k2, hbuck, hne⟩ := hnot_inj
  have hlt_or : k1.val < k2.val ∨ k2.val < k1.val :=
    lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  -- WLOG `a < b` with the same bucket.
  have hex : ∃ a b : ℕ, a < b ∧
      |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| < 1 / (N : ℝ) := by
    have hclose : ∀ x y : Fin (N + 1), bucket x = bucket y →
        |Int.fract ((y.val : ℝ) * α) - Int.fract ((x.val : ℝ) * α)| < 1 / (N : ℝ) := by
      intro x y hxy
      have hfl : Nat.floor ((N : ℝ) * Int.fract ((x.val : ℝ) * α)) =
          Nat.floor ((N : ℝ) * Int.fract ((y.val : ℝ) * α)) := congrArg Fin.val hxy
      set m := Nat.floor ((N : ℝ) * Int.fract ((x.val : ℝ) * α))
      have hx_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((x.val : ℝ) * α) :=
        Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg _))
      have hx_hi : (N : ℝ) * Int.fract ((x.val : ℝ) * α) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hy_lo : (m : ℝ) ≤ (N : ℝ) * Int.fract ((y.val : ℝ) * α) := by
        rw [hfl]; exact Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg _))
      have hy_hi : (N : ℝ) * Int.fract ((y.val : ℝ) * α) < (m : ℝ) + 1 := by
        rw [hfl]; exact Nat.lt_floor_add_one _
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_right₀ hN_real]
        have hmul1 : -(1 / (N : ℝ)) * (N : ℝ) = -1 := by field_simp [hN_real.ne']
        nlinarith
      · rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hN_real]
        have hmul1 : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hN_real.ne']
        nlinarith
    rcases hlt_or with hlt | hlt
    · exact ⟨k1.val, k2.val, hlt, hclose k1 k2 hbuck⟩
    · exact ⟨k2.val, k1.val, hlt, hclose k2 k1 hbuck.symm⟩
  obtain ⟨a, b, hab, hdiff_lt⟩ := hex
  set d : ℕ := b - a
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
  have hba : (b : ℝ) - (a : ℝ) = (d : ℝ) := by
    have : a + d = b := Nat.add_sub_of_le hab.le
    have hcast : (a : ℝ) + (d : ℝ) = (b : ℝ) := by exact_mod_cast this
    linarith
  -- Since `a * α < b * α`, `⌊a * α⌋ ≤ ⌊b * α⌋`, so `m := ⌊b * α⌋ - ⌊a * α⌋` is a `ℕ`.
  have ha_nonneg : 0 ≤ (a : ℝ) * α := mul_nonneg (Nat.cast_nonneg a) hα_pos.le
  have hb_nonneg : 0 ≤ (b : ℝ) * α := mul_nonneg (Nat.cast_nonneg b) hα_pos.le
  have hfl_le : Nat.floor ((a : ℝ) * α) ≤ Nat.floor ((b : ℝ) * α) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab.le) hα_pos.le)
  set m : ℕ := Nat.floor ((b : ℝ) * α) - Nat.floor ((a : ℝ) * α)
  have hm_cast : (m : ℝ) = (Nat.floor ((b : ℝ) * α) : ℝ) - (Nat.floor ((a : ℝ) * α) : ℝ) := by
    have : Nat.floor ((a : ℝ) * α) + m = Nat.floor ((b : ℝ) * α) := Nat.add_sub_of_le hfl_le
    have hcast : (Nat.floor ((a : ℝ) * α) : ℝ) + (m : ℝ) = (Nat.floor ((b : ℝ) * α) : ℝ) := by
      exact_mod_cast this
    linarith
  have hfr_eq : Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α) = (d : ℝ) * α - (m : ℝ) := by
    rw [Int.fract, Int.fract,
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hb_nonneg,
        by exact_mod_cast Nat.lt_floor_add_one ((b : ℝ) * α)⟩,
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ha_nonneg,
        by exact_mod_cast Nat.lt_floor_add_one ((a : ℝ) * α)⟩]
    push_cast
    have hba_mul : (b : ℝ) * α - (a : ℝ) * α = (d : ℝ) * α := by rw [← sub_mul, hba]
    linarith [hba_mul, hm_cast]
  rw [hfr_eq] at hdiff_lt
  have hstep_ne : (d : ℝ) * α - (m : ℝ) ≠ 0 := by
    intro h0
    have heq : (d : ℝ) * Real.log 5 = (m : ℝ) * Real.log 3 := by
      have : (d : ℝ) * (Real.log 5 / Real.log 3) = (m : ℝ) := by linarith
      field_simp [hlog3_pos.ne'] at this
      linarith
    exact nat_mul_log5_ne_log3 hd_pos heq
  -- Helper converting `L1 < j * α - i < L2` into `r1 < 5^j / 3^i < r2`.
  have hfrom_log : ∀ i j : ℕ, L1 < (j : ℝ) * α - (i : ℝ) → (j : ℝ) * α - (i : ℝ) < L2 →
      r1 < (5 : ℝ) ^ j / (3 : ℝ) ^ i ∧ (5 : ℝ) ^ j / (3 : ℝ) ^ i < r2 := by
    intro i j hlo hhi
    have hmul_lo : Real.log r1 < (j : ℝ) * Real.log 5 - (i : ℝ) * Real.log 3 := by
      have h1 := (mul_lt_mul_iff_right₀ hlog3_pos).2 hlo
      dsimp [L1, α] at h1
      field_simp [hlog3_pos.ne'] at h1
      linarith
    have hmul_hi : (j : ℝ) * Real.log 5 - (i : ℝ) * Real.log 3 < Real.log r2 := by
      have h1 := (mul_lt_mul_iff_right₀ hlog3_pos).2 hhi
      dsimp [L2, α] at h1
      field_simp [hlog3_pos.ne'] at h1
      linarith
    have hexp_eq : Real.exp ((j : ℝ) * Real.log 5 - (i : ℝ) * Real.log 3) =
        (5 : ℝ) ^ j / (3 : ℝ) ^ i := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hr2_pos : 0 < r2 := lt_trans hr1 hr12
    constructor
    · rw [← Real.exp_log hr1, ← hexp_eq]
      exact Real.exp_lt_exp.mpr hmul_lo
    · rw [← Real.exp_log hr2_pos, ← hexp_eq]
      exact Real.exp_lt_exp.mpr hmul_hi
  rcases lt_or_gt_of_ne hstep_ne with hneg | hpos
  · -- Negative step: `-δ = (d * α - m) ∈ (-1/N, 0)`. Start above `L2` at `(0, J)` and step down!
    set δ : ℝ := (m : ℝ) - (d : ℝ) * α
    have hδ_pos : 0 < δ := by linarith
    have hδ_lt : δ < L2 - L1 := by
      have habs : δ < 1 / (N : ℝ) := by
        have h1 := (abs_lt.mp hdiff_lt).1
        linarith
      linarith
    obtain ⟨J, hJ⟩ := exists_nat_gt (max 0 (L2 / α))
    have hstart : L2 < (J : ℝ) * α := by
      have hJ1 : L2 / α < (J : ℝ) := lt_of_le_of_lt (le_max_right 0 _) hJ
      exact (div_lt_iff₀ hα_pos).mp hJ1
    set t : ℕ := Nat.floor (((J : ℝ) * α - L2) / δ) + 1
    have hdiv_nonneg : 0 ≤ ((J : ℝ) * α - L2) / δ := div_nonneg (by linarith) hδ_pos.le
    have ht_lo : ((J : ℝ) * α - L2) / δ < (t : ℝ) := by
      dsimp [t]
      push_cast
      exact Nat.lt_floor_add_one _
    have ht_hi : (t : ℝ) ≤ ((J : ℝ) * α - L2) / δ + 1 := by
      dsimp [t]
      push_cast
      linarith [Nat.floor_le hdiv_nonneg]
    have hhi : ((J + t * d : ℕ) : ℝ) * α - ((t * m : ℕ) : ℝ) < L2 := by
      push_cast
      have h1 : (J : ℝ) * α - L2 < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht_lo
      dsimp [δ] at h1
      linarith
    have hlo : L1 < ((J + t * d : ℕ) : ℝ) * α - ((t * m : ℕ) : ℝ) := by
      push_cast
      have h1 : (t : ℝ) * δ ≤ (J : ℝ) * α - L2 + δ := by
        have := mul_le_mul_of_nonneg_right ht_hi hδ_pos.le
        rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at this
        exact this
      dsimp [δ] at h1 hδ_lt
      linarith
    exact ⟨t * m, J + t * d, hfrom_log (t * m) (J + t * d) hlo hhi⟩
  · -- Positive step: `δ = (d * α - m) ∈ (0, 1/N)`. Start below `L1` at `(I, 0)` and step up!
    set δ : ℝ := (d : ℝ) * α - (m : ℝ)
    have hδ_pos : 0 < δ := hpos
    have hδ_lt : δ < L2 - L1 := by
      have habs : δ < 1 / (N : ℝ) := (abs_lt.mp hdiff_lt).2
      linarith
    obtain ⟨I, hI⟩ := exists_nat_gt (max 0 (-L1))
    have hstart : -(I : ℝ) < L1 := by
      have hI1 : -L1 < (I : ℝ) := lt_of_le_of_lt (le_max_right 0 _) hI
      linarith
    set t : ℕ := Nat.floor ((L1 + (I : ℝ)) / δ) + 1
    have hdiv_nonneg : 0 ≤ (L1 + (I : ℝ)) / δ := div_nonneg (by linarith) hδ_pos.le
    have ht_lo : (L1 + (I : ℝ)) / δ < (t : ℝ) := by
      dsimp [t]
      push_cast
      exact Nat.lt_floor_add_one _
    have ht_hi : (t : ℝ) ≤ (L1 + (I : ℝ)) / δ + 1 := by
      dsimp [t]
      push_cast
      linarith [Nat.floor_le hdiv_nonneg]
    have hlo : L1 < ((t * d : ℕ) : ℝ) * α - ((I + t * m : ℕ) : ℝ) := by
      push_cast
      have h1 : L1 + (I : ℝ) < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht_lo
      dsimp [δ] at h1
      linarith
    have hhi : ((t * d : ℕ) : ℝ) * α - ((I + t * m : ℕ) : ℝ) < L2 := by
      push_cast
      have h1 : (t : ℝ) * δ ≤ L1 + (I : ℝ) + δ := by
        have := mul_le_mul_of_nonneg_right ht_hi hδ_pos.le
        rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at this
        exact this
      dsimp [δ] at h1 hδ_lt
      linarith
    exact ⟨I + t * m, t * d, hfrom_log (I + t * m) (t * d) hlo hhi⟩

/-- No safe invariant `E` for Benchmark B' can contain any open subset `U` that
meets the strictly positive quadrant `{(u, v) | 0 < u ∧ 0 < v}`. -/
theorem bprime_no_open_quadrant_invariant {E U : Set (ℝ × ℝ)}
    (hsafe : ∀ p ∈ E, 0 ≤ bprimeR p.1 p.2)
    (hF : ∀ u v, (u, v) ∈ E → (u / 3, v) ∈ E)
    (hJ : ∀ u v, (u, v) ∈ E → (u, v / 5) ∈ E)
    (hU_open : IsOpen U) (hU_sub : U ⊆ E)
    {p : ℝ × ℝ} (hp : p ∈ U) (hu : 0 < p.1) (hv : 0 < p.2) : False := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open p hp
  set ε : ℝ := min (δ / 2) (p.2 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_v : ε < p.2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr1_pos : 0 < (p.2 - ε) / (10 * p.1) := div_pos (by linarith) (by positivity)
  have hr12 : (p.2 - ε) / (10 * p.1) < (p.2 + ε) / (10 * p.1) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨i, j, hlo, hhi⟩ := dense_pow5_div_pow3 hr1_pos hr12
  set v' : ℝ := 10 * (5 : ℝ) ^ j / (3 : ℝ) ^ i * p.1
  have hv'_eq : v' = (10 * p.1) * ((5 : ℝ) ^ j / (3 : ℝ) ^ i) := by dsimp [v']; ring
  have h10u_pos : 0 < 10 * p.1 := by positivity
  have hv'_lo : p.2 - ε < v' := by
    rw [hv'_eq]
    have := (div_lt_iff₀ h10u_pos).mp hlo
    linarith
  have hv'_hi : v' < p.2 + ε := by
    rw [hv'_eq]
    have := (lt_div_iff₀ h10u_pos).mp hhi
    linarith
  have hdist : dist (p.1, v') p < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    have habs : |v' - p.2| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact max_lt hδ_pos (lt_trans habs hε_lt_δ)
  have hmem : (p.1, v') ∈ E := hU_sub (hball hdist)
  exact bprime_preimage_ray_exclusion hsafe hF hJ i j hu hmem

/-- Complete H2B semialgebraic contradiction: no finite union of equality-plus-open
semialgebraic branches `⋃ r, ({p | P_r(p) = 0} ∩ U_r)` (with `U_r` open) can be a
safe inductive invariant for Benchmark B' containing the orbit `{(3^(-a), 5^(-b)) : a, b >= 1}`. -/
theorem bprime_no_semialgebraic_open_eq_invariant {m : ℕ}
    (P : Fin m → Polynomial (Polynomial ℝ))
    (U : Fin m → Set (ℝ × ℝ))
    (hU_open : ∀ r : Fin m, IsOpen (U r))
    (E : Set (ℝ × ℝ))
    (hE_def : E = ⋃ r : Fin m,
      ({p : ℝ × ℝ | ((P r).eval (Polynomial.C p.1)).eval p.2 = 0} ∩ U r))
    (hsafe : ∀ p ∈ E, 0 ≤ bprimeR p.1 p.2)
    (hF : ∀ u v, (u, v) ∈ E → (u / 3, v) ∈ E)
    (hJ : ∀ u v, (u, v) ∈ E → (u, v / 5) ∈ E)
    (horbit : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ((3 : ℝ)⁻¹ ^ a, (5 : ℝ)⁻¹ ^ b) ∈ E) : False := by
  by_cases hzero_branch : ∃ r : Fin m, P r = 0 ∧ ∃ p ∈ U r, 0 < p.1 ∧ 0 < p.2
  · obtain ⟨r, hPr, p, hpU, hu, hv⟩ := hzero_branch
    have hsub : U r ⊆ E := by
      intro q hq
      rw [hE_def]
      refine Set.mem_iUnion.mpr ⟨r, ?_, hq⟩
      simp [hPr]
    exact bprime_no_open_quadrant_invariant hsafe hF hJ (hU_open r) hsub hpU hu hv
  · push Not at hzero_branch
    -- Every orbit point `(3^(-a), 5^(-b))` lies in some branch with `P r ≠ 0`.
    let S : Finset (Fin m) := Finset.univ.filter (fun r => P r ≠ 0)
    let Q : Polynomial (Polynomial ℝ) := ∏ r ∈ S, P r
    have hQ_ne : Q ≠ 0 := by
      dsimp [Q]
      exact Finset.prod_ne_zero_iff.mpr fun r hr => (Finset.mem_filter.mp hr).2
    have hQ_vanish : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        (Q.eval (Polynomial.C ((3 : ℝ)⁻¹ ^ a))).eval ((5 : ℝ)⁻¹ ^ b) = 0 := by
      intro a b ha hb
      have hmem := horbit a b ha hb
      rw [hE_def, Set.mem_iUnion] at hmem
      obtain ⟨r, hPr_eval, hpUr⟩ := hmem
      have hPr_ne : P r ≠ 0 := by
        intro h0
        have hpos_u : (0 : ℝ) < (3 : ℝ)⁻¹ ^ a := by positivity
        have hpos_v : (0 : ℝ) < (5 : ℝ)⁻¹ ^ b := by positivity
        exact absurd hpos_v (not_lt.mpr (hzero_branch r h0 _ hpUr hpos_u))
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hPr_ne⟩
      dsimp [Q]
      rw [Polynomial.eval_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hrS hPr_eval
    exact hQ_ne (bprime_orbit_zariski_dense Q hQ_vanish)

end

end Max.Hypotheses.CoupledDynamics.ParityAndRayObstruction
