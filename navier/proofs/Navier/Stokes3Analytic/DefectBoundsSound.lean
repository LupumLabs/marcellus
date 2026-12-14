import Navier.Stokes3Analytic.DefectBounds
import Navier.Stokes3Analytic.DefectBridge

/-! `checkBounds` bounds `normRho` and `H` of the recorded curve on every cell.

`bounds_spec : buildFrame R = some F -> checkBounds F S Hb = true -> ∀ c < C, ∀ t ∈ [c h, (c + 1)
h], normRho (1/50) L (curve t) <= S ∧ H (1/50) L (curve t) <= Hb`, `L = fixtureLengths`. The
rational atoms: `sqUp_spec`, `expUp_spec` (from `Real.exp_bound`), `qUp_spec` (from `kappa_sq` and
`Real.pi_lt_d20`), `upNat_spec`. The norms: a sine field is bounded mode by mode by the signed rows
it sums (`norm_sfield_le`, Minkowski in `EuclideanSpace ℝ (Fin 3)`), the cell polynomial's row
vector by the Bernstein combination of the control rows (`norm_rv_pamp_le`, nonnegative weights
summing to one), so any weighted sum over `s0` is at most the largest control's signed-row sum
(`wsum_poly_le`); `normRho` and `H` are such sums on the finite support (`normRho_poly`,
`H_poly`). -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice Energy TubeEnergy BRecord

/-! ### Rational atoms -/

theorem sqUp_spec (n : ℕ) : n ≤ sqUp n * sqUp n := by
  unfold sqUp
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · exact h2
  · exact Nat.le_mul_self n

theorem sqrt_le_sqUp (n : ℕ) : Real.sqrt n ≤ sqUp n := by
  have h : (n : ℝ) ≤ (sqUp n : ℝ) * sqUp n := by exact_mod_cast sqUp_spec n
  calc Real.sqrt n ≤ Real.sqrt ((sqUp n : ℝ) * sqUp n) := Real.sqrt_le_sqrt h
    _ = sqUp n := Real.sqrt_mul_self (Nat.cast_nonneg _)

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, ih, Nat.factorial_succ]

theorem expSum_cast (n : ℕ) (x : ℚ) :
    ((expSum n x : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [expSum]
  | succ n ih => rw [expSum, sum_range_succ, ← ih, fact_eq]; push_cast; ring

/-- `exp x <= expUp x` on `[0, 1]`. -/
theorem expUp_spec {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ expUp x := by
  have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have hx : |(x : ℝ)| ≤ 1 := by rw [abs_of_nonneg hx0]; exact_mod_cast h1
  have hb := Real.exp_bound hx (n := expN) (by decide)
  have e : ((expUp x : ℚ) : ℝ) = ∑ i ∈ range expN, (x : ℝ) ^ i / (i.factorial : ℝ) +
      |(x : ℝ)| ^ expN * ((expN.succ : ℝ) / ((expN.factorial : ℝ) * expN)) := by
    rw [abs_of_nonneg hx0, expUp, Rat.cast_add, expSum_cast, fact_eq]
    push_cast
    ring
  rw [e]
  linarith [(abs_le.1 hb).2]

theorem nn_nonneg (l : Z3) : 0 ≤ nn l := by
  simp only [nn, dot3]
  nlinarith [mul_self_nonneg (wave l).1, mul_self_nonneg (wave l).2.1, mul_self_nonneg (wave l).2.2]

/-- `|kappa_l| <= qUp l`. -/
theorem qUp_spec (l : Z3) : ‖kappa fixtureLengths (toMode l)‖ ≤ qUp l := by
  have hn := nn_nonneg l
  have e : (((nn l).toNat : ℕ) : ℝ) = (nn l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hk : ‖kappa fixtureLengths (toMode l)‖ = Real.pi / 15 * Real.sqrt (nn l) := by
    rw [← Real.sqrt_sq (norm_nonneg _), kappa_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    simp [problem]
  have h1 := sqrt_le_sqUp ((nn l).toNat * 2 ^ 64)
  rw [Nat.cast_mul, e, Real.sqrt_mul (by exact_mod_cast hn),
    show (((2 ^ 64 : ℕ) : ℝ)) = 4294967296 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have h2 := SchurReplay.lt_piHi
  have h3 : 0 ≤ Real.sqrt (nn l) := Real.sqrt_nonneg _
  rw [hk, qUp]
  push_cast
  calc Real.pi / 15 * Real.sqrt (nn l) ≤ (SchurReplay.piHi : ℝ) / 15 * Real.sqrt (nn l) := by
        gcongr
    _ ≤ (SchurReplay.piHi : ℝ) / 15 * (sqUp ((nn l).toNat * 2 ^ 64) : ℝ) / 4294967296 := by
        rw [mul_div_assoc]
        gcongr
        · linarith [Real.pi_pos]
        · rw [le_div_iff₀ (by norm_num)]; exact h1

theorem qUp_nonneg (l : Z3) : (0 : ℝ) ≤ qUp l := (norm_nonneg _).trans (qUp_spec l)

/-- `q <= upNat q D / D`. -/
theorem upNat_spec (q : ℚ) {D : ℕ} (hD : 0 < D) : (q : ℝ) ≤ (upNat q D : ℝ) / D := by
  have hd := q.den_pos
  have hq : q.num.toNat * D ≤ q.den * upNat q D := by
    unfold upNat
    have h1 := Nat.div_add_mod (q.num.toNat * D + q.den - 1) q.den
    have h2 := Nat.mod_lt (q.num.toNat * D + q.den - 1) hd
    generalize q.den * ((q.num.toNat * D + q.den - 1) / q.den) = Q at h1 ⊢
    omega
  have h1 : (q : ℝ) ≤ (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Int.self_le_toNat q.num
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hD)]
  have : ((q.num.toNat * D : ℕ) : ℝ) ≤ ((q.den * upNat q D : ℕ) : ℝ) := by exact_mod_cast hq
  push_cast at this
  linarith

/-! ### Folds -/

theorem foldl_pair (f g : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun s r => (s.1 + f r, s.2 + g r)) (0, 0) =
      (∑ r ∈ range n, f r, ∑ r ∈ range n, g r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [sum_range_succ]

theorem foldl_max (s : ℕ → ℕ × ℕ) : ∀ (l : List ℕ) (m : ℕ × ℕ),
    m.1 ≤ (l.foldl (fun m k => (max m.1 (s k).1, max m.2 (s k).2)) m).1 ∧
    m.2 ≤ (l.foldl (fun m k => (max m.1 (s k).1, max m.2 (s k).2)) m).2 ∧
    ∀ k ∈ l, (s k).1 ≤ (l.foldl (fun m k => (max m.1 (s k).1, max m.2 (s k).2)) m).1 ∧
      (s k).2 ≤ (l.foldl (fun m k => (max m.1 (s k).1, max m.2 (s k).2)) m).2 := by
  intro l
  induction l with
  | nil => intro m; simp
  | cons x l ih =>
    intro m
    obtain ⟨h1, h2, h3⟩ := ih (max m.1 (s x).1, max m.2 (s x).2)
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_left _ _) h2, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨le_trans (le_max_right _ _) h1, le_trans (le_max_right _ _) h2⟩
    · exact h3 k hk

namespace BRecord

variable (B : BRecord)

theorem ctrlSums_eq (rb : RowBounds) (c k : ℕ) : ctrlSums B rb c k =
    (∑ r ∈ range B.R, rb.w.getD r 0 * amag B c k r, ∑ r ∈ range B.R, rb.v.getD r 0 * amag B c k r) :=
  foldl_pair _ _ _

theorem ctrlSums_le (rb : RowBounds) (c : ℕ) {k : ℕ} (hk : k < 7) :
    2 * (sigmaQ B.e B.d : ℝ) / wD * (ctrlSums B rb c k).1 ≤ (cellBounds B rb c).1 ∧
    2 * (sigmaQ B.e B.d : ℝ) / wD * (ctrlSums B rb c k).2 ≤ (cellBounds B rb c).2 := by
  have hσ : (0 : ℝ) ≤ 2 * (sigmaQ B.e B.d : ℝ) / wD := by
    rw [sigmaQ_cast]; unfold wD; positivity
  obtain ⟨-, -, h⟩ := foldl_max (ctrlSums B rb c) (List.range 7) (0, 0)
  obtain ⟨h1, h2⟩ := h k (List.mem_range.2 hk)
  unfold cellBounds
  dsimp only
  push_cast
  constructor
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hσ
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hσ

/-! ### Rows -/

/-- The real vector of row `r` of the amplitudes `A`. -/
noncomputable def rv (A : ℕ → ℕ → ℝ) (r : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a : Fin 3 => A r a

theorem mantW_eq (c k r a : ℕ) : mantW B.bytes B c k r a = B.mant c k r a := by
  simp only [mantW]
  rw [sval_rdI64, mant]

theorem sigma_nonneg : 0 ≤ B.sigma := by unfold sigma; positivity

theorem norm_rv_amp (c k r : ℕ) : ‖rv (B.amp c k) r‖ ≤ B.sigma * amag B c k r := by
  have hs := B.sigma_nonneg
  rw [EuclideanSpace.norm_eq]
  simp only [rv, PiLp.toLp_apply, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, amp, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsum : (B.sigma * B.mant c k r 0) ^ 2 + (B.sigma * B.mant c k r 1) ^ 2 +
      (B.sigma * B.mant c k r 2) ^ 2 = B.sigma ^ 2 * (((B.mant c k r 0).natAbs * (B.mant c k r 0).natAbs +
        (B.mant c k r 1).natAbs * (B.mant c k r 1).natAbs +
          (B.mant c k r 2).natAbs * (B.mant c k r 2).natAbs : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    simp only [abs_mul_abs_self]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]
  unfold amag
  simp only [mantW_eq]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqUp _) hs

theorem abs_sgn (i : ℕ) : |(B.sgn i : ℝ)| = 1 := by
  unfold sgn; split_ifs <;> simp

/-- A sine field is bounded mode by mode by the signed rows it sums. -/
theorem norm_sfield_le (A : ℕ → ℕ → ℝ) (μ : Mode) :
    ‖B.sfield A μ‖ ≤ ∑ i ∈ range (2 * B.R), if toMode (B.sig i) = μ then ‖rv A (B.base i)‖ else 0 := by
  have e1 : ‖B.sfield A μ‖ = ‖(WithLp.toLp 2 fun a : Fin 3 => B.sre A μ a : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp [sfield_apply]
  have e2 : (WithLp.toLp 2 fun a : Fin 3 => B.sre A μ a : EuclideanSpace ℝ (Fin 3)) =
      ∑ i ∈ range (2 * B.R), if toMode (B.sig i) = μ then (B.sgn i : ℝ) • rv A (B.base i) else 0 := by
    ext a
    simp only [sre, WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [rv]
  rw [e1, e2]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, B.abs_sgn, one_mul]
  · simp

end BRecord

theorem bp_nonneg {n k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bp n k s := by
  simp only [bp, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast]
  have h0 := hs.1
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  positivity

namespace BRecord

variable (B : BRecord)

theorem norm_rv_pamp_le (c : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    ‖rv (B.pamp c s) r‖ ≤ ∑ k ∈ range 7, bp 6 k s * ‖rv (B.amp c k) r‖ := by
  have e : rv (B.pamp c s) r = ∑ k ∈ range 7, bp 6 k s • rv (B.amp c k) r := by
    ext a
    simp [rv, pamp, WithLp.ofLp_sum, Finset.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bp_nonneg hs)]

/-- A weighted sum over `s0` of the cell polynomial is at most the largest control's
signed-row sum. -/
theorem wsum_poly_le (g : Mode → ℝ) (hg : ∀ μ, 0 ≤ g μ) (G : ℕ → ℝ)
    (hG : ∀ i < 2 * B.R, g (toMode (B.sig i)) ≤ G (B.base i)) {c : ℕ} {M : ℝ}
    (hM : ∀ k < 7, ∑ i ∈ range (2 * B.R), G (B.base i) * ‖rv (B.amp c k) (B.base i)‖ ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∑ μ ∈ B.s0, g μ * ‖B.poly c s μ‖ ≤ M := by
  have hmem : ∀ i ∈ range (2 * B.R), toMode (B.sig i) ∈ B.s0 := fun i hi => mem_image.2 ⟨i, hi, rfl⟩
  calc ∑ μ ∈ B.s0, g μ * ‖B.poly c s μ‖
      ≤ ∑ μ ∈ B.s0, g μ * ∑ i ∈ range (2 * B.R),
          if toMode (B.sig i) = μ then ‖rv (B.pamp c s) (B.base i)‖ else 0 :=
        sum_le_sum fun μ _ => mul_le_mul_of_nonneg_left (B.norm_sfield_le _ μ) (hg μ)
    _ = ∑ i ∈ range (2 * B.R), g (toMode (B.sig i)) * ‖rv (B.pamp c s) (B.base i)‖ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        simp_rw [mul_ite, mul_zero]
        rw [sum_ite_eq (B.s0) (toMode (B.sig i)), if_pos (hmem i hi)]
    _ ≤ ∑ i ∈ range (2 * B.R), G (B.base i) * ∑ k ∈ range 7, bp 6 k s * ‖rv (B.amp c k) (B.base i)‖ :=
        sum_le_sum fun i hi => mul_le_mul (hG i (mem_range.1 hi)) (B.norm_rv_pamp_le c hs _)
          (norm_nonneg _) ((hg _).trans (hG i (mem_range.1 hi)))
    _ = ∑ k ∈ range 7, bp 6 k s * ∑ i ∈ range (2 * B.R), G (B.base i) * ‖rv (B.amp c k) (B.base i)‖ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ k ∈ range 7, bp 6 k s * M :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hM k (mem_range.1 hk)) (bp_nonneg hs)
    _ = M := by rw [← sum_mul, bp_sum 6 s, one_mul]

theorem normRho_poly (ρ : ℝ) (c : ℕ) (s : ℝ) :
    normRho ρ fixtureLengths (B.poly c s) = ∑ μ ∈ B.s0, weight ρ fixtureLengths μ * ‖B.poly c s μ‖ :=
  tsum_eq_sum fun μ hμ => by rw [poly, B.sfield_finite _ μ hμ, norm_zero, mul_zero]

theorem H_poly (ρ : ℝ) (c : ℕ) (s : ℝ) :
    H ρ fixtureLengths (B.poly c s) = ∑ μ ∈ B.s0,
      weight ρ fixtureLengths μ * ‖kappa fixtureLengths μ‖ * ‖B.poly c s μ‖ :=
  tsum_eq_sum fun μ hμ => by rw [poly, B.sfield_finite _ μ hμ, norm_zero, mul_zero]

theorem sum_base (f : ℕ → ℝ) : ∑ i ∈ range (2 * B.R), f (B.base i) = 2 * ∑ r ∈ range B.R, f r := by
  rw [two_mul, sum_range_add, two_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [base, if_pos (mem_range.1 hi)]
  · exact sum_congr rfl fun i _ => by rw [base, if_neg (by omega)]; congr 1; omega

theorem norm_kappa_sig (i : ℕ) :
    ‖kappa fixtureLengths (toMode (B.sig i))‖ = ‖kappa fixtureLengths (toMode (B.row (B.base i)))‖ := by
  rcases B.sig_eq (i := i) with h | h <;> rw [h]
  rw [toMode_neg3, kappa_neg, norm_neg]

/-- The per-row facts of `rowBounds` when `ok`. -/
theorem rowBounds_spec (hok : (rowBounds B).ok = true) {r : ℕ} (hr : r < B.R) :
    Real.exp (1 / 50 * ‖kappa fixtureLengths (toMode (B.row r))‖) ≤ ((rowBounds B).w.getD r 0 : ℝ) / wD ∧
    Real.exp (1 / 50 * ‖kappa fixtureLengths (toMode (B.row r))‖) * ‖kappa fixtureLengths (toMode (B.row r))‖ ≤
      ((rowBounds B).v.getD r 0 : ℝ) / wD := by
  have hx1 : xOf (B.row r) ≤ 1 := by
    simp only [rowBounds, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    exact hok r hr
  have hq := qUp_spec (B.row r)
  have hxr : ((xOf (B.row r) : ℚ) : ℝ) = 1 / 50 * (qUp (B.row r) : ℝ) := by
    simp only [xOf, sigB]; push_cast; ring
  have hx0 : 0 ≤ xOf (B.row r) := by
    have : (0 : ℝ) ≤ xOf (B.row r) := by rw [hxr]; have := qUp_nonneg (B.row r); positivity
    exact_mod_cast this
  have he : Real.exp (1 / 50 * ‖kappa fixtureLengths (toMode (B.row r))‖) ≤ expUp (xOf (B.row r)) := by
    refine le_trans ?_ (expUp_spec hx0 hx1)
    rw [hxr]
    exact Real.exp_le_exp.2 (by linarith)
  have hD : 0 < wD := by unfold wD; positivity
  constructor
  · simp only [rowBounds]
    rw [getD_ofFn _ _ hr]
    exact he.trans (upNat_spec _ hD)
  · simp only [rowBounds]
    rw [getD_ofFn _ _ hr]
    refine le_trans ?_ (upNat_spec _ hD)
    push_cast
    rw [mul_comm (qUp (B.row r) : ℝ)]
    exact mul_le_mul he hq (norm_nonneg _) ((Real.exp_pos _).le.trans he)

end BRecord

theorem checkBounds_iff (F : Frame) (S Hb : ℚ) :
    checkBounds F S Hb = true ↔ (rowBounds F.record).ok = true ∧
      ∀ c < F.record.cells, cellOk S Hb (cellBounds F.record (rowBounds F.record) c) = true := by
  unfold checkBounds
  simp [List.all_eq_true]

/-- The analytic bounds of the recorded curve on every closed cell, at `σ = 1/50`. -/
theorem bounds_spec {R : BRecord} {F : Frame} (hF : buildFrame R = some F) {S Hb : ℚ}
    (h : checkBounds F S Hb = true) : ∀ c < R.cells, ∀ t ∈ Set.Icc (R.τ c) (R.τ (c + 1)),
      normRho (1 / 50) fixtureLengths (R.curve t) ≤ S ∧ H (1 / 50) fixtureLengths (R.curve t) ≤ Hb := by
  obtain ⟨lk, Hf⟩ := frame_facts hF
  obtain ⟨-, -, hh, -⟩ := R.pre_facts Hf.pre
  have hh' : (0 : ℝ) < R.h := by exact_mod_cast hh
  rw [checkBounds_iff, Hf.record] at h
  obtain ⟨hok, hcells⟩ := h
  intro c hc t ht
  have hs := R.coord_mem hh' ht
  rw [R.curve_eq hh' hc ht]
  set rb := rowBounds R
  have hcell := hcells c hc
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at hcell
  have hsig : R.sigma = (sigmaQ R.e R.d : ℝ) := by rw [sigmaQ_cast]; rfl
  have hD : (0 : ℝ) < wD := by unfold wD; positivity
  -- the signed-row sum of control `k` with row weights `X r / wD`
  have key : ∀ (X : Array ℕ), ∀ k < 7,
      ∑ i ∈ range (2 * R.R), (X.getD (R.base i) 0 : ℝ) / wD * ‖rv (R.amp c k) (R.base i)‖ ≤
        2 * (sigmaQ R.e R.d : ℝ) / wD * ((∑ r ∈ range R.R, X.getD r 0 * amag R c k r : ℕ) : ℝ) := by
    intro X k _
    rw [R.sum_base (fun r => (X.getD r 0 : ℝ) / wD * ‖rv (R.amp c k) r‖), Nat.cast_sum, mul_sum,
      mul_sum]
    refine sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (R.norm_rv_amp c k r) (by positivity : (0 : ℝ) ≤ (X.getD r 0 : ℝ) / wD)
    rw [hsig] at this
    push_cast
    calc 2 * ((X.getD r 0 : ℝ) / wD * ‖rv (R.amp c k) r‖)
        ≤ 2 * ((X.getD r 0 : ℝ) / wD * ((sigmaQ R.e R.d : ℝ) * amag R c k r)) := by linarith
      _ = 2 * (sigmaQ R.e R.d : ℝ) / wD * ((X.getD r 0 : ℝ) * amag R c k r) := by ring
  constructor
  · rw [R.normRho_poly]
    refine R.wsum_poly_le _ (fun μ => (weight_pos _ _ μ).le) (fun r => (rb.w.getD r 0 : ℝ) / wD)
      (fun i hi => ?_) (fun k hk => ?_) hs
    · rw [weight, R.norm_kappa_sig]
      exact (R.rowBounds_spec hok (R.base_lt hi)).1
    · refine (key rb.w k hk).trans ?_
      have h1 := (R.ctrlSums_le rb c hk).1
      rw [R.ctrlSums_eq] at h1
      refine h1.trans ?_
      exact_mod_cast hcell.1
  · rw [R.H_poly]
    refine R.wsum_poly_le _ (fun μ => mul_nonneg (weight_pos _ _ μ).le (norm_nonneg _))
      (fun r => (rb.v.getD r 0 : ℝ) / wD) (fun i hi => ?_) (fun k hk => ?_) hs
    · rw [weight, R.norm_kappa_sig]
      exact (R.rowBounds_spec hok (R.base_lt hi)).2
    · refine (key rb.v k hk).trans ?_
      have h1 := (R.ctrlSums_le rb c hk).2
      rw [R.ctrlSums_eq] at h1
      refine h1.trans ?_
      exact_mod_cast hcell.2

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.expUp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.expUp_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.qUp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.qUp_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.BRecord.wsum_poly_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.BRecord.wsum_poly_le

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.checkBounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.checkBounds_iff

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.bounds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.bounds_spec
