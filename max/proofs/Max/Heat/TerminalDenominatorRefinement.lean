import Max.Arithmetic.CheckedDotRefinement
import Max.Arithmetic.MaxArithClosureRefinement
import Max.Heat.TerminalDenominator
import Max.Heat.TerminalPrecision

/-! From the extracted fixed-width verifier to the exact scale and circuit precision. -/

namespace Max.TerminalDenominator.Refinement

open Aeneas Aeneas.Std Result ControlFlow WP MaxArithClosureSource Matrix
open CertVerdict Arithmetic.CheckedDotRefinement Arithmetic.MaxArithClosureRefinement

set_option autoImplicit false

variable {N : Usize}

def vector (a : Array I64 N) (i : Fin N.val) : ℤ := (entry a i.val).val

def matrix (A : Array (Array I64 N) N) : Matrix (Fin N.val) (Fin N.val) ℤ :=
  Matrix.of fun i => vector (entry A i.val)

variable (A : Array (Array I64 N) N) (b : Array I64 N) (w : terminal.TerminalWitness N)

private theorem row_spec (a b : Array I64 N) :
    ∃ o, quadratic.checked_dot_i64 a.to_slice b.to_slice = ok o ∧
      Exact (rowTerm a.to_slice b.to_slice) N.val o := by
  obtain ⟨o, h, ho⟩ := checked_dot_spec a.to_slice b.to_slice
  refine ⟨o, h, ?_⟩
  change (if a.val.length = b.val.length then Exact _ a.val.length _ else _) at ho
  simpa only [Array.length_eq, if_true] using ho

private lemma row_sum (a b : Array I64 N) :
    partialSum (rowTerm a.to_slice b.to_slice) N.val = vector a ⬝ᵥ vector b := by
  rw [partialSum, ← Fin.sum_univ_eq_sum_range]
  rfl

private lemma column_sum (r : Array I64 N) (i : Fin N.val) :
    partialSum (columnTerm A r i.val) N.val = (vector r ᵥ* matrix A) i := by
  rw [partialSum, ← Fin.sum_univ_eq_sum_range]
  rfl

def RowFits (a b : Array I64 N) : Prop := Fits (rowTerm a.to_slice b.to_slice) N.val

/-- The pairing, every primal row and every dual column fit at each partial sum. -/
def FitsAll : Prop :=
  RowFits w.row b ∧ ∀ i : Fin N.val,
    RowFits (entry A i.val) w.numerator ∧ Fits (columnTerm A w.row i.val) N.val

def Equation (d : ℕ) (i : Fin N.val) : Prop :=
  RowFits (entry A i.val) w.numerator ∧
  (matrix A *ᵥ vector w.numerator) i = (d : ℤ) * vector b i ∧
  Fits (columnTerm A w.row i.val) N.val ∧
  (w.modulus.val : ℤ) ∣ (vector w.row ᵥ* matrix A) i

/-- The column is read only after the primal equality succeeds. -/
def ExceedsAt (d : ℕ) (i : Fin N.val) : Prop :=
  ¬ RowFits (entry A i.val) w.numerator ∨
  (matrix A *ᵥ vector w.numerator) i = (d : ℤ) * vector b i ∧
    ¬ Fits (columnTerm A w.row i.val) N.val

def ExceedsFrom (d start : ℕ) : Prop :=
  ∃ k : Fin N.val, start ≤ k.val ∧ ExceedsAt A b w d k ∧
    ∀ j : Fin N.val, start ≤ j.val → j.val < k.val → Equation A b w d j

/-- The first inconclusive operation must be reached before any rejection. -/
def Overflows : Prop :=
  0 < w.modulus.val ∧ (¬ RowFits w.row b ∨
    ExceedsFrom A b w (w.modulus.val / Int.gcd (w.modulus.val : ℤ) (vector w.row ⬝ᵥ vector b)) 0)

private theorem equation_step (hm : 0 < w.modulus.val) (d : U64) (i : Usize)
    (hi : i.val < N.val) :
    ∃ c, terminal.equations_loop.body A b w d i = ok c ∧
      match c with
      | cont j => j.val = i.val + 1 ∧ Equation A b w d.val ⟨i.val, hi⟩
      | done o => o ≠ some true ∧ ¬ Equation A b w d.val ⟨i.val, hi⟩ ∧
          (o = none ↔ ExceedsAt A b w d.val ⟨i.val, hi⟩) := by
  let k : Fin N.val := ⟨i.val, hi⟩
  obtain ⟨o, hrow, hs⟩ := row_spec (entry A i.val) w.numerator
  simp only [terminal.equations_loop.body, UScalar.lt_equiv, hi, if_true, index_array _ _ hi,
    lift, bind_tc_ok, hrow, bne_iff_ne]
  cases o with
  | none => exact ⟨done none, rfl, by decide, fun h => hs h.1, iff_of_true rfl (.inl hs)⟩
  | some s =>
    obtain ⟨hf, hs⟩ := hs
    rw [row_sum] at hs
    change s.val = (matrix A *ᵥ vector w.numerator) k at hs
    have hd : |(UScalar.hcast .I128 d).val| < 2 ^ 64 := by
      rw [widen_unsigned, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast d.hBounds
    obtain ⟨t, ht, tv⟩ := product (UScalar.hcast .I128 d) (entry b i.val) hd
    rw [widen_unsigned] at tv
    change t.val = (d.val : ℤ) * vector b k at tv
    simp only [bind_tc_ok, ht]
    by_cases he : s = t
    case neg =>
      rw [if_pos he]
      have ne : (matrix A *ᵥ vector w.numerator) k ≠ (d.val : ℤ) * vector b k :=
        fun h => he (IScalar.eq_of_val_eq (hs.trans (h.trans tv.symm)))
      exact ⟨done (some false), rfl, by decide, fun h => ne h.2.1,
        iff_of_false (by decide) (fun h => ne (h.resolve_left (not_not.mpr hf)).1)⟩
    rw [if_neg (not_not.mpr he)]
    have heq := hs.symm.trans ((IScalar.val_eq_of_eq he).trans tv)
    obtain ⟨o, hcol, hc⟩ := column_product_spec A w.row i hi
    rw [hcol, bind_tc_ok]
    cases o with
    | none => exact ⟨done none, rfl, by decide, fun h => hc h.2.2.1,
        iff_of_true rfl (.inr ⟨heq, hc⟩)⟩
    | some r =>
      obtain ⟨hcf, hr⟩ := hc
      rw [column_sum A w.row k] at hr
      have hn : (UScalar.hcast .I128 w.modulus).val ≠ 0 := by
        rw [widen_unsigned]
        exact Int.natCast_ne_zero.mpr hm.ne'
      obtain ⟨res, hres, hv⟩ := spec_imp_exists (I128.rem_spec r hn)
      rw [widen_unsigned, hr] at hv
      have hdvd : (w.modulus.val : ℤ) ∣ (vector w.row ᵥ* matrix A) k ↔ res = 0#i128 := by
        rw [Int.dvd_iff_tmod_eq_zero, ← hv]
        exact ⟨fun h => IScalar.eq_of_val_eq h, IScalar.val_eq_of_eq⟩
      simp only [hres, bind_tc_ok]
      by_cases hz : res = 0#i128
      case neg =>
        rw [if_pos hz]
        exact ⟨done (some false), rfl, by decide, fun h => hz (hdvd.mp h.2.2.2),
          iff_of_false (by decide) (fun h => (h.resolve_left (not_not.mpr hf)).2 hcf)⟩
      have hfit : i.val + (1#usize).val ≤ Usize.max :=
        (Nat.succ_le_of_lt hi).trans (by scalar_tac)
      obtain ⟨j, hj, hjv⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) hfit)
      rw [if_neg (not_not.mpr hz), hj, bind_tc_ok]
      exact ⟨cont j, rfl, hjv, hf, heq, hcf, hdvd.mpr hz⟩

private theorem equations_spec (hm : 0 < w.modulus.val) (d : U64) (i : Usize) :
    ∃ o, terminal.equations_loop A b w d i = ok o ∧
      (o = some true ↔ ∀ k : Fin N.val, i.val ≤ k.val → Equation A b w d.val k) ∧
      (o = none ↔ ExceedsFrom A b w d.val i.val) := by
  by_cases hi : i.val < N.val
  case neg =>
    refine ⟨some true, ?_, iff_of_true rfl (fun k hk => False.elim (hi (hk.trans_lt k.isLt))),
      iff_of_false (by decide) (by rintro ⟨k, hk, _⟩; exact hi (hk.trans_lt k.isLt))⟩
    change loop _ i = _
    rw [loop.eq_1]
    simp only [terminal.equations_loop.body, UScalar.lt_equiv, hi, if_false]
  obtain ⟨c, hc, hs⟩ := equation_step A b w hm d i hi
  cases c with
  | done o =>
    obtain ⟨h, he, hx⟩ := hs
    refine ⟨o, ?_, iff_of_false h (fun H => he (H ⟨i.val, hi⟩ le_rfl)), hx.trans ?_⟩
    · change loop _ i = _
      rw [loop.eq_1]
      simp only [hc]
    constructor
    · exact fun e => ⟨⟨i.val, hi⟩, le_rfl, e, fun j hj hlt => False.elim (hlt.not_ge hj)⟩
    · rintro ⟨k, hk, e, prev⟩
      rcases hk.eq_or_lt with h | h
      · rwa [show (⟨i.val, hi⟩ : Fin N.val) = k from Fin.ext h]
      exact False.elim (he (prev ⟨i.val, hi⟩ le_rfl h))
  | cont j =>
    obtain ⟨hj, he⟩ := hs
    obtain ⟨o, ho, hh, hx⟩ := equations_spec hm d j
    refine ⟨o, ?_, hh.trans ?_, hx.trans ?_⟩
    · change loop _ i = _
      rw [loop.eq_1]
      simp only [hc]
      exact ho
    · constructor
      · intro H k hk
        rcases hk.eq_or_lt with h | h
        · rwa [show k = ⟨i.val, hi⟩ from Fin.ext h.symm]
        exact H k (by omega)
      · exact fun H k hk => H k (by omega)
    · constructor
      · rintro ⟨k, hk, e, prev⟩
        refine ⟨k, by omega, e, fun l hl hlt => ?_⟩
        rcases hl.eq_or_lt with h | h
        · rwa [show l = ⟨i.val, hi⟩ from Fin.ext h.symm]
        exact prev l (by omega) hlt
      · rintro ⟨k, hk, e, prev⟩
        rcases hk.eq_or_lt with h | h
        · rw [show k = ⟨i.val, hi⟩ from Fin.ext h.symm] at e
          exact False.elim ((e.resolve_left (not_not.mpr he.1)).2 he.2.2.1)
        exact ⟨k, by omega, e, fun l hl => prev l (by omega)⟩
termination_by N.val - i.val
decreasing_by omega

private theorem order_spec {α : Type} (m : U64) (x : I128) (hm : 0 < m.val)
    (finish : U64 → Result α) :
    ∃ d : U64,
      (do let a ← diophantine_reduce.abs_i128_u128 x
          let g ← diophantine_reduce.gcd_u128 (UScalar.cast .U128 m) a
          let q ← UScalar.cast .U128 m / g
          finish (UScalar.cast .U64 q)) = finish d ∧
      0 < d.val ∧ d.val = m.val / Int.gcd (m.val : ℤ) x.val := by
  obtain ⟨a, ha, hav⟩ := diophantine_abs_i128_u128_spec x
  obtain ⟨g, hg, hgv⟩ := gcd_u128_spec (UScalar.cast .U128 m) a
  have he : a.val = x.val.natAbs := Int.natCast_inj.mp (hav.trans (Int.natCast_natAbs _).symm)
  rw [U64.cast_U128_val_eq, he] at hgv
  have hd : g.val ∣ m.val := hgv ▸ Nat.gcd_dvd_left _ _
  have hp := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists (U128.div_spec (UScalar.cast .U128 m) hp.ne')
  rw [U64.cast_U128_val_eq] at hqv
  have hfit : q.val ≤ UScalar.max .U64 := by
    rw [hqv]
    exact (Nat.div_le_self _ _).trans (by scalar_tac)
  obtain ⟨d, h, hv⟩ := spec_imp_exists (UScalar.cast_inBounds_spec .U64 q hfit)
  refine ⟨d, ?_, ?_, ?_⟩
  · have eq : UScalar.cast .U64 q = d := Result.ok.inj h
    simp only [ha, bind_tc_ok, hg, hq, eq]
  · rw [hv, hqv]
    exact Nat.div_pos (Nat.le_of_dvd hm hd) hp
  · rw [hv, hqv, hgv]
    rfl

/-- The witness and both input arrays are retained verbatim by the checker. -/
structure Accepted (v : terminal.VerifiedTerminalDenominator N) : Prop where
  inputs : v.matrix = A ∧ v.rhs = b ∧ v.witness = w
  fits : FitsAll A b w
  cert : Certificate (matrix A) (vector b) v.denominator.val w.modulus.val
    (vector w.numerator) (vector w.row)

private def finish (d : U64) :
    Result (CertVerdict (terminal.VerifiedTerminalDenominator N)) := do
  let o ← terminal.equations A b w d
  match o with
  | none => ok Overflow
  | some a => if a then ok (Accept ⟨A, b, w, d⟩) else ok Reject

private theorem finish_spec (hm : 0 < w.modulus.val) (d : U64) (hd : 0 < d.val)
    (ho : d.val = w.modulus.val / Int.gcd (w.modulus.val : ℤ) (vector w.row ⬝ᵥ vector b))
    (hf : RowFits w.row b) :
    ∃ z, finish A b w d = ok z ∧ (z = Overflow ↔ Overflows A b w) ∧
      ∀ v, z = Accept v ↔ Accepted A b w v := by
  obtain ⟨o, run, eq, hx⟩ := equations_spec A b w hm d 0#usize
  have hover : Overflows A b w ↔ o = none := by
    rw [Overflows, ← ho, and_iff_right hm, or_iff_right (not_not.mpr hf)]
    exact hx.symm
  have good : ∀ v, Accepted A b w v ↔ o = some true ∧ v = ⟨A, b, w, d⟩ := by
    intro v
    constructor
    · intro h
      obtain ⟨⟨hA, hb, hw⟩, ⟨_, hsum⟩, hc⟩ := h
      have he : v.denominator = d := UScalar.eq_of_val_eq (hc.order.trans ho.symm)
      refine ⟨eq.mpr (fun i _ => ?_), ?_⟩
      · refine ⟨(hsum i).1, ?_, (hsum i).2, hc.dual i⟩
        rw [hc.primal, he]
        rfl
      · rw [← hA, ← hb, ← hw, ← he]
    · rintro ⟨hs, rfl⟩
      have he := fun i => eq.mp hs i (Nat.zero_le _)
      exact ⟨⟨rfl, rfl, rfl⟩, ⟨hf, fun i => ⟨(he i).1, (he i).2.2.1⟩⟩,
        hd, hm, funext fun i => (he i).2.1, fun i => (he i).2.2.2, ho⟩
  unfold finish terminal.equations
  rw [run, bind_tc_ok]
  cases o with
  | none => exact ⟨Overflow, rfl, by simp [hover], fun v => by simp [good]⟩
  | some a =>
    cases a with
    | false => exact ⟨Reject, rfl, by simp [hover], fun v => by simp [good]⟩
    | true => exact ⟨Accept ⟨A, b, w, d⟩, rfl, by simp [hover], fun v => by simp [good, eq_comm]⟩

/-- Totality and classification of all three verdicts in evaluation order. -/
theorem verify_spec :
    ∃ z, terminal.verify_terminal_denominator A b w = ok z ∧
      (z = Overflow ↔ Overflows A b w) ∧ ∀ v, z = Accept v ↔ Accepted A b w v := by
  unfold terminal.verify_terminal_denominator
  by_cases hz : w.modulus = 0#u64
  · rw [if_pos hz]
    refine ⟨Reject, rfl, by simp [Overflows, hz], fun _ => iff_of_false (by simp) fun h => ?_⟩
    have := h.cert.modulus
    rw [hz] at this
    exact (Nat.lt_irrefl 0) this
  have hm : 0 < w.modulus.val := Nat.pos_of_ne_zero fun h => hz (UScalar.eq_of_val_eq h)
  obtain ⟨o, h, hs⟩ := row_spec w.row b
  simp only [if_neg hz, lift, bind_tc_ok, h]
  cases o with
  | none => exact ⟨Overflow, rfl, iff_of_true rfl ⟨hm, .inl hs⟩,
      fun _ => iff_of_false (by simp) fun h => hs h.fits.1⟩
  | some x =>
    obtain ⟨hf, hx⟩ := hs
    rw [row_sum] at hx
    obtain ⟨d, hr, hd, ho⟩ := order_spec w.modulus x hm (finish A b w)
    rw [hx] at ho
    obtain ⟨z, hrun, he⟩ := finish_spec A b w hm d hd ho hf
    exact ⟨z, hr.trans hrun, he⟩

variable {A b w} {v : terminal.VerifiedTerminalDenominator N}

theorem verify_iff :
    terminal.verify_terminal_denominator A b w = ok (Accept v) ↔ Accepted A b w v := by
  obtain ⟨z, hz, _, he⟩ := verify_spec A b w
  rw [hz, Result.ok.injEq, he]

theorem overflow_iff :
    terminal.verify_terminal_denominator A b w = ok Overflow ↔ Overflows A b w := by
  obtain ⟨z, hz, he, _⟩ := verify_spec A b w
  rw [hz, Result.ok.injEq, he]

theorem reject_iff :
    terminal.verify_terminal_denominator A b w = ok Reject ↔
      ¬ Overflows A b w ∧ ¬ ∃ v, Accepted A b w v := by
  obtain ⟨z, hz, he, ha⟩ := verify_spec A b w
  simp only [hz, Result.ok.injEq, ← he, ← ha]
  cases z <;> simp

/-- The extracted denominator describes the entire integral scale spectrum. -/
theorem verify_scale_iff (h : terminal.verify_terminal_denominator A b w = ok (Accept v)) (k : ℕ) :
    (∃ y, matrix A *ᵥ y = (k : ℤ) • vector b) ↔ v.denominator.val ∣ k :=
  (verify_iff.mp h).cert.scale_iff k

/-- With the row factors checked against the circuit, the extracted query
decides every fractional-bit budget. A returned `none` rules out all budgets. -/
theorem verify_steady_iff {electrodes faces : ℕ}
    {c : CurrentCertificate.Circuit N.val electrodes faces} {factor : Fin N.val → ℕ}
    (valid : (SteadyDyadicReplay.ClearedRows.mk factor (matrix A) (vector b)).ValidFor c)
    (h : terminal.verify_terminal_denominator A b w = ok (Accept v)) :
    ∃ p, terminal.VerifiedTerminalDenominator.dyadic_precision v = ok p ∧
      ∀ e : ℕ, (∃ y, c.Steady (SteadyDyadicReplay.dyadicPotential e y)) ↔
        ∃ k : U32, p = some k ∧ k.val ≤ e := by
  obtain ⟨p, hp, he⟩ := dyadic_precision_spec v
  exact ⟨p, hp, fun e => ((verify_iff.mp h).cert.steady_iff valid e).trans (he e).symm⟩

end Max.TerminalDenominator.Refinement
