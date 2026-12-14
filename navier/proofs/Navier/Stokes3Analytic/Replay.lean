import Navier.Stokes3Analytic.Continuation

/-! Kernel replay of a finite continuation record.

A `Row` carries the exact operands of one substep as `Nat` numerator and denominator pairs.
`verifyRow` is the substep check of `check_continuation_substep` by integer
cross-multiplication, with positive denominators, `E ≥ 1` and `0 < C ≤ 1` required;
`verifyChain` adds the handoff equalities `r₁ i = r₀ (i + 1)`. Rows carry no times: the chain
starts at `0` and `t (i + 1) = t i + h i`, ending at `duration`. A passing row is a
`SubstepContractC` (`Row.toContract`) and a passing chain a `ChainC` whose terminal radius is
the last `r₁` (`verifyChain_sound`, `verifyChain_terminal`). -/

namespace Navier.Stokes3Analytic.Replay

open Set Filter Topology Continuation

/-! ### Pair arithmetic -/

/-- The rational `a.1 / a.2`. -/
def qval (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / a.2

/-- Sum of pairs, without reduction. -/
def qadd (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

/-- Product of pairs, without reduction. -/
def qmul (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1, a.2 * b.2)

/-- `a ≤ b`, cross-multiplied. -/
def qle (a b : ℕ × ℕ) : Bool := Nat.ble (a.1 * b.2) (b.1 * a.2)

/-- `a = b`, cross-multiplied. -/
def qeq (a b : ℕ × ℕ) : Bool := Nat.beq (a.1 * b.2) (b.1 * a.2)

theorem qval_nonneg (a : ℕ × ℕ) : 0 ≤ qval a := by
  unfold qval; positivity

theorem qval_mul (a b : ℕ × ℕ) : qval (qmul a b) = qval a * qval b := by
  simp only [qval, qmul, Nat.cast_mul]
  rw [div_mul_div_comm]

theorem qval_add {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    qval (qadd a b) = qval a + qval b := by
  have ha' : (a.2 : ℚ) ≠ 0 := by positivity
  have hb' : (b.2 : ℚ) ≠ 0 := by positivity
  simp only [qval, qadd, Nat.cast_add, Nat.cast_mul]
  field_simp

theorem qadd_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qadd a b).2 :=
  Nat.mul_pos ha hb

theorem qmul_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (qmul a b).2 :=
  Nat.mul_pos ha hb

theorem qle_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) (h : qle a b = true) :
    qval a ≤ qval b := by
  have cross := Nat.le_of_ble_eq_true h
  unfold qval
  rw [div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast cross

theorem qeq_sound {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) (h : qeq a b = true) :
    qval a = qval b := by
  have cross := Nat.eq_of_beq_eq_true h
  unfold qval
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast cross

/-! ### Rows -/

/-- One substep: `⟨h_n, h_d, V_n, V_d, D_n, D_d, eps_n, eps_d, r0_n, r0_d, b_n, b_d, r1_n, r1_d,
alpha_n, alpha_d, E_n, E_d, C_n, C_d, n⟩`. -/
structure Row where
  hn : ℕ
  hd : ℕ
  Vn : ℕ
  Vd : ℕ
  Dn : ℕ
  Dd : ℕ
  epsn : ℕ
  epsd : ℕ
  r0n : ℕ
  r0d : ℕ
  bn : ℕ
  bd : ℕ
  r1n : ℕ
  r1d : ℕ
  alphan : ℕ
  alphad : ℕ
  En : ℕ
  Ed : ℕ
  Cn : ℕ := 1
  Cd : ℕ := 1
  n : ℕ

namespace Row

variable (r : Row)

def h : ℕ × ℕ := (r.hn, r.hd)
def V : ℕ × ℕ := (r.Vn, r.Vd)
def D : ℕ × ℕ := (r.Dn, r.Dd)
def eps : ℕ × ℕ := (r.epsn, r.epsd)
def r0 : ℕ × ℕ := (r.r0n, r.r0d)
def b : ℕ × ℕ := (r.bn, r.bd)
def r1 : ℕ × ℕ := (r.r1n, r.r1d)
def alpha : ℕ × ℕ := (r.alphan, r.alphad)
def E : ℕ × ℕ := (r.En, r.Ed)
def C : ℕ × ℕ := (r.Cn, r.Cd)

end Row

/-! ### Taylor upper -/

/-- The loop of `taylor_within`: at counter `m + 1` the coefficient becomes
`c_m = c (m + 1) = n n!/m!`, then `w ← w q` and `s ← s p + c_m w`. Returns `(c_0 q^n, s)`. -/
def horner (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, s, w => (c * w, s)
  | m + 1, c, s, w => horner p q m (c * (m + 1)) (s * p + c * (m + 1) * (w * q)) (w * q)

/-- `T_n(p/q) ≤ E`, homogeneous: `s E_d ≤ E_n n! n q^n`. -/
def taylorWithin (p q n : ℕ) (E : ℕ × ℕ) : Bool :=
  let t := horner p q n n (n + 1) 1
  Nat.ble (t.2 * E.2) (E.1 * t.1)

theorem horner_val {p q : ℕ} (hq : 0 < q) :
    ∀ (m c s w : ℕ), 0 < c → 0 < w →
      0 < (horner p q m c s w).1 ∧
        ((horner p q m c s w).2 : ℚ) / (horner p q m c s w).1 =
          s / (c * w * m.factorial) * ((p : ℚ) / q) ^ m +
            ∑ j ∈ Finset.range m, ((p : ℚ) / q) ^ j / j.factorial
  | 0, c, s, w, hc, hw => by
    refine ⟨Nat.mul_pos hc hw, ?_⟩
    simp [horner]
  | m + 1, c, s, w, hc, hw => by
    obtain ⟨pos, eq⟩ := horner_val hq m (c * (m + 1)) (s * p + c * (m + 1) * (w * q)) (w * q)
      (Nat.mul_pos hc m.succ_pos) (Nat.mul_pos hw hq)
    refine ⟨pos, ?_⟩
    simp only [horner]
    rw [eq, Finset.sum_range_succ, Nat.factorial_succ]
    have hq' : (q : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    have hw' : (w : ℚ) ≠ 0 := by positivity
    have hf : (m.factorial : ℚ) ≠ 0 := by positivity
    have key : ((s * p + c * (m + 1) * (w * q) : ℕ) : ℚ) / ((c * (m + 1) : ℕ) * (w * q : ℕ) *
        m.factorial) = s / (c * w * ((m + 1 : ℕ) * m.factorial : ℕ)) * ((p : ℚ) / q) +
          1 / m.factorial := by
      push_cast
      field_simp
    rw [key]
    ring

theorem taylorWithin_sound {p q n : ℕ} {E : ℕ × ℕ} (hq : 0 < q) (hn : 0 < n) (hE : 0 < E.2)
    (h : taylorWithin p q n E = true) : taylorUpperQ n ((p : ℚ) / q) ≤ qval E := by
  obtain ⟨pos, eq⟩ := horner_val (p := p) hq n n (n + 1) 1 hn one_pos
  have cross := Nat.le_of_ble_eq_true h
  have value : taylorUpperQ n ((p : ℚ) / q) =
      ((horner p q n n (n + 1) 1).2 : ℚ) / (horner p q n n (n + 1) 1).1 := by
    rw [eq, taylorUpperQ]
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [value, qval, div_le_div_iff₀ (by exact_mod_cast pos) (by exact_mod_cast hE)]
  exact_mod_cast cross

/-! ### The substep check -/

/-- Signs, denominators, `C ∈ (0, 1]`, `E ≥ 1` and `1 ≤ n ≤ 64`. -/
def Row.shape (r : Row) : Bool :=
  Nat.blt 0 r.hn && Nat.blt 0 r.hd && Nat.blt 0 r.Vd && Nat.blt 0 r.Dd && Nat.blt 0 r.epsd &&
    Nat.blt 0 r.r0d && Nat.blt 0 r.bd && Nat.blt 0 r.r1d && Nat.blt 0 r.alphad &&
    Nat.blt 0 r.Ed && Nat.blt 0 r.Cn && Nat.blt 0 r.Cd && Nat.ble r.Cn r.Cd &&
    Nat.ble r.Ed r.En && Nat.ble 1 r.n && Nat.ble r.n 64

/-- `(C (V + b))^2 + 4 nu C D ≤ 4 nu alpha`. -/
def Row.rateOk (nu : ℕ × ℕ) (r : Row) : Bool :=
  let fourNu := qmul (4, 1) nu
  let cv := qmul r.C (qadd r.V r.b)
  qle (qadd (qmul cv cv) (qmul fourNu (qmul r.C r.D))) (qmul fourNu r.alpha)

/-- `h alpha ≤ 1` and `T_n(h alpha) ≤ E`. -/
def Row.expOk (r : Row) : Bool :=
  qle (qmul r.h r.alpha) (1, 1) && taylorWithin (r.hn * r.alphan) (r.hd * r.alphad) r.n r.E

/-- The scaled excursion: `alpha E r0 + eps (E - 1)`, or `r0 + eps h` for `alpha = 0`. -/
def Row.excursion (r : Row) : ℕ × ℕ :=
  match r.alphan with
  | 0 => qadd r.r0 (qmul r.eps r.h)
  | _ + 1 => qadd (qmul r.alpha (qmul r.E r.r0)) (qmul r.eps (r.En - r.Ed, r.Ed))

/-- The excursion scale: `alpha`, or one for `alpha = 0`. -/
def Row.scale (r : Row) : ℕ × ℕ :=
  match r.alphan with
  | 0 => (1, 1)
  | _ + 1 => r.alpha

/-- Barrier and handoff: the excursion is at most `scale b` and `scale r1`. -/
def Row.barrierOk (r : Row) : Bool :=
  qle r.excursion (qmul r.scale r.b) && qle r.excursion (qmul r.scale r.r1)

/-- Positive viscosity pair. -/
def nuOk (nu : ℕ × ℕ) : Bool := Nat.blt 0 nu.1 && Nat.blt 0 nu.2

theorem nuOk_pos {nu : ℕ × ℕ} (h : nuOk nu = true) : 0 < qval nu := by
  unfold nuOk at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  unfold qval; exact div_pos (by exact_mod_cast h.1) (by exact_mod_cast h.2)

/-- The substep check of `check_continuation_substep`. -/
def verifyRow (nu : ℕ × ℕ) (r : Row) : Bool :=
  nuOk nu && r.shape && r.rateOk nu && r.expOk && r.barrierOk

/-- The facts a passing row supplies. -/
structure Row.Valid (nu : ℕ × ℕ) (r : Row) : Prop where
  viscous : 0 < qval nu
  step_pos : 0 < qval r.h
  r0_den : 0 < r.r0d
  r1_den : 0 < r.r1d
  h_den : 0 < r.hd
  order_pos : 0 < r.n
  C_pos : 0 < qval r.C
  C_le_one : qval r.C ≤ 1
  alpha_upper : (qval r.C * (qval r.V + qval r.b)) ^ 2 ≤
    4 * qval nu * (qval r.alpha - qval r.C * qval r.D)
  exponent : qval r.h * qval r.alpha ≤ 1
  exp_upper : taylorUpperQ r.n (qval r.h * qval r.alpha) ≤ qval r.E
  barrier : (0 < qval r.alpha ∧ qval r.alpha * qval r.E * qval r.r0 + qval r.eps * (qval r.E - 1) ≤
      qval r.alpha * qval r.b) ∨ (qval r.alpha = 0 ∧ qval r.r0 + qval r.eps * qval r.h ≤ qval r.b)
  handoff : (0 < qval r.alpha ∧ qval r.alpha * qval r.E * qval r.r0 + qval r.eps * (qval r.E - 1) ≤
      qval r.alpha * qval r.r1) ∨
    (qval r.alpha = 0 ∧ qval r.r0 + qval r.eps * qval r.h ≤ qval r.r1)

/-- The two-case excursion check against a target `y`. -/
theorem Row.excursion_sound {r : Row} {y : ℕ × ℕ} (hy : 0 < y.2) (hh : 0 < r.hd)
    (he : 0 < r.epsd) (hr : 0 < r.r0d) (ha : 0 < r.alphad) (hE : 0 < r.Ed) (one : r.Ed ≤ r.En)
    (check : qle r.excursion (qmul r.scale y) = true) :
    (0 < qval r.alpha ∧ qval r.alpha * qval r.E * qval r.r0 + qval r.eps * (qval r.E - 1) ≤
      qval r.alpha * qval y) ∨ (qval r.alpha = 0 ∧ qval r.r0 + qval r.eps * qval r.h ≤ qval y) := by
  unfold Row.excursion Row.scale at check
  rcases hα : r.alphan with _ | k
  · rw [hα] at check
    right
    refine ⟨by simp [qval, Row.alpha, hα], ?_⟩
    have le := qle_sound (qadd_pos (a := r.r0) hr (qmul_pos (a := r.eps) he hh))
      (qmul_pos (a := (1, 1)) one_pos hy) check
    rw [qval_add hr (qmul_pos (a := r.eps) he hh), qval_mul, qval_mul] at le
    simpa [qval] using le
  · rw [hα] at check
    left
    have alpha_pos : 0 < qval r.alpha := by
      unfold qval Row.alpha; rw [hα]; positivity
    refine ⟨alpha_pos, ?_⟩
    have growth : qval (r.En - r.Ed, r.Ed) = qval r.E - 1 := by
      unfold qval Row.E
      rw [Nat.cast_sub one]
      have : (r.Ed : ℚ) ≠ 0 := by positivity
      field_simp
    have le := qle_sound
      (qadd_pos (qmul_pos (a := r.alpha) ha (qmul_pos (a := r.E) hE hr))
        (qmul_pos (a := r.eps) (b := (r.En - r.Ed, r.Ed)) he hE))
      (qmul_pos (a := r.alpha) ha hy) check
    rw [qval_add (qmul_pos (a := r.alpha) ha (qmul_pos (a := r.E) hE hr))
      (qmul_pos (a := r.eps) (b := (r.En - r.Ed, r.Ed)) he hE),
      qval_mul, qval_mul, qval_mul, qval_mul, growth] at le
    linarith [le, mul_assoc (qval r.alpha) (qval r.E) (qval r.r0)]

theorem verifyRow_valid {nu : ℕ × ℕ} {r : Row} (ok : verifyRow nu r = true) : r.Valid nu := by
  simp only [verifyRow, nuOk, Row.shape, Row.expOk, Row.barrierOk, Bool.and_eq_true,
    Nat.blt_eq, Nat.ble_eq, and_assoc] at ok
  obtain ⟨nu1, nu2, hn, hd, Vd, Dd, epsd, r0d, bd, r1d, alphad, Ed, Cn, Cd, CnCd, EdEn,
    order, -, rate, unit, taylor, barrier, handoff⟩ := ok
  have hq : 0 < r.hd * r.alphad := Nat.mul_pos hd alphad
  have hx : qval r.h * qval r.alpha = ((r.hn * r.alphan : ℕ) : ℚ) / (r.hd * r.alphad : ℕ) := by
    rw [← qval_mul]; rfl
  have nuPos : 0 < qval nu := by unfold qval; positivity
  have CPos : 0 < qval r.C := by unfold qval Row.C; positivity
  refine
    { viscous := nuPos
      step_pos := by unfold qval Row.h; positivity
      r0_den := r0d
      r1_den := r1d
      h_den := hd
      order_pos := order
      C_pos := CPos
      C_le_one := by
        unfold qval Row.C
        rw [div_le_one (by positivity)]
        exact_mod_cast CnCd
      alpha_upper := ?_
      exponent := ?_
      exp_upper := by rw [hx]; exact taylorWithin_sound hq order Ed taylor
      barrier := Row.excursion_sound bd hd epsd r0d alphad Ed EdEn barrier
      handoff := Row.excursion_sound r1d hd epsd r0d alphad Ed EdEn handoff }
  · unfold Row.rateOk at rate
    have hC : 0 < r.C.2 := Cd
    have hV : 0 < (qadd r.V r.b).2 := qadd_pos (a := r.V) (b := r.b) Vd bd
    have hcv : 0 < (qmul r.C (qadd r.V r.b)).2 := qmul_pos hC hV
    have h4 : 0 < (qmul (4, 1) nu).2 := qmul_pos (a := (4, 1)) one_pos nu2
    have le := qle_sound (qadd_pos (qmul_pos hcv hcv) (qmul_pos h4 (qmul_pos hC
      (show 0 < r.D.2 from Dd)))) (qmul_pos h4 (show 0 < r.alpha.2 from alphad)) rate
    rw [qval_add (qmul_pos hcv hcv) (qmul_pos h4 (qmul_pos hC (show 0 < r.D.2 from Dd))),
      qval_mul, qval_mul, qval_add (a := r.V) (b := r.b) Vd bd] at le
    simp only [qval_mul] at le
    have four : qval (4, 1) = 4 := by simp [qval]
    rw [four] at le
    nlinarith [le]
  · have le := qle_sound (qmul_pos (a := r.h) (b := r.alpha) hd alphad)
      (b := (1, 1)) one_pos unit
    rw [qval_mul] at le
    simpa [qval] using le

/-- The contract of a passing row. -/
def Row.toContract {nu : ℕ × ℕ} (r : Row) (v : r.Valid nu) : SubstepContractC (qval nu) where
  h := qval r.h
  V := qval r.V
  D := qval r.D
  ε := qval r.eps
  r₀ := qval r.r0
  b := qval r.b
  r₁ := qval r.r1
  alpha := qval r.alpha
  E := qval r.E
  n := r.n
  C := qval r.C
  viscous := v.viscous
  step_nonneg := qval_nonneg _
  velocity_nonneg := qval_nonneg _
  damping_nonneg := qval_nonneg _
  residual_nonneg := qval_nonneg _
  radius_nonneg := qval_nonneg _
  barrier_nonneg := qval_nonneg _
  handoff_nonneg := qval_nonneg _
  order_pos := v.order_pos
  C_pos := v.C_pos
  C_le_one := v.C_le_one
  alpha_nonneg := qval_nonneg _
  alpha_upper := v.alpha_upper
  exponent := ⟨mul_nonneg (qval_nonneg _) (qval_nonneg _), v.exponent⟩
  exp_upper := v.exp_upper
  barrier := v.barrier
  handoff := v.handoff

/-- A passing row discharges the real barrier and handoff checks at rate `rateC`. -/
theorem verifyRow_real {nu : ℕ × ℕ} {r : Row} (ok : verifyRow nu r = true) :
    gronwallBound ((qval r.r0 : ℚ) : ℝ) (rateC (qval nu : ℝ) (qval r.C) (qval r.D) (qval r.V)
        (qval r.b)) (qval r.eps) (qval r.h) ≤ ((qval r.b : ℚ) : ℝ) ∧
      gronwallBound ((qval r.r0 : ℚ) : ℝ) (rateC (qval nu : ℝ) (qval r.C) (qval r.D) (qval r.V)
        (qval r.b)) (qval r.eps) (qval r.h) ≤ ((qval r.r1 : ℚ) : ℝ) :=
  substep_realC (r.toContract (verifyRow_valid ok))

/-! ### The chain check -/

/-- Handoff equalities `r1 i = r0 (i + 1)`. -/
def linked : List Row → Bool
  | [] => true
  | a :: rest =>
    match rest with
    | [] => true
    | b :: _ => qeq a.r1 b.r0 && linked rest

/-- Rows pass and are linked. -/
def chunkOk (nu : ℕ × ℕ) (rows : List Row) : Bool := rows.all (verifyRow nu) && linked rows

/-- The handoff across a split `l₁ ++ l₂`. -/
def junction (l₁ l₂ : List Row) : Bool :=
  match l₁.getLast? with
  | none => true
  | some a =>
    match l₂.head? with
    | none => true
    | some b => qeq a.r1 b.r0

/-- The chain check: positive viscosity, at least one row, passing linked rows. -/
def verifyChain (nu : ℕ × ℕ) (rows : List Row) : Bool :=
  nuOk nu && !rows.isEmpty && chunkOk nu rows

/-- The last outgoing radius, zero for no rows. -/
def terminal (rows : List Row) : ℚ := qval ((rows.getLast?.map Row.r1).getD (0, 1))

/-- The summed widths. -/
def duration (rows : List Row) : ℕ × ℕ := rows.foldr (fun r acc => qadd r.h acc) (0, 1)

theorem linked_append : ∀ {l₁ l₂ : List Row}, linked l₁ = true → linked l₂ = true →
    junction l₁ l₂ = true → linked (l₁ ++ l₂) = true
  | [], _, _, h₂, _ => h₂
  | [a], [], _, _, _ => rfl
  | [a], b :: rest, _, h₂, hj => by
    show (qeq a.r1 b.r0 && linked (b :: rest)) = true
    rw [show qeq a.r1 b.r0 = true from hj, h₂]; rfl
  | a :: b :: rest, l₂, h₁, h₂, hj => by
    have split : (qeq a.r1 b.r0 && linked (b :: rest)) = true := h₁
    rw [Bool.and_eq_true] at split
    have tail : linked ((b :: rest) ++ l₂) = true := by
      refine linked_append split.2 h₂ ?_
      have last : (a :: b :: rest).getLast? = (b :: rest).getLast? := by
        rw [List.getLast?_cons_cons]
      unfold junction at hj ⊢
      rw [← last]; exact hj
    show (qeq a.r1 b.r0 && linked ((b :: rest) ++ l₂)) = true
    rw [split.1, tail]; rfl

theorem chunkOk_append {nu : ℕ × ℕ} {l₁ l₂ : List Row} (h₁ : chunkOk nu l₁ = true)
    (h₂ : chunkOk nu l₂ = true) (hj : junction l₁ l₂ = true) : chunkOk nu (l₁ ++ l₂) = true := by
  unfold chunkOk at h₁ h₂ ⊢
  rw [Bool.and_eq_true] at h₁ h₂
  rw [List.all_append, h₁.1, h₂.1, linked_append h₁.2 h₂.2 hj]; rfl

theorem verifyChain_intro {nu : ℕ × ℕ} {rows : List Row} (hnu : nuOk nu = true)
    (nonempty : rows.isEmpty = false) (h : chunkOk nu rows = true) :
    verifyChain nu rows = true := by
  unfold verifyChain
  rw [hnu, nonempty, h]; rfl

theorem linked_get : ∀ {rows : List Row}, linked rows = true → ∀ (i : ℕ)
    (hi : i + 1 < rows.length), qeq (rows[i]'(by omega)).r1 (rows[i + 1]'hi).r0 = true
  | [], _, _, hi => absurd hi (by simp)
  | [_], _, _, hi => absurd hi (by simp)
  | a :: b :: rest, h, i, hi => by
    have split : (qeq a.r1 b.r0 && linked (b :: rest)) = true := h
    rw [Bool.and_eq_true] at split
    cases i with
    | zero => exact split.1
    | succ i =>
      have hi' : i + 1 < (b :: rest).length := by simp at hi ⊢; omega
      exact linked_get split.2 i hi'

theorem duration_val : ∀ {rows : List Row}, (∀ r ∈ rows, 0 < r.hd) →
    0 < (duration rows).2 ∧ qval (duration rows) = (rows.map fun r => qval r.h).sum
  | [], _ => ⟨one_pos, by simp [duration, qval]⟩
  | r :: rest, pos => by
    have tail := duration_val (rows := rest) fun s hs => pos s (List.mem_cons_of_mem r hs)
    have head : 0 < r.h.2 := pos r List.mem_cons_self
    have unfolded : duration (r :: rest) = qadd r.h (duration rest) := rfl
    rw [unfolded]
    refine ⟨qadd_pos head tail.1, ?_⟩
    rw [qval_add head tail.1, tail.2, List.map_cons, List.sum_cons]

/-- The terminal pad: zero width, radius `ρ` in and out, rate `ρ²/(4 nu) + 1`. -/
def pad {nu : ℚ} (viscous : 0 < nu) (ρ : ℚ) (radius : 0 ≤ ρ) : SubstepContractC nu where
  h := 0
  V := 0
  D := 0
  ε := 0
  r₀ := ρ
  b := ρ
  r₁ := ρ
  alpha := ρ ^ 2 / (4 * nu) + 1
  E := 1
  n := 1
  C := 1
  viscous := viscous
  step_nonneg := le_rfl
  velocity_nonneg := le_rfl
  damping_nonneg := le_rfl
  residual_nonneg := le_rfl
  radius_nonneg := radius
  barrier_nonneg := radius
  handoff_nonneg := radius
  order_pos := one_pos
  C_pos := one_pos
  C_le_one := le_rfl
  alpha_nonneg := by positivity
  alpha_upper := by
    have : 4 * nu * (ρ ^ 2 / (4 * nu) + 1) = ρ ^ 2 + 4 * nu := by field_simp
    nlinarith [this]
  exponent := by simp
  exp_upper := by simp [taylorUpperQ]
  barrier := Or.inl ⟨by positivity, by ring_nf; exact le_rfl⟩
  handoff := Or.inl ⟨by positivity, by ring_nf; exact le_rfl⟩

/-- The contracts of a passing chain, padded past the last row by `pad` at `terminal rows`. -/
def chainContract {nu : ℕ × ℕ} (rows : List Row) (viscous : 0 < qval nu)
    (valid : ∀ r ∈ rows, r.Valid nu) (i : ℕ) : SubstepContractC (qval nu) :=
  if hi : i < rows.length then rows[i].toContract (valid _ (List.getElem_mem hi))
  else pad viscous (terminal rows) (qval_nonneg _)

/-- Real operands of a row starting at `t`. -/
def Row.substep (r : Row) (t : ℝ) : Substep :=
  ⟨t, (qval r.h : ℝ), (qval r.V : ℝ), (qval r.D : ℝ), (qval r.eps : ℝ), (qval r.r0 : ℝ),
    (qval r.b : ℝ)⟩

/-- A passing chain is a `ChainC` with the rows' operands and factors, starting at `0`, ending at
`duration rows`, with terminal radius the last `r1`. -/
theorem verifyChain_sound {nu : ℕ × ℕ} {rows : List Row} {ν : ℚ} {m : ℕ}
    (ok : verifyChain nu rows = true) (viscosity : qval nu = ν) (length : rows.length = m) :
    ∃ c : ChainC (ν : ℝ) m, c.time 0 = 0 ∧
      (∀ i (hi : i < rows.length), c.step i = rows[i].substep (c.time i) ∧
        c.C i = (qval rows[i].C : ℝ)) ∧
      c.time m = (qval (duration rows) : ℝ) ∧ (c.step m).r = (terminal rows : ℝ) := by
  subst viscosity length
  unfold verifyChain chunkOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨hnu, -⟩, all, link⟩ := ok
  have viscous : 0 < qval nu := nuOk_pos hnu
  have valid : ∀ r ∈ rows, r.Valid nu := fun r hr => verifyRow_valid (List.all_eq_true.mp all r hr)
  let cc := chainContract rows viscous valid
  have cc_lt : ∀ i (hi : i < rows.length),
      cc i = rows[i].toContract (valid _ (List.getElem_mem hi)) := fun i hi => dif_pos hi
  let t : ℕ → ℝ := fun i => ((rows.take i).map fun r => (qval r.h : ℝ)).sum
  have consecutive : ∀ i < rows.length, t (i + 1) = t i + (cc i).h := by
    intro i hi
    simp only [t, cc_lt i hi, Row.toContract]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append]
    simp
  have positive : ∀ i < rows.length, 0 < (cc i).h := by
    intro i hi
    rw [cc_lt i hi]
    exact (valid _ (List.getElem_mem hi)).step_pos
  have linkedQ : ∀ i < rows.length, (cc i).r₁ = (cc (i + 1)).r₀ := by
    intro i hi
    rw [cc_lt i hi]
    by_cases next : i + 1 < rows.length
    · rw [cc_lt (i + 1) next]
      exact qeq_sound (valid _ (List.getElem_mem hi)).r1_den
        (valid _ (List.getElem_mem next)).r0_den (linked_get link i next)
    · have last : i = rows.length - 1 := by omega
      have eq : cc (i + 1) = pad viscous (terminal rows) (qval_nonneg _) := dif_neg next
      rw [eq]
      show qval rows[i].r1 = terminal rows
      unfold terminal
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      subst last; rfl
  refine ⟨ChainC.ofContracts rows.length cc t consecutive positive linkedQ, ?_, ?_, ?_, ?_⟩
  · show t 0 = 0
    simp [t]
  · intro i hi
    refine ⟨?_, ?_⟩
    · show (⟨t i, (cc i).h, (cc i).V, (cc i).D, (cc i).ε, (cc i).r₀, (cc i).b⟩ : Substep) = _
      rw [cc_lt i hi]; rfl
    · show ((cc i).C : ℝ) = _
      rw [cc_lt i hi]; rfl
  · show t rows.length = _
    simp only [t, List.take_length]
    rw [(duration_val fun r hr => (valid r hr).h_den).2]
    rw [Rat.cast_list_sum, List.map_map]; rfl
  · show ((cc rows.length).r₀ : ℝ) = _
    have eq : cc rows.length = pad viscous (terminal rows) (qval_nonneg _) :=
      dif_neg (lt_irrefl _)
    rw [eq]; rfl

/-- A passing chain bounds any radius obeying the rows' slope inequalities at the terminal time
by the last `r1`. -/
theorem verifyChain_terminal {nu : ℕ × ℕ} {rows : List Row} {ν : ℚ} {m : ℕ}
    (ok : verifyChain nu rows = true) (viscosity : qval nu = ν) (length : rows.length = m) :
    ∃ c : ChainC (ν : ℝ) m, c.time 0 = 0 ∧
      (∀ i (hi : i < rows.length), c.step i = rows[i].substep (c.time i) ∧
        c.C i = (qval rows[i].C : ℝ)) ∧
      c.time m = (qval (duration rows) : ℝ) ∧ (c.step m).r = (terminal rows : ℝ) ∧
      ∀ {R : ℝ → ℝ}, ContinuousOn R (Icc 0 (c.time m)) →
        (∀ i < m, ∀ x ∈ Ico (c.time i) (c.time i + (c.step i).h), ∀ q,
          polynomialC ν (c.C i) (c.step i).D (c.step i).V (c.step i).ε (R x) < q →
            ∃ᶠ z in 𝓝[>] x, slope R x z < q) →
        R 0 ≤ (c.step 0).r → R (c.time m) ≤ (terminal rows : ℝ) := by
  obtain ⟨c, start, steps, finish, last⟩ := verifyChain_sound ok viscosity length
  have viscous : (0 : ℝ) < ν := by
    unfold verifyChain at ok
    simp only [Bool.and_eq_true] at ok
    rw [← viscosity]; exact_mod_cast nuOk_pos ok.1.1
  refine ⟨c, start, steps, finish, last, fun continuous slope initial => ?_⟩
  rw [← last]
  rw [← start] at continuous initial
  exact c.terminal viscous continuous slope initial

/-! ### The ceiling -/

/-- `V + b ≤ K0` for one row, with positive denominators. -/
def Row.ceilingOk (K0 : ℕ × ℕ) (r : Row) : Bool :=
  Nat.blt 0 r.Vd && Nat.blt 0 r.bd && qle (qadd r.V r.b) K0

/-- The ceiling check of `ContinuationChain::new`: `V_i + b_i ≤ K0` for every row. -/
def verifyCeiling (K0 : ℕ × ℕ) (rows : List Row) : Bool :=
  Nat.blt 0 K0.2 && rows.all (Row.ceilingOk K0)

theorem all_append_true {f : Row → Bool} {l₁ l₂ : List Row} (h₁ : l₁.all f = true)
    (h₂ : l₂.all f = true) : (l₁ ++ l₂).all f = true := by
  rw [List.all_append, h₁, h₂]; rfl

theorem verifyCeiling_intro {K0 : ℕ × ℕ} {rows : List Row} (pos : Nat.blt 0 K0.2 = true)
    (h : rows.all (Row.ceilingOk K0) = true) : verifyCeiling K0 rows = true := by
  unfold verifyCeiling
  rw [pos, h]; rfl

/-- A passing ceiling discharges the `check` of `restart_from_chainC` for any chain carrying the
rows' operands. -/
theorem verifyCeiling_sound {K0 : ℕ × ℕ} {rows : List Row} {ν : ℝ} {m : ℕ}
    (ok : verifyCeiling K0 rows = true) (c : ChainC ν m) (length : rows.length = m)
    (steps : ∀ i (hi : i < rows.length), c.step i = rows[i].substep (c.time i)) :
    ∀ i < m, (c.step i).V + (c.step i).b ≤ ((qval K0 : ℚ) : ℝ) := by
  subst length
  intro i hi
  unfold verifyCeiling at ok
  rw [Bool.and_eq_true, Nat.blt_eq] at ok
  have row := List.all_eq_true.mp ok.2 _ (List.getElem_mem hi)
  unfold Row.ceilingOk at row
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at row
  obtain ⟨⟨Vd, bd⟩, le⟩ := row
  have bound := qle_sound (qadd_pos (a := rows[i].V) (b := rows[i].b) Vd bd) ok.1 le
  rw [qval_add (a := rows[i].V) (b := rows[i].b) Vd bd] at bound
  rw [steps i hi]
  show ((qval rows[i].V : ℚ) : ℝ) + ((qval rows[i].b : ℚ) : ℝ) ≤ _
  exact_mod_cast bound

/-- Unit convection factor `C = 1/1`. -/
def Row.unitC (r : Row) : Bool := Nat.beq r.Cn 1 && Nat.beq r.Cd 1

theorem unitC_val {rows : List Row} (h : rows.all Row.unitC = true) (i : ℕ)
    (hi : i < rows.length) : qval rows[i].C = 1 := by
  have row := List.all_eq_true.mp h _ (List.getElem_mem hi)
  unfold Row.unitC at row
  rw [Bool.and_eq_true] at row
  unfold qval Row.C
  rw [Nat.eq_of_beq_eq_true row.1, Nat.eq_of_beq_eq_true row.2]
  norm_num

end Navier.Stokes3Analytic.Replay

/-- info: 'Navier.Stokes3Analytic.Replay.qval_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qval_nonneg

/-- info: 'Navier.Stokes3Analytic.Replay.qval_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qval_mul

/-- info: 'Navier.Stokes3Analytic.Replay.qval_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qval_add

/-- info: 'Navier.Stokes3Analytic.Replay.qadd_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qadd_pos

/-- info: 'Navier.Stokes3Analytic.Replay.qmul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qmul_pos

/-- info: 'Navier.Stokes3Analytic.Replay.qle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qle_sound

/-- info: 'Navier.Stokes3Analytic.Replay.qeq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.qeq_sound

/-- info: 'Navier.Stokes3Analytic.Replay.horner_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.horner_val

/-- info: 'Navier.Stokes3Analytic.Replay.taylorWithin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.taylorWithin_sound

/-- info: 'Navier.Stokes3Analytic.Replay.nuOk_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.nuOk_pos

/-- info: 'Navier.Stokes3Analytic.Replay.verifyRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyRow

/-- info: 'Navier.Stokes3Analytic.Replay.Row.excursion_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.Row.excursion_sound

/-- info: 'Navier.Stokes3Analytic.Replay.verifyRow_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyRow_valid

/-- info: 'Navier.Stokes3Analytic.Replay.Row.toContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.Row.toContract

/-- info: 'Navier.Stokes3Analytic.Replay.verifyRow_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyRow_real

/-- info: 'Navier.Stokes3Analytic.Replay.linked' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.linked

/-- info: 'Navier.Stokes3Analytic.Replay.junction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.junction

/-- info: 'Navier.Stokes3Analytic.Replay.verifyChain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyChain

/-- info: 'Navier.Stokes3Analytic.Replay.linked_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.linked_append

/-- info: 'Navier.Stokes3Analytic.Replay.chunkOk_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.chunkOk_append

/-- info: 'Navier.Stokes3Analytic.Replay.verifyChain_intro' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyChain_intro

/-- info: 'Navier.Stokes3Analytic.Replay.linked_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.linked_get

/-- info: 'Navier.Stokes3Analytic.Replay.duration_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.duration_val

/-- info: 'Navier.Stokes3Analytic.Replay.pad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.pad

/-- info: 'Navier.Stokes3Analytic.Replay.chainContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.chainContract

/-- info: 'Navier.Stokes3Analytic.Replay.verifyChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyChain_sound

/-- info: 'Navier.Stokes3Analytic.Replay.verifyChain_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyChain_terminal

/-- info: 'Navier.Stokes3Analytic.Replay.verifyCeiling' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyCeiling

/-- info: 'Navier.Stokes3Analytic.Replay.all_append_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.all_append_true

/-- info: 'Navier.Stokes3Analytic.Replay.verifyCeiling_intro' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyCeiling_intro

/-- info: 'Navier.Stokes3Analytic.Replay.verifyCeiling_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.verifyCeiling_sound

/-- info: 'Navier.Stokes3Analytic.Replay.unitC_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Replay.unitC_val
