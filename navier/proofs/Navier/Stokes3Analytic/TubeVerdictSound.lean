import Navier.Stokes3Analytic.TubeVerdict
import Navier.Stokes3Analytic.DefectBoundsSound
import Navier.Stokes3Analytic.TailBarrier

/-! The exponential enclosures and the conversion check of `TubeVerdict.lean` are sound.

`expUpH_spec`: `0 ≤ x ≤ 2^j` gives `e^x ≤ expUpH j x`; `expLoA_spec`, `expUpA_spec`: `0 ≤ y` gives
`0 ≤ expLoA y ≤ e^(-y) ≤ expUpA y`. Both from `Real.exp_bound` on `[-1, 1]` and `e^x = (e^(x/2))^2`.

`conversion_spec`: `checkConversion Lc F Cq = true` gives `lowConst (1/50) fixtureLengths Λ_K Lc ≤
Cq √30`. A low mode `l` has `|n(l)|^2 ≤ F` (`kappa_sq`, `piLo_lt`), lies in the box, and has `7 ∣ adj K
l` (`l = K m` gives `adj K l = 7 m`); its squared weight `e^(2 σ |kappa_l|)` is at most the term over
`wD` (`qUp_spec`, `expUpH_spec`, `upNat_spec`); the low modes inject into the box indices, so their sum
is at most `convSum/wD ≤ 30 Cq^2`. The constant of `lowConst` has no `1/|T|`, so `Cq` is the Rust
constant `C(B, σ) = ((1/|T|) sum e^(2 σ q))^(1/2)` and the Lean bound is `√|T| = √30` times it. -/

namespace Navier.Stokes3Analytic.BernsteinDefect

open Finset Lattice TailBarrier

/-! ### The exponential -/

theorem expRem_cast (x : ℚ) :
    ((expRem x : ℚ) : ℝ) = |(x : ℝ)| ^ expM * ((expM.succ : ℝ) / ((expM.factorial : ℝ) * expM))
      ∨ x < 0 := by
  rcases lt_or_ge x 0 with h | h
  · exact Or.inr h
  · left
    have hx : (0 : ℝ) ≤ x := by exact_mod_cast h
    rw [abs_of_nonneg hx, expRem, fact_eq]
    push_cast
    ring

/-- `e^(-y)` within `expSum (-y) ± expRem y` on `[0, 1]`. -/
theorem expNeg_base {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ((expSum expM (-y) - expRem y : ℚ) : ℝ) ≤ Real.exp (-(y : ℝ)) ∧
      Real.exp (-(y : ℝ)) ≤ ((expSum expM (-y) + expRem y : ℚ) : ℝ) := by
  have hy0 : (0 : ℝ) ≤ y := by exact_mod_cast h0
  have hx : |(-(y : ℝ))| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; exact_mod_cast h1
  have hb := Real.exp_bound hx (n := expM) (by decide)
  have hs := expSum_cast expM (-y)
  have hr : ((expRem y : ℚ) : ℝ) =
      |(-(y : ℝ))| ^ expM * ((expM.succ : ℝ) / ((expM.factorial : ℝ) * expM)) := by
    rw [abs_neg]
    rcases expRem_cast y with e | e
    · exact e
    · exact absurd e (not_lt.mpr h0)
  push_cast at hs ⊢
  rw [hs, hr]
  constructor <;> linarith [(abs_le.1 hb).1, (abs_le.1 hb).2]

theorem exp_half_sq (x : ℝ) : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
  rw [← Real.exp_add]; ring_nf

/-- `e^x ≤ expUpH j x` for `0 ≤ x ≤ 2^j`. -/
theorem expUpH_spec : ∀ (j : ℕ) {x : ℚ}, 0 ≤ x → x ≤ 2 ^ j → Real.exp x ≤ expUpH j x
  | 0, x, h0, h1 => expUp_spec h0 (by simpa using h1)
  | j + 1, x, h0, h1 => by
    have ih := expUpH_spec j (x := x / 2) (by positivity) (by rw [pow_succ] at h1; linarith)
    have e : ((expUpH (j + 1) x : ℚ) : ℝ) = (expUpH j (x / 2) : ℝ) * (expUpH j (x / 2) : ℝ) := by
      simp [expUpH]
    rw [e, ← exp_half_sq]
    push_cast at ih
    exact mul_le_mul ih ih (Real.exp_pos _).le ((Real.exp_pos _).le.trans ih)

/-- `0 ≤ expLoNeg j y ≤ e^(-y) ≤ expUpNeg j y` for `0 ≤ y ≤ 2^j`. -/
theorem expNeg_spec : ∀ (j : ℕ) {y : ℚ}, 0 ≤ y → y ≤ 2 ^ j →
    0 ≤ expLoNeg j y ∧ (expLoNeg j y : ℝ) ≤ Real.exp (-(y : ℝ)) ∧
      Real.exp (-(y : ℝ)) ≤ expUpNeg j y
  | 0, y, h0, h1 => by
    have b := expNeg_base h0 (by simpa using h1)
    refine ⟨le_max_left _ _, ?_, b.2⟩
    simp only [expLoNeg, Rat.cast_max, Rat.cast_zero]
    exact max_le (Real.exp_pos _).le b.1
  | j + 1, y, h0, h1 => by
    obtain ⟨p, lo, up⟩ := expNeg_spec j (y := y / 2) (by positivity)
      (by rw [pow_succ] at h1; linarith)
    have e : -(y : ℝ) = -((y / 2 : ℚ) : ℝ) + -((y / 2 : ℚ) : ℝ) := by push_cast; ring
    have pe : (0 : ℝ) ≤ expLoNeg j (y / 2) := by exact_mod_cast p
    refine ⟨mul_nonneg p p, ?_, ?_⟩
    · simp only [expLoNeg, Rat.cast_mul]
      rw [e, Real.exp_add]
      exact mul_le_mul lo lo pe (Real.exp_pos _).le
    · simp only [expUpNeg, Rat.cast_mul]
      rw [e, Real.exp_add]
      exact mul_le_mul up up (Real.exp_pos _).le ((Real.exp_pos _).le.trans up)

theorem expLoA_spec {y : ℚ} (h0 : 0 ≤ y) :
    0 ≤ expLoA y ∧ (expLoA y : ℝ) ≤ Real.exp (-(y : ℝ)) := by
  unfold expLoA
  split_ifs with h
  · exact ⟨(expNeg_spec _ h0 h).1, (expNeg_spec _ h0 h).2.1⟩
  · exact ⟨le_rfl, by simpa using (Real.exp_pos _).le⟩

theorem expUpA_spec {y : ℚ} (h0 : 0 ≤ y) : Real.exp (-(y : ℝ)) ≤ expUpA y := by
  unfold expUpA
  split_ifs with h
  · exact (expNeg_spec _ h0 h).2.2
  · have hy : (0 : ℝ) ≤ y := by exact_mod_cast h0
    have : Real.exp (-(y : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simpa using this

/-! ### Folds over the box -/

theorem sumBelow_eq (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i ∈ range n, f i := by
  unfold sumBelow
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [sum_range_succ]

theorem allBelow_iff (n : ℕ) (p : ℕ → Bool) : allBelow n p = true ↔ ∀ i < n, p i = true := by
  simp [allBelow, List.all_eq_true, List.mem_range]

/-! ### The low modes -/

/-- The integer triple of a mode. -/
def ofMode3 (l : Mode) : Z3 := (l 0, l 1, l 2)

theorem toMode_ofMode3 (l : Mode) : toMode (ofMode3 l) = l := by
  funext i; fin_cases i <;> rfl

theorem nn_ofMode3 (l : Mode) :
    nn (ofMode3 l) = (15 * l 0) ^ 2 + (10 * l 1) ^ 2 + (6 * l 2) ^ 2 := by
  simp only [nn, dot3, wave, factors, ofMode3]; ring

/-- A lattice mode has `7 ∣ adj K l`. -/
theorem inK_of_mem {l : Mode} (hl : l ∈ fixtureLattice) : inK (ofMode3 l) = true := by
  obtain ⟨m, hm⟩ := mem_latticeOf.mp hl
  have e : ∀ i, l i = fixtureK.mulVec m i := fun i => by rw [hm]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, fixtureK] at e0 e1 e2
  have a0 : -l 0 + 5 * l 1 + 3 * l 2 = 7 * m 0 := by rw [e0, e1, e2]; ring
  have a1 : 2 * l 0 - 3 * l 1 + l 2 = 7 * m 1 := by rw [e0, e1, e2]; ring
  have a2 : 3 * l 0 - l 1 - 2 * l 2 = 7 * m 2 := by rw [e0, e1, e2]; ring
  simp only [inK, ofMode3, a0, a1, a2, Int.mul_emod_right, beq_self_eq_true, Bool.and_self]

/-- `|kappa_l| ≤ Lc` and `(15 Lc)^2 < (F + 1) piLo^2` give `|n(l)|^2 ≤ F`. -/
theorem nn_le_of_kappa {l : Mode} {Lc F : ℕ} (hk : ‖kappa fixtureLengths l‖ ≤ Lc)
    (hF : (((15 * Lc : ℕ) : ℚ)) ^ 2 < ((F : ℚ) + 1) * SchurReplay.piLo ^ 2) :
    nn (ofMode3 l) ≤ F := by
  have hsq := BRecord.kappa_sq (ofMode3 l)
  rw [toMode_ofMode3] at hsq
  have hD : (problem.D : ℝ) = 15 := by norm_num [problem]
  rw [hD] at hsq
  have k2 : ‖kappa fixtureLengths l‖ ^ 2 ≤ (Lc : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hq : (((15 * Lc : ℕ) : ℚ) : ℝ) ^ 2 < (((F : ℚ) + 1 : ℚ) : ℝ) * (SchurReplay.piLo : ℝ) ^ 2 := by
    exact_mod_cast hF
  push_cast at hq
  have pi2 : (SchurReplay.piLo : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ SchurReplay.piLo_nonneg SchurReplay.piLo_lt.le 2
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hF0 : (0 : ℝ) ≤ (F : ℝ) + 1 := by positivity
  have h1 : Real.pi ^ 2 * (nn (ofMode3 l) : ℝ) ≤ (15 * (Lc : ℝ)) ^ 2 := by
    have : (Real.pi / 15) ^ 2 * (nn (ofMode3 l) : ℝ) ≤ (Lc : ℝ) ^ 2 := hsq ▸ k2
    have e : Real.pi ^ 2 * (nn (ofMode3 l) : ℝ) = 15 ^ 2 * ((Real.pi / 15) ^ 2 * nn (ofMode3 l)) := by
      ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have h2 : Real.pi ^ 2 * (nn (ofMode3 l) : ℝ) < Real.pi ^ 2 * ((F : ℝ) + 1) := by
    calc _ ≤ (15 * (Lc : ℝ)) ^ 2 := h1
      _ < ((F : ℝ) + 1) * (SchurReplay.piLo : ℝ) ^ 2 := hq
      _ ≤ ((F : ℝ) + 1) * Real.pi ^ 2 := mul_le_mul_of_nonneg_left pi2 hF0
      _ = _ := by ring
  have h3 : (nn (ofMode3 l) : ℝ) < (F : ℝ) + 1 := lt_of_mul_lt_mul_left h2 hpi.le
  have h4 : nn (ofMode3 l) < (F : ℤ) + 1 := by exact_mod_cast h3
  omega

/-- `c^2 l^2 ≤ F < c^2 (b + 1)^2` gives `|l| ≤ b`. -/
theorem abs_le_of_box {x : ℤ} {c F b : ℕ} (hc : 0 < c) (hx : ((c : ℤ) * x) ^ 2 ≤ F)
    (hb : F < c * c * ((b + 1) * (b + 1))) : |x| ≤ b := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have h : ((c : ℤ) * x) ^ 2 < ((c : ℤ) * ((b : ℤ) + 1)) ^ 2 := by
    calc ((c : ℤ) * x) ^ 2 ≤ (F : ℤ) := hx
      _ < _ := by
        have : (F : ℤ) < ((c * c * ((b + 1) * (b + 1)) : ℕ) : ℤ) := by exact_mod_cast hb
        push_cast at this; nlinarith
  have := abs_lt_of_sq_lt_sq h (by positivity)
  rw [abs_mul, abs_of_pos hc'] at this
  have : |x| < (b : ℤ) + 1 := lt_of_mul_lt_mul_left this hc'.le
  omega

/-- The squared weight of a counted point is at most its term over `wD`. -/
theorem weight_sq_le {l : Z3} {F : ℕ} (hc : counted F l = true) (hok : convOk F l = true) :
    weight (1 / 50) fixtureLengths (toMode l) ^ 2 ≤ (convTerm F l : ℝ) / wD := by
  have hx : xConv l ≤ 2 ^ halv (xConv l) := by
    simpa [convOk, hc] using hok
  have hk := qUp_spec l
  have hu := upNat_spec (2 * sigB * qUp l) (D := 2 ^ 64) (by positivity)
  have x0 : (0 : ℚ) ≤ xConv l := by unfold xConv; positivity
  have e1 := expUpH_spec (halv (xConv l)) x0 hx
  have hw := upNat_spec (expUpH (halv (xConv l)) (xConv l)) (D := wD) (by unfold wD; positivity)
  have hxc : ((xConv l : ℚ) : ℝ) = (upNat (2 * sigB * qUp l) (2 ^ 64) : ℝ) / (2 ^ 64 : ℕ) := by
    simp [xConv]
  rw [weight, sq, ← Real.exp_add]
  have hterm : (convTerm F l : ℝ) = upNat (expUpH (halv (xConv l)) (xConv l)) wD := by
    simp [convTerm, hc]
  rw [hterm]
  refine le_trans (Real.exp_le_exp.mpr ?_) (e1.trans hw)
  rw [hxc]
  push_cast at hu ⊢
  have : (sigB : ℝ) = 1 / 50 := by norm_num [sigB]
  rw [this] at hu
  linarith

/-- `lowConst (1/50) fixtureLengths Λ_K Lc ≤ Cq √30` from the native check. -/
theorem conversion_spec {Lc F : ℕ} {Cq : ℚ} (h : checkConversion Lc F Cq = true) :
    lowConst (1 / 50) fixtureLengths fixtureLattice Lc ≤ Cq * Real.sqrt 30 := by
  simp only [checkConversion, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hC, hF⟩, hb0⟩, hb1⟩, hb2⟩, hall⟩, hsum⟩ := h
  set b0 := boxB F 15
  set b1 := boxB F 10
  set b2 := boxB F 6
  set G : ℕ × ℕ × ℕ → ℝ := fun p => (convTerm F (boxPt b0 b1 b2 p.1 p.2.1 p.2.2) : ℝ) / wD
  set φ : Mode → ℕ × ℕ × ℕ := fun l => ((l 0 + b0).toNat, (l 1 + b1).toNat, (l 2 + b2).toNat)
  have low : ∀ l ∈ lowModes fixtureLengths fixtureLattice Lc,
      |l 0| ≤ b0 ∧ |l 1| ≤ b1 ∧ |l 2| ≤ b2 ∧ counted F (ofMode3 l) = true := by
    intro l hl
    simp only [lowModes, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hl
    obtain ⟨hΛ, h0, hk⟩ := hl
    have hn := nn_le_of_kappa hk hF
    rw [nn_ofMode3] at hn
    refine ⟨abs_le_of_box (c := 15) (by norm_num)
      (by push_cast; nlinarith [sq_nonneg (15 * l 0), sq_nonneg (10 * l 1), sq_nonneg (6 * l 2)]) hb0,
      abs_le_of_box (c := 10) (by norm_num)
      (by push_cast; nlinarith [sq_nonneg (15 * l 0), sq_nonneg (10 * l 1), sq_nonneg (6 * l 2)]) hb1,
      abs_le_of_box (c := 6) (by norm_num)
      (by push_cast; nlinarith [sq_nonneg (15 * l 0), sq_nonneg (10 * l 1), sq_nonneg (6 * l 2)]) hb2, ?_⟩
    have hz : ofMode3 l ≠ (0, 0, 0) := fun e => h0 (by
      rw [← toMode_ofMode3 l, e]; funext i; fin_cases i <;> rfl)
    have hn' := nn_le_of_kappa hk hF
    simp only [counted, inK_of_mem hΛ, Bool.and_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq]
    exact ⟨hz, hn'⟩
  have back : ∀ l ∈ lowModes fixtureLengths fixtureLattice Lc,
      boxPt b0 b1 b2 (φ l).1 (φ l).2.1 (φ l).2.2 = ofMode3 l := by
    intro l hl
    obtain ⟨a0, a1, a2, -⟩ := low l hl
    simp only [boxPt, φ, ofMode3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> [have := abs_le.mp a0; have := abs_le.mp a1; have := abs_le.mp a2] <;>
      omega
  have inj : Set.InjOn φ (lowModes fixtureLengths fixtureLattice Lc) := by
    intro l hl l' hl' e
    rw [← toMode_ofMode3 l, ← toMode_ofMode3 l', ← back l hl, ← back l' hl', e]
  have box : ∀ l ∈ lowModes fixtureLengths fixtureLattice Lc,
      φ l ∈ range (2 * b0 + 1) ×ˢ (range (2 * b1 + 1) ×ˢ range (2 * b2 + 1)) := by
    intro l hl
    obtain ⟨a0, a1, a2, -⟩ := low l hl
    have := abs_le.mp a0
    have := abs_le.mp a1
    have := abs_le.mp a2
    simp only [φ, mem_product, mem_range]
    omega
  have Gnn : ∀ p, 0 ≤ G p := fun p => by positivity
  have term : ∀ l ∈ lowModes fixtureLengths fixtureLattice Lc,
      weight (1 / 50) fixtureLengths l ^ 2 ≤ G (φ l) := by
    intro l hl
    obtain ⟨-, -, -, hc⟩ := low l hl
    have hb := box l hl
    simp only [mem_product, mem_range] at hb
    have hok := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ((allBelow_iff _ _).mp hall _ hb.1)
      _ hb.2.1) _ hb.2.2
    simp only [G]
    rw [back l hl] at hok ⊢
    have := weight_sq_le hc hok
    rwa [toMode_ofMode3] at this
  have total : ∑ l ∈ lowModes fixtureLengths fixtureLattice Lc,
      weight (1 / 50) fixtureLengths l ^ 2 ≤ (convSum F b0 b1 b2 : ℝ) / wD := by
    calc _ ≤ ∑ l ∈ lowModes fixtureLengths fixtureLattice Lc, G (φ l) := sum_le_sum term
      _ = ∑ p ∈ (lowModes fixtureLengths fixtureLattice Lc).image φ, G p := (sum_image inj).symm
      _ ≤ ∑ p ∈ range (2 * b0 + 1) ×ˢ (range (2 * b1 + 1) ×ˢ range (2 * b2 + 1)), G p :=
          sum_le_sum_of_subset_of_nonneg (by
            intro p hp
            obtain ⟨l, hl, rfl⟩ := mem_image.mp hp
            exact box l hl) fun p _ _ => Gnn p
      _ = (convSum F b0 b1 b2 : ℝ) / wD := by
          rw [sum_product, convSum, sumBelow_eq, Nat.cast_sum, sum_div]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_product, sumBelow_eq, Nat.cast_sum, sum_div]
          refine sum_congr rfl fun j _ => ?_
          rw [sumBelow_eq, Nat.cast_sum, sum_div]
  have hs : (convSum F b0 b1 b2 : ℝ) / wD ≤ 30 * (Cq : ℝ) ^ 2 := by
    have : ((convSum F b0 b1 b2 : ℚ) : ℝ) ≤ ((30 * Cq ^ 2 * (wD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hsum
    push_cast at this
    rw [div_le_iff₀ (by unfold wD; positivity)]
    linarith
  have hC' : (0 : ℝ) ≤ Cq := by exact_mod_cast hC
  unfold lowConst
  calc Real.sqrt _ ≤ Real.sqrt (30 * (Cq : ℝ) ^ 2) := Real.sqrt_le_sqrt (total.trans hs)
    _ = Cq * Real.sqrt 30 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hC', mul_comm]

end Navier.Stokes3Analytic.BernsteinDefect

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.expUpH_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.expUpH_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.expLoA_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.expLoA_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.expUpA_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.expUpA_spec

/-- info: 'Navier.Stokes3Analytic.BernsteinDefect.conversion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.BernsteinDefect.conversion_spec
