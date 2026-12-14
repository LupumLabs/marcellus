import Navier.Stokes3Analytic.TubeRecords

/-! The closed-form envelopes of one tube cell and the finite guard of `tube/envelope.rs`.

In the local time `s ∈ [0, h]` of a cell, the `L^2` envelope is `dEnv ε a D₀ s = ε/a + (D₀ - ε/a)
e^(-a s)` and the base tail `wEnv λ a p q ε D₀ W₀ s` the solution of `W' = -λ W + p dEnv + q`,
`W(0) = W₀` (`wEnv_hasDerivAt`, `λ ≠ 0`, `λ ≠ a`): `A + B e^(-a s) + (W₀ - A - B) e^(-λ s)` with
`A = (q + p ε/a)/λ`, `B = p (D₀ - ε/a)/(λ - a)`, the `ExpSum::solve` of `envelope.rs` on the rates
`{0, a, λ}`. `wEnv_upper` is `UpperSlope` by `upperSlope_of_deriv` for any `f ≤ W'`.

The guard of `TubeInputs::propagate` is the finite form `C max(D₀, D₁) + max(W₀, (p max(D₀, D₁) +
q)/λ) < R`. Its argument: `dEnv` is monotone in `s`, so `dEnv ≤ max(D₀, dEnv h) ≤ max(D₀, D₁)` on
the cell (`dEnv_le_max`); `e^(λ s) (W - K)` is antitone for `K = max(W₀, F/λ)`, `F ≥ p dEnv + q`
(`wEnv_le`); together `cell_guard`. `envelope_eq` reads the Lean energy envelope of `TubeRecords`
at node values `D c/√30` as `dEnv/√30`, the Rust `L^2` envelope in the coefficient energy. -/

namespace Navier.Stokes3Analytic.TubeEnvelope

open Set Real TubeBarrier

/-- `ε/a + (D₀ - ε/a) e^(-a s)`. -/
noncomputable def dEnv (ε a D₀ s : ℝ) : ℝ := ε / a + (D₀ - ε / a) * exp (-(a * s))

/-- The solution of `W' = -λ W + p dEnv + q`, `W(0) = W₀`. -/
noncomputable def wEnv (lam a p q ε D₀ W₀ s : ℝ) : ℝ :=
  (q + p * (ε / a)) / lam + p * (D₀ - ε / a) / (lam - a) * exp (-(a * s)) +
    (W₀ - (q + p * (ε / a)) / lam - p * (D₀ - ε / a) / (lam - a)) * exp (-(lam * s))

theorem hasDerivAt_decay (r s : ℝ) :
    HasDerivAt (fun s => exp (-(r * s))) (-r * exp (-(r * s))) s := by
  have := ((hasDerivAt_id s).const_mul r).neg.exp
  simpa [mul_comm] using this

theorem wEnv_zero (lam a p q ε D₀ W₀ : ℝ) : wEnv lam a p q ε D₀ W₀ 0 = W₀ := by
  simp [wEnv]

/-- `W' = -λ W + p dEnv + q`. -/
theorem wEnv_hasDerivAt {lam a p q ε D₀ W₀ : ℝ} (hl : lam ≠ 0) (ha : lam - a ≠ 0) (s : ℝ) :
    HasDerivAt (wEnv lam a p q ε D₀ W₀)
      (-lam * wEnv lam a p q ε D₀ W₀ s + p * dEnv ε a D₀ s + q) s := by
  have h := (((hasDerivAt_decay a s).const_mul (p * (D₀ - ε / a) / (lam - a))).const_add
    ((q + p * (ε / a)) / lam)).add ((hasDerivAt_decay lam s).const_mul
      (W₀ - (q + p * (ε / a)) / lam - p * (D₀ - ε / a) / (lam - a)))
  refine h.congr_deriv ?_
  simp only [wEnv, dEnv]
  field_simp
  ring

theorem continuous_wEnv {lam a p q ε D₀ W₀ : ℝ} (hl : lam ≠ 0) (ha : lam - a ≠ 0) :
    Continuous (wEnv lam a p q ε D₀ W₀) :=
  continuous_iff_continuousAt.mpr fun s => (wEnv_hasDerivAt hl ha s).continuousAt

/-- `wEnv` on a cell from `τ` is an upper solution of any `f ≤ -λ W + p dEnv + q`. -/
theorem wEnv_upper {lam a p q ε D₀ W₀ τ τ' : ℝ} {f : ℝ → ℝ} (hl : lam ≠ 0) (ha : lam - a ≠ 0)
    (hf : ∀ x ∈ Ico τ τ', f x ≤ -lam * wEnv lam a p q ε D₀ W₀ (x - τ) +
      p * dEnv ε a D₀ (x - τ) + q) :
    UpperSlope (fun x => wEnv lam a p q ε D₀ W₀ (x - τ)) f τ τ' :=
  upperSlope_of_deriv (fun x _ => ((wEnv_hasDerivAt hl ha (x - τ)).comp_sub_const x τ).hasDerivWithinAt)
    hf

/-- `dEnv` lies between its values at `0` and `h`. -/
theorem dEnv_le_max {ε a D₀ h s : ℝ} (ha : 0 ≤ a) (hs : s ∈ Icc 0 h) :
    dEnv ε a D₀ s ≤ max D₀ (dEnv ε a D₀ h) := by
  have e1 : exp (-(a * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hs.1])
  have e2 : exp (-(a * h)) ≤ exp (-(a * s)) := exp_le_exp.mpr (by nlinarith [hs.2])
  rcases le_or_gt 0 (D₀ - ε / a) with hM | hM
  · refine le_max_of_le_left ?_
    have := mul_le_mul_of_nonneg_left e1 hM
    simp only [dEnv]; linarith
  · refine le_max_of_le_right ?_
    have := mul_le_mul_of_nonpos_left e2 hM.le
    simp only [dEnv]; linarith

/-- `dEnv ≥ 0` from `ε/a ≥ 0`, `D₀ ≥ 0` and `a s ≥ 0`. -/
theorem dEnv_nonneg {ε a D₀ s : ℝ} (hε : 0 ≤ ε / a) (hD : 0 ≤ D₀) (hs : 0 ≤ a * s) :
    0 ≤ dEnv ε a D₀ s := by
  have e1 : exp (-(a * s)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have e0 := (exp_pos (-(a * s))).le
  have : dEnv ε a D₀ s = ε / a * (1 - exp (-(a * s))) + D₀ * exp (-(a * s)) := by
    simp only [dEnv]; ring
  rw [this]
  exact add_nonneg (mul_nonneg hε (by linarith)) (mul_nonneg hD e0)

/-- `F ≥ p dEnv + q` on the cell, `W₀ ≤ K`, `F ≤ λ K` give `wEnv ≤ K` on the cell. -/
theorem wEnv_le {lam a p q ε D₀ W₀ h F K : ℝ} (hl : 0 < lam) (ha : lam - a ≠ 0)
    (hF : ∀ s ∈ Icc 0 h, p * dEnv ε a D₀ s + q ≤ F) (hK : W₀ ≤ K) (hFK : F ≤ lam * K) :
    ∀ s ∈ Icc 0 h, wEnv lam a p q ε D₀ W₀ s ≤ K := by
  set W := wEnv lam a p q ε D₀ W₀
  set g : ℝ → ℝ := fun s => exp (lam * s) * (W s - K)
  have dg : ∀ s, HasDerivAt g (exp (lam * s) * (p * dEnv ε a D₀ s + q - lam * K)) s := by
    intro s
    have e := ((hasDerivAt_id s).const_mul lam).exp
    have w := (wEnv_hasDerivAt (p := p) (q := q) (ε := ε) (D₀ := D₀) (W₀ := W₀) hl.ne' ha s).sub_const K
    refine (e.mul w).congr_deriv ?_
    try simp only [id]
    ring
  have anti : AntitoneOn g (Icc 0 h) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 h)
      (continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt).continuousOn
      (fun s _ => (dg s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have := hF s (Ioo_subset_Icc_self hs)
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hs.1.trans hs.2⟩
  have := anti h0 hs hs.1
  have hW0 : W 0 = W₀ := wEnv_zero lam a p q ε D₀ W₀
  simp only [g, mul_zero, exp_zero, one_mul, hW0] at this
  have hpos := exp_pos (lam * s)
  by_contra hc
  have : 0 < exp (lam * s) * (W s - K) := mul_pos hpos (by linarith)
  linarith

/-- The finite guard of the Rust check: on the cell `C' dEnv + wEnv < R` for any `0 ≤ C' ≤ C`. -/
theorem cell_guard {lam a p q ε D₀ D₁ W₀ h C C' R : ℝ} (hl : 0 < lam) (ha : lam - a ≠ 0)
    (ha0 : 0 ≤ a) (hp : 0 ≤ p) (hε : 0 ≤ ε / a) (hD : 0 ≤ D₀) (hC' : 0 ≤ C') (hC : C' ≤ C)
    (step : dEnv ε a D₀ h ≤ D₁)
    (hR : C * max D₀ D₁ + max W₀ ((p * max D₀ D₁ + q) / lam) < R) :
    ∀ s ∈ Icc 0 h, C' * dEnv ε a D₀ s + wEnv lam a p q ε D₀ W₀ s < R := by
  intro s hs
  have hd : ∀ s ∈ Icc 0 h, dEnv ε a D₀ s ≤ max D₀ D₁ := fun s hs =>
    (dEnv_le_max ha0 hs).trans (max_le_max le_rfl step)
  have hw := wEnv_le (lam := lam) (a := a) (p := p) (ε := ε) (D₀ := D₀) (q := q) (W₀ := W₀)
    (F := p * max D₀ D₁ + q)
    (K := max W₀ ((p * max D₀ D₁ + q) / lam)) hl ha
    (fun s hs => by linarith [mul_le_mul_of_nonneg_left (hd s hs) hp]) (le_max_left _ _)
    ((div_le_iff₀' hl).mp (le_max_right W₀ ((p * max D₀ D₁ + q) / lam))) s hs
  have hn := dEnv_nonneg (s := s) hε hD (mul_nonneg ha0 hs.1)
  have : C' * dEnv ε a D₀ s ≤ C * max D₀ D₁ :=
    (mul_le_mul_of_nonneg_right hC hn).trans (mul_le_mul_of_nonneg_left (hd s hs) (hC'.trans hC))
  linarith

/-- `c e ≤ c up` or `c lo` by the sign of `c`, for `lo ≤ e ≤ up`. -/
theorem mul_le_encl {c e lo up : ℝ} (hlo : lo ≤ e) (hup : e ≤ up) :
    c * e ≤ if 0 ≤ c then c * up else c * lo := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hup h
  · exact mul_le_mul_of_nonpos_left hlo (not_le.mp h).le

/-- The node value of `dEnv` from an enclosure of `e^(-a h)`. -/
theorem dEnv_at_le {ε a D₀ h lo up : ℝ} (hlo : lo ≤ exp (-(a * h))) (hup : exp (-(a * h)) ≤ up) :
    dEnv ε a D₀ h ≤ ε / a + if 0 ≤ D₀ - ε / a then (D₀ - ε / a) * up else (D₀ - ε / a) * lo := by
  have := mul_le_encl (c := D₀ - ε / a) hlo hup
  simp only [dEnv]; linarith

/-- The node value of `wEnv` from enclosures of `e^(-a h)` and `e^(-λ h)`. -/
theorem wEnv_at_le {lam a p q ε D₀ W₀ h lo up lo' up' : ℝ} (hlo : lo ≤ exp (-(a * h)))
    (hup : exp (-(a * h)) ≤ up) (hlo' : lo' ≤ exp (-(lam * h))) (hup' : exp (-(lam * h)) ≤ up') :
    let A := (q + p * (ε / a)) / lam
    let B := p * (D₀ - ε / a) / (lam - a)
    wEnv lam a p q ε D₀ W₀ h ≤ A + (if 0 ≤ B then B * up else B * lo) +
      if 0 ≤ W₀ - A - B then (W₀ - A - B) * up' else (W₀ - A - B) * lo' := by
  intro A B
  have h1 := mul_le_encl (c := B) hlo hup
  have h2 := mul_le_encl (c := W₀ - A - B) hlo' hup'
  simp only [wEnv]; linarith

open TubeRecords BernsteinDefect in
/-- The energy envelope of `TubeRecords` at node values `D c/√30` and rate `a` is `dEnv/√30`. -/
theorem envelope_eq (R : BRecord) (a : ℝ) (D : ℕ → ℝ) (c : ℕ) (t : ℝ) :
    envelope R (fun _ => a) (fun c => D c / Real.sqrt 30) c t =
      dEnv (R.epsC c) a (D c) (t - R.τ c) / Real.sqrt 30 := by
  simp only [envelope, dEnv]
  ring

end Navier.Stokes3Analytic.TubeEnvelope

/-! ### Axiom guards -/

/-- info: 'Navier.Stokes3Analytic.TubeEnvelope.wEnv_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnvelope.wEnv_hasDerivAt

/-- info: 'Navier.Stokes3Analytic.TubeEnvelope.wEnv_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnvelope.wEnv_upper

/-- info: 'Navier.Stokes3Analytic.TubeEnvelope.wEnv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnvelope.wEnv_le

/-- info: 'Navier.Stokes3Analytic.TubeEnvelope.cell_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnvelope.cell_guard

/-- info: 'Navier.Stokes3Analytic.TubeEnvelope.envelope_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.TubeEnvelope.envelope_eq
