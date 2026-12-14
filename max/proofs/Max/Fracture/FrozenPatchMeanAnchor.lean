import Max.Fracture.FrozenPatchUnknownSupport
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.Round

/-! # Three rational atoms with a prescribed mean node

For the capture `(8, 5, 29/8)`, the middle node is `5/8`. The two gaps
uniquely determine the weights. A target in the open heat interval admits
such a positive rational fit exactly when its Eisenstein conic has a rational point.
This is equivalent to even signed valuations at all primes congruent to two modulo three.
-/

namespace Max.FrozenPatchMeanAnchor

open Max.FrozenPatchMomentCertificates Max.FrozenPatchUnknownSupport
open Set

set_option autoImplicit false

noncomputable section

def normForm {F : Type*} [CommSemiring F] (x y : F) : F := x ^ 2 + x * y + y ^ 2

def level {F : Type*} [Field F] (h : F) : F := 9061 / 768 - 4 * h

/-- The ordered nodes have left and right gaps `p,q` from the fixed mean. -/
def nodes (p q : ℝ) : Fin 3 → ℝ := ![5 / 8 - p, 5 / 8, 5 / 8 + q]

def weights {F : Type*} [Field F] (p q : F) : Fin 3 → F :=
  ![1 / (2 * p * (p + q)), 8 - 1 / (2 * p * q), 1 / (2 * q * (p + q))]

/-- Ordered, distinct rational nodes in the closed support, with arbitrary positive
rational masses replayed against the physical capture and heat. -/
def MeanAnchoredFit (h : ℚ) : Prop :=
  ∃ p q : ℚ, 0 < p ∧ p ≤ 13 / 8 ∧ 0 < q ∧ q ≤ 3 / 8 ∧
    ∃ g : Fin 3 → ℚ, (∀ i, 0 < g i) ∧
      MatchesCapture (nodes p q) (fun i => (g i : ℝ)) ∧
      heat (nodes p q) (fun i => (g i : ℝ)) = (h : ℝ)

private theorem capture_straddles_mean {e g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i)
    (hc : MatchesCapture e g) : (∃ i, e i < 5 / 8) ∧ (∃ i, 5 / 8 < e i) := by
  have mass : ∑ i, g i = 8 := by simpa [moment] using hc.mass
  have first : ∑ i, g i * e i = 5 := by simpa [moment] using hc.first
  have centered : ∑ i, g i * (e i - 5 / 8) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, first]
    norm_num
  have nonconstant := not_constant hc (5 / 8)
  have cannot (zero : ∀ i, g i * (e i - 5 / 8) = 0) : False := by
    apply nonconstant
    exact fun i => sub_eq_zero.mp ((mul_eq_zero.mp (zero i)).resolve_left (hg i).ne')
  constructor <;> by_contra! hn
  · have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (hg i).le (sub_nonneg.mpr (hn i)))).mp centered
    exact cannot (fun i => zero i (Finset.mem_univ _))
  · have zero := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hg i).le (sub_nonpos.mpr (hn i)))).mp centered
    exact cannot (fun i => zero i (Finset.mem_univ _))

/-- The gap description is equivalent to three actual rational rows in any
order. Distinctness, closed support, positive weights and the mean-node
requirement are explicit in this formulation. -/
theorem meanAnchoredFit_iff_three_rows (h : ℚ) :
    MeanAnchoredFit h ↔ ∃ e g : Fin 3 → ℚ, Function.Injective e ∧
      (∃ j, e j = 5 / 8) ∧ (∀ i, e i ∈ Icc (-1 : ℚ) 1) ∧ (∀ i, 0 < g i) ∧
      MatchesCapture (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) ∧
      heat (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) = (h : ℝ) := by
  constructor
  · rintro ⟨p, q, hp, hpl, hq, hqu, g, hg, hc, hh⟩
    let e : Fin 3 → ℚ := ![5 / 8 - p, 5 / 8, 5 / 8 + q]
    have casted : (fun i => (e i : ℝ)) = nodes p q := by
      funext i
      fin_cases i <;> simp [e, nodes]
    refine ⟨e, g, ?_, ⟨1, rfl⟩, ?_, hg, casted ▸ hc, casted ▸ hh⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;> linarith
    · intro i
      fin_cases i <;> constructor <;> dsimp [e] <;> linarith
  · rintro ⟨e, g, _, ⟨j, hj⟩, hs, hg, hc, hh⟩
    have pos (i) : 0 < (g i : ℝ) := by exact_mod_cast hg i
    obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := capture_straddles_mean pos hc
    have hl' : e l < 5 / 8 := by apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact hl
    have hr' : 5 / 8 < e r := by apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact hr
    have lj : l ≠ j := fun eq => (hl'.ne (eq ▸ hj))
    have jr : j ≠ r := fun eq => (hr'.ne' (eq ▸ hj))
    have lr : l ≠ r := fun eq => (hl'.trans hr').ne (congrArg e eq)
    let f : Fin 3 → Fin 3 := ![l, j, r]
    have inj : Function.Injective f := by
      intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all [f, ne_comm]
    let σ := Equiv.ofBijective f inj.bijective_of_finite
    let p := 5 / 8 - e l
    let q := e r - 5 / 8
    let w (i : Fin 3) := g (σ i)
    have eq : (fun i => (e (σ i) : ℝ)) = nodes p q := by
      funext i
      fin_cases i <;> simp [σ, f, nodes, p, q, hj]
    have row (k : ℕ) : moment (nodes p q) (fun i => (w i : ℝ)) k =
        moment (fun i => (e i : ℝ)) (fun i => (g i : ℝ)) k := by
      rw [← eq]
      exact σ.sum_comp (fun i => (g i : ℝ) * (e i : ℝ) ^ k)
    refine ⟨p, q, sub_pos.mpr hl', ?_, sub_pos.mpr hr', ?_, w, fun i => hg (σ i),
      ⟨(row 0).trans hc.mass, (row 1).trans hc.first, (row 2).trans hc.second⟩, ?_⟩
    · dsimp [p]
      linarith only [(hs l).1]
    · dsimp [q]
      linarith only [(hs r).2]
    · rw [heat_eq_second_sub_fourth, row 2, row 4, ← heat_eq_second_sub_fourth, hh]

private theorem moment_nodes (p q : ℝ) (g : Fin 3 → ℝ) (k : ℕ) :
    moment (nodes p q) g k =
      g 0 * (5 / 8 - p) ^ k + g 1 * (5 / 8) ^ k + g 2 * (5 / 8 + q) ^ k := by
  simp [moment, Fin.sum_univ_succ, nodes, add_assoc]

theorem capture_iff_weights {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (g : Fin 3 → ℝ) :
    MatchesCapture (nodes p q) g ↔ g = weights p q := by
  have hs := add_pos hp hq
  constructor
  · intro hc
    have mass := hc.mass
    have first := hc.first
    have second := hc.second
    simp only [moment_nodes, pow_zero, pow_one, mul_one] at mass first second
    have center₁ : -p * g 0 + q * g 2 = 0 := by
      linear_combination first - 5 / 8 * mass
    have center₂ : p ^ 2 * g 0 + q ^ 2 * g 2 = 1 / 2 := by
      linear_combination second - 5 / 4 * first + 25 / 64 * mass
    have left : g 0 = 1 / (2 * p * (p + q)) := by
      apply (eq_div_iff (by positivity)).mpr
      linear_combination 2 * center₂ - 2 * q * center₁
    have right : g 2 = 1 / (2 * q * (p + q)) := by
      apply (eq_div_iff (by positivity)).mpr
      linear_combination 2 * center₂ + 2 * p * center₁
    have middle : g 1 = 8 - 1 / (2 * p * q) := by
      rw [left, right] at mass
      calc
        g 1 = 8 - 1 / (2 * p * (p + q)) - 1 / (2 * q * (p + q)) := by linarith
        _ = _ := by field_simp [hp.ne', hq.ne', hs.ne']; ring
    funext i
    fin_cases i
    · exact left
    · exact middle
    · exact right
  · rintro rfl
    constructor <;> rw [moment_nodes] <;> simp [weights] <;>
      field_simp [hp.ne', hq.ne', hs.ne'] <;> ring

theorem weights_pos_iff {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {p q : F} (hp : 0 < p) (hq : 0 < q) :
    (∀ i, 0 < weights p q i) ↔ 1 / 16 < p * q := by
  have hm : 0 < 8 - 1 / (2 * p * q) ↔ 1 / 16 < p * q := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    exact hm.mp (h 1)
  · intro h i
    fin_cases i
    · change 0 < 1 / (2 * p * (p + q))
      positivity
    · exact hm.mpr h
    · change 0 < 1 / (2 * q * (p + q))
      positivity

theorem capture_fourth_moment {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {g : Fin 3 → ℝ} (hc : MatchesCapture (nodes p q) g) :
    moment (nodes p q) g 4 =
      (256 * (5 / 8 - p) ^ 2 + 256 * (5 / 8 - p) * (5 / 8 + q) +
       160 * (5 / 8 - p) + 256 * (5 / 8 + q) ^ 2 + 160 * (5 / 8 + q) + 725) / 512 := by
  rw [(capture_iff_weights hp hq g).mp hc, moment_nodes]
  simp [weights]
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne']
  ring

theorem capture_heat_conic {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {g : Fin 3 → ℝ} (hc : MatchesCapture (nodes p q) g) :
    normForm (5 / 6 - p) (5 / 6 + q) = level (heat (nodes p q) g) := by
  rw [level, heat_eq_second_sub_fourth, hc.second, capture_fourth_moment hp hq hc, normForm]
  ring

private theorem weights_ratCast (p q : ℚ) :
    (fun i => ((weights p q i : ℚ) : ℝ)) = weights (p : ℝ) (q : ℝ) := by
  funext i
  fin_cases i <;> simp [weights]

/-- This equivalence also retains boundary nodes in the closed support. -/
theorem fit_iff_guarded_conic (h : ℚ) :
    MeanAnchoredFit h ↔ ∃ p q : ℚ, 0 < p ∧ p ≤ 13 / 8 ∧ 0 < q ∧ q ≤ 3 / 8 ∧
      1 / 16 < p * q ∧ normForm (5 / 6 - p) (5 / 6 + q) = level h := by
  constructor
  · rintro ⟨p, q, hp, hpl, hq, hqu, g, hg, hc, hh⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hw := (capture_iff_weights hp' hq' _).mp hc
    have positive : ∀ i, 0 < weights (p : ℝ) (q : ℝ) i := by
      rw [← hw]
      intro i
      change (0 : ℝ) < (g i : ℝ)
      exact_mod_cast hg i
    have prod := (weights_pos_iff hp' hq').mp positive
    have conic := capture_heat_conic hp' hq' hc
    rw [hh] at conic
    refine ⟨p, q, hp, hpl, hq, hqu, ?_, ?_⟩
    · apply (Rat.cast_lt (K := ℝ)).mp
      push_cast
      exact prod
    · apply Rat.cast_injective (α := ℝ)
      unfold normForm level at conic ⊢
      push_cast
      exact conic
  · rintro ⟨p, q, hp, hpl, hq, hqu, hprod, hconic⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hc := (capture_iff_weights hp' hq' _).mpr (weights_ratCast p q)
    refine ⟨p, q, hp, hpl, hq, hqu, weights p q, (weights_pos_iff hp hq).mpr hprod, hc, ?_⟩
    have hreal : normForm (5 / 6 - (p : ℝ)) (5 / 6 + (q : ℝ)) = level (h : ℝ) := by
      unfold normForm level at hconic ⊢
      have e := congrArg (fun k : ℚ => (k : ℝ)) hconic
      push_cast at e
      exact e
    rw [capture_heat_conic hp' hq' hc] at hreal
    unfold level at hreal
    linarith only [hreal]

/-- All five strict inequalities for the two outer gaps. -/
def OpenGuards {F : Type*} [Field F] [LinearOrder F] (p q : F) : Prop :=
  0 < p ∧ p < 13 / 8 ∧ 0 < q ∧ q < 3 / 8 ∧ 1 / 16 < p * q

/-- Interpolate the gap pairs of the two endpoint contacts. Their products agree
at the endpoints and increase strictly above that value inside the segment. -/
theorem real_feasible_conic {h : ℝ} (hl : lowerHeat < h) (hu : h < upperHeat) :
    ∃ p q : ℝ, OpenGuards p q ∧ normForm (5 / 6 - p) (5 / 6 + q) = level h := by
  let s := Real.sqrt 29
  have hs : s ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs₅ : 5 < s := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs₆ : s < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let u := (5 + s) / 8
  let v := (s - 5) / 8
  have hul : 1 / 6 < u := by dsimp [u]; linarith only [hs₅]
  have hur : u < 13 / 8 := by dsimp [u]; linarith only [hs₆]
  have hvl : 0 < v := by dsimp [v]; linarith only [hs₅]
  have hvr : v < 3 / 8 := by dsimp [v]; linarith only [hs₆]
  have huv : u * v = 1 / 16 := by dsimp [u, v]; nlinarith only [hs]
  let p (t : ℝ) := (1 - t) / 6 + t * u
  let q (t : ℝ) := (1 - t) * (3 / 8) + t * v
  let f (t : ℝ) := (9061 / 768 - normForm (5 / 6 - p t) (5 / 6 + q t)) / 4
  have hzero : f 0 = lowerHeat := by norm_num [f, p, q, normForm, lowerHeat]
  have hone : f 1 = upperHeat := by
    dsimp [f, p, q, u, v, normForm, upperHeat]
    nlinarith only [hs]
  have cont : Continuous f := by dsimp [f, normForm, p, q]; fun_prop
  have hh : h ∈ Ioo (f 0) (f 1) := by rw [hzero, hone]; exact ⟨hl, hu⟩
  obtain ⟨t, ht, hit⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) cont.continuousOn hh
  obtain ⟨ht₀, ht₁⟩ := ht
  have pl : 1 / 6 < p t := by
    dsimp [p]
    nlinarith only [mul_pos ht₀ (sub_pos.mpr hul)]
  have pr : p t < u := by
    dsimp [p]
    nlinarith only [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hul)]
  have ql : v < q t := by
    dsimp [q]
    nlinarith only [mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hvr)]
  have qr : q t < 3 / 8 := by
    dsimp [q]
    nlinarith only [mul_pos ht₀ (sub_pos.mpr hvr)]
  have prod : p t * q t = (1 - t) / 16 + t * (u * v) +
      t * (1 - t) * (u - 1 / 6) * (3 / 8 - v) := by dsimp [p, q]; ring
  have strict := mul_pos (mul_pos (mul_pos ht₀ (sub_pos.mpr ht₁)) (sub_pos.mpr hul))
    (sub_pos.mpr hvr)
  refine ⟨p t, q t, ⟨lt_trans (by norm_num) pl, pr.trans hur, hvl.trans ql, qr, ?_⟩, ?_⟩
  · rw [prod, huv]
    linarith only [strict]
  · dsimp [f] at hit
    unfold level
    linarith only [hit]

private theorem chart_den_pos {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (t : F) : 0 < 1 + t + t ^ 2 := by
  nlinarith only [sq_nonneg (2 * t + 1)]

/-- Signed horizontal displacement to the second intersection along slope `t`. -/
def chordStep {F : Type*} [Field F] (x y t : F) : F :=
  -(2 * x + y + t * (x + 2 * y)) / (1 + t + t ^ 2)

theorem chord_on_conic {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y t : F) : normForm (x + chordStep x y t) (y + t * chordStep x y t) = normForm x y := by
  dsimp [normForm, chordStep]
  field_simp [(chart_den_pos t).ne']
  ring

/-- Rational points meet every nonempty open piece of a real level conic once
one rational seed is known. The second point on a vertical chord is rational too. -/
theorem rational_conic_meets_open (a b : ℚ) {x y : ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hxy : (x, y) ∈ U)
    (hc : normForm x y = normForm (a : ℝ) (b : ℝ)) :
    ∃ r s : ℚ, normForm r s = normForm a b ∧ ((r : ℝ), (s : ℝ)) ∈ U := by
  by_cases hx : x = (a : ℝ)
  · subst x
    have factor : (y - b) * (y + a + b) = 0 := by
      unfold normForm at hc
      linear_combination hc
    rcases mul_eq_zero.mp factor with h | h
    · have hy : y = b := sub_eq_zero.mp h
      exact ⟨a, b, rfl, hy ▸ hxy⟩
    · have hy : y = ((-a - b : ℚ) : ℝ) := by push_cast; linarith only [h]
      exact ⟨a, -a - b, by unfold normForm; ring, hy ▸ hxy⟩
  · let t := (y - (b : ℝ)) / (x - (a : ℝ))
    have incidence : y = (b : ℝ) + t * (x - a) := by
      dsimp [t]
      field_simp [sub_ne_zero.mpr hx]
      ring
    have factor : (x - a) * ((x - a) * (1 + t + t ^ 2) +
        (2 * (a : ℝ) + b + t * (a + 2 * b))) = 0 := by
      unfold normForm at hc
      rw [incidence] at hc
      linear_combination hc
    have hstep : chordStep (a : ℝ) (b : ℝ) t = x - a := by
      apply (div_eq_iff (chart_den_pos t).ne').mpr
      linarith only [(mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr hx)]
    let chart (u : ℝ) : ℝ × ℝ :=
      (a + chordStep (a : ℝ) b u, b + u * chordStep (a : ℝ) b u)
    have continuous : Continuous chart := by
      dsimp [chart, chordStep]
      fun_prop (disch := exact fun z => (chart_den_pos z).ne')
    have ht : chart t ∈ U := by
      simpa only [chart, hstep, add_sub_cancel, ← incidence] using hxy
    obtain ⟨u, hu⟩ := Rat.denseRange_cast.exists_mem_open (hU.preimage continuous)
      ⟨t, ht⟩
    refine ⟨a + chordStep a b u, b + u * chordStep a b u, chord_on_conic a b u, ?_⟩
    change chart (u : ℝ) ∈ U at hu
    dsimp [chart, chordStep] at hu ⊢
    push_cast
    exact hu

private def admissible : Set (ℝ × ℝ) :=
  {z | OpenGuards (5 / 6 - z.1) (z.2 - 5 / 6)}

private theorem admissible_open : IsOpen admissible := by
  let p (z : ℝ × ℝ) := 5 / 6 - z.1
  let q (z : ℝ × ℝ) := z.2 - 5 / 6
  have hp : Continuous p := continuous_const.sub continuous_fst
  have hq : Continuous q := continuous_snd.sub continuous_const
  exact (isOpen_lt continuous_const hp).inter ((isOpen_lt hp continuous_const).inter
    ((isOpen_lt continuous_const hq).inter ((isOpen_lt hq continuous_const).inter
      (isOpen_lt continuous_const (hp.mul hq)))))

/-- Complete rational-seed criterion throughout the strict heat interval. -/
theorem meanAnchoredFit_iff_rational_conic {h : ℚ}
    (hl : lowerHeat < (h : ℝ)) (hu : (h : ℝ) < upperHeat) :
    MeanAnchoredFit h ↔ ∃ a b : ℚ, normForm a b = level h := by
  rw [fit_iff_guarded_conic]
  constructor
  · rintro ⟨p, q, _, _, _, _, _, hit⟩
    exact ⟨5 / 6 - p, 5 / 6 + q, hit⟩
  · rintro ⟨a, b, seed⟩
    obtain ⟨p, q, guards, hconic⟩ := real_feasible_conic hl hu
    have hseed : normForm (a : ℝ) (b : ℝ) = level (h : ℝ) := by
      unfold normForm level at seed ⊢
      have casted := congrArg (fun v : ℚ => (v : ℝ)) seed
      push_cast at casted
      exact casted
    have hguard : (5 / 6 - p, 5 / 6 + q) ∈ admissible := by
      change OpenGuards (5 / 6 - (5 / 6 - p)) (5 / 6 + q - 5 / 6)
      simpa only [sub_sub_cancel, add_sub_cancel_left] using guards
    obtain ⟨r, s, hit, good⟩ := rational_conic_meets_open a b admissible_open hguard
      (hconic.trans hseed.symm)
    have hrat : OpenGuards (5 / 6 - r) (s - 5 / 6) := by
      unfold admissible at good
      change OpenGuards (5 / 6 - (r : ℝ)) ((s : ℝ) - 5 / 6) at good
      unfold OpenGuards at good ⊢
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := good
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply (Rat.cast_lt (K := ℝ)).mp <;> push_cast <;> assumption
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hrat
    refine ⟨5 / 6 - r, s - 5 / 6, h₁, h₂.le, h₃, h₄.le, h₅, ?_⟩
    simpa only [sub_sub_cancel, add_sub_cancel] using hit.trans seed

section Arithmetic

/-- An inert prime has no nontrivial zero of the reduced binary norm. -/
theorem inert_norm_zero {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) (u v : ZMod p) :
    normForm u v = 0 → u = 0 ∧ v = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro h
  by_cases hv : v = 0
  · simpa [normForm, hv] using h
  · let r := u / v
    have hpoly : r ^ 2 + r + 1 = 0 := by
      dsimp [r]
      field_simp [hv]
      unfold normForm at h
      linear_combination h
    have cube : r ^ 3 = 1 := by linear_combination (r - 1) * hpoly
    have exponent : p = 3 * (p / 3) + 2 := by omega
    have idempotent : r ^ 2 = r := calc
      r ^ 2 = r ^ (3 * (p / 3) + 2) := by rw [pow_add, pow_mul, cube, one_pow, one_mul]
      _ = r ^ p := congrArg (fun k : ℕ => r ^ k) exponent.symm
      _ = r := ZMod.pow_card r
    have factors : r * (r - 1) = 0 := by linear_combination idempotent
    exfalso
    rcases mul_eq_zero.mp factors with hr | hr
    · simp [hr] at hpoly
    · have hone := sub_eq_zero.mp hr
      have hz : ((3 : ℕ) : ZMod p) = 0 := by
        linear_combination (norm := (rw [hone]; norm_num)) hpoly
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
      · exact hp.ne_one h
      · omega

/-- A reduced rational slope gives a primitive integral norm; its denominator
contributes an even valuation. This covers arbitrary rational coordinates. -/
theorem inert_valuation_even {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) (x y : ℚ) :
    Even (padicValRat p (normForm x y)) := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hy : y = 0
  · rw [hy, normForm]
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), padicValRat.pow]
    exact ⟨padicValRat p x, by ring⟩
  · let r := x / y
    let w : ℤ := normForm r.num (r.den : ℤ)
    have not_dvd : ¬ (p : ℤ) ∣ w := by
      intro hd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr hd
      dsimp [w, normForm] at hz
      push_cast at hz
      obtain ⟨hu, hv⟩ := inert_norm_zero hp hmod (r.num : ZMod p) (r.den : ZMod p) hz
      have hu' := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd r.num p).mp hu)
      have hv' := (ZMod.natCast_eq_zero_iff r.den p).mp hv
      have hdiv := Nat.dvd_gcd hu' hv'
      rw [r.reduced.gcd_eq_one] at hdiv
      exact hp.ne_one (Nat.dvd_one.mp hdiv)
    have hw : w ≠ 0 := fun hz => not_dvd (hz ▸ dvd_zero _)
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have hratio : (r.num : ℚ) = (x / y) * r.den :=
      (div_eq_iff hd).mp r.num_div_den
    have hx : x * r.den = (r.num : ℚ) * y := by
      rw [hratio]
      field_simp
    have heq : normForm x y = (y / r.den) ^ 2 * (w : ℚ) := by
      dsimp [w, normForm]
      push_cast
      field_simp [hd]
      linear_combination (x * r.den + r.num * y + y * r.den) * hx
    have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw
    rw [heq, padicValRat.mul (pow_ne_zero _ (div_ne_zero hy hd)) hw', padicValRat.pow,
      padicValRat.of_int, padicValInt.eq_zero_of_not_dvd not_dvd]
    exact ⟨padicValRat p (y / r.den), by simp; ring⟩

theorem two_not_rational_norm : ¬ ∃ x y : ℚ, normForm x y = 2 := by
  rintro ⟨x, y, h⟩
  obtain ⟨v, hv⟩ := inert_valuation_even (by decide : Nat.Prime 2) (by decide) x y
  rw [h, show padicValRat 2 2 = 1 from padicValRat.self (by decide : 1 < 2)] at hv
  omega

/-- This heat is ruled out for three nodes with the specified middle node. -/
theorem no_mean_anchor_7525 : ¬ MeanAnchoredFit (7525 / 3072) := by
  intro h
  obtain ⟨p, q, _, _, _, _, _, hit⟩ := (fit_iff_guarded_conic _).mp h
  apply two_not_rational_norm
  exact ⟨_, _, hit.trans (by norm_num [level])⟩

/-- Multiplication of two numbers in the basis `1, ζ₆`. -/
theorem normForm_mul {R : Type*} [CommRing R] (a b c d : R) :
    normForm (a * c - b * d) (a * d + b * c + b * d) = normForm a b * normForm c d := by
  unfold normForm
  ring

private theorem normForm_nonneg (a b : ℤ) : 0 ≤ normForm a b := by
  unfold normForm
  nlinarith only [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

private theorem normForm_zero {a b : ℤ} (h : normForm a b = 0) : a = 0 ∧ b = 0 := by
  unfold normForm at h
  constructor <;> apply sq_eq_zero_iff.mp <;>
    nlinarith only [h, sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]

private theorem norm_rounding (x y : ℚ) :
    normForm (x - round x) (y - round y) < 1 := by
  obtain ⟨xl, xu⟩ := abs_le.mp (abs_sub_round x)
  obtain ⟨yl, yu⟩ := abs_le.mp (abs_sub_round y)
  let u := x - (round x : ℚ)
  let v := y - (round y : ℚ)
  have hu : 0 ≤ (1 / 2 - u) * (1 / 2 + u) :=
    mul_nonneg (by dsimp [u]; linarith only [xu]) (by dsimp [u]; linarith only [xl])
  have hv : 0 ≤ (1 / 2 - v) * (1 / 2 + v) :=
    mul_nonneg (by dsimp [v]; linarith only [yu]) (by dsimp [v]; linarith only [yl])
  change u ^ 2 + u * v + v ^ 2 < 1
  nlinarith only [hu, hv, sq_nonneg (u - v)]

/-- Rounding both coordinates of the quotient by a nonzero integral element
gives a remainder of strictly smaller norm. Only integral dividends `(z,0)` are needed. -/
private theorem smaller_remainder (z a b : ℤ) (h : 0 < normForm a b) :
    ∃ c d : ℤ, normForm (z - (a * c - b * d)) (-(a * d + b * c + b * d)) < normForm a b := by
  let n := normForm (a : ℚ) (b : ℚ)
  have hn : 0 < n := by dsimp [n, normForm]; unfold normForm at h; exact_mod_cast h
  let x := (z : ℚ) * (a + b) / n
  let y := -(z : ℚ) * b / n
  have realPart : (a : ℚ) * x - b * y = z := by
    dsimp [x, y]
    field_simp [hn.ne']
    dsimp [n, normForm]
    ring
  have imagPart : (a : ℚ) * y + b * x + b * y = 0 := by
    dsimp [x, y]
    field_simp [hn.ne']
    ring
  let c := round x
  let d := round y
  have left : (z : ℚ) - (a * c - b * d : ℤ) =
      (a : ℚ) * (x - c) - b * (y - d) := by push_cast; linear_combination -realPart
  have right : (-(a * d + b * c + b * d) : ℤ) =
      (a : ℚ) * (y - d) + b * (x - c) + b * (y - d) := by push_cast; linear_combination -imagPart
  have rem : normForm ((z : ℚ) - (a * c - b * d : ℤ)) ((-(a * d + b * c + b * d) : ℤ) : ℚ) < n := by
    rw [left, right, normForm_mul]
    exact mul_lt_of_lt_one_right hn (norm_rounding x y)
  refine ⟨c, d, ?_⟩
  dsimp [normForm, n] at rem ⊢
  exact_mod_cast rem

private theorem split_root {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ z : ZMod p, z ^ 2 + z + 1 = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have three : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    exact ⟨p / 3, by omega⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 three
  have hne : (u : ZMod p) ≠ 1 := by
    intro h
    have hu' : u = 1 := Units.ext h
    simp [hu'] at hu
  have eq : (u : ZMod p) ^ 3 = 1 := by
    have e := pow_orderOf_eq_one u
    rw [hu] at e
    simpa using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) e
  have fac : ((u : ZMod p) - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination eq
  exact ⟨u, (mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr hne)⟩

/-- A split prime is an integral norm. Minimize a positive represented multiple
of the prime, then divide the element `(p,0)` by that minimizer. -/
theorem split_prime_norm {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ a b : ℤ, normForm a b = (p : ℤ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := split_root hp hm
  let z := r.val
  let m := z ^ 2 + z + 1
  let P (n : ℕ) := 0 < n ∧ p ∣ n ∧ ∃ a b : ℤ, normForm a b = (n : ℤ)
  have hz : z < p := r.val_lt
  have hm_dvd : p ∣ m := by
    apply (ZMod.natCast_eq_zero_iff m p).mp
    simpa [m, z, ZMod.natCast_zmod_val] using hr
  have hm_rep : P m := by
    refine ⟨by dsimp [m]; omega, hm_dvd, (z : ℤ), 1, ?_⟩
    simp [normForm, m]
  have hm_lt : m < p ^ 2 := by
    have hp₁ := hp.one_lt
    by_cases hz₀ : z = 0
    · simp only [m, hz₀, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
      nlinarith only [hp₁]
    · have bound := Nat.pow_le_pow_left (by omega : z + 1 ≤ p) 2
      dsimp [m]
      nlinarith only [bound, Nat.pos_of_ne_zero hz₀]
  have ex : ∃ n, P n := ⟨m, hm_rep⟩
  let n := Nat.find ex
  have spec : P n := Nat.find_spec ex
  obtain ⟨hn, hpn, a, b, hab⟩ := spec
  have hpos : 0 < normForm a b := by rw [hab]; exact_mod_cast hn
  have below : n < p ^ 2 := (Nat.find_min' ex hm_rep).trans_lt hm_lt
  obtain ⟨c, d, small⟩ := smaller_remainder (p : ℤ) a b hpos
  let u := a * c - b * d
  let v := a * d + b * c + b * d
  let e := normForm ((p : ℤ) - u) (-v)
  have hmul : normForm u v = (n : ℤ) * normForm c d := (normForm_mul a b c d).trans (by rw [hab])
  have he : e = (p : ℤ) * (p - 2 * u - v) + n * normForm c d := by
    dsimp [e]
    rw [← hmul]
    unfold normForm
    ring
  have he_dvd : (p : ℤ) ∣ e := by
    rw [he]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (Nat.cast_dvd_cast hpn) _)
  have nonneg : 0 ≤ e := normForm_nonneg _ _
  have he₀ : e = 0 := by
    by_contra h
    have hc : (e.toNat : ℤ) = e := Int.toNat_of_nonneg nonneg
    have pe : P e.toNat := by
      refine ⟨by omega, Int.natCast_dvd_natCast.mp (hc ▸ he_dvd), (p : ℤ) - u, -v, hc.symm⟩
    have lt : e < (n : ℤ) := lt_of_lt_of_eq small hab
    have at_least : n ≤ e.toNat := Nat.find_min' ex pe
    omega
  obtain ⟨hl, hr'⟩ := normForm_zero he₀
  have up : u = p := (sub_eq_zero.mp hl).symm
  have v₀ : v = 0 := neg_eq_zero.mp hr'
  have divides : n ∣ p ^ 2 := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨normForm c d, ?_⟩
    simpa only [up, v₀, normForm, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Nat.cast_pow] using hmul
  obtain ⟨k, hk, hnk⟩ := (Nat.dvd_prime_pow hp).mp divides
  have key : n = p := by
    interval_cases k
    · simp only [pow_zero] at hnk
      exact (hp.ne_one ((Nat.dvd_one.mp (hnk ▸ hpn)))).elim
    · simpa only [pow_one] using hnk
    · exact (below.ne hnk).elim
  exact ⟨a, b, hab.trans (congrArg Nat.cast key)⟩

private def integralNorms : Submonoid ℕ where
  carrier := {n | ∃ a b : ℤ, normForm a b = (n : ℤ)}
  one_mem' := ⟨1, 0, by norm_num [normForm]⟩
  mul_mem' := by
    rintro n m ⟨a, b, hab⟩ ⟨c, d, hcd⟩
    exact ⟨_, _, (normForm_mul a b c d).trans (by rw [hab, hcd, Nat.cast_mul])⟩

/-- Factorization realizes every natural number with even exponents at the
inert primes as an integral Eisenstein norm. -/
theorem integral_norm_of_even (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) :
    ∃ a b : ℤ, normForm a b = (n : ℤ) := by
  by_cases hn : n = 0
  · exact ⟨0, 0, by simp [hn, normForm]⟩
  change n ∈ integralNorms
  rw [← Nat.prod_factorization_pow_eq_self hn]
  unfold Finsupp.prod
  apply integralNorms.prod_mem
  intro p hmem
  have prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hmem)
  by_cases hm : p % 3 = 2
  · obtain ⟨k, hk⟩ := h p prime hm
    refine ⟨(p : ℤ) ^ k, 0, ?_⟩
    simp [normForm, hk, pow_add, pow_two]
  · apply integralNorms.pow_mem
    by_cases heq : p = 3
    · exact ⟨1, 1, by norm_num [heq, normForm]⟩
    · have nd : ¬ 3 ∣ p := by
        intro hd
        rcases (Nat.dvd_prime prime).mp hd with h | h <;> omega
      have residue : p % 3 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at nd; omega
      exact split_prime_norm prime residue

private theorem clear_denominator {k : ℚ} (hk : 0 < k) :
    ((k.num.natAbs * k.den : ℕ) : ℚ) = k * (k.den : ℚ) ^ 2 := by
  have hi : (k.num.natAbs : ℤ) = k.num :=
    (Int.natCast_natAbs _).trans (abs_of_nonneg (Rat.num_nonneg.mpr hk.le))
  have hq : (k.num.natAbs : ℚ) = (k.num : ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hi
  have hden : (k.den : ℚ) ≠ 0 := by exact_mod_cast k.den_ne_zero
  have he := (div_eq_iff hden).mp k.num_div_den
  push_cast
  rw [hq, he]
  ring

/-- Clearing the reduced denominator represents the integer `|num| * den` as a
norm whenever the signed rational valuations at inert primes are even. -/
theorem cleared_integral_norm {k : ℚ} (hk : 0 < k)
    (h : ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValRat p k)) :
    ∃ a b : ℤ, normForm a b = ((k.num.natAbs * k.den : ℕ) : ℤ) := by
  apply integral_norm_of_even
  intro p hp hm
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← Int.even_coe_nat, ← padicValRat.of_nat]
  have hd : (k.den : ℚ) ≠ 0 := by exact_mod_cast k.den_ne_zero
  rw [clear_denominator hk, padicValRat.mul hk.ne' (pow_ne_zero _ hd), padicValRat.pow]
  obtain ⟨v, hv⟩ := h p hp hm
  exact ⟨v + padicValRat p (k.den : ℚ), by rw [hv]; push_cast; ring⟩

/-- The rational Eisenstein norm criterion, with signed valuations on an
arbitrary positive rational input. -/
theorem rational_norm_iff_inert_even {k : ℚ} (hk : 0 < k) :
    (∃ x y : ℚ, normForm x y = k) ↔
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValRat p k) := by
  constructor
  · rintro ⟨x, y, rfl⟩ p hp hm
    exact inert_valuation_even hp hm x y
  · intro h
    obtain ⟨a, b, hab⟩ := cleared_integral_norm hk h
    have casted : normForm (a : ℚ) (b : ℚ) = ((k.num.natAbs * k.den : ℕ) : ℚ) := by
      have eq := congrArg (fun z : ℤ => (z : ℚ)) hab
      dsimp [normForm] at eq ⊢
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul] using eq
    rw [clear_denominator hk] at casted
    have hd : (k.den : ℚ) ≠ 0 := by exact_mod_cast k.den_ne_zero
    refine ⟨a / (k.den : ℚ), b / (k.den : ℚ), ?_⟩
    unfold normForm at casted ⊢
    field_simp [hd]
    linear_combination casted

/-- The complete arithmetic classification for exactly three rational atoms
containing the prescribed mean, throughout the interior heat interval. -/
theorem meanAnchoredFit_iff_inert_even {h : ℚ}
    (hl : lowerHeat < (h : ℝ)) (hu : (h : ℝ) < upperHeat) :
    MeanAnchoredFit h ↔ ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValRat p (level h)) := by
  apply (meanAnchoredFit_iff_rational_conic hl hu).trans
  apply rational_norm_iff_inert_even
  have hupper : h < 2871 / 1024 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact hu
  unfold level
  linarith only [hupper]

end Arithmetic

end

end Max.FrozenPatchMeanAnchor

/-- info: 'Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_three_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_three_rows

/-- info: 'Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_rational_conic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_rational_conic

/-- info: 'Max.FrozenPatchMeanAnchor.rational_norm_iff_inert_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMeanAnchor.rational_norm_iff_inert_even

/-- info: 'Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_inert_even' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMeanAnchor.meanAnchoredFit_iff_inert_even

/-- info: 'Max.FrozenPatchMeanAnchor.no_mean_anchor_7525' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchMeanAnchor.no_mean_anchor_7525
