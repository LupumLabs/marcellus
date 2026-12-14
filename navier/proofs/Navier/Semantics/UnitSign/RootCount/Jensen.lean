import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! Jensen's inequality for complex polynomials, through the Mahler measure.

No meromorphic divisor enters. `mahlerMeasure_le_of_norm_le`: `|g| ≤ |h|` on the unit circle
gives `M(g) ≤ M(h)`; the zeros of `g` on the circle are absorbed by scaling both sides by a
constant `t ≥ 1 / |h|` at each of them (`log 0 = 0`). A linear substitution `z = μ(w)` with
`f a * w + g a = D(w) (μ(w) - a)` on the circle turns `F` into the product
`G = lead F * ∏ (f a * X + g a)` over the roots of `F`, with `G(w) = D(w)^N F(μ(w))`; Mathlib's
`M(C a * X + C b) = max |a| |b|` evaluates `M(G)` root by root (`jensen_linear`). Two instances:
a disc `|z - c| = R` (`jensen_disc`), and the disc of center `c` and radius `1 - c`, tangent to
the unit circle at `1`, through `w = (1 - c) z / (1 - 2 c + c z)` (`jensen_tangent`).
`exists_root_of_le_norm` is the minimum-modulus reading: `|F(c)| < m ≤ |F|` on a circle puts a
root inside. -/

namespace Navier.Semantics.UnitSign.RootCount

open Polynomial

set_option autoImplicit false

noncomputable section

/-- Pointwise domination on the unit circle bounds the Mahler measure. -/
theorem mahlerMeasure_le_of_norm_le {g h : ℂ[X]} (hh : h ≠ 0)
    (hle : ∀ w : ℂ, ‖w‖ = 1 → ‖g.eval w‖ ≤ ‖h.eval w‖) :
    g.mahlerMeasure ≤ h.mahlerMeasure := by
  classical
  rcases eq_or_ne g 0 with rfl | hg
  · simp [mahlerMeasure_nonneg]
  set t : ℝ := 1 + ∑ a ∈ g.roots.toFinset, ‖h.eval a‖⁻¹ with ht_def
  have ht1 : 1 ≤ t :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))
  have ht0 : 0 < t := by linarith
  have hroot : ∀ a, g.eval a = 0 → ‖h.eval a‖⁻¹ ≤ t := by
    intro a ha
    have hmem : a ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hg).mpr ha)
    have := Finset.single_le_sum (f := fun a => ‖h.eval a‖⁻¹)
      (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hmem
    linarith
  have htC : (C (t : ℂ)) ≠ 0 := by simp [ht0.ne']
  have hCg : C (t : ℂ) * g ≠ 0 := mul_ne_zero htC hg
  have hCh : C (t : ℂ) * h ≠ 0 := mul_ne_zero htC hh
  have hnt : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have key : (C (t : ℂ) * g).logMahlerMeasure ≤ (C (t : ℂ) * h).logMahlerMeasure := by
    rw [logMahlerMeasure_def, logMahlerMeasure_def]
    refine Real.circleAverage_mono (C (t : ℂ) * g).intervalIntegrable_mahlerMeasure
      (C (t : ℂ) * h).intervalIntegrable_mahlerMeasure fun w hw => ?_
    have hw1 : ‖w‖ = 1 := by simpa using hw
    simp only [eval_mul, eval_C, norm_mul, hnt]
    by_cases hgw : g.eval w = 0
    · rw [hgw, norm_zero, mul_zero, Real.log_zero]
      by_cases hhw : h.eval w = 0
      · rw [hhw, norm_zero, mul_zero, Real.log_zero]
      · apply Real.log_nonneg
        have h1 := hroot w hgw
        have hpos : 0 < ‖h.eval w‖ := norm_pos_iff.mpr hhw
        have := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at this
    · exact Real.log_le_log (mul_pos ht0 (norm_pos_iff.mpr hgw))
        (mul_le_mul_of_nonneg_left (hle w hw1) ht0.le)
  rw [logMahlerMeasure_eq_log_MahlerMeasure, logMahlerMeasure_eq_log_MahlerMeasure] at key
  have h1 := (Real.log_le_log_iff (mahlerMeasure_pos_of_ne_zero hCg)
    (mahlerMeasure_pos_of_ne_zero hCh)).mp key
  rw [mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_const, hnt] at h1
  exact le_of_mul_le_mul_left h1 ht0

/-- `M(a X + b) = max |a| |b|`, also for `a = 0`. -/
theorem mahlerMeasure_linear (a b : ℂ) : (C a * X + C b).mahlerMeasure = max ‖a‖ ‖b‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact mahlerMeasure_C_mul_X_add_C ha b

theorem norm_prod_multiset (s : Multiset ℂ) : ‖s.prod‖ = (s.map fun a => ‖a‖).prod :=
  map_multiset_prod normHom s

theorem mahlerMeasure_pow (p : ℂ[X]) (n : ℕ) : (p ^ n).mahlerMeasure = p.mahlerMeasure ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mahlerMeasure_mul, ih, pow_succ]

/-- A complex polynomial is its leading coefficient times the product over its roots. -/
theorem eval_eq_prod_roots (F : ℂ[X]) (z : ℂ) :
    F.eval z = F.leadingCoeff * (F.roots.map fun a => z - a).prod := by
  conv_lhs => rw [Splits.eq_prod_roots (IsAlgClosed.splits F)]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  ext a
  simp

theorem card_roots_eq (F : ℂ[X]) : F.roots.card = F.natDegree :=
  (IsAlgClosed.splits F).natDegree_eq_card_roots.symm

/-- Jensen through a linear substitution. `K > 0`, `D ≠ 0`. If `f a * w + g a = D(w) (μ(w) - a)`
for every root `a` and `|w| = 1`, and `|F(μ(w))| ≤ K` there, then
`|lead F| ∏_a max |f a| |g a| ≤ K M(D)^(deg F)`. -/
theorem jensen_linear (F : ℂ[X]) (f g : ℂ → ℂ) (D : ℂ[X]) (μ : ℂ → ℂ) {K : ℝ} (hK : 0 < K)
    (hD : D ≠ 0)
    (hfac : ∀ w : ℂ, ‖w‖ = 1 → ∀ a ∈ F.roots, f a * w + g a = D.eval w * (μ w - a))
    (hbound : ∀ w : ℂ, ‖w‖ = 1 → ‖F.eval (μ w)‖ ≤ K) :
    ‖F.leadingCoeff‖ * (F.roots.map fun a => max ‖f a‖ ‖g a‖).prod ≤
      K * D.mahlerMeasure ^ F.natDegree := by
  set G : ℂ[X] := C F.leadingCoeff * (F.roots.map fun a => C (f a) * X + C (g a)).prod
  set h : ℂ[X] := C (K : ℂ) * D ^ F.natDegree
  have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hh : h ≠ 0 := mul_ne_zero (by simpa using hKC) (pow_ne_zero _ hD)
  have hG : G.mahlerMeasure = ‖F.leadingCoeff‖ * (F.roots.map fun a => max ‖f a‖ ‖g a‖).prod := by
    simp only [G]
    rw [mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
      Multiset.map_map]
    congr 2
    ext a
    simp [mahlerMeasure_linear]
  have hH : h.mahlerMeasure = K * D.mahlerMeasure ^ F.natDegree := by
    simp only [h]
    rw [mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hK]
  rw [← hG, ← hH]
  refine mahlerMeasure_le_of_norm_le hh fun w hw => ?_
  have hGw : G.eval w = D.eval w ^ F.natDegree * F.eval (μ w) := by
    simp only [G]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, eval_eq_prod_roots F (μ w)]
    have e : (F.roots.map ((fun p => eval w p) ∘ fun a => C (f a) * X + C (g a))) =
        F.roots.map fun a => D.eval w * (μ w - a) := by
      refine Multiset.map_congr rfl fun a ha => ?_
      simp only [Function.comp_apply, eval_add, eval_mul, eval_C, eval_X]
      exact hfac w hw a ha
    rw [e, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_roots_eq]
    ring
  have hhw : h.eval w = (K : ℂ) * D.eval w ^ F.natDegree := by simp [h]
  rw [hGw, hhw, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK,
    mul_comm K]
  exact mul_le_mul_of_nonneg_left (hbound w hw) (by positivity)

/-- Jensen on a disc: `|F| ≤ K` on `|z - c| = R` gives `|lead F| ∏_a max R |c - a| ≤ K`. -/
theorem jensen_disc (F : ℂ[X]) {c : ℂ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hbound : ∀ z : ℂ, ‖z - c‖ = R → ‖F.eval z‖ ≤ K) :
    ‖F.leadingCoeff‖ * (F.roots.map fun a => max R ‖c - a‖).prod ≤ K := by
  have h := jensen_linear F (fun _ => (R : ℂ)) (fun a => c - a) 1 (fun w => c + R * w) hK
    one_ne_zero (fun w _ a _ => by simp; ring) (fun w hw => hbound _ (by
      rw [add_sub_cancel_left, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]))
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] using h

/-- Jensen on a disc, ratio form: with `F(c) ≠ 0`, `∏_a max R |c - a| / |c - a| ≤ K / |F(c)|`. -/
theorem jensen_disc_ratio (F : ℂ[X]) {c : ℂ} {R K : ℝ} (hR : 0 < R) (hK : 0 < K)
    (hc : F.eval c ≠ 0) (hbound : ∀ z : ℂ, ‖z - c‖ = R → ‖F.eval z‖ ≤ K) :
    (F.roots.map fun a => max R ‖c - a‖ / ‖c - a‖).prod ≤ K / ‖F.eval c‖ := by
  have hF : F ≠ 0 := fun h => hc (by simp [h])
  have hlead : 0 < ‖F.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hF)
  have hev : ‖F.eval c‖ = ‖F.leadingCoeff‖ * (F.roots.map fun a => ‖c - a‖).prod := by
    rw [eval_eq_prod_roots, norm_mul, norm_prod_multiset, Multiset.map_map]
    rfl
  have hpos : 0 < ‖F.eval c‖ := norm_pos_iff.mpr hc
  rw [Multiset.prod_map_div, le_div_iff₀ hpos, hev]
  have hprod : 0 < (F.roots.map fun a => ‖c - a‖).prod := by
    have : 0 < ‖F.eval c‖ := hpos
    rw [hev] at this
    exact pos_of_mul_pos_right this hlead.le
  calc (F.roots.map fun a => max R ‖c - a‖).prod / (F.roots.map fun a => ‖c - a‖).prod *
        (‖F.leadingCoeff‖ * (F.roots.map fun a => ‖c - a‖).prod)
      = ‖F.leadingCoeff‖ * (F.roots.map fun a => max R ‖c - a‖).prod := by
        field_simp
    _ ≤ K := jensen_disc F hR hK hbound

/-- Minimum modulus: if `|F(c)| < m ≤ |F|` on `|z - c| = R`, a root lies in `|z - c| < R`. -/
theorem exists_root_of_le_norm {F : ℂ[X]} {c : ℂ} {R m : ℝ} (hR : 0 < R)
    (hc : ‖F.eval c‖ < m) (hm : ∀ z : ℂ, ‖z - c‖ = R → m ≤ ‖F.eval z‖) :
    ∃ a ∈ F.roots, ‖a - c‖ < R := by
  by_contra hno
  push Not at hno
  have hm0 : 0 < m := lt_of_le_of_lt (norm_nonneg _) hc
  set G : ℂ[X] := C F.leadingCoeff * (F.roots.map fun a => C (R : ℂ) * X + C (c - a)).prod
  have hGm : G.mahlerMeasure = ‖F.eval c‖ := by
    simp only [G]
    rw [mahlerMeasure_mul, mahlerMeasure_const, prod_mahlerMeasure_eq_mahlerMeasure_prod,
      Multiset.map_map, eval_eq_prod_roots, norm_mul, norm_prod_multiset, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply, mahlerMeasure_linear, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    rw [norm_sub_rev] at *
    exact max_eq_right (hno a ha)
  have hGw : ∀ w : ℂ, G.eval w = F.eval (c + R * w) := fun w => by
    simp only [G]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, eval_eq_prod_roots]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hcirc : ∀ w : ℂ, ‖w‖ = 1 → ‖(c + R * w) - c‖ = R := fun w hw => by
    rw [add_sub_cancel_left, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  have hG0 : G ≠ 0 := by
    intro h0
    have := hm _ (hcirc 1 (by simp))
    rw [← hGw, h0, eval_zero, norm_zero] at this
    linarith
  have hle := mahlerMeasure_le_of_norm_le (g := C (m : ℂ)) hG0 fun w hw => by
    rw [eval_C, hGw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    exact hm _ (hcirc w hw)
  rw [mahlerMeasure_const, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, hGm] at hle
  linarith

/-! Products and sums over root multisets. -/

/-- Factors at least `1` everywhere and at least `exp (φ a)` on `P`:
`exp (∑_{a ∈ s, P a} φ a) ≤ ∏_{a ∈ s} u a`. -/
theorem exp_sum_filter_le_prod (s : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] (φ u : ℂ → ℝ)
    (hu : ∀ a ∈ s, 1 ≤ u a) (hφ : ∀ a ∈ s, P a → Real.exp (φ a) ≤ u a) :
    Real.exp (((s.filter P).map φ).sum) ≤ (s.map u).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun b hb => hu b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hφ b (Multiset.mem_cons_of_mem hb))
    have hua := hu a (Multiset.mem_cons_self a s)
    have hprod : 0 ≤ (s.map u).prod := le_trans (Real.exp_pos _).le ih'
    rw [Multiset.map_cons, Multiset.prod_cons]
    by_cases hPa : P a
    · rw [Multiset.filter_cons_of_pos _ hPa, Multiset.map_cons, Multiset.sum_cons, Real.exp_add]
      exact mul_le_mul (hφ a (Multiset.mem_cons_self a s) hPa) ih' (Real.exp_pos _).le
        (by linarith)
    · rw [Multiset.filter_cons_of_neg _ hPa]
      exact ih'.trans (le_mul_of_one_le_left hprod hua)

/-- A finite set of elements of `s` satisfying `P`, summed against `f ≥ 0`, is at most the sum
over `s` filtered by `P` with multiplicity. -/
theorem sum_finset_le_sum_filter (s : Multiset ℂ) (P : ℂ → Prop) [DecidablePred P]
    (A : Finset ℂ) (f : ℂ → ℝ) (hA : ∀ a ∈ A, a ∈ s ∧ P a) (hf : ∀ a ∈ s, P a → 0 ≤ f a) :
    ∑ a ∈ A, f a ≤ ((s.filter P).map f).sum := by
  have hle : A.val ≤ s.filter P :=
    (Multiset.le_iff_subset A.nodup).mpr fun a ha => Multiset.mem_filter.mpr (hA a ha)
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have ht0 : 0 ≤ (t.map f).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    have hb' : b ∈ s.filter P := by rw [ht]; exact Multiset.mem_add.mpr (Or.inr hb)
    exact hf b (Multiset.mem_filter.mp hb').1 (Multiset.mem_filter.mp hb').2
  rw [ht, Multiset.map_add, Multiset.sum_add, Finset.sum_eq_multiset_sum]
  linarith

end

end Navier.Semantics.UnitSign.RootCount

/-- info: 'Navier.Semantics.UnitSign.RootCount.mahlerMeasure_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.mahlerMeasure_le_of_norm_le

/-- info: 'Navier.Semantics.UnitSign.RootCount.jensen_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.jensen_linear

/-- info: 'Navier.Semantics.UnitSign.RootCount.jensen_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.jensen_disc

/-- info: 'Navier.Semantics.UnitSign.RootCount.jensen_disc_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.jensen_disc_ratio

/-- info: 'Navier.Semantics.UnitSign.RootCount.exists_root_of_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.exists_root_of_le_norm

/-- info: 'Navier.Semantics.UnitSign.RootCount.exp_sum_filter_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.exp_sum_filter_le_prod

/-- info: 'Navier.Semantics.UnitSign.RootCount.sum_finset_le_sum_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.RootCount.sum_finset_le_sum_filter
