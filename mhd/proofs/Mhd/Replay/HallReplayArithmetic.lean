import Mhd.Generated.HallReplay
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Exact bounded integer arithmetic for the extracted Hall stencil.
The scalar results track units through the centered curl, gather, and signed cross product. -/

namespace Mhd.HallReplayArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.Hall.hall_replay.kernel
open scoped BigOperators

set_option autoImplicit false

private theorem i64_bounds {n : ℤ} (h : |n| ≤ 2 ^ 62) : I64.min ≤ n ∧ n ≤ I64.max := by
  rw [abs_le] at h
  rw [I64.min_eq, I64.max_eq]
  omega

private theorem product_bound {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

theorem input_bound (x : I16) : |x.val| ≤ 2 ^ 15 := by
  have low : -(2 : ℤ) ^ 15 ≤ x.val := x.hmin
  have high : x.val < (2 : ℤ) ^ 15 := x.hmax
  rw [abs_le]
  omega

theorem widen_input (x : I16) : (IScalar.cast .I64 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I64 x (by decide)

/-- The doubled guide fits the denominator of the centered curl. -/
theorem magnetic_component_bound (curl : ℤ) (guide : I16) (h : |curl| ≤ 4 * 2 ^ 15) :
    |curl + 2 * guide.val| ≤ 2 ^ 18 := by
  have guideBound := input_bound guide
  rw [abs_le] at h guideBound ⊢
  omega

/-- The extracted curl gives the difference of the two centered difference numerators. -/
theorem curl_component_spec (a b c d : I64) {bound : ℤ} (h : bound ≤ 2 ^ 60)
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound)
    (hd : |d.val| ≤ bound) :
    ∃ out : I64, curl_component a b c d = ok out ∧
      out.val = (a.val - b.val) - (c.val - d.val) ∧ |out.val| ≤ 4 * bound := by
  simp only [abs_le] at ha hb hc hd
  have left := i64_bounds (n := a.val - b.val) (by rw [abs_le]; omega)
  have right := i64_bounds (n := c.val - d.val) (by rw [abs_le]; omega)
  obtain ⟨p, pRun, pVal⟩ := spec_imp_exists (I64.sub_spec left.1 left.2)
  obtain ⟨q, qRun, qVal⟩ := spec_imp_exists (I64.sub_spec right.1 right.2)
  have fits := i64_bounds (n := p.val - q.val) (by rw [pVal, qVal, abs_le]; omega)
  obtain ⟨out, run, value⟩ := spec_imp_exists (I64.sub_spec fits.1 fits.2)
  rw [pVal, qVal] at value
  exact ⟨out, by simp only [curl_component, pRun, qRun, bind_tc_ok, run], value,
    by rw [value, abs_le]; omega⟩

/-- The extracted gather computes the unscaled three-point stencil with weights `1, 2, 1`. -/
theorem gather_component_spec (a b c : I64) {bound : ℤ} (h : bound ≤ 2 ^ 60)
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound) :
    ∃ out : I64, gather_component a b c = ok out ∧
      out.val = a.val + 2 * b.val + c.val ∧ |out.val| ≤ 4 * bound := by
  simp only [abs_le] at ha hb hc
  have two : (2#i64 : I64).val = 2 := rfl
  have twice := i64_bounds (n := (2#i64 : I64).val * b.val) (by rw [two, abs_le]; omega)
  obtain ⟨p, pRun, pVal⟩ := spec_imp_exists (I64.mul_spec twice.1 twice.2)
  rw [two] at pVal
  have partialFit := i64_bounds (n := a.val + p.val) (by rw [pVal, abs_le]; omega)
  obtain ⟨s, sRun, sVal⟩ := spec_imp_exists (I64.add_spec partialFit.1 partialFit.2)
  rw [pVal] at sVal
  have fits := i64_bounds (n := s.val + c.val) (by rw [sVal, abs_le]; omega)
  obtain ⟨out, run, value⟩ := spec_imp_exists (I64.add_spec fits.1 fits.2)
  rw [sVal] at value
  exact ⟨out, by simp only [gather_component, pRun, sRun, bind_tc_ok, run], value,
    by rw [value, abs_le]; omega⟩

/-- The extracted cross product is exact at the gathered current and flux bounds. -/
theorem cross_component_spec (k : I16) (jl jr bl br : I64)
    (hjl : |jl.val| ≤ 2 ^ 22) (hjr : |jr.val| ≤ 2 ^ 22)
    (hbl : |bl.val| ≤ 2 ^ 20) (hbr : |br.val| ≤ 2 ^ 20) :
    ∃ out : I64, cross_component k jl jr bl br = ok out ∧
      out.val = k.val * (jl.val * br.val - jr.val * bl.val) ∧ |out.val| ≤ 2 ^ 58 := by
  have pBound : |jl.val * br.val| ≤ 2 ^ 42 := by
    simpa only [← pow_add] using product_bound hjl hbr
  have qBound : |jr.val * bl.val| ≤ 2 ^ 42 := by
    simpa only [← pow_add] using product_bound hjr hbl
  have left := i64_bounds (n := jl.val * br.val) (pBound.trans (by decide))
  have right := i64_bounds (n := jr.val * bl.val) (qBound.trans (by decide))
  obtain ⟨p, pRun, pVal⟩ := spec_imp_exists (I64.mul_spec left.1 left.2)
  obtain ⟨q, qRun, qVal⟩ := spec_imp_exists (I64.mul_spec right.1 right.2)
  have difference : |p.val - q.val| ≤ 2 ^ 43 := by
    rw [pVal, qVal]
    rw [abs_le] at pBound qBound ⊢
    omega
  have diffFits := i64_bounds (n := p.val - q.val) (difference.trans (by decide))
  obtain ⟨s, sRun, sVal⟩ := spec_imp_exists (I64.sub_spec diffFits.1 diffFits.2)
  have bounded : |(IScalar.cast .I64 k).val * s.val| ≤ 2 ^ 58 := by
    rw [widen_input]
    have hs : |s.val| ≤ 2 ^ 43 := sVal ▸ difference
    simpa only [← pow_add] using product_bound (input_bound k) hs
  have fits := i64_bounds (n := (IScalar.cast .I64 k).val * s.val) (bounded.trans (by decide))
  obtain ⟨out, run, value⟩ := spec_imp_exists (I64.mul_spec fits.1 fits.2)
  refine ⟨out, by simp only [cross_component, lift, pRun, qRun, sRun, bind_tc_ok, run],
    by simpa only [widen_input, sVal, pVal, qVal] using value, value ▸ bounded⟩

theorem curl_component_units (unit : ℝ) (a b c d : I64) {bound : ℤ} (h : bound ≤ 2 ^ 60)
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound)
    (hd : |d.val| ≤ bound) :
    ∃ out : I64, curl_component a b c d = ok out ∧
      (out.val : ℝ) * (unit / 2) =
        ((a.val : ℝ) * unit - (b.val : ℝ) * unit) / 2 -
        ((c.val : ℝ) * unit - (d.val : ℝ) * unit) / 2 := by
  obtain ⟨out, run, value, _⟩ := curl_component_spec a b c d h ha hb hc hd
  refine ⟨out, run, ?_⟩
  simp only [value, Int.cast_sub]
  ring

theorem gather_component_units (unit : ℝ) (a b c : I64) {bound : ℤ} (h : bound ≤ 2 ^ 60)
    (ha : |a.val| ≤ bound) (hb : |b.val| ≤ bound) (hc : |c.val| ≤ bound) :
    ∃ out : I64, gather_component a b c = ok out ∧
      (out.val : ℝ) * (unit / 4) =
        ((a.val : ℝ) * unit + 2 * ((b.val : ℝ) * unit) + (c.val : ℝ) * unit) / 4 := by
  obtain ⟨out, run, value, _⟩ := gather_component_spec a b c h ha hb hc
  refine ⟨out, run, ?_⟩
  simp only [value, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring

theorem cross_component_units (currentUnit fluxUnit : ℝ) (k : I16) (jl jr bl br : I64)
    (hjl : |jl.val| ≤ 2 ^ 22) (hjr : |jr.val| ≤ 2 ^ 22)
    (hbl : |bl.val| ≤ 2 ^ 20) (hbr : |br.val| ≤ 2 ^ 20) :
    ∃ out : I64, cross_component k jl jr bl br = ok out ∧
      (out.val : ℝ) * (currentUnit * fluxUnit) = (k.val : ℝ) *
        (((jl.val : ℝ) * currentUnit) * ((br.val : ℝ) * fluxUnit) -
         ((jr.val : ℝ) * currentUnit) * ((bl.val : ℝ) * fluxUnit)) := by
  obtain ⟨out, run, value, _⟩ := cross_component_spec k jl jr bl br hjl hjr hbl hbr
  refine ⟨out, run, ?_⟩
  simp only [value, Int.cast_sub, Int.cast_mul]
  ring

private theorem sum_bound {n : ℕ} {b : ℤ} (s : Finset (Fin n)) (f : Fin n → ℤ)
    (hnonneg : 0 ≤ b) (hf : ∀ i ∈ s, |f i| ≤ b) :
    |∑ i ∈ s, f i| ≤ (n : ℤ) * b := by
  have cardBound : (s.card : ℤ) ≤ n := by exact_mod_cast card_finset_fin_le s
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ s.card • b := Finset.sum_le_card_nsmul s _ _ hf
    _ ≤ (n : ℤ) * b := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cardBound hnonneg

/-- The three products and all partial row dots obey the same bound. -/
theorem dot_bound (s : Finset (Fin 3)) {u v : Fin 3 → ℤ} {a b : ℤ}
    (hu : ∀ j, |u j| ≤ a) (hv : ∀ j, |v j| ≤ b) :
    |∑ j ∈ s, u j * v j| ≤ 3 * (a * b) := by
  exact sum_bound s (fun j ↦ u j * v j)
    (mul_nonneg ((abs_nonneg _).trans (hu 0)) ((abs_nonneg _).trans (hv 0)))
    (fun j _ ↦ product_bound (hu j) (hv j))

/-- Each partial energy sum and helicity sum fits a signed 128-bit word. -/
theorem pairing_sums_bound {n : ℕ} (hn : n < 2 ^ 32) (s : Finset (Fin n))
    (a b e rate : Fin n → Fin 3 → ℤ)
    (ha : ∀ i j, |a i j| ≤ 2 ^ 15) (hb : ∀ i j, |b i j| ≤ 2 ^ 18)
    (he : ∀ i j, |e i j| ≤ 2 ^ 60) (hr : ∀ i j, |rate i j| ≤ 2 ^ 62) :
    |∑ i ∈ s, ∑ j, b i j * rate i j| < 2 ^ 115 ∧
      |∑ i ∈ s, ((∑ j, a i j * rate i j) - (∑ j, b i j * e i j))| < 2 ^ 115 := by
  have count : (n : ℤ) < 2 ^ 32 := by exact_mod_cast hn
  have fits (f : Fin n → ℤ) (hf : ∀ i, |f i| ≤ 2 ^ 82) :
      |∑ i ∈ s, f i| < 2 ^ 115 :=
    (sum_bound s f (by decide) (fun i _ ↦ hf i)).trans_lt (by omega)
  constructor
  · exact fits _ fun i ↦ (dot_bound Finset.univ (hb i) (hr i)).trans (by decide)
  · refine fits _ fun i ↦ ?_
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have ad := dot_bound Finset.univ (ha i) (hr i)
    have be := dot_bound Finset.univ (hb i) (he i)
    exact (add_le_add ad be).trans (by decide)

theorem pairing_word_bounds {n : ℤ} (h : |n| < 2 ^ 115) : I128.min ≤ n ∧ n ≤ I128.max := by
  rw [abs_lt] at h
  rw [I128.min_eq, I128.max_eq]
  omega

/-- info: 'Mhd.HallReplayArithmetic.curl_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curl_component_spec

/-- info: 'Mhd.HallReplayArithmetic.gather_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gather_component_spec

/-- info: 'Mhd.HallReplayArithmetic.cross_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cross_component_spec

/-- info: 'Mhd.HallReplayArithmetic.curl_component_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms curl_component_units

/-- info: 'Mhd.HallReplayArithmetic.gather_component_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gather_component_units

/-- info: 'Mhd.HallReplayArithmetic.cross_component_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cross_component_units

/-- info: 'Mhd.HallReplayArithmetic.pairing_sums_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairing_sums_bound

end Mhd.HallReplayArithmetic
