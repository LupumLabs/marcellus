import Mhd.Replay.HallExchangeReplayArithmetic
import Mhd.Hall.HallExchangeNativeBounds
import Mhd.Hall.HallExchangeMidpoint

/-!
# Physical meaning of the two finite-time Hall replay results

The Rust constructor checks positive common scale and unit mass. The scalar
kernels recover signed moments, apply separate time rules, and decide the real
shared-record test at the candidate's integer millionth precision.
-/

namespace Mhd.HallExchangeReplay

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallExchange.hall_exchange.kernel
open Mhd.HallAdjoint (Triple dot)
open Mhd.HelicityContinuationMoments
open Mhd.HelicityRestriction.SixLayer (grid)
open Mhd.HallExchangeReplayArithmetic

noncomputable section

def decode (d : U16) (a b c : I16) : Triple :=
  ((a.val : ℝ) / d.val, (b.val : ℝ) / d.val, (c.val : ℝ) / d.val)

private theorem scale_pos (d : U16) (hd : 0 < d.val) : 0 < (d.val : ℝ) := by
  exact_mod_cast hd

/-- The positive scale square and both receipt denominators fit their Rust words. -/
theorem scale_words (d : U16) (hd : 0 < d.val) :
    0 < d.val ^ 2 ∧ d.val ^ 2 < 2 ^ 63 ∧
      2000000 * d.val ^ 2 < 2 ^ 64 ∧ 12994 * d.val ^ 2 < 2 ^ 64 := by
  have range : d.val < 2 ^ 16 := d.bv.isLt
  have upper : d.val ^ 2 ≤ 65535 ^ 2 := by
    gcongr
    omega
  exact ⟨pow_pos hd _, by omega, by omega, by omega⟩

/-- The constructor's square check is equivalent to the physical unit-mass
condition. Both extracted moments decode in units of one over twice the scale squared. -/
theorem checkpoint_decode (d : U16) (hd : 0 < d.val) (x0 x1 x2 y0 y1 y2 : I16)
    {m a b : I64} (run : checkpoint x0 x1 x2 y0 y1 y2 = ok (m, a, b)) :
    let u := decode d x0 x1 x2
    let v := decode d y0 y1 y2
    (m.val = (d.val : ℤ)^2 ↔ mass u v = 1) ∧
    momentA u v = (a.val : ℝ) / (2 * (d.val : ℝ)^2) ∧
    momentB u v = (b.val : ℝ) / (2 * (d.val : ℝ)^2) := by
  obtain ⟨massWord, aWord, bWord, exec, hm, ha, hb⟩ := checkpoint_spec x0 x1 x2 y0 y1 y2
  have same : (m, a, b) = (massWord, aWord, bWord) := Result.ok.inj (run.symm.trans exec)
  obtain ⟨rfl, eq⟩ := Prod.mk.inj same
  cases eq
  have hn := ne_of_gt (scale_pos d hd)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    have eq : mass (decode d x0 x1 x2) (decode d y0 y1 y2) =
        (normNumerator x0.val x1.val x2.val y0.val y1.val y2.val : ℝ) / (d.val : ℝ)^2 := by
      simp only [mass, decode, dot, normNumerator, Int.cast_add, Int.cast_pow]
      field_simp [hn]
      ring
    rw [eq, div_eq_iff (pow_ne_zero _ hn), one_mul]
    exact_mod_cast Iff.rfl
  · rw [ha]
    simp only [momentA, decode, dot, Q, aNumerator, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp [hn]
    ring
  · rw [hb]
    simp only [momentB, decode, dot, S, bNumerator, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_ofNat]
    field_simp [hn]

private theorem signed_interval (n lo hi : ℤ) (r : ℝ)
    (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) :
    (((if n < 0 then hi else lo) : ℤ) : ℝ) * n ≤ r * n ∧
      r * n ≤ (((if n < 0 then lo else hi) : ℤ) : ℝ) * n := by
  by_cases hn : n < 0
  · have hs : (n : ℝ) ≤ 0 := by exact_mod_cast hn.le
    simpa only [if_pos hn] using
      And.intro (mul_le_mul_of_nonpos_right hhi hs) (mul_le_mul_of_nonpos_right hlo hs)
  · have hs : 0 ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt hn
    simpa only [if_neg hn] using
      And.intro (mul_le_mul_of_nonneg_right hlo hs) (mul_le_mul_of_nonneg_right hhi hs)

private theorem enclosure (a b : ℤ) :
    let canonical := (1000000 * Real.sin (1 / 2)) * a + (1000000 * (Real.cos (1 / 2) - 1)) * b
    (lowerNumerator a b : ℝ) ≤ canonical ∧ canonical ≤ (upperNumerator a b : ℝ) := by
  have hs := HallExchangeNativeBounds.sine_bounds
  have hc := HallExchangeNativeBounds.cosine_offset_bounds
  obtain ⟨slo, shi⟩ := signed_interval a 479425 479426 (1000000 * Real.sin (1 / 2))
    (by norm_num; linarith only [hs.1]) (by norm_num; linarith only [hs.2])
  obtain ⟨clo, chi⟩ := signed_interval b (-122418) (-122417) (1000000 * (Real.cos (1 / 2) - 1))
    (by norm_num; linarith only [hc.1]) (by norm_num; linarith only [hc.2])
  simpa only [lowerNumerator, upperNumerator, Int.cast_add, Int.cast_mul] using
    And.intro (add_le_add slo clo) (add_le_add shi chi)

/-- The extracted ODE enclosure contains the signed change between any two
periodic endpoint primitives of the trajectory from this decoded start. -/
theorem native_ode_endpoint (d : U16) (hd : 0 < d.val) (x0 x1 x2 y0 y1 y2 : I16)
    {m a b : I64} (run : checkpoint x0 x1 x2 y0 y1 y2 = ok (m, a, b)) :
    let u := decode d x0 x1 x2
    let v := decode d y0 y1 y2
    ∃ lo hi : I128, native_numerators a b = ok (lo, hi) ∧
      ∀ (x y : ℝ → Strip), x 0 = hidden u → y 0 = hidden v → IsNativeSolution 1 x y →
        ∀ a₀ a₁ : NativeHallGuide.Density (Fin 6),
          NativeHallGuide.totalField grid (0, 0, 1) a₀ = stripField (x 0) (y 0) →
          NativeHallGuide.totalField grid (0, 0, 1) a₁ = stripField (x 1) (y 1) →
          let endpoint := NativeHallGuide.helicity grid a₁ - NativeHallGuide.helicity grid a₀
          (lo.val : ℝ) / (2000000 * (d.val : ℝ)^2) ≤ endpoint ∧
            endpoint ≤ (hi.val : ℝ) / (2000000 * (d.val : ℝ)^2) := by
  obtain ⟨_, ha, hb⟩ := checkpoint_decode d hd x0 x1 x2 y0 y1 y2 run
  obtain ⟨lo, hi, exec, hlo, hhi⟩ := native_numerators_spec a b
  refine ⟨lo, hi, exec, ?_⟩
  intro x y hx hy hsol a₀ a₁ h₀ h₁
  dsimp only
  rw [helicity_endpoints_eq_exchange _ _ hx hy hsol 1 a₀ a₁ h₀ h₁]
  have hD := scale_pos d hd
  have hden : 0 < 2000000 * (d.val : ℝ)^2 := by positivity
  rw [div_le_iff₀ hden, le_div_iff₀ hden, hlo, hhi]
  have eq : exchange 1 1 (decode d x0 x1 x2) (decode d y0 y1 y2) * (2000000 * (d.val : ℝ)^2) =
      (1000000 * Real.sin (1 / 2)) * (a.val : ℝ) +
        (1000000 * (Real.cos (1 / 2) - 1)) * (b.val : ℝ) := by
    rw [exchange, readout, ha, hb, one_mul]
    field_simp [ne_of_gt hD]
    ring
  rw [eq]
  exact enclosure a.val b.val

/-- The extracted midpoint numerator equals the native unit-stage signed
exchange and the helicity of its endpoint, since the admitted start has zero helicity. -/
theorem accepted_midpoint_endpoint (d : U16) (hd : 0 < d.val) (x0 x1 x2 y0 y1 y2 : I16)
    {m a b : I64} (run : checkpoint x0 x1 x2 y0 y1 y2 = ok (m, a, b)) :
    let u := decode d x0 x1 x2
    let v := decode d y0 y1 y2
    ∃ n : I128, midpoint_numerator a b = ok n ∧
      (∃! w, HallExchangeMidpoint.IsAccepted u v w) ∧
      ∀ w, HallExchangeMidpoint.IsAccepted u v w →
        (n.val : ℝ) / (12994 * (d.val : ℝ)^2) = HallExchangeMidpoint.signedExchange u v w ∧
        (n.val : ℝ) / (12994 * (d.val : ℝ)^2) =
          NativeHallGuide.helicity grid (HallExchangeMidpoint.endpointPrimitive u v w) := by
  obtain ⟨_, ha, hb⟩ := checkpoint_decode d hd x0 x1 x2 y0 y1 y2 run
  obtain ⟨n, exec, hn⟩ := midpoint_numerator_spec a b
  refine ⟨n, exec, HallExchangeMidpoint.unique_accepted _ _, ?_⟩
  intro w hw
  rw [HallExchangeMidpoint.signed_exchange_of_accepted _ _ w hw,
    HallExchangeMidpoint.endpoint_helicity_of_accepted _ _ w hw, ha, hb, hn]
  have hD := ne_of_gt (scale_pos d hd)
  have eq : ((2528 * a.val - 512 * b.val : ℤ) : ℝ) / (12994 * (d.val : ℝ)^2) =
      (2528 * ((a.val : ℝ) / (2 * (d.val : ℝ)^2)) -
        512 * ((b.val : ℝ) / (2 * (d.val : ℝ)^2))) / 6497 := by
    push_cast
    field_simp [hD]
    ring
  exact ⟨eq, eq⟩

/-- The fit test decides a universal claim over the real physical fiber. Its
domain includes states beyond the signed mantissas used for individual replay. -/
theorem native_record_fits_iff (candidate : I32) (tolerance : U32) :
    native_record_fits candidate tolerance = ok true ↔
      ∀ (u v : Triple) (x y : ℝ → Strip), mass u v = 1 → x 0 = hidden u → y 0 = hidden v →
        IsNativeSolution 1 x y →
          |helicityDifference x y 1 - (candidate.val : ℝ) / 1000000| ≤
            (tolerance.val : ℝ) / 1000000 := by
  have physical := HallExchangeNativeBounds.native_acceptance_millionths
    candidate.val (tolerance.val : ℤ)
  simp only [Int.cast_natCast] at physical
  rw [native_record_fits_true_iff, physical]
  omega

/-- info: 'Mhd.HallExchangeReplay.scale_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_words

/-- info: 'Mhd.HallExchangeReplay.checkpoint_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkpoint_decode

/-- info: 'Mhd.HallExchangeReplay.native_ode_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_ode_endpoint

/-- info: 'Mhd.HallExchangeReplay.accepted_midpoint_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_midpoint_endpoint

/-- info: 'Mhd.HallExchangeReplay.native_record_fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_record_fits_iff

end

end Mhd.HallExchangeReplay
