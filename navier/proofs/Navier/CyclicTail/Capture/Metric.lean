import Navier.CyclicTail.Capture.Funs
import Navier.CyclicTail.FullImageMoments
import Navier.CyclicTail.OrbitMetric

/-! Strict separation with independently rounded radius and pairing bounds. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel
open scoped InnerProductSpace

set_option autoImplicit false

private theorem wide_product (x y : U64) :
    ∃ z : U128, UScalar.cast .U128 x * UScalar.cast .U128 y = ok z ∧
      z.val = x.val * y.val := by
  have bound (a : U64) : a.val ≤ 2 ^ 64 - 1 := by have := U64.lt_succ_max a; omega
  simpa only [U64.cast_U128_val_eq] using spec_imp_exists (U128.mul_spec
    (x := UScalar.cast .U128 x) (y := UScalar.cast .U128 y)
    (by rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq, U128.max_eq]
        exact (Nat.mul_le_mul (bound x) (bound y)).trans (by decide)))

theorem check_metric_exclusion_exact (w : MetricObstruction) (n d : U64) :
    check_metric_exclusion w n d = ok
      (if d.val ≤ n.val then HomStatus.InvalidScale
       else if n.val * w.response_cap.val < d.val * w.deficit_floor.val
         then HomStatus.Ok else HomStatus.BracketFailed) := by
  obtain ⟨a, ha, av⟩ := wide_product n w.response_cap
  obtain ⟨b, hb, bv⟩ := wide_product d w.deficit_floor
  simp only [check_metric_exclusion, ge_iff_le, UScalar.le_equiv, lift, bind_tc_ok, ha, hb,
    UScalar.lt_equiv, av, bv]
  split_ifs <;> rfl

theorem check_metric_exclusion_iff (w : MetricObstruction) (n d : U64) :
    check_metric_exclusion w n d = ok HomStatus.Ok ↔
      n.val < d.val ∧ n.val * w.response_cap.val < d.val * w.deficit_floor.val := by
  rw [check_metric_exclusion_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

namespace Lattice.Relaxation

variable {M : Lattice →L[ℝ] Lattice} {m b ρ s u q : ℝ} {R : ℕ}

private theorem conversion (h : CommonMetric M m b ρ)
    (w : MetricObstruction) (n d : U64) (run : check_metric_exclusion w n d = ok HomStatus.Ok)
    (hu : 0 < u) (radius : (q ^ 2 - 1) / (q ^ 2 + 1) ≤ (n.val : ℝ) / d.val)
    {c D : ℝ} (test : 0 ≤ c + (b - m) / (m + b) * D)
    (loss : w.deficit_floor.val * u ≤ -c) (cap : D ≤ w.response_cap.val * u) :
    q < Real.sqrt (b / m) := by
  obtain ⟨nd, strict⟩ := (check_metric_exclusion_iff w n d).mp run
  have hd : (0 : ℝ) < d.val := by exact_mod_cast Nat.zero_lt_of_lt nd
  have sep : (n.val : ℝ) / d.val * w.response_cap.val < w.deficit_floor.val := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd, mul_comm (w.deficit_floor.val : ℝ)]
    exact_mod_cast strict
  apply h.restricted_conversion test cap (by positivity)
  have tighter := mul_le_mul_of_nonneg_right radius
    (show 0 ≤ (w.response_cap.val : ℝ) * u by positivity)
  linarith only [loss, tighter, mul_lt_mul_of_pos_right sep hu]

/-- The grid unit u includes any common normalization of the witness. -/
theorem CommonMetric.centered_exclusion (h : CommonMetric M m b ρ)
    (w : MetricObstruction) (n d : U64) (run : check_metric_exclusion w n d = ok HomStatus.Ok)
    (hu : 0 < u) (radius : (q ^ 2 - 1) / (q ^ 2 + 1) ≤ (n.val : ℝ) / d.val)
    (outside : ∀ z, exterior R z = z → M z = ((m + b) / 2) • z) (x : Lattice)
    (loss : w.deficit_floor.val * u ≤ -⟪x, atAmplitude 20 x - ρ • x⟫_ℝ)
    (cap : restrictedMass R x (atAmplitude 20 x - ρ • x) ≤ w.response_cap.val * u) :
    q < Real.sqrt (b / m) :=
  conversion h w n d run hu radius (h.restricted_centered outside x) loss cap

/-- A free scalar requires a cap that includes the exterior trace. -/
theorem CommonMetric.scalar_exclusion (h : CommonMetric M m b ρ)
    (w : MetricObstruction) (n d : U64) (run : check_metric_exclusion w n d = ok HomStatus.Ok)
    (hu : 0 < u) (radius : (q ^ 2 - 1) / (q ^ 2 + 1) ≤ (n.val : ℝ) / d.val)
    (outside : ∀ z, exterior R z = z → M z = s • z) (x : Lattice)
    (loss : w.deficit_floor.val * u ≤ -⟪x, atAmplitude 20 x - ρ • x⟫_ℝ)
    (cap : let y := atAmplitude 20 x - ρ • x
           restrictedMass R x y + |⟪exterior R x, y⟫_ℝ| ≤ w.response_cap.val * u) :
    q < Real.sqrt (b / m) :=
  conversion h w n d run hu radius (h.restricted_scalar outside x) loss cap

/-- No choice of entries in the existing correction through shell four can beat
this conversion if the two outward witness enclosures hold. -/
theorem OrbitBlock.shear_metric_four (B : OrbitBlock) (h : CommonMetric B.metric m b (1 / 20))
    (x : Lattice) (hx : x ≠ 0)
    (loss : 81389583832726890 * (‖x‖ ^ 2 / 10 ^ 18) ≤
      -⟪x, atAmplitude 20 x - (1 / 20 : ℝ) • x⟫_ℝ)
    (cap : let y := atAmplitude 20 x - (1 / 20 : ℝ) • x
           restrictedMass 4 x y + |⟪exterior 4 x, y⟫_ℝ| ≤
             2894642661302699193 * (‖x‖ ^ 2 / 10 ^ 18)) :
    102852396390 / 100000000000 < Real.sqrt (b / m) := by
  let w : MetricObstruction := ⟨81389583832726890#u64, 2894642661302699193#u64⟩
  have run : check_metric_exclusion w 28117316481456853#u64 1000000000000000000#u64 =
      ok HomStatus.Ok := (check_metric_exclusion_iff _ _ _).mpr (by decide)
  have outside (z : Lattice) (hz : exterior 4 z = z) : B.metric z = (1 : ℝ) • z := by
    rw [one_smul, B.outside_four z hz]
  refine h.scalar_exclusion w _ _ run (u := ‖x‖ ^ 2 / 10 ^ 18)
    (by have := norm_pos_iff.mpr hx; positivity) ?_ outside x ?_ ?_
  · norm_num [UScalar.ofNatCore_val_eq]
  · simpa only [w, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using loss
  · simpa only [w, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using cap

/-- The only witness obligations are finite rational comparisons. -/
theorem OrbitBlock.shear_metric_finite (B : OrbitBlock) (h : CommonMetric B.metric m b (1 / 20))
    {f : FullImage.Field}
    (cert : FullImage.Certificate 13 4 (1 / 20) f 81389583832726890 2894642661302699193) :
    102852396390 / 100000000000 < Real.sqrt (b / m) := by
  obtain ⟨x, hx, loss, cap⟩ := cert.sound
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Nat.cast_ofNat] at loss cap
  exact B.shear_metric_four h x hx loss cap

end Lattice.Relaxation
end Navier.CyclicTail
