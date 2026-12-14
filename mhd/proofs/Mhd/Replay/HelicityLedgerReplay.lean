import Mhd.Generated.HelicityLedgerReplay
import Mhd.Helicity.NativeHelicityAssembly

/-!
# Soundness of the extracted helicity ledger arithmetic

Success of the bounded Rust comparisons fixes the signs and all unit factors
in the decoded integer equations.
-/

namespace Mhd.HelicityLedgerReplay

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HelicityLedger.helicity_ledger.kernel

private theorem widen16 (x : I16) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widen64 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widenU16 (x : U16) : (UScalar.hcast .I128 x).val = x.val := by
  have hx : x.val < 2 ^ 16 := x.bv.isLt
  have bound : (x.val : ℤ) ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem checked_add_value (x y z : I128) (h : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have spec := I128.checked_add_bv_spec x y
  change (match I128.checked_add x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

private theorem checked_sub_value (x y z : I128) (h : I128.checked_sub x y = some z) :
    z.val = x.val - y.val := by
  have spec := I128.checked_sub_bv_spec x y
  change (match I128.checked_sub x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

private theorem checked_mul_value (x y z : I128) (h : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have spec := I128.checked_mul_bv_spec x y
  change (match I128.checked_mul x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

/-- The widened sum of curl and guide fits for every represented input. -/
theorem exact_flux_component_iff (flux : I16) (curl guide : I64) :
    exact_flux_component flux curl guide = ok true ↔ flux.val = curl.val + guide.val := by
  have c₀ : -(2 : ℤ) ^ 63 ≤ curl.val := curl.hmin
  have c₁ : curl.val < (2 : ℤ) ^ 63 := curl.hmax
  have g₀ : -(2 : ℤ) ^ 63 ≤ guide.val := guide.hmin
  have g₁ : guide.val < (2 : ℤ) ^ 63 := guide.hmax
  obtain ⟨sum, run, value⟩ := spec_imp_exists
    (I128.add_spec (x := IScalar.cast .I128 curl) (y := IScalar.cast .I128 guide)
      (by rw [widen64, widen64, I128.min_eq]; omega)
      (by rw [widen64, widen64, I128.max_eq]; omega))
  simp only [exact_flux_component, lift, bind_tc_ok, run, Result.ok.injEq,
    decide_eq_true_eq, IScalar.eq_equiv, value, widen16, widen64]

/-- A product of two signed 64-bit operands is always representable at 128 bits. -/
theorem wedge_term_spec (edge face : I64) :
    ∃ out, wedge_term edge face = ok out ∧ out.val = edge.val * face.val := by
  have bound (w : I64) : |w.val| ≤ (2 : ℤ) ^ 63 := abs_le.mpr ⟨w.hmin, w.hmax.le⟩
  have product : |edge.val * face.val| ≤ (2 : ℤ) ^ 126 := calc
    _ = |edge.val| * |face.val| := abs_mul _ _
    _ ≤ (2 : ℤ) ^ 63 * (2 : ℤ) ^ 63 := mul_le_mul (bound edge) (bound face) (abs_nonneg _)
      (by positivity)
    _ = _ := by norm_num
  have fit := abs_le.mp product
  obtain ⟨out, run, value⟩ := spec_imp_exists
    (I128.mul_spec (x := IScalar.cast .I128 edge) (y := IScalar.cast .I128 face)
      (by rw [widen64, widen64, I128.min_eq]; omega)
      (by rw [widen64, widen64, I128.max_eq]; omega))
  exact ⟨out, by simpa only [wedge_term, lift, bind_tc_ok] using run,
    by simpa only [widen64] using value⟩

theorem anchored_ok (h s out : I128) (run : anchored h s = ok (some out)) :
    out.val = h.val + s.val :=
  checked_add_value _ _ _ (Result.ok.inj run)

private theorem difference16 (a b : I16) :
    ∃ n : I128, IScalar.cast .I128 a - IScalar.cast .I128 b = ok n ∧
      n.val = a.val - b.val := by
  have a₀ : -(2 : ℤ) ^ 15 ≤ a.val := a.hmin
  have a₁ : a.val < (2 : ℤ) ^ 15 := a.hmax
  have b₀ : -(2 : ℤ) ^ 15 ≤ b.val := b.hmin
  have b₁ : b.val < (2 : ℤ) ^ 15 := b.hmax
  obtain ⟨n, run, value⟩ := spec_imp_exists
    (I128.sub_spec (x := IScalar.cast .I128 a) (y := IScalar.cast .I128 b)
      (by rw [widen16, widen16, I128.min_eq]; omega)
      (by rw [widen16, widen16, I128.max_eq]; omega))
  exact ⟨n, run, by simpa only [widen16] using value⟩

private theorem twice_duration (p : U16) :
    ∃ n : I128, (2#i128 : I128) * UScalar.hcast .I128 p = ok n ∧ n.val = 2 * p.val := by
  have hi : p.val < 2 ^ 16 := p.bv.isLt
  have two : (2#i128 : I128).val = 2 := rfl
  obtain ⟨n, run, value⟩ := spec_imp_exists
    (I128.mul_spec (x := 2#i128) (y := UScalar.hcast .I128 p)
      (by rw [two, widenU16, I128.min_eq]; omega)
      (by rw [two, widenU16, I128.max_eq]; omega))
  exact ⟨n, run, by simpa only [two, widenU16] using value⟩

/-- Every accepted component uses the same duration and EMF denominator. -/
theorem faraday_component_ok (b₀ b₁ : I16) (c D : I128) (p q : U16)
    (run : faraday_component b₀ b₁ c D p q = ok (some true)) :
    (b₁.val - b₀.val) * (D.val * q.val) + c.val * p.val = 0 := by
  obtain ⟨diff, hd, vd⟩ := difference16 b₁ b₀
  simp only [faraday_component, lift, bind_tc_ok, hd] at run
  split at run <;> try (solve | simp at run)
  rename_i den hden
  split at run <;> try (solve | simp at run)
  rename_i incr hi
  split at run <;> try (solve | simp at run)
  rename_i circ hc
  split at run <;> try (solve | simp at run)
  rename_i residual hr
  have hz : residual = 0#i128 := by simpa using run
  have value := checked_add_value _ _ _ hr
  rw [hz, checked_mul_value _ _ _ hi, checked_mul_value _ _ _ hc, vd,
    checked_mul_value _ _ _ hden, widenU16, widenU16] at value
  exact value.symm

/-- Successful midpoint replay returns the actual signed helicity difference,
checks its cross-multiplied guide exchange, and subtracts it from history. -/
theorem midpoint_delta_ok (h₀ h₁ s₀ s₁ w D : I128) (p q : U16) (out : I128)
    (run : midpoint_delta h₀ h₁ s₀ s₁ w D p q = ok (.Ok out)) :
    out.val = h₁.val - h₀.val ∧
      out.val * (D.val * q.val) = w.val * (2 * p.val) ∧
      s₀.val - out.val = s₁.val := by
  obtain ⟨twice, ht, vt⟩ := twice_duration p
  simp only [midpoint_delta, lift, bind_tc_ok, ht, bne_iff_ne] at run
  split at run <;> try (solve | simp at run)
  rename_i delta hd
  split at run <;> try (solve | simp at run)
  rename_i den hden
  split at run <;> try (solve | simp at run)
  rename_i endpoint he
  split at run <;> try (solve | simp at run)
  rename_i exchange hx
  split at run <;> try (solve | simp at run)
  rename_i same
  split at run <;> try (solve | simp at run)
  rename_i history hs
  split at run <;> try (solve | simp at run)
  rename_i sameHistory
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at run
  subst out
  have values := congrArg IScalar.val (not_ne_iff.mp same)
  have historyValues := congrArg IScalar.val (not_ne_iff.mp sameHistory)
  rw [checked_mul_value _ _ _ he, checked_mul_value _ _ _ hden, widenU16,
    checked_mul_value _ _ _ hx, vt] at values
  rw [checked_sub_value _ _ _ hs] at historyValues
  exact ⟨checked_sub_value _ _ _ hd, values, historyValues⟩

/-- A successful remap preserves the history word and takes coarse minus fine. -/
theorem remap_delta_ok (fine coarse sFine sCoarse out : I128)
    (run : remap_delta fine coarse sFine sCoarse = ok (.Ok out)) :
    sFine.val = sCoarse.val ∧ out.val = coarse.val - fine.val := by
  simp only [remap_delta, lift, bind_tc_ok, bne_iff_ne] at run
  split at run <;> try (solve | simp at run)
  rename_i same
  split at run <;> try (solve | simp at run)
  rename_i delta hd
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at run
  subst out
  exact ⟨congrArg IScalar.val (not_ne_iff.mp same), checked_sub_value _ _ _ hd⟩

open Mhd.NativeHelicityReceipt
open Mhd.NativeHallGuide (Grid totalField midpoint curl energy helicity wedge electricField constant)
open scoped BigOperators

variable {Site : Type*}

def wordRows {ty : IScalarTy} (rows : Site → Axis → IScalar ty) : Cochain Site :=
  fun i d ↦ (rows i d).val

/-- Stored endpoint words together with the two checked readouts. -/
structure Endpoint (Site : Type*) where
  potential : Site → Axis → I16
  flux : Site → Axis → I16
  history : I128
  h8 : I128
  anchored8 : I128

private abbrev FluxChecks (m : Grid Site) (g : Axis → I64) (b : Endpoint Site) : Prop :=
  ∀ i d, ∃ c : I64, c.val = circulation m.wraps (wordRows b.potential) i d ∧
    exact_flux_component (b.flux i d) c (g d) = ok true

private abbrev WedgeChecks [Fintype Site] (m : Grid Site) (g : Axis → I64)
    (b : Endpoint Site) : Prop :=
  ∃ terms : Site → Axis → I128,
    (∀ i d, ∃ e f : I64, e.val = edgeSum m.wraps (wordRows b.potential) i d ∧
      f.val = faceSum m.wraps (wordRows b.flux) i d - 2 * (g d).val ∧
      wedge_term e f = ok (terms i d)) ∧
    b.h8.val = ∑ i, ((terms i .x).val + (terms i .y).val + (terms i .z).val)

/-- Row and fold evidence for the native fluctuation. Each arithmetic
comparison is an execution of the extracted Rust function. -/
structure FluctuationChecks [Fintype Site] (m : Grid Site) (g : Axis → I64)
    (b : Endpoint Site) : Prop where
  flux : FluxChecks m g b
  sum : WedgeChecks m g b

/-- The history-aware receipt also checks the anchored helicity word. -/
structure EndpointChecks [Fintype Site] (m : Grid Site) (g : Axis → I64)
    (b : Endpoint Site) : Prop where
  flux : FluxChecks m g b
  sum : WedgeChecks m g b
  anchor : anchored b.h8 b.history = ok (some b.anchored8)

theorem FluctuationChecks.flux_rows [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : FluctuationChecks m g b) (i : Site) (d : Axis) :
    wordRows b.flux i d = circulation m.wraps (wordRows b.potential) i d + (g d).val := by
  obtain ⟨c, val, run⟩ := checks.flux i d
  rw [← val]
  exact (exact_flux_component_iff _ _ _).mp run

/-- The accumulated checked products measure native fluctuation helicity. -/
theorem FluctuationChecks.h8_value [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : FluctuationChecks m g b) :
    b.h8.val = helicity8 m (wordRows b.potential) := by
  obtain ⟨terms, rows, sum⟩ := checks.sum
  rw [sum, ← endpoint_wedge8 m _ _ _ checks.flux_rows]
  unfold wedge8
  apply Finset.sum_congr rfl
  intro i _
  have term (d : Axis) : (terms i d).val = edgeSum m.wraps (wordRows b.potential) i d *
      faceSum m.wraps (fun q j ↦ wordRows b.flux q j - (g j).val) i d := by
    obtain ⟨e, f, ev, fv, run⟩ := rows i d
    obtain ⟨out, returns, value⟩ := wedge_term_spec e f
    rw [returns, Result.ok.injEq] at run
    rw [← run, value, ev, fv, faceSum, faceSum]
    ring
  rw [term .x, term .y, term .z]

theorem EndpointChecks.toFluctuationChecks [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : EndpointChecks m g b) : FluctuationChecks m g b :=
  ⟨checks.flux, checks.sum⟩

theorem EndpointChecks.flux_rows [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : EndpointChecks m g b) (i : Site) (d : Axis) :
    wordRows b.flux i d = circulation m.wraps (wordRows b.potential) i d + (g d).val :=
  checks.toFluctuationChecks.flux_rows i d

theorem EndpointChecks.h8_value [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : EndpointChecks m g b) :
    b.h8.val = helicity8 m (wordRows b.potential) :=
  checks.toFluctuationChecks.h8_value

theorem EndpointChecks.anchor_value [Fintype Site] {m : Grid Site} {g : Axis → I64}
    {b : Endpoint Site} (checks : EndpointChecks m g b) :
    (b.anchored8.val : ℝ) = 8 * Mhd.NativeHallGuide.anchored m
      (edgeDensity m (wordRows b.potential)) (b.history.val / 16) := by
  rw [anchored_ok _ _ _ checks.anchor, checks.h8_value]
  exact anchored_units _ _ _

/-- If every Faraday comparison accepted, the signed edge circulations
supply the physical face update on this very grid. -/
theorem faraday_rows (m : Grid Site) (b₀ b₁ : Endpoint Site)
    (e : Site → Axis → I128) (D : I128) (p q : U16) (hD : D.val ≠ 0) (hq : q.val ≠ 0)
    (runs : ∀ i d, ∃ c : I128, c.val = circulation m.wraps (wordRows e) i d ∧
      faraday_component (b₀.flux i d) (b₁.flux i d) c D p q = ok (some true)) :
    faceDensity m (wordRows b₁.flux) - faceDensity m (wordRows b₀.flux) =
      (-((p.val : ℝ) / q.val)) • curl m (emfDensity m (wordRows e) D.val) := by
  apply faraday_of_rows m _ _ _ D.val (p.val : ℤ) (q.val : ℤ) hD (by exact_mod_cast hq)
  intro i d
  obtain ⟨c, val, run⟩ := runs i d
  rw [← val]
  exact faraday_component_ok _ _ _ _ _ _ run

/-- Physical energy, signed helicity eighths, guide exchange, history and the
anchored readout of one native midpoint step. -/
def MidpointReadouts [Fintype Site] (m : Grid Site) (g : Axis → I64) (b₀ b₁ : Endpoint Site)
    (e : Site → Axis → I128) (D out : I128) (p q : U16) : Prop :=
    let a₀ := edgeDensity m (wordRows b₀.potential)
    let a₁ := edgeDensity m (wordRows b₁.potential)
    let E := emfDensity m (wordRows e) D.val
    let guide := constant (guideDensity m fun d ↦ (g d).val)
    let τ := (p.val : ℝ) / q.val
    energy m (faceDensity m (wordRows b₁.flux)) = energy m (faceDensity m (wordRows b₀.flux)) ∧
      (out.val : ℝ) = 8 * (helicity m a₁ - helicity m a₀) ∧
      helicity m a₁ - helicity m a₀ = 2 * τ * wedge m E guide ∧
      (b₁.history.val : ℝ) / 16 = b₀.history.val / 16 - τ * wedge m E guide ∧
      Mhd.NativeHallGuide.anchored m a₁ (b₁.history.val / 16) =
        Mhd.NativeHallGuide.anchored m a₀ (b₀.history.val / 16)

/-- The accepted ledger receives the reduced guide operand. Exact common
volume factors lift its signed exchange and history law to the same public EMF
that passed all face comparisons. -/
theorem accepted_midpoint [Fintype Site] (m : Grid Site) (g : Axis → I64)
    (b₀ b₁ : Endpoint Site) (e : Site → Axis → I128) (r : Cochain Site)
    (v : ℤ) (D Dr w out : I128) (p q : U16) (k : Site → ℝ)
    (before : EndpointChecks m g b₀) (after : EndpointChecks m g b₁)
    (volume : (v : ℝ) = m.volume) (scale : D.val = v * Dr.val)
    (edges : ∀ i d, (e i d).val = v * r i d)
    (hDr : Dr.val ≠ 0) (hq : q.val ≠ 0)
    (assembled : emfDensity m (wordRows e) D.val =
      electricField m k (midpoint (faceDensity m (wordRows b₀.flux))
        (faceDensity m (wordRows b₁.flux))))
    (faces : ∀ i d, ∃ c : I128, c.val = circulation m.wraps (wordRows e) i d ∧
      faraday_component (b₀.flux i d) (b₁.flux i d) c D p q = ok (some true))
    (guideSum : w.val = guideDot8 r (fun d ↦ (g d).val))
    (run : midpoint_delta b₀.h8 b₁.h8 b₀.history b₁.history w Dr p q = ok (.Ok out)) :
    MidpointReadouts m g b₀ b₁ e D out p q := by
  dsimp only [MidpointReadouts]
  have hv : v ≠ 0 := by
    intro zero
    obtain hv := m.volume_pos
    rw [← volume, zero, Int.cast_zero] at hv
    exact lt_irrefl _ hv
  have hD : D.val ≠ 0 := scale ▸ mul_ne_zero hv hDr
  have reducedEmf : emfDensity m (wordRows e) D.val = emfDensity m r Dr.val := by
    rw [show wordRows e = fun i d ↦ v * r i d from funext fun i ↦ funext (edges i), scale,
      emfDensity_cancel m r v Dr.val hv]
  have total₀ := totalField_of_rows m _ _ _ before.flux_rows
  have total₁ := totalField_of_rows m _ _ _ after.flux_rows
  have hF := faraday_rows m b₀ b₁ e D p q hD hq faces
  rw [← total₀, ← total₁] at assembled hF
  obtain ⟨delta, exchange, history⟩ := midpoint_delta_ok _ _ _ _ _ _ _ _ _ run
  rw [before.h8_value, after.h8_value] at delta
  rw [delta, guideSum, ← constant_guide_sum _ r (fun d ↦ (g d).val)] at exchange
  rw [delta] at history
  have hq' : (q.val : ℤ) ≠ 0 := by exact_mod_cast hq
  have hs := history_of_rows m _ _ _ _ Dr.val (p.val : ℤ) (q.val : ℤ)
    b₀.history.val b₁.history.val hDr hq' exchange history
  push_cast at hs
  rw [← reducedEmf] at hs
  have native := Mhd.NativeHallGuide.accepted_hall_midpoint m k _ _ _ _ _
    (b₀.history.val / 16) (b₁.history.val / 16) assembled hF hs
  rw [total₀, total₁] at native
  refine ⟨native.1, ?_, native.2.1, hs, native.2.2⟩
  rw [delta, Int.cast_sub, helicity8_eq, helicity8_eq]
  ring

open Mhd.NativeHelicityAssembly (emfDenominator emfNumerators emfNumerators_eq
  reducedEmfNumerators volumeWord)

/-- Each stored EMF row here equals the actual integral Hall assembly on the
supplied midpoint flux words. The physical field identification and the
common volume cancellation then follow from the stencil and its metric. -/
theorem assembled_midpoint_receipt [Fintype Site] (m : Grid Site) (g : Axis → I64)
    (b₀ b₁ : Endpoint Site) (h : Axis → ℤ) (samples : Site → I16)
    (e : Site → Axis → I128) (D Dr w out : I128) (p q : U16)
    (before : EndpointChecks m g b₀) (after : EndpointChecks m g b₁)
    (hh : ∀ d, (h d : ℝ) = length m d) (hq : q.val ≠ 0)
    (stored : wordRows e = emfNumerators m.wraps h (fun i ↦ (samples i).val)
      (wordRows b₀.flux) (wordRows b₁.flux))
    (den : D.val = emfDenominator h) (reducedDen : Dr.val = 2048 * volumeWord h ^ 2)
    (faces : ∀ i d, ∃ c : I128, c.val = circulation m.wraps (wordRows e) i d ∧
      faraday_component (b₀.flux i d) (b₁.flux i d) c D p q = ok (some true))
    (guideSum : w.val = guideDot8
      (reducedEmfNumerators m.wraps h (fun i ↦ (samples i).val) (wordRows b₀.flux)
        (wordRows b₁.flux)) (fun d ↦ (g d).val))
    (run : midpoint_delta b₀.h8 b₁.h8 b₀.history b₁.history w Dr p q = ok (.Ok out)) :
    MidpointReadouts m g b₀ b₁ e D out p q := by
  have hv : (volumeWord h : ℝ) = m.volume := by
    simp only [volumeWord, Int.cast_mul, hh, length, Mhd.NativeHallGuide.Grid.volume]
  have hp : 0 < volumeWord h := by
    have positive : 0 < (volumeWord h : ℝ) := hv.symm ▸ m.volume_pos
    exact_mod_cast positive
  have scale : D.val = volumeWord h * Dr.val := by rw [den, reducedDen, emfDenominator]; ring
  have hDr : Dr.val ≠ 0 := by rw [reducedDen]; positivity
  apply accepted_midpoint m g b₀ b₁ e _ (volumeWord h) D Dr w out p q
    (fun i ↦ ((samples i).val : ℝ)) before after hv scale _ hDr hq _ faces guideSum run
  · intro i d
    exact congrFun (congrFun stored i) d
  · rw [stored, den]
    exact emfNumerators_eq m h _ _ _ hh

/-- The unmodified history word makes the checked signed event jump identical
to the fluctuation and anchored jumps across two admitted grids. -/
theorem accepted_remap {Coarse : Type*} [Fintype Site] [Fintype Coarse]
    (fine : Grid Site) (coarse : Grid Coarse) (gf gc : Axis → I64)
    (b : Endpoint Site) (c : Endpoint Coarse) (out : I128)
    (fineChecks : EndpointChecks fine gf b) (coarseChecks : EndpointChecks coarse gc c)
    (run : remap_delta b.h8 c.h8 b.history c.history = ok (.Ok out)) :
    let af := edgeDensity fine (wordRows b.potential)
    let ac := edgeDensity coarse (wordRows c.potential)
    b.history.val = c.history.val ∧
      (out.val : ℝ) = 8 * (helicity coarse ac - helicity fine af) ∧
      (out.val : ℝ) = 8 * (Mhd.NativeHallGuide.anchored coarse ac (c.history.val / 16) -
        Mhd.NativeHallGuide.anchored fine af (b.history.val / 16)) := by
  dsimp only
  obtain ⟨history, delta⟩ := remap_delta_ok _ _ _ _ _ run
  rw [coarseChecks.h8_value, fineChecks.h8_value] at delta
  rw [history, Mhd.NativeHallGuide.anchored_remap_jump, delta, Int.cast_sub,
    helicity8_eq, helicity8_eq]
  exact ⟨rfl, by ring, by ring⟩

/-- On the actual six-to-three periodic coarsening, the two coarse primitive
checks suffice even when the supplied coarse primitive chose another gauge. -/
theorem accepted_strip_remap (gf gc : Axis → I64) (b : Endpoint (Fin 6)) (c : Endpoint (Fin 3))
    (out : I128)
    (fineChecks : EndpointChecks Mhd.HelicityRestriction.SixLayer.grid gf b)
    (coarseChecks : EndpointChecks Mhd.HelicityRestriction.SixLayer.coarseGrid gc c)
    (restricted : ∀ i d, (c.flux i d).val =
      circulation Mhd.HelicityRestriction.SixLayer.coarseGrid.wraps
        (restrictEdges (wordRows b.potential)) i d + (gc d).val)
    (run : remap_delta b.h8 c.h8 b.history c.history = ok (.Ok out)) :
    (out.val : ℝ) = -8 * ∑ j, Mhd.HelicityRestriction.SixLayer.blockLoss
      (edgeDensity Mhd.HelicityRestriction.SixLayer.grid (wordRows b.potential)) j := by
  have hc : circulation Mhd.HelicityRestriction.SixLayer.coarseGrid.wraps (wordRows c.potential) =
      circulation Mhd.HelicityRestriction.SixLayer.coarseGrid.wraps
        (restrictEdges (wordRows b.potential)) := by
    funext i d
    exact add_right_cancel ((coarseChecks.flux_rows i d).symm.trans (restricted i d))
  rw [(remap_delta_ok _ _ _ _ _ run).2, coarseChecks.h8_value, fineChecks.h8_value]
  exact strip_remap_gauge _ _ hc

/-- info: 'Mhd.HelicityLedgerReplay.exact_flux_component_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_flux_component_iff

/-- info: 'Mhd.HelicityLedgerReplay.wedge_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wedge_term_spec

/-- info: 'Mhd.HelicityLedgerReplay.anchored_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchored_ok

/-- info: 'Mhd.HelicityLedgerReplay.faraday_component_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faraday_component_ok

/-- info: 'Mhd.HelicityLedgerReplay.midpoint_delta_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_delta_ok

/-- info: 'Mhd.HelicityLedgerReplay.remap_delta_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms remap_delta_ok

/-- info: 'Mhd.HelicityLedgerReplay.EndpointChecks.h8_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndpointChecks.h8_value

/-- info: 'Mhd.HelicityLedgerReplay.EndpointChecks.anchor_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EndpointChecks.anchor_value

/-- info: 'Mhd.HelicityLedgerReplay.faraday_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faraday_rows

/-- info: 'Mhd.HelicityLedgerReplay.accepted_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_midpoint

/-- info: 'Mhd.HelicityLedgerReplay.assembled_midpoint_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assembled_midpoint_receipt

/-- info: 'Mhd.HelicityLedgerReplay.accepted_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_remap

/-- info: 'Mhd.HelicityLedgerReplay.accepted_strip_remap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_strip_remap

end Mhd.HelicityLedgerReplay
