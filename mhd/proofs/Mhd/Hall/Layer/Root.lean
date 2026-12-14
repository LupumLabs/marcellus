import Mhd.Hall.Layer.Norm
import Mhd.Hall.Layer.Stencil
import Mhd.Hall.Layer.Stress
import Mhd.Hall.HallCorrectionEnclosure

/-!
# The native midpoint endpoint from a single line of data

The guide operator preserves the range of the layer embedding. Its restriction
is bijective by finite dimensionality, and the resulting midpoint solves the
nonlinear problem. Bounds transferred to that midpoint exclude competitors
on the entire grid.
-/

namespace Mhd.HallLayer

open HallAdjoint (Triple)
open HallAdjoint.Periodic (cartesian)
open HallMidpoint NativeHallGuide

variable {n ny nz : ℕ} {m : Grid (Site n ny nz)}

theorem layered_material (hw : m.wraps = cartesian n ny nz) (k : Fin n → ℝ) :
    Layered m (material ny nz k) := by
  constructor <;> rw [hw] <;> rfl

theorem transverseLayers_field (hw : m.wraps = cartesian n ny nz) (a b : Fin n → ℝ) :
    TransverseLayers m (field ny nz a b) := by
  refine ⟨⟨?_, ?_⟩, fun _ ↦ rfl⟩ <;> rw [hw] <;> rfl

private noncomputable def embed (n ny nz : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] Density (Site n ny nz) where
  toFun p := field ny nz p.1 p.2
  map_add' p q := by funext x; simp [field]
  map_smul' c p := by funext x; simp [field]

/-- The solution is representable by two scalar lines, even for signed,
nonconstant coefficients and arbitrarily large guide and step. -/
theorem solve_line (hw : m.wraps = cartesian n ny nz)
    (g : Triple) (h : ℝ) (k a b : Fin n → ℝ) :
    ∃ u v, guidePreconditioner m (material ny nz k) g h (field ny nz u v) =
      field ny nz a b := by
  let W := LinearMap.range (embed n ny nz)
  let P := guidePreconditioner m (material ny nz k) g h
  have hmem (u v : Fin n → ℝ) : field ny nz u v ∈ W := ⟨(u, v), rfl⟩
  have hstable : ∀ x ∈ W, P x ∈ W := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change guidePreconditioner m (material ny nz k) g h (field ny nz u v) ∈ W
    rw [guidePreconditioner_field hw]
    exact hmem _ _
  let T : Module.End ℝ W := P.restrict hstable
  have hi : Function.Injective T := fun _ _ he ↦ Subtype.ext
    (guidePreconditioner_injective m (material ny nz k) g h (congrArg Subtype.val he))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨field ny nz a b, hmem a b⟩
  obtain ⟨⟨u, v⟩, he⟩ := x.property
  refine ⟨u, v, ?_⟩
  change P (embed n ny nz (u, v)) = _
  rw [he]
  exact congrArg Subtype.val hx

/-- A one-line residual controls the error of the exact layered midpoint. -/
theorem solve_error (hw : m.wraps = cartesian n ny nz) (hny : 0 < ny) (hnz : 0 < nz)
    (g : Triple) (h : ℝ) (k a b y z : Fin n → ℝ) {r : ℝ}
    (hres : ∑ i, ((y i - a i - h * g.1 / (8 * m.spacing.1 ^ 2) * bend k z i) ^ 2 +
      (z i - b i + h * g.1 / (8 * m.spacing.1 ^ 2) * bend k y i) ^ 2) ≤ r ^ 2) :
    ∃ u v, midpointResidual m (material ny nz k) g h (field ny nz a b) (field ny nz u v) = 0 ∧
      ∑ i, ((y i - u i) ^ 2 + (z i - v i) ^ 2) ≤ r ^ 2 := by
  obtain ⟨u, v, hs⟩ := solve_line hw g h k a b
  refine ⟨u, v, (transverseLayers_field hw a b).root (layered_material hw k) hs,
    (line_error m hny hnz g h hs (guidePreconditioner_field hw k y z g h)).trans ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) hres
  ring

/-- The line residual encloses a nonlinear midpoint, with explicit bounds
on its jumps and directional work on the full grid. The enclosure holds
even if the certified directional margin is nonpositive. -/
theorem enclosed_root (hw : m.wraps = cartesian n ny nz) (hny : 0 < ny) (hnz : 0 < nz)
    (g : Triple) (h : ℝ) (k a b y z : Fin n → ℝ) {r JY JZ K aspect : ℝ}
    (hr : 0 ≤ r)
    (hres : ∑ i, ((y i - a i - h * g.1 / (8 * m.spacing.1 ^ 2) * bend k z i) ^ 2 +
      (z i - b i + h * g.1 / (8 * m.spacing.1 ^ 2) * bend k y i) ^ 2) ≤ r ^ 2)
    (hJY : 0 ≤ JY) (hJZ : 0 ≤ JZ) (hK : 0 ≤ K)
    (hy : ∀ i, |jump k y i| ≤ JY) (hz : ∀ i, |jump k z i| ≤ JZ)
    (hk : 2 < n → ∀ i, |k i| ≤ K)
    (ha : 0 ≤ aspect) (hxy : m.spacing.1 ≤ aspect * m.spacing.2.1)
    (hxz : m.spacing.1 ≤ aspect * m.spacing.2.2) :
    ∃ u v, midpointResidual m (material ny nz k) g h (field ny nz a b) (field ny nz u v) = 0 ∧
      ∑ i, ((y i - u i) ^ 2 + (z i - v i) ^ 2) ≤ r ^ 2 ∧
      (∀ i, |jump k u i| ≤ JY + (jumpFactor n : ℝ) * K * r) ∧
      (∀ i, |jump k v i| ≤ JZ + (jumpFactor n : ℝ) * K * r) ∧
      DirectionalCoercive m (material ny nz k) h (field ny nz u v)
        (1 - |h| / (8 * m.spacing.1 ^ 2) * (1 + aspect / 2) *
          (JY + (jumpFactor n : ℝ) * K * r + (JZ + (jumpFactor n : ℝ) * K * r))) := by
  obtain ⟨u, v, hm, he⟩ := solve_error hw hny hnz g h k a b y z hres
  have hu := jump_transfer (u := u) hr hK hk hy
    ((Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (sq_nonneg (z i - v i))).trans he)
  have hv := jump_transfer (u := v) hr hK hk hz
    ((Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_left (sq_nonneg (y i - u i))).trans he)
  exact ⟨u, v, hm, he, hu, hv,
    directionalCoercive_field hw (by positivity) (by positivity) hu hv ha hxy hxz h⟩

/-- Positive margin at the enclosed root excludes all competitors, including
fields with tangential variation. -/
theorem endpoint_of_root {g : Triple} {h : ℝ} {k a b y z u v : Fin n → ℝ} {r α : ℝ}
    (hm : midpointResidual m (material ny nz k) g h (field ny nz a b) (field ny nz u v) = 0)
    (he : ∑ i, ((y i - u i) ^ 2 + (z i - v i) ^ 2) ≤ r ^ 2)
    (hc : DirectionalCoercive m (material ny nz k) h (field ny nz u v) α)
    (hα : 0 < α) :
    ∃ v, faradayResidual m (material ny nz k) h (field ny nz a b + constant g) v = 0 ∧
      densityL2 ((2 : ℝ) • field ny nz y z - field ny nz a b + constant g - v) ^ 2 ≤
        4 * (ny : ℝ) * nz * r ^ 2 ∧
      ∀ w, faradayResidual m (material ny nz k) h (field ny nz a b + constant g) w = 0 → w = v := by
  refine ⟨(2 : ℝ) • field ny nz u v - field ny nz a b + constant g, ?_, ?_, ?_⟩
  · have hmid : midpoint (field ny nz a b) ((2 : ℝ) • field ny nz u v - field ny nz a b) =
        field ny nz u v := by unfold NativeHallGuide.midpoint; module
    rw [faradayResidual_eq_two_smul, hmid, hm, smul_zero]
  · rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, ← smul_sub,
      densityL2_two_smul_sq, densityL2_field_sub_sq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
      (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    ring
  · intro w hw'
    rw [← sub_add_cancel w (constant g), faradayResidual_eq_two_smul] at hw'
    have hmid := midpoint_unique_of_root_margin hα hc hm
      ((smul_eq_zero.mp hw').resolve_left (by norm_num))
    rw [← hmid]
    unfold NativeHallGuide.midpoint
    module

/-- info: 'Mhd.HallLayer.enclosed_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms enclosed_root

/-- info: 'Mhd.HallLayer.endpoint_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_of_root

end Mhd.HallLayer
