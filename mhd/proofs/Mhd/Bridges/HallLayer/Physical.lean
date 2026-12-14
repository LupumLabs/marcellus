import Mhd.Bridges.HallLayer.Endpoint
import Mhd.Bridges.HallLayer.Face
import Mhd.Hall.Layer.Candidate

/-! The installed and prepared face buffers of a pure Hall step.
The caller supplies the actual x-fastest word at every Cartesian site. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallBinding Mhd.Generated.HallLayer
open HallCtExactBalanceScalar (binary64Value)
open HallAdjoint.Periodic (cartesian)
open NativeHallGuide HallMidpoint HallLayer

/-- The solver stores the lower faces in x-fastest order. -/
def offset {n ny nz : ℕ} (j : Site n ny nz) : Fin (n * ny * nz) :=
  ⟨j.1.val + n * (j.2.1.val + ny * j.2.2.val), by
    have packed {a b : ℕ} (x : Fin a) (y : Fin b) : x.val + a * y.val < a * b :=
      calc
        _ < a + a * y.val := Nat.add_lt_add_right x.isLt _
        _ = a * (y.val + 1) := by ring
        _ ≤ a * b := Nat.mul_le_mul_left _ y.isLt
    rw [Nat.mul_assoc]
    exact packed j.1 (⟨_, packed j.2.1 j.2.2⟩ : Fin (ny * nz))⟩

theorem offset_layer {n ny nz : ℕ} (j : Site n ny nz) :
    (offset j).val % n = j.1.val := by
  simp [offset, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.1.isLt]

structure GridWords where
  dx : U64
  dy : U64
  dz : U64
  duration : U64

structure GridRun (d : GridWords) (p : Parameters) (g : geometry.Grid)
    (a : geometry.Factors) : Prop where
  dx : readScale d.dx = ok (some g.dx)
  dy : readScale d.dy = ok (some g.dy)
  dz : readScale d.dz = ok (some g.dz)
  duration : readScale d.duration = ok (some g.duration)
  numerator : g.numerator = p.numerator
  denominator : g.denominator = p.denominator
  aspect : g.aspect = p.aspect
  check : geometry.check g = ok (some a)

/-- The candidate may break layer symmetry. Its allowance is per component
in density units and is separate from the line correction radius. -/
theorem physical_endpoint {ny nz : ℕ} {p : Parameters} {line : Slice Layer} {b : Bounds}
    {d : GridWords} {g : geometry.Grid} {a : geometry.Factors} {w : U32}
    {buf : Fin (line.length * ny * nz) → SiteWords} {m : Grid (Site line.length ny nz)}
    (hn : 0 < line.length)
    (hw : m.wraps = cartesian line.length ny nz) (hny : 0 < ny) (hnz : 0 < nz)
    (hd : m.spacing = (binary64Value d.dx, binary64Value d.dy, binary64Value d.dz))
    (grid : GridRun d p g a) (run : produce p line = ok (.Ok b))
    (sites : ∀ i, SiteRun a p.guide w
      (values line ⟨i.val % line.length, Nat.mod_lt _ hn⟩) (buf i)) :
    let s := fun j ↦ buf (offset j)
    let k := fun j ↦ binary64Value (s j).material
    let initial := fun j ↦ densities m.spacing (s j).initial
    let candidate := fun j ↦ densities m.spacing (s j).candidate
    let F := (2 : ℝ) ^ g.density.val
    ∃ v, faradayResidual m k (binary64Value d.duration) initial v = 0 ∧
      densityL2 (candidate - v) ≤
        2 * Real.sqrt ((ny : ℝ) * nz) * (F * b.radius.val / p.denominator.val) +
          Real.sqrt (3 * (line.length : ℝ) * ny * nz) * (F * w.val) ∧
      ∀ u, faradayResidual m k (binary64Value d.duration) initial u = 0 → u = v := by
  have hg := geometry_spec grid.check
  rw [← (readScale_spec grid.dx).2, ← (readScale_spec grid.dy).2,
    ← (readScale_spec grid.dz).2] at hd
  have hs := hg.step
  rw [grid.numerator, grid.denominator] at hs
  have xy := hg.xy
  have xz := hg.xz
  rw [grid.aspect] at xy xz
  let F := (2 : ℝ) ^ g.density.val
  have hF : 0 < F := zpow_pos (by norm_num) _
  have hK : 0 < (2 : ℝ) ^ g.material.val := zpow_pos (by norm_num) _
  obtain ⟨v, hv, he, hu⟩ := endpoint run hw hny hnz hF hK
    (physicalGuide F p.guide) (value g.duration) rfl (by rw [hd]; exact hs)
      (by rw [hd]; exact xy) (by rw [hd]; exact xz)
  have checked (j : Site line.length ny nz) :
      SiteRun a p.guide w (values line j.1) (buf (offset j)) := by
    have h := sites (offset j)
    rw [show (⟨_, _⟩ : Fin line.length) = j.1 from Fin.ext (offset_layer j)] at h
    exact h
  obtain ⟨km, hi, hc⟩ := site_spec hg checked
  dsimp only
  rw [hd, km, hi, ← (readScale_spec grid.duration).2]
  exact ⟨v, hv, candidate_bound (by positivity) (by positivity) he hc, hu⟩

end Mhd.LayerCertificate
