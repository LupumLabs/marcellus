import Mhd.Bridges.HallLayer.Axis
import Mhd.Bridges.HallLayer.Binary
import Mhd.Bridges.HallLayer.Geometry
import Mhd.Bridges.HallLayer.Scale

/-! Per-site binary64 checks identify the exact physical input and enclose the candidate. -/

namespace Mhd.LayerCertificate

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallBinding Mhd.Generated.HallLayer
open HallCtExactBalanceScalar (binary64Value)
open HallAdjoint (Triple)
open NativeHallGuide HallLayer

/-- The three lower face fluxes and one material word at a site. -/
abbrev FluxWords := U64 × U64 × U64

structure SiteWords where
  material : U64
  initial : FluxWords
  candidate : FluxWords

noncomputable def densities (d : Triple) (f : FluxWords) : Triple :=
  (binary64Value f.1 / (d.2.1 * d.2.2),
   binary64Value f.2.1 / (d.2.2 * d.1),
   binary64Value f.2.2 / (d.1 * d.2.1))

def FaceRun (unit : number.Number) (i t : I32) (w : U32) (x y : U64) : Prop :=
  ∃ a b, readWord x = ok (some a) ∧ readWord y = ok (some b) ∧
    axis unit i t w a b = ok true

structure SiteRun (a : geometry.Factors) (guide : I32) (w : U32) (l : Layer)
    (s : SiteWords) : Prop where
  material : ∃ k, readWord s.material = ok (some k) ∧
    Generated.HallBinding.exact a.k (core.convert.num.FromI32I16.from l.material) k = ok true
  x : FaceRun a.x guide guide w s.initial.1 s.candidate.1
  y : FaceRun a.y l.initial_y l.trial_y w s.initial.2.1 s.candidate.2.1
  z : FaceRun a.z l.initial_z l.trial_z w s.initial.2.2 s.candidate.2.2

theorem FaceRun.spec {f : number.Number} {i t : I32} {w : U32} {x y : U64}
    {A F : ℝ} (run : FaceRun f i t w x y) (hA : 0 < A) (hf : value f = A * F) :
    binary64Value x / A = F * i.val ∧
      |binary64Value y / A - F * (2 * (t.val : ℝ) - i.val)| ≤ F * w.val := by
  obtain ⟨a, b, hx, hy, h⟩ := run
  obtain ⟨hi, ht⟩ := axis_spec h
  rw [← (readWord_spec hx).2, ← (readWord_spec hy).2, hi, hf]
  rw [hf] at ht
  constructor
  · field_simp
  · rw [div_sub', abs_div, abs_of_pos hA, div_le_iff₀ hA] <;> try positivity
    simpa only [mul_assoc, mul_comm, mul_left_comm] using ht

variable {n ny nz : ℕ} {g : geometry.Grid} {a : geometry.Factors}
    {x : Fin n → Layer} {guide : I32} {w : U32} {s : Site n ny nz → SiteWords}

noncomputable def physicalGuide (F : ℝ) (guide : I32) : Triple :=
  (F * guide.val, 0, 0)

theorem site_spec (grid : GeometryValid g a)
    (runs : ∀ j, SiteRun a guide w (x j.1) (s j)) :
    let F := (2 : ℝ) ^ g.density.val
    let d := (value g.dx, value g.dy, value g.dz)
    let c := constant (Site := Site n ny nz) (physicalGuide F guide)
    let u := (2 : ℝ) • trialField ny nz F x - initialField ny nz F x + c
    (fun j ↦ binary64Value (s j).material) = decodedMaterial ny nz ((2 : ℝ) ^ g.material.val) x ∧
    (fun j ↦ densities d (s j).initial) = initialField ny nz F x + c ∧
    ∀ j, let b := densities d (s j).candidate
         |b.1 - (u j).1| ≤ F * w.val ∧ |b.2.1 - (u j).2.1| ≤ F * w.val ∧
           |b.2.2 - (u j).2.2| ≤ F * w.val := by
  intro F d c u
  have dx := mul_pos grid.dy grid.dz
  have dy := mul_pos grid.dz grid.dx
  have dz := mul_pos grid.dx grid.dy
  refine ⟨?_, ?_, ?_⟩
  · funext j
    obtain ⟨k, hk, he⟩ := (runs j).material
    rw [← (readWord_spec hk).2, exact_spec he, grid.k, core.convert.num.FromI32I16.from_val_eq]
    rfl
  · funext j
    have r := runs j
    simp only [densities, d, (r.x.spec dx grid.x).1, (r.y.spec dy grid.y).1,
      (r.z.spec dz grid.z).1, initialField, field, component, c, constant, physicalGuide,
      Pi.add_apply, Prod.mk_add_mk, zero_add, add_zero, F]
  · intro j
    have r := runs j
    have hx := (r.x.spec dx grid.x).2
    have hy := (r.y.spec dy grid.y).2
    have hz := (r.z.spec dz grid.z).2
    dsimp [densities, d, u, trialField, initialField, field, component, c, constant,
      physicalGuide, F]
    refine ⟨?_, ?_, ?_⟩
    · convert hx using 2
      ring
    · convert hy using 2
      ring
    · convert hz using 2
      ring

end Mhd.LayerCertificate
