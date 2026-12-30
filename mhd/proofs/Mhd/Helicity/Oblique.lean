import Mhd.Helicity.Gauge

/-! An oblique eigenmode with no axial signal. One edge unit is 1/32 Wb. -/

namespace Mhd.Oblique

open Mhd.PeriodicHelicity
open Aeneas.Std Result

set_option autoImplicit false

abbrev Row := ℤ × ℤ × ℤ

def edge : Fin 4 → Row := ![(1,0,-1), (0,1,-1), (-1,0,1), (0,-1,1)]

/-- The phase increases by one in every forward direction. -/
def turn (a b : Row) : Row :=
  let x := b.1 - a.1
  let y := b.2.1 - a.2.1
  let z := b.2.2 - a.2.2
  (z-y, x-z, y-x)

def flux (q : Fin 4) : Row := turn (edge q) (edge (q+1))

def magnitude (v : Row) : ℤ := v.1^2 + v.2.1^2 + v.2.2^2

def edgesAt (q : Fin 4) : Cube :=
  let side (f : Row → ℤ) : E :=
    ⟨f (edge q), f (edge (q+1)), f (edge (q+1)), f (edge (q+2))⟩
  (side Prod.fst, side (fun v => v.2.1), side (fun v => v.2.2))

def wave : Potential 4 4 4 := fun i j k => edge (i+j+k)

theorem stencil (i j k : Fin 4) : edges wave i j k = edgesAt (i+j+k) := by
  have succ : ∀ x : Fin 4, Mhd.PeriodicHelicity.next x = x + 1 := by decide
  simp only [edges, wave, edgesAt, succ, show (2 : Fin 4) = 1+1 by decide]
  abel_nf

/-- The forward curl gives the flux and its backward curl is six times
    the original edge cochain. The guide has zero backward curl. -/
theorem eigenmode : ∀ q : Fin 4,
    let a := edgesAt q
    let b := flux q
    let j := turn (flux (q-1)) b
    (circulation a.2.1 a.2.2).lower = b.1 ∧
    (circulation a.2.2 a.1).lower = b.2.1 ∧
    (circulation a.1 a.2.1).lower = b.2.2 ∧
    j = (6*(edge q).1, 6*(edge q).2.1, 6*(edge q).2.2) := by decide

def component (f : Row → ℤ) : Mhd.PeriodicHelicity.Field 4 4 4 :=
  fun i j k => f (flux (i+j+k))

def Matches (a : Potential 4 4 4) : Prop :=
  Represents a (component Prod.fst) (component (·.2.1)) (component (·.2.2))

theorem represented : Matches wave := by
  intro i j k
  rw [stencil]
  obtain ⟨hx, hy, hz, _⟩ := eigenmode (i+j+k)
  exact ⟨hx, hy, hz⟩

theorem plane : ∀ r : Fin 4,
    flux r + flux (r+1) + flux (r+2) + flux (r+3) = (0,0,0) := by decide

theorem energy :
    magnitude (flux 0) + magnitude (flux 1) + magnitude (flux 2) + magnitude (flux 3) = 48 := by
  decide

theorem measured (i j k : Fin 4) :
    let a := edges wave i j k
    evaluate a.1 a.2.1 a.2.2 = ok (-36) := by
  have value : ∀ q : Fin 4,
      let a := edgesAt q
      cell72 a.1 a.2.1 a.2.2 = -36 := by decide
  rw [stencil]
  simp only [evaluate, curl_spec, pair_spec, bind_tc_ok]
  exact congrArg ok (value (i+j+k))

/-- In the units of the input potential, for any gauge with this curl. -/
theorem signed_total {a : Potential 4 4 4} (ha : Matches a) :
    pairing a a = -2304 ∧ helicity108 a = -3456 := by
  have cell (i j k : Fin 4) : mixed (edges wave i j k) (edges wave i j k) = -36 := by
    have h := measured i j k
    simp only [evaluate, curl_spec, pair_spec, bind_tc_ok] at h
    exact Result.ok.inj h
  have h : pairing wave wave = -2304 := by norm_num [pairing, cell]
  have norm := normalization a
  have := gauge_invariant represented ha
  omega

noncomputable section

/-- Sixteen copies of the four phases on the 4³ unit grid. -/
theorem units (a : ℝ) :
    16 * ((magnitude (flux 0) + magnitude (flux 1) + magnitude (flux 2) +
      magnitude (flux 3) : ℤ) : ℝ) / 2 * (a/32)^2 = 3/8 * a^2 ∧
    -2304 / 72 * (a/32)^2 = -1/32 * a^2 := by
  rw [energy]
  push_cast
  constructor <;> ring

/-- `s` is the equilibrium amplitude set by a constant external drive. -/
def Step (dt s a b : ℝ) : Prop := b - a = -dt * (3/4) * ((a+b)/2 - s)

def gain (dt : ℝ) : ℝ := (1 - dt * (3/8)) / (1 + dt * (3/8))

theorem step_iff (dt s a b : ℝ) (hd : 0 ≤ dt) :
    Step dt s a b ↔ b = s + gain dt * (a-s) := by
  have h : 0 < 1 + dt * (3/8) := by positivity
  unfold Step gain
  constructor <;> intro eq <;> field_simp at eq ⊢ <;> linarith

theorem free (dt a : ℝ) (hd : 0 ≤ dt) : Step dt 0 a (gain dt * a) := by
  simp [step_iff dt _ _ _ hd]

theorem held (dt a b : ℝ) (hd : 0 ≤ dt) : Step dt a a b ↔ b = a := by
  simp [step_iff dt _ _ _ hd]

/-- Fluctuation energy change plus Ohmic loss equals the supplied work. -/
theorem work (dt s a b : ℝ) (h : Step dt s a b) :
    let m := (a+b)/2
    3/8 * (b^2-a^2) + (9/16) * dt * m^2 = (9/16) * dt * s * m := by
  unfold Step at h
  dsimp only
  have product := congrArg (fun x => 3/8 * (a+b) * x) h
  linarith

end

end Mhd.Oblique
