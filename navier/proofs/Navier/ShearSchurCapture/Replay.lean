import Navier.Analysis.ShearAssemblyData
import Navier.Analysis.ShearSchur
import Navier.HomPolyCapture.Meaning.ShearStorage
import Navier.ShearSchurCapture.Refinement

/-! # Executable signed matrices at both ends of the 64 storage cells -/

namespace Navier.ShearSchurCapture

open Navier.Shear Navier.Shear.Joint Navier.Shear.Joint.Assembly
open Navier.HomPolyCapture.Meaning.ShearStorage (ticks)

set_option autoImplicit false

private def axis : List ℤ := [-3,-2,-1,0,1,2,3]

/-- Rust order, including both coordinates of every vertical partial mean. -/
def order (a : ℤ) : List Index :=
  (([a] ×ˢ (axis ×ˢ axis)).filter fun k : Wave => k != 0) ×ˢ [false, true]

theorem order_nodup (a : ℤ) : (order a).Nodup := by
  have h : axis.Nodup := by decide
  exact (((List.nodup_singleton a).product (h.product h)).filter _).product (by decide)

theorem order_indices (a : ℤ) : (order a).toFinset = indices a := by
  have mem (m n : ℤ) : (m ∈ axis ∧ n ∈ axis) ↔ (m,n) ∈ transverse := by
    simp [axis, transverse]
  ext ⟨⟨u,m,n⟩,r⟩
  have tangent : r ∈ [false,true] := by cases r <;> decide
  simp only [order, indices, waves, List.mem_toFinset, List.mem_product, List.mem_filter,
    bne_iff_ne, tangent, List.mem_singleton, Finset.mem_product, Finset.mem_univ,
    Finset.mem_erase, Finset.mem_singleton, and_true]
  rw [mem, and_comm]

private def quantize (q : ℚ) : ℤ :=
  let v := q * 100000000
  v.num.tdiv v.den * 1000

/-- Evaluate the degree-13 heat polynomial over rationals, then round
each signed coefficient toward zero on the coarser grid. -/
def endpoint (cell knot : ℕ) : Data :=
  let t := (knot : ℚ) / 64
  let y := (List.range 13).foldr (fun j p => 1 - t*p/(j+1 : ℚ)) 1
  let w := (ticks knot : ℤ) * 1000
  let slope := 64000 * ((ticks (cell+1) : ℤ) - ticks cell) - 170 * ticks knot - 6000000000
  ⟨w, slope, quantize (y^2), quantize (-6 * (y-y^2)), quantize (-2/5 * (y^2-y^5))⟩

def checkBlock (D : Data) (a : ℤ) : Bool :=
  Schur.check Schur.integerStep (order a) (entry D)

def checkEndpoint (D : Data) : Bool :=
  decide (0 ≤ D.w ∧
    (∀ d ∈ shifts, 2 ∣ coeff D d ∧ 0 ≤ charge D d ∧
      dot d d * dot (direction d) (direction d) * coeff D d ^ 2 ≤ (2 * charge D d)^2) ∧
    2 * (∑ d ∈ shifts, charge D d) ≤ D.slope + 18 * D.w ∧
    ∀ a ∈ sectors, checkBlock D a = true)

def replay (cells : ℕ) : Bool :=
  (List.range cells).all fun i =>
    checkEndpoint (endpoint i i) && checkEndpoint (endpoint i (i+1))

theorem block_sound (D : Data) (a : ℤ) (h : checkBlock D a = true) : PSD D a := by
  unfold checkBlock at h
  rw [← captured_eq] at h
  have bound := Schur.check_sound captured_exact (order a) (entry D) (order_nodup a)
    (fun i _ j _ => entry_symm D i j) h
  rwa [order_indices] at bound

end Navier.ShearSchurCapture

/-- info: 'Navier.ShearSchurCapture.block_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearSchurCapture.block_sound
