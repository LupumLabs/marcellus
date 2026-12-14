import Navier.ShearJetCapture.Funs
import Navier.Analysis.ShearJetModel

/-! # Exact Fourier symbols from signed 16-bit wave numbers -/

namespace Navier.ShearJetCapture

open Aeneas Aeneas.Std Result WP NavierShearJetCapture.hom_poly.jet
open Navier.Shear.Nonlinear.Fourier Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false

def decode (p : PlaneSymbol) : Symbol := ⟨p.rate.val, p.yy.val, p.yz.val, p.zz.val⟩

private abbrev widen := core.convert.num.FromI64I16.from

private theorem cap (x : I16) : (widen x).val.natAbs ≤ 32768 := by
  rw [core.convert.num.FromI64I16.from_val_eq]
  have h : -32768 ≤ x.val ∧ x.val ≤ 32767 := by constructor <;> scalar_tac
  omega

private theorem product (x y : I64) (hx : x.val.natAbs ≤ 32768) (hy : y.val.natAbs ≤ 32768) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val.natAbs ≤ 1073741824 := by
  have h := Nat.mul_le_mul hx hy
  rw [← Int.natAbs_mul] at h
  obtain ⟨z, run, hz⟩ := spec_imp_exists (I64.mul_spec (x := x) (y := y)
    (by rw [I64.min_eq]; omega) (by rw [I64.max_eq]; omega))
  exact ⟨z, run, hz, by rw [hz]; exact h⟩

theorem plane_symbol_spec (y z : I16) :
    ∃ out, plane_symbol y z = ok out ∧ decode out = symbol (y.val, z.val) := by
  have hy := cap y
  have hz := cap z
  obtain ⟨yy, runyy, hyy, cyy⟩ := product _ _ hz hz
  obtain ⟨zz, runzz, hzz, czz⟩ := product _ _ hy hy
  obtain ⟨r, runr, hr⟩ := spec_imp_exists (I64.add_spec (x := yy) (y := zz)
    (by rw [I64.min_eq]; omega) (by rw [I64.max_eq]; omega))
  obtain ⟨n, runn, hn⟩ := spec_imp_exists (HNeg.hNeg.step (widen y) (by
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    omega))
  obtain ⟨yz, runyz, hyz, _⟩ := product n _ (by rw [hn, Int.natAbs_neg]; exact hy) hz
  simp only [plane_symbol, lift, bind_tc_ok, runyy, runzz, runr, runn, runyz]
  refine ⟨_, rfl, ?_⟩
  simp only [decode, symbol, hr, hyy, hzz, hyz, hn, widen, core.convert.num.FromI64I16.from_val_eq]

def Fits (k : K) : Prop :=
  (-32768 ≤ k.1 ∧ k.1 ≤ 32767) ∧ (-32768 ≤ k.2 ∧ k.2 ≤ 32767)

instance (k : K) : Decidable (Fits k) := by unfold Fits; infer_instance

private def encode (i : ℤ) (h : -32768 ≤ i ∧ i ≤ 32767) : I16 :=
  IScalar.ofIntCore i (by scalar_tac)

def captured (k : K) : Option Symbol :=
  if h : Fits k then
    match plane_symbol (encode k.1 h.1) (encode k.2 h.2) with
    | ok out => some (decode out)
    | _ => none
  else none

theorem captured_eq (k : K) (h : Fits k) : captured k = some (symbol k) := by
  obtain ⟨out, run, spec⟩ := plane_symbol_spec (encode k.1 h.1) (encode k.2 h.2)
  rw [captured, dif_pos h, run]
  simp [spec, encode]

end Navier.ShearJetCapture

/-- info: 'Navier.ShearJetCapture.plane_symbol_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.plane_symbol_spec

/-- info: 'Navier.ShearJetCapture.captured_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.captured_eq
