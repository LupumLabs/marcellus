import Mhd.Bridges.EddyMidpoint
import Mhd.Core.Energy
import Mathlib.Algebra.BigOperators.Field

/-! Closed winding columns, reciprocal flux and exact work across a midpoint interval. -/

namespace Mhd.Eddy

open Mhd.Energy Mhd.Generated.EddyMidpoint

set_option autoImplicit false

variable {c f n : ℕ}

structure Winding (c f n : ℕ) where
  graph : FaceIncidence c f
  g : Fin f → ℚ
  positive : ∀ e, 0 < g e
  turns : Fin f → Fin n → ℚ
  inductance : Fin n → Fin n → ℚ
  reciprocal : ∀ i j, inductance i j = inductance j i

namespace Winding

variable (w : Winding c f n)

/-- Each unit winding closes independently of any excitation. -/
def Closed := ∀ a v, w.graph.netInflow (fun e => w.turns e a) v = 0

def link (k : Fin n → ℚ) (e : Fin f) := ∑ a, w.turns e a * k a

theorem continuity (closed : w.Closed) (k : Fin n → ℚ) (v : Fin c) :
    w.graph.netInflow (w.link k) v = 0 := by
  calc
    _ = ∑ a, w.graph.netInflow (fun e => w.turns e a) v * k a := by
      simp only [FaceIncidence.netInflow, Finset.sum_mul, sub_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Finset.sum_sub_distrib, atSlot, ite_mul, zero_mul, link]
      split_ifs <;> simp
    _ = 0 := by simp [closed _ _]

def flux (x : Fin n → ℚ) (a : Fin n) := ∑ b, w.inductance a b * x b

def energy (x : Fin n → ℚ) := (∑ a, x a * w.flux x a) / 2

private theorem symmetric (x y : Fin n → ℚ) :
    ∑ a, x a * w.flux y a = ∑ b, y b * w.flux x b := by
  simp only [flux, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [w.reciprocal a b]
  ring

theorem midpoint_energy (x y k : Fin n → ℚ) (mid : ∀ a, k a = (x a + y a) / 2) :
    w.energy y - w.energy x = ∑ a, k a * (w.flux y a - w.flux x a) := by
  have h (a : Fin n) : k a * (w.flux y a - w.flux x a) =
      (y a * w.flux y a - x a * w.flux x a + (x a * w.flux y a - y a * w.flux x a)) / 2 := by
    rw [mid]
    ring
  simp only [energy, h, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    w.symmetric x y, sub_self, add_zero, sub_div]

def work (k : Fin n → ℚ) (dt : ℚ) (volts : Fin f → ℚ) :=
  dt * ∑ e, w.link k e * volts e

/-- The transpose of the same winding map sends induced voltage back to loops. -/
theorem magnetic (x y k : Fin n → ℚ) (mid : ∀ a, k a = (x a + y a) / 2)
    (dt : ℚ) (emf : Fin f → ℚ)
    (law : ∀ a, faraday rational (w.flux x a) (w.flux y a) dt
      (∑ e, w.turns e a * emf e) = .ok true) :
    w.energy y - w.energy x = -w.work k dt emf := by
  rw [w.midpoint_energy x y k mid]
  have each (a : Fin n) := (faraday_iff ..).mp (law a)
  simp only [each, work, link, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def loss (k : Fin n → ℚ) (dt : ℚ) (e : Fin f) := dt * w.link k e ^ 2 / w.g e

theorem electrical (closed : w.Closed) (k : Fin n → ℚ) (dt : ℚ)
    (p : Fin c → ℚ) (s m emf : Fin f → ℚ)
    (ohm : ∀ e, restored rational (w.g e) (p (w.graph.tail e) - p (w.graph.head e))
      (s e) (m e) (emf e) (w.link k e) = .ok true) :
    w.work k dt s + w.work k dt m + w.work k dt emf = ∑ e, w.loss k dt e := by
  have zero := electrical_power_zero w.graph p (w.link k) (w.continuity closed k)
  have each (e : Fin f) :
      w.link k e * s e + w.link k e * m e + w.link k e * emf e =
        w.link k e ^ 2 / w.g e - w.graph.electricalPower p (w.link k) e := by
    have pos := w.positive e
    unfold FaceIncidence.electricalPower
    rw [(restored_iff ..).mp (ohm e)]
    field_simp
    ring
  unfold work
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [each, Finset.sum_sub_distrib, zero, sub_zero, loss, Finset.mul_sum, mul_div_assoc]

/-- From the two local checks and a closed winding, the extracted ledger check
succeeds. No independent balance or continuity assumption is needed. -/
theorem balance (closed : w.Closed) (x y k : Fin n → ℚ)
    (mid : ∀ a, k a = (x a + y a) / 2) (dt : ℚ) (hd : 0 < dt)
    (p : Fin c → ℚ) (s m emf : Fin f → ℚ)
    (ohm : ∀ e, restored rational (w.g e) (p (w.graph.tail e) - p (w.graph.head e))
      (s e) (m e) (emf e) (w.link k e) = .ok true)
    (law : ∀ a, faraday rational (w.flux x a) (w.flux y a) dt
      (∑ e, w.turns e a * emf e) = .ok true) :
    balanced rational (w.work k dt s) (-w.work k dt m) (w.energy y - w.energy x)
      (∑ e, w.loss k dt e) (∑ v, w.graph.depositedHeat (w.loss k dt) v) = .ok true ∧
    (∀ e, heat rational dt (w.link k e) (w.g e) = .ok (w.loss k dt e) ∧
      0 ≤ w.loss k dt e) := by
  refine ⟨(balanced_iff ..).mpr ⟨(deposited_heat_total ..).symm, ?_⟩,
    fun e => heat_spec dt _ _ hd (w.positive e)⟩
  linarith only [w.magnetic x y k mid dt emf law, w.electrical closed k dt p s m emf ohm]

end Winding
end Mhd.Eddy
