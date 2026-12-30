import Mhd.Eddy.Balance

/-! A singular solve can leave coordinates free, but not physical link currents. -/

namespace Mhd.Eddy.Winding

open Mhd.Energy Mhd.Generated.EddyMidpoint

set_option autoImplicit false

variable {c f n : ℕ} (w : Winding c f n)

private theorem link_sub (x y : Fin n → ℚ) (e : Fin f) :
    w.link (x - y) e = w.link x e - w.link y e := by
  simp only [link, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem flux_sub (x y : Fin n → ℚ) (a : Fin n) :
    w.flux (x - y) a = w.flux x a - w.flux y a := by
  simp only [flux, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- An accepted homogeneous step from rest cannot excite any conducting link. -/
theorem rest (closed : w.Closed) (passive : ∀ x, 0 ≤ w.energy x)
    (y k : Fin n → ℚ) (mid : ∀ a, k a = (0 + y a) / 2)
    (dt : ℚ) (hd : 0 < dt) (p : Fin c → ℚ) (emf : Fin f → ℚ)
    (ohm : ∀ e, restored rational (w.g e) (p (w.graph.tail e) - p (w.graph.head e))
      0 0 (emf e) (w.link k e) = .ok true)
    (law : ∀ a, faraday rational (w.flux 0 a) (w.flux y a) dt
      (∑ e, w.turns e a * emf e) = .ok true) :
    ∀ e, w.link k e = 0 := by
  obtain ⟨ledger, heat⟩ := w.balance closed 0 y k mid dt hd p 0 0 emf ohm law
  have h := ((balanced_iff ..).mp ledger).2
  have nil : w.work k dt 0 = 0 := by simp [work]
  have empty : w.energy 0 = 0 := by simp [energy]
  rw [nil, empty] at h
  have hn (e : Fin f) (_ : e ∈ Finset.univ) := (heat e).2
  have total : ∑ e, w.loss k dt e = 0 := by
    linarith only [h, passive y, Finset.sum_nonneg hn]
  intro e
  have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp total e (Finset.mem_univ e)
  by_contra hne
  exact (div_pos (mul_pos hd (sq_pos_of_ne_zero hne)) (w.positive e)).ne' he

/-- The local checks suffice for uniqueness of all measured currents, even
with redundant columns or a singular inductance and different voltage gauges. -/
theorem unique_link (closed : w.Closed) (passive : ∀ x, 0 ≤ w.energy x)
    (x y z k l : Fin n → ℚ) (dt : ℚ) (hd : 0 < dt)
    (p q : Fin c → ℚ) (s m u v : Fin f → ℚ)
    (mk : ∀ a, k a = (x a + y a) / 2) (ml : ∀ a, l a = (x a + z a) / 2)
    (ik : ∀ e, restored rational (w.g e) (p (w.graph.tail e) - p (w.graph.head e))
      (s e) (m e) (u e) (w.link k e) = .ok true)
    (il : ∀ e, restored rational (w.g e) (q (w.graph.tail e) - q (w.graph.head e))
      (s e) (m e) (v e) (w.link l e) = .ok true)
    (fy : ∀ a, faraday rational (w.flux x a) (w.flux y a) dt
      (∑ e, w.turns e a * u e) = .ok true)
    (fz : ∀ a, faraday rational (w.flux x a) (w.flux z a) dt
      (∑ e, w.turns e a * v e) = .ok true) :
    w.link k = w.link l := by
  have mid (a : Fin n) : (k - l) a = (0 + (y - z) a) / 2 := by
    simp only [Pi.sub_apply, mk, ml]
    ring
  have off := w.rest closed passive (y - z) (k - l) mid dt hd (p - q) (u - v)
  have zero : ∀ e, w.link (k - l) e = 0 := by
    apply off
    · intro e
      apply (restored_iff ..).mpr
      simp only [w.link_sub, Pi.sub_apply, (restored_iff ..).mp (ik e), (restored_iff ..).mp (il e)]
      ring
    · intro a
      apply (faraday_iff ..).mpr
      have nil : w.flux 0 a = 0 := by simp [flux]
      simp only [nil, w.flux_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith only [(faraday_iff ..).mp (fy a), (faraday_iff ..).mp (fz a)]
  funext e
  exact sub_eq_zero.mp ((w.link_sub k l e).symm.trans (zero e))

end Mhd.Eddy.Winding
