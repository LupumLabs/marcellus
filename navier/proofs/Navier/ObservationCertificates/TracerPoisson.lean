import Navier.ObservationCertificates.Poisson
import Navier.ObservationCertificates.Tracer

/-! Exact Poisson witnesses for the signed outgoing move of the tracer register
and its ring lift. -/

namespace Navier.ObservationCertificates.TracerPoisson

open Tracer

private def rotationData {S : Type*} [Fintype S] [DecidableEq S] (r : ℚ)
    (copy flip : S ≃ S) (readout potential : S → ℚ) : RationalPoissonData S where
  transition s t := (if t = copy s then (1 + r) / 2 else 0) +
    (if t = flip s then (1 - r) / 2 else 0)
  weight _ := 1 / Fintype.card S
  readout := readout
  potential := potential

private theorem rotation_data_step {S : Type*} [Fintype S] [DecidableEq S] (r : ℚ)
    (copy flip : S ≃ S) (readout potential g : S → ℚ) (s : S) :
    (∑ t, (rotationData r copy flip readout potential).transition s t * g t) =
      (1 + r) / 2 * g (copy s) + (1 - r) / 2 * g (flip s) := by
  simp [rotationData, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem rotation_data_average {S : Type*} [Fintype S] [DecidableEq S] (r : ℚ)
    (copy flip : S ≃ S) (readout potential g : S → ℚ) :
    (∑ s, (rotationData r copy flip readout potential).weight s * g s) =
      (∑ s, g s) / Fintype.card S := by
  change (∑ s, (1 / Fintype.card S) * g s) = _
  rw [← Finset.mul_sum, one_div, div_eq_inv_mul]

private theorem rotation_data_check {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (r : ℚ) (copy flip : S ≃ S) (readout potential : S → ℚ)
    (hlo : -1 ≤ r) (hhi : r ≤ 1)
    (hpoisson : ∀ s, readout s = potential s -
      ((1 + r) / 2 * potential (copy s) + (1 - r) / 2 * potential (flip s))) :
    (rotationData r copy flip readout potential).check = true := by
  let data := rotationData r copy flip readout potential
  change decide data.Valid = true
  apply decide_eq_true
  have hp := probabilities r hlo hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t
    change 0 ≤ (if t = copy s then (1 + r) / 2 else 0) +
      (if t = flip s then (1 - r) / 2 else 0)
    exact add_nonneg
      (by split <;> first | exact hp.1 | exact le_rfl)
      (by split <;> first | exact hp.2.1 | exact le_rfl)
  · intro s
    exact div_nonneg zero_le_one (Nat.cast_nonneg (Fintype.card S))
  · intro s
    simpa only [mul_one, hp.2.2] using rotation_data_step r copy flip readout potential
      (fun _ => 1) s
  · change (∑ _ : S, (1 : ℚ) / Fintype.card S) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · intro t
    have hperm (e : S ≃ S) (c : ℚ) : (∑ s, if t = e s then c else 0) = c := by
      calc
        _ = ∑ s : S, if t = s then c else 0 := e.sum_comp _
        _ = c := by simp
    have hcolumn : (∑ s, data.transition s t) = 1 := by
      simp only [data, rotationData, Finset.sum_add_distrib, hperm, hp.2.2]
    change (∑ s, (1 / Fintype.card S) * data.transition s t) = 1 / Fintype.card S
    rw [← Finset.mul_sum, hcolumn, mul_one]
  · intro s
    change readout s = potential s -
      ∑ t, (rotationData r copy flip readout potential).transition s t * potential t
    rw [rotation_data_step]
    exact hpoisson s

/-- The sum of the signed register entries divided by `1 - r`. -/
def potential {k : ℕ} (r : ℚ) (s : State k) : ℚ :=
  (∑ i : Fin (k + 1), bit i s) / (1 - r)

private theorem transition_bit_sum {k : ℕ} (r : ℚ) (s : State k) :
    transition r (fun t : State k => ∑ i : Fin (k + 1), bit i t) s =
      (∑ i : Fin k, bit i.succ s) + r * bit 0 s := by
  have h : transition r (fun t : State k => ∑ i : Fin (k + 1), bit i t) s =
      ∑ i : Fin (k + 1), transition r (bit i) s := by
    simp [transition, Finset.mul_sum, Finset.sum_add_distrib]
  rw [h, Fin.sum_univ_castSucc, feedback]
  simp_rw [shift]

private theorem potential_equation {k : ℕ} (r : ℚ) (hhi : r < 1) (s : State k) :
    bit 0 s = potential r s - transition r (potential r) s := by
  have hpot : potential (k := k) r = fun t => (1 - r)⁻¹ * ∑ i : Fin (k + 1), bit i t := by
    funext t
    exact div_eq_inv_mul _ _
  rw [hpot, transition_scale]
  dsimp only
  rw [transition_bit_sum, Fin.sum_univ_succ]
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hhi)
  field_simp
  ring

/-- Checker input with the uniform register weights and outgoing signed move. -/
def registerData (k : ℕ) (r : ℚ) : RationalPoissonData (State k) :=
  rotationData r (rotation false) (rotation true) (bit 0) (potential r)

theorem register_step_eq (k : ℕ) (r : ℚ) (g : State k → ℚ) (s : State k) :
    (∑ t, (registerData k r).transition s t * g t) = transition r g s :=
  rotation_data_step r (rotation false) (rotation true) (bit 0) (potential r) g s

theorem register_average_eq (k : ℕ) (r : ℚ) (g : State k → ℚ) :
    (∑ s, (registerData k r).weight s * g s) = mean g :=
  rotation_data_average r (rotation false) (rotation true) (bit 0) (potential r) g

theorem register_check_accepts (k : ℕ) (r : ℚ) (hlo : -1 ≤ r) (hhi : r < 1) :
    (registerData k r).check = true :=
  rotation_data_check r (rotation false) (rotation true) (bit 0) (potential r)
    hlo hhi.le (potential_equation r hhi)

/-- Checker input whose state also contains the tracer's current cell. -/
def ringData (k m : ℕ) [NeZero m] (r : ℚ) : RationalPoissonData (ZMod m × State k) :=
  rotationData r (ringRotation m false) (ringRotation m true)
    (fun z => bit 0 z.2) (fun z => potential r z.2)

theorem ring_step_eq (k m : ℕ) [NeZero m] (r : ℚ) (g : ZMod m × State k → ℚ)
    (z : ZMod m × State k) :
    (∑ w, (ringData k m r).transition z w * g w) = ringTransition r g z :=
  rotation_data_step r (ringRotation m false) (ringRotation m true)
    (fun y => bit 0 y.2) (fun y => potential r y.2) g z

theorem ring_average_eq (k m : ℕ) [NeZero m] (r : ℚ) (g : ZMod m × State k → ℚ) :
    (∑ z, (ringData k m r).weight z * g z) = ringMean g :=
  rotation_data_average r (ringRotation m false) (ringRotation m true)
    (fun z => bit 0 z.2) (fun z => potential r z.2) g

theorem ring_check_accepts (k m : ℕ) [NeZero m] (r : ℚ) (hlo : -1 ≤ r) (hhi : r < 1) :
    (ringData k m r).check = true :=
  rotation_data_check r (ringRotation m false) (ringRotation m true)
    (fun z => bit 0 z.2) (fun z => potential r z.2) hlo hhi.le
    (fun z => potential_equation r hhi z.2)

end Navier.ObservationCertificates.TracerPoisson
