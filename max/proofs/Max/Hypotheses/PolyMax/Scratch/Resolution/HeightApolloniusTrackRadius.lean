import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRing

/-! # A shared denominator for fifth-power reciprocal inputs

The difference of squared distances factors by the sum of the
distances. Division gives the actual derivative at equal rows.
One input then costs six, and a common denominator for all labels
costs six times the number of sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRadius

open HeightApolloniusTrack HeightApolloniusSpace HeightApolloniusCost
open HeightApolloniusTrackRing Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {J : Type*} {p : Fin n → Space} {x : J → Space} {y : Space}

def weight (p : Fin n → Space) (x : J → Space) (y : Space) (i : Fin n) (z : J) :=
  (dist (x z) (p i) + dist y (p i)) * dist (x z) (p i)^5

def full (p : Fin n → Space) (x : J → Space) (y : Space) (z : J) :=
  ∏ i, weight p x y i z

private theorem deriv {a : Space} (ne : y ≠ a) {L : Space →L[ℝ] ℝ}
    (h : HasFDerivAt (fun t => dist t a ^2) L y) :
    HasFDerivAt (fun t => dist t a) ((dist y a + dist y a)⁻¹ • L) y := by
  rw [← two_mul]
  simpa only [Real.sqrt_sq dist_nonneg,one_div] using h.sqrt (pow_ne_zero 2 (dist_ne_zero.mpr ne))

private theorem sec {r s z : ℝ} (ne : r+s ≠ 0) (h : z = r^2 - s^2) :
    (r+s)⁻¹ * z = r-s := by
  rw [h]; field_simp; ring

private theorem extract {f : Space → ℝ} (low : Cost p x 1 (fun z => f (x z)))
    (sq : Plain p x y 2 (fun t => f t ^ 2))
    (pos : ∀ z, f (x z)+f y ≠ 0)
    (limit : ∀ L : Space →L[ℝ] ℝ, HasFDerivAt (fun t => f t^2) L y →
      HasFDerivAt f ((f y + f y)⁻¹ • L) y) :
    Track p x y (fun z => f (x z) + f y) 2 f := by
  obtain ⟨L,row,der,cost⟩ := sq.forms
  have w := plus low (fixed (f y))
  refine Track.mk ?_ ?_ ⟨fun z => (f (x z)+f y)⁻¹ • L z,?_,?_,?_⟩
  · exact enlarge w (Nat.le_succ 1)
  · have low2 := times w low
    rw [show (1:ℕ) + 1 = 2 from rfl] at low2
    exact low2
  · intro z
    rw [_root_.smul_apply,smul_eq_mul]
    exact sec (pos z) (row z)
  · intro z eq
    dsimp only
    rw [eq]
    exact limit _ (der z eq)
  intro v
  refine HeightApolloniusCost.change (cost v) fun z => ?_
  rw [_root_.smul_apply,smul_eq_mul,one_mul]
  exact (mul_inv_cancel_left₀ (pos z) _).symm

theorem radius (off : ∀ i, y ≠ p i) (i : Fin n) :
    Track p x y (fun z => dist (x z) (p i) + dist y (p i)) 2 (fun t => dist t (p i)) :=
  extract (f := fun t => dist t (p i)) (HeightApolloniusRadii.radius i)
    (HeightApolloniusTrackRing.squared (p i))
    (fun _ => (add_pos_of_nonneg_of_pos dist_nonneg (dist_pos.mpr (off i))).ne')
    (fun _ => deriv (off i))

theorem input (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i) (i : Fin n) :
    Track p x y (weight p x y i) 6 (fun t => (dist t (p i)^5)⁻¹) := by
  have d := HeightApolloniusTrackRing.squared (p := p) (x := x) (y := y) (p i)
  have pow := append (radius (x := x) off i) (HeightApolloniusTrackRing.mul d d)
  have eq (t : Space) : dist t (p i) * (dist t (p i)^2 * dist t (p i)^2) =
      dist t (p i)^5 := by ring
  simp only [eq] at pow
  exact pow.inv (pow_ne_zero _ (dist_ne_zero.mpr (off i))) fun z =>
    pow_ne_zero _ (dist_ne_zero.mpr (clear z i))

theorem positive (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i) (z : J) :
    0 < full p x y z := prod_pos fun i _ =>
  mul_pos (add_pos (dist_pos.mpr (clear z i)) (dist_pos.mpr (off i)))
    (pow_pos (dist_pos.mpr (clear z i)) _)

theorem denominator (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i) :
    Cost p x (n*6) (full p x y) := by
  have h := product univ (F := weight p x y) fun j _ => (input off clear j).weight
  rwa [card_univ,Fintype.card_fin] at h

theorem common (off : ∀ i, y ≠ p i) (clear : ∀ z i, x z ≠ p i) (i : Fin n) :
    Track p x y (full p x y) (n*6) (fun t => (dist t (p i)^5)⁻¹) := by
  let T := univ.erase i
  have low := product T (F := weight p x y) fun j _ => (input off clear j).weight
  have size : T.card + 1 = n := by
    simpa [T] using card_erase_add_one (s := univ) (mem_univ i)
  have eq : 6 + T.card*6 = n*6 := by omega
  rw [← eq]
  exact (input off clear i).adjust low fun z => (mul_prod_erase _ _ (mem_univ i)).symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRadius
