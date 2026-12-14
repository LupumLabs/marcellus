import Navier.Analysis.ShearColumnExterior
import Navier.Analysis.ShearColumnPhaseExchangeTransport

/-!
# Physical-sector exchange with arbitrary second harmonic and drift

The cosine adds a skew pair of jumps of length two. The drift is the
zero jump. Neither reaches any new guard rows.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Pair Set Complex
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {S : Band} {a b c d T t : ℝ} {f : ℝ → Sector} {x p : ℝ → S.Field}

theorem background_row (a b c d s : ℝ) (j : ℤ) :
    advection a b c d s background j = 6 * forcing a b c d s j := by
  have pulse (k : ℤ) : background k = (if k = 0 then 1 else 0) * (-6 * I) := by
    simp [background, Pi.single_apply, ite_mul]
  have shift : I * (-6 * I) = 6 := by rw [mul_left_comm, I_mul_I]; ring
  calc
    _ = I * (-6 * I) * forcing a b c d s j := by
      simp only [advection, pulse, forcing, sub_eq_zero, add_eq_zero_iff_eq_neg]
      ring
    _ = _ := by rw [shift]

theorem Evolution.reverse_row (flow : Evolution a b c d T f) (ht : t ∈ Ioo 0 T) :
    ∃ w : Sector, HasDerivAt (reverseState T f) w t ∧
      ∀ j : ℤ, (w + sourceSector t) j =
        ((j : ℝ)^2) • reverseState T f t j +
          advection a b c d (T-t) (reverseState T f t) j := by
  obtain ⟨w,hw,row⟩ := flow.row (T-t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have h := (hw.scomp t ((hasDerivAt_id' t).const_sub T)).add_const background
  refine ⟨_, (((hasDerivAt_id' t).neg.exp).div_const 2).smul h, fun j => ?_⟩
  have bg : (j : ℂ)^2 * background j = 0 := by
    by_cases hj : j = 0 <;> simp [background, hj]
  simp only [reverseState, sourceSector, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, neg_smul, one_smul, lp.coeFn_neg, row, ← background_row,
    advection, Complex.real_smul]
  push_cast
  linear_combination -(Complex.exp (-↑t) / 2 : ℂ) * bg

theorem advection_sum (f : Sector) (a b c d s : ℝ) :
    HasSum (fun j => ⟪f j, advection a b c d s f j⟫_ℝ) 0 := by
  have h := ((TwoRoll.advection_sum f a b s).add
    (jump_sum f 2 (I * ↑(c * Real.exp (-4*s))))).add (jump_sum f 0 (I * ↑d / 2))
  rw [add_zero, add_zero] at h
  refine h.congr_fun fun j => ?_
  rw [← inner_add_right, ← inner_add_right]
  congr 1
  simp only [advection, TwoRoll.advection, add_zero, sub_zero, map_mul,
    map_div₀, map_ofNat, conj_ofReal, conj_I]
  ring

private theorem sampled_transport (strip_eq : IsStrip S) (v : Sector) (a b c d s : ℝ)
    (j : S.waves) (hj : |j.val.1| ≤ 6) :
    S.transport (velocity a b c d s) (sample S v) j =
      (j.val.2 : ℂ) * advection a b c d s (fun k => signed v (k,j.val.2)) j.val.1 := by
  have inside (k : ℤ) (hk : |k| ≤ 8) : coeff (sample S v) (k,j.val.2) = signed v (k,j.val.2) :=
    by rw [coeff, dif_pos ((strip_eq (k,j.val.2)).mpr ⟨hk, ((strip_eq _).mp j.property).2⟩),
      sample_apply]
  simp only [abs_le] at hj inside
  rw [transport_coeff]
  simp only [advection, inside (j.val.1-1) (by omega), inside (j.val.1+1) (by omega),
    inside (j.val.1-2) (by omega), inside (j.val.1+2) (by omega), inside j.val.1 (by omega)]

private theorem leak_guard (strip_eq : IsStrip S) (v w : Sector) (a b c d s : ℝ)
    (row : ∀ j : ℤ, w j = ((j : ℝ)^2) • v j + advection a b c d s v j)
    (x : S.Field) (hx : ∀ j : S.waves, 6 < |j.val.1| → x j = 0) :
    ⟪rowLeak S (velocity a b c d s) v w, x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases le_or_gt |j.val.1| 6 with hj|hj
  · suffices rowLeak S (velocity a b c d s) v w j = 0 by rw [this, inner_zero_left]
    simp only [rowLeak, PiLp.sub_apply, sampled_transport strip_eq v a b c d s j hj,
      damping, LinearMap.coe_mk, AddHom.coe_mk, sample_apply]
    rcases j with ⟨⟨k,l⟩,hkl⟩
    rcases ((strip_eq _).mp hkl).2 with hl|hl <;> change l = _ at hl <;> subst l
    · simp [signed_pos, row, gap]
    simp only [signed, if_neg (by norm_num : (-1 : ℤ) ≠ 1), row, advection, gap,
      Complex.real_smul, map_add, map_sub, map_mul, map_neg, conj_I, conj_ofReal,
      neg_sub, neg_add]
    push_cast
    ring_nf
  rw [hx _ hj, inner_zero_right]

def Evolution.projected (flow : Evolution a b c d T f) (strip_eq : IsStrip S)
    (hx : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → x t j = 0)
    (hp : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → p t j = 0) :
    Projected (velocity a b c d) T (sample S ∘ f) x p (exterior S (f 0) / 2) := by
  have rows : ReverseRows S (velocity a b c d) T f := by
    refine ⟨reverseState_cont flow.state, fun t ht => ?_⟩
    obtain ⟨w,hw,row⟩ := flow.reverse_row ht
    have work := reverse_work_of_skew _ _ _ (advection_sum _ a b c d (T-t)) row
    exact ⟨w,hw,sample_damping_of_work strip_eq _ _ (work _),
      leak_guard strip_eq _ _ a b c d (T-t) row⟩
  exact rows.projected strip_eq hx hp

/-- The signed reading uses one vertical sign. Exterior launch energy
restores exactly the full sector norm in the scalar charge. -/
theorem sample_price (S : Band) (T : ℝ) (f : ℝ → Sector) :
    ⟪S.detector, (sample S ∘ f) T⟫_ℝ / 2 -
      0.192 * (‖(sample S ∘ f) 0‖^2 / 2 + exterior S (f 0) / 2) =
      (f T 1).re - 0.192 * ‖f 0‖^2 := by
  rw [Function.comp_apply, sample_observation, Function.comp_apply, exterior]
  ring

theorem Evolution.bound (flow : Evolution a b c d T f) (strip_eq : IsStrip S)
    (hx : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → x t j = 0)
    (hp : ∀ t ∈ Ioo 0 T, ∀ j : S.waves, 6 < |j.val.1| → p t j = 0)
    (w : Grid (velocity a b c d) T x p) :
    (f T 1).re - 0.192 * ‖f 0‖^2 ≤ w.price := by
  have h := w.projected_bound (flow.projected strip_eq hx hp)
  rwa [sample_price] at h

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.projected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.projected

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Evolution.bound
