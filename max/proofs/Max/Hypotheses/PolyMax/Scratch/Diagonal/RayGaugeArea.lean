import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGauge

/-! # Integrating an arbitrary list of physical radius tests

One fixed list of m lengths per site costs 96nm ratio pairs. For each
position one entry need only supply the radial error bound after a scalar
subtraction. Both that entry and the scalar can vary nonmeasurably.
The only measurability condition is on the spatial weight being integrated.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGaugeArea

open Electrostatics RayGauge RayDisplace RayCrossover RayAtlas RayPanels RayIntegral
open RaySurface RayCompass RayBudget RayWedge RayRows RayArea RaySelect
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {ι : Type} {n j : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Fin n → ι → ℝ} {S : Set Space} {A : Atlas S} {f : Plane → Space}
  {B : ℝ} {y : Plane} {w : Space → ℝ≥0∞}

abbrev Label (n : ℕ) (ι : Type) := Pick n ι × Axis × Axis

def menu (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ) (a : Label n ι) :=
  pairs (RayGauge.rows p q L a.1) a.2

def Fits (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ)
    (x : Space) (M : ℝ) : Prop :=
  ∃ i u k, 0 ≤ L i u ∧
    ‖diff p q x i k‖ ≤ 524288 * tail (dist x (p i)) (L i u) * M ∧
    ∀ v, ‖v‖ ≤ dist x (p i) → ‖fderiv ℝ (field p q) x v‖ ≤ 4194304 * M

theorem selected (d : f y ∈ Domain p q) (hf : ContDiffAt ℝ 1 f y)
    (inside : bearing p q (f y) ∈ square) (hq : ∀ i, q i ≠ 0) (b : 0 ≤ B)
    (fit : Fits p q L (f y) (B * ‖field p q (f y)‖)) :
    Pays (menu p q L) (((Fintype.card Axis : ℝ) * (16777216 * B))^2) p q f y := by
  obtain ⟨i,u,k,h,low,side⟩ := fit
  obtain ⟨C⟩ := RayCoordinate.exists_frame d.1.1 q i
  have m := mul_nonneg b (norm_nonneg (field p q (f y)))
  have cap (l : Axis) := RaySlope.factor d inside b (RayGauge.bounded C i h m low side l)
  have project (v : Plane) :
      fderiv ℝ (bearing p q ∘ f) y v =
        ∑ l, row (RayGauge.rows p q L (chosen C i u) l) f y v •
          output p q (f y) (column C i (L i u) k l) := by
    have a := congrArg (output p q (f y)) (RayGauge.lift C i L u (hq i) h m low
      (fderiv ℝ f y v))
    rw [map_sub,map_smul,map_smul,RayRows.radial d,smul_zero,smul_zero,sub_zero,
      RayRows.derivative d hf,map_sum] at a
    simp only [map_smul] at a
    exact a
  obtain ⟨l,paid⟩ := pay hf (RayGauge.rows p q L (chosen C i u)) id _
    (legal C i L u (hq i) h) cap project
  exact ⟨(chosen C i u,l),paid⟩

def Admits (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ)
    (x : Space) (w : ℝ≥0∞) :=
  ∃ B : ℝ, 0 < B ∧ w ≤ (ENNReal.ofReal B ^ 2)⁻¹ ∧ Fits p q L x (B * ‖field p q x‖)

variable [Fintype ι]

theorem point (hq : ∀ i, q i ≠ 0) (sub : S ⊆ Domain p q) (hy : y ∈ params A j)
    (ad : Admits p q L (A.param j y) (w (A.param j y))) :
    density (bearing p q ∘ A.param j) y * window (bearing p q (A.param j y)) *
      w (A.param j y) ≤ ENNReal.ofReal RaySlopeWeight.constant *
        ∑ i, fee A (menu p q L i) j y := by
  obtain ⟨B,pos,up,ok⟩ := ad
  obtain ⟨mem,_,hf⟩ := represented A j y hy
  have h := bound (menu p q L) (sq_nonneg _) hy
    (fun inside => selected (sub (A.sub j mem)) hf inside hq pos.le ok)
  have e : ((Fintype.card Axis : ℝ) * (16777216 * B))^2 =
      RaySlopeWeight.constant * B^2 := by rw [RaySlopeWeight.constant,← mul_pow,mul_assoc]
  rw [e,ENNReal.ofReal_mul (by unfold RaySlopeWeight.constant; positivity),
    ENNReal.ofReal_pow pos.le] at h
  apply (mul_le_mul' h up).trans_eq
  rw [mul_right_comm _ _ (_⁻¹),mul_assoc (ENNReal.ofReal RaySlopeWeight.constant),
    ENNReal.mul_inv_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr pos).ne') (by finiteness),
    mul_one]

def price (n m : ℕ) := 2^52 * (96*n*m * (4*RayLines.cost n))

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mass : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S) (hw : Measurable w)
    (ok : ∀ x ∈ S, Admits p q L x (w x)) :
    ∫⁻ x, w x ∂RaySpatial.mass p q A ≤ price n (Fintype.card ι) := by
  rw [RaySpatial.weighted p q A hw]
  apply le_trans (b := ∑' j, ∫⁻ y in params A j, ENNReal.ofReal RaySlopeWeight.constant *
    ∑ i, fee A (menu p q L i) j y)
  · exact ENNReal.tsum_le_tsum fun j => setLIntegral_mono' (A.image j) fun y hy =>
      point hq sub hy (w := w) (ok _ (A.sub j (represented A j y hy).1))
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun _ _ => measurable_fee ..)]
  rw [ENNReal.tsum_mul_left,RayEstimate.exchange]
  simp_rw [account]
  apply (mul_le_mul_right (Finset.sum_le_sum fun i _ => RayPencil.estimate hp hq mass
    (fun _ hx => (sub hx.1).1) (fun _ hx => hx.2) (restrict A (menu p q L i))) _).trans_eq
  rw [RaySlopeWeight.constant,ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  simp only [Label,Pick,Axis,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_prod,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,price]
  push_cast
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGaugeArea
