import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedAxis

/-! # A simultaneous first-jet payment at arbitrary fixed positive lengths

All candidate scores are measured using the actual field and Jacobian.
Neither a nearest-site choice nor any partition of charges is part of
the weight. The costs count the slots even if some lengths coincide.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedFee

open Electrostatics RaySignedAxis RayGaugeArea RayAtlas Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {ι : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Fin n → ι → ℝ} {S : Set Space} {x : Space}

def burden (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (d : ℝ) (x : Space) :=
  bill d (x-p i) (field p q x) (fderiv ℝ (field p q) x)

def score (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (d : ℝ) (x : Space) :=
  (ENNReal.ofReal (burden p q i d x) ^ 2)⁻¹

theorem measurable_entry (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (d : ℝ) :
    Measurable (score p q i d) := by
  have hf := RayReached.field_measurable p q
  have hj := measurable_fderiv ℝ (field p q)
  have ct : Continuous (fun z : RaySignedAxis.Matrix × Space => z.1 z.2) := by fun_prop
  have mv : Measurable (fun x => fderiv ℝ (field p q) x (x - p i)) :=
    ct.measurable.comp (hj.prodMk (measurable_id.sub measurable_const))
  unfold score burden bill RaySignedAxis.residual rate RayCrossover.tail
  fun_prop

theorem point (h : x ∈ Domain p q) (i : Fin n) (a : ι) (hd : 0 < L i a) :
    Admits p q L x (score p q i (L i a) x) := by
  have hf : field p q x ≠ 0 := by
    intro z
    have pos := h.2
    rw [z] at pos
    exact lt_irrefl _ pos
  obtain ⟨one,side,low⟩ := paid hf (sub_ne_zero.mpr (h.1.1 i)) hd (fderiv ℝ (field p q) x)
  let v := fderiv ℝ (field p q) x (x-p i)
  refine ⟨burden p q i (L i a) x,zero_lt_one.trans_le one,le_rfl,
    i,a,rate (field p q x) v,hd.le,?_,?_⟩
  · rw [dist_eq_norm]
    exact low
  intro u small
  rw [dist_eq_norm] at small
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left small (norm_nonneg _))).trans side

variable [NeZero n] [Fintype ι] [Nonempty ι]

def weight (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ) (x : Space) :=
  univ.sup' univ_nonempty (fun a : Fin n × ι => score p q a.1 (L a.1 a.2) x)

theorem measurable (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ) :
    Measurable (weight p q L) := by
  convert Finset.measurable_sup' univ_nonempty
    (f := fun a : Fin n × ι => score p q a.1 (L a.1 a.2))
    (fun _ _ => measurable_entry ..) using 1
  funext x
  rw [Finset.sup'_apply]
  rfl

theorem slot (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ)
    (i : Fin n) (a : ι) (x : Space) : score p q i (L i a) x ≤ weight p q L x :=
  le_sup' (fun h : Fin n × ι => score p q h.1 (L h.1 h.2) x) (mem_univ (i,a))

theorem upper (p : Fin n → Space) (q : Fin n → ℝ) (L : Fin n → ι → ℝ)
    (x : Space) : weight p q L x ≤ 1 := by
  apply sup'_le _ _ _
  intro a _
  rw [score,ENNReal.inv_le_one]
  apply one_le_pow₀
  exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (le_max_left ..)

theorem estimate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (sub : S ⊆ Domain p q) (A : Atlas S) (pos : ∀ i a, 0 < L i a) :
    ∫⁻ x, weight p q L x ∂RaySpatial.mass p q A ≤ price n (Fintype.card ι) := by
  apply RayGaugeArea.estimate (L := L) hp hq net sub A (measurable ..)
  intro x hx
  obtain ⟨⟨i,a⟩,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
    (fun b : Fin n × ι => score p q b.1 (L b.1 b.2) x)
  unfold weight
  rw [eq]
  exact point (sub hx) _ _ (pos i a)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedFee
