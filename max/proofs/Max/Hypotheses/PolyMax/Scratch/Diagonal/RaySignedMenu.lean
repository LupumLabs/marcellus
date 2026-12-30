import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedFee
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLoss

/-! # A first-jet payment at least as strong as either cluster test

The joined menu tests the former signed and unsigned lengths. Replace
unused zero lengths by one to keep the new denominator positive.
The same price covers both choices and every nearest-site tie.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedMenu

open Electrostatics RayAtlas RaySignedAxis RaySignedFee Finset
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Fin n → ι → ℝ} {T : Fin n → κ → ℝ} {x : Space} {d B : ℝ}

theorem norm_bound {A : RaySignedAxis.Matrix} {r M : ℝ} (rp : 0 < r)
    (h : ∀ v, ‖v‖ ≤ r → ‖A v‖ ≤ M) : ‖A‖ * r ≤ M := by
  have m : 0 ≤ M := (norm_nonneg _).trans (h 0 (by simp [rp.le]))
  apply (le_div_iff₀ rp).mp
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg m rp.le)
  intro v hv
  apply (le_div_iff₀ rp).mpr
  have a := h (r • v) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,hv,mul_one])
  rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_comm] at a

def adjust (d : ℝ) := if 0 < d then d else 1

theorem positive (d : ℝ) : 0 < adjust d := by
  unfold adjust
  split <;> positivity

theorem improved {r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    RayCrossover.tail r d ≤ RayCrossover.tail r (adjust d) := by
  rcases hd.eq_or_lt with e | e
  · subst d
    simpa [RayCrossover.tail] using RayCrossover.nonneg hr.le (positive 0).le
  rw [adjust,if_pos e]

theorem nonzero (h : x ∈ Domain p q) : field p q x ≠ 0 := by
  intro e
  have d := h.2
  rw [e] at d
  exact lt_irrefl _ d

variable [NeZero n] [Fintype ι] [Nonempty ι]

theorem benefit (h : x ∈ Domain p q) (inc : ∀ i a, ∃ b, L i b = adjust (T i a))
    (one : 1 ≤ B) (fit : RayGaugeArea.Fits p q T x (B * ‖field p q x‖)) :
    (ENNReal.ofReal B ^ 2)⁻¹ ≤ weight p q L x := by
  obtain ⟨i,u,k,d,low,side⟩ := fit
  obtain ⟨a,e⟩ := inc i u
  apply le_trans _ (slot p q L i a x)
  rw [score,e]
  apply ENNReal.inv_le_inv.mpr
  apply pow_le_pow_left' _ _
  apply ENNReal.ofReal_le_ofReal
  have rp := dist_pos.mpr (h.1.1 i)
  apply enough (nonzero h) (sub_ne_zero.mpr (h.1.1 i)) (positive _) one _ k
  · rw [← dist_eq_norm]
    exact low.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (improved rp d) (by norm_num))
      (mul_nonneg (zero_le_one.trans one) (norm_nonneg _)))
  rw [← dist_eq_norm]
  exact norm_bound rp side

abbrev Choice (n : ℕ) := RayLengths.Index n ⊕ RayDipoleMenu.Slot n

def joined (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) : Choice n → ℝ :=
  Sum.elim (fun a => adjust (RayLengths.lengths p q i a))
    (fun b => adjust (RayDipoleMenu.lengths p q i b))

omit [NeZero n] in
theorem valid (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (a : Choice n) :
    0 < joined p q i a := by
  cases a <;> exact positive _

theorem unsigned (h : x ∈ Domain p q) :
    RaySlopeWeight.weight p q x ≤ weight p q (joined p q) x := by
  let B := RaySlopeWeight.burden p q x
  have b : 1 ≤ B := le_max_left ..
  have m := le_mul_of_one_le_left (norm_nonneg (field p q x)) b
  apply benefit (T := RayLengths.lengths p q) h (fun _ a => ⟨.inl a,rfl⟩) b
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => dist x (p j))
  change Resolution.SplitScale.gap p x = dist x (p i) at hi
  have near (j) : dist x (p i) ≤ dist x (p j) := hi ▸ Resolution.SplitScale.nearest p x j
  have slope := RaySlopeWeight.size h
  rw [hi] at slope
  obtain ⟨a,k,low⟩ := RayLengths.select (h.1.1 i) near slope m
  refine ⟨i,a,k,RayLengths.nonneg ..,low,fun v small => ?_⟩
  rw [fderiv_field h.1.1]
  apply (Conditioned.WeakSite.jacobian_bound q h.1.1 v).trans
  have nn : 0 ≤ Conditioned.slope p q x := sum_nonneg fun j _ => by positivity
  change _ ≤ 4194304 * (RaySlopeWeight.burden p q x * ‖field p q x‖)
  linarith only [mul_le_mul_of_nonneg_left small nn,slope,(norm_nonneg _).trans m]

theorem signed (h : x ∈ Domain p q) :
    RayDipoleFee.weight p q x ≤ weight p q (joined p q) x := by
  apply sup'_le _ _ _
  rintro ⟨i,j⟩ _
  let s := RayLengths.group p i j
  by_cases ok : RaySplit.Layout p x (p i) s
  · rw [RayDipoleFee.entry,RayDipoleFee.atSite,
      Set.indicator_of_mem (show x ∈ {y | RaySplit.Layout p y (p i) s} from ok)]
    have b : 1 ≤ RayDipoleFee.ratio p q (p i) s x := le_max_left ..
    exact benefit h (fun _ a => ⟨.inr a,rfl⟩) b
      (RayDipoleMenu.fits ok (RayDipoleFee.exact h _ _)
        (le_mul_of_one_le_left (norm_nonneg _) b))
  rw [RayDipoleFee.entry,RayDipoleFee.atSite,
    Set.indicator_of_notMem (show x ∉ {y | RaySplit.Layout p y (p i) s} from ok)]
  exact bot_le

theorem better (h : x ∈ Domain p q) :
    RayClusterLoss.best p q x ≤ weight p q (joined p q) x :=
  max_le (unsigned h) (signed h)

theorem price (n : ℕ) :
    RayGaugeArea.price n (Fintype.card (Choice n)) =
      RaySlopeArea.price n + RayDipoleMenu.price n := by
  simp only [Choice,RayLengths.Index,RayDipoleMenu.Slot,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,RayGaugeArea.price,RayDipoleMenu.price,RaySlopeArea.price]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedMenu
