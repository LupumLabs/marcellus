import Max.Hypotheses.PolyMax.Annulus.Probe.Budget

/-! # Covering arbitrary small-field sets by the degree of one fiber -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Finset WeakCore ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {o : Fin n} {M η : ℝ}

private theorem resolution (big : 8 ≤ M) (pos : 0 < η) :
    M^1167 * (η/(M^14000)^2 + η/(M^14000)^2) ≤ η := by
  have unit : 1 ≤ M := by linarith
  have room : 2*M^1167 ≤ (M^14000)^2 := by
    rw [← pow_mul]
    calc
      _ ≤ M*M^1167 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M^1168 := (pow_succ' M 1167).symm
      _ ≤ _ := pow_le_pow_right₀ unit (by decide)
  rw [← add_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left room pos.le]

/-- A finite cover for the entire small-field set, including singular points.
No quantitative separation from any site is required of the test points. -/
theorem cover (scale : Scale p o M) (peak : |q o| = 1) (cap : ∀ i, |q i| ≤ 1)
    (pos : 0 < η) (unit : η ≤ 1) :
    ∃ s : Finset Space, s.card ≤ degree (n+10) ∧
      (∀ y ∈ s, Small p q M (tolerance n M η) y) ∧
      ∀ x, Small p q M (tolerance n M η) x → ∃ y ∈ s, ‖x-y‖ ≤ η := by
  classical
  obtain ⟨t,frame⟩ := exists_frame scale
  obtain ⟨s,bd,test⟩ := locate_at scale frame peak cap pos unit
  let P := Small p q M (tolerance n M η)
  let close := Fits (p o) t (η/(M^14000)^2)
  let u := s.filter fun z => ∃ x, P x ∧ close z x
  have live (z) (hz : z ∈ u) : ∃ x, P x ∧ close z x := (mem_filter.mp hz).2
  choose! y inside matched using live
  refine ⟨u.image y,card_image_le.trans ((card_filter_le _ _).trans bd),?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact inside z hz
  intro x hx
  obtain ⟨z,hz,fx⟩ := test x hx
  have mem : z ∈ u := mem_filter.mpr ⟨hz,x,hx,fx⟩
  exact ⟨y z,mem_image_of_mem _ mem,(diameter scale frame hx (inside z mem) fx
    (matched z mem)).trans (resolution scale.large pos)⟩

/-- The centers need not themselves be equilibria. -/
theorem packing {J : Type*} [Fintype J] (scale : Scale p o M)
    (peak : |q o| = 1) (cap : ∀ i, |q i| ≤ 1) (pos : 0 < η) (unit : η ≤ 1)
    (x : J → Space) (small : ∀ j, Small p q M (tolerance n M η) (x j))
    (sep : ∀ i j, i ≠ j → 2*η < ‖x i - x j‖) :
    Fintype.card J ≤ degree (n+10) := by
  classical
  obtain ⟨s,bd,_,net⟩ := cover scale peak cap pos unit
  choose y mem close using fun j => net (x j) (small j)
  let f (j) : s := ⟨y j,mem j⟩
  have inj : Function.Injective f := by
    intro i j eq
    have e : y i = y j := congrArg Subtype.val eq
    by_contra ne
    apply (sep i j ne).not_ge
    rw [two_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (y i) _).trans (add_le_add (close i) ?_)
    rw [e,norm_sub_rev]
    exact close j
  exact (Fintype.card_le_of_injective f inj).trans ((Fintype.card_coe s).le.trans bd)

end
end Max.Hypotheses.PolyMax.Annulus.Probe
