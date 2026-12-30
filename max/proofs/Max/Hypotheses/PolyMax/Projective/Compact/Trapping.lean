import Max.Hypotheses.PolyMax.Projective.Compact.Squeeze

/-! # No poles or escape to infinity for the ordered equations -/

namespace Max.Hypotheses.PolyMax.Projective.Compact

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c w : Fin n → ℝ} {r : Fin b → ℝ} {y : Fin b → ℂ}

variable {z : Fin b → ℂ} {N : ℕ}

private theorem separated (hd : Function.Injective d)
    (nz : ∀ j, c j ≠ 0) (unit : ‖w‖ = 1)
    (rel : comparable d c w z N) (rows : ∀ i, residue d w (z i) = 0) :
    ∀ i j, value (d j) (z i) ≠ 0 := by
  have nw : w ≠ 0 := by
    rintro rfl
    simp at unit
  obtain ⟨k,hk⟩ := Function.ne_iff.mp nw
  have nonzero (i) : value (d k) (z i) ≠ 0 := fun h => hk (vanishing hd (rows i) h)
  intro i j h
  have bad := rel j k
  rw [vanishing hd (rows i) h,abs_zero,zero_mul,mul_zero] at bad
  exact bad.not_gt (mul_pos (abs_pos.mpr (nz j))
    (mul_pos (abs_pos.mpr hk) (lower_pos nonzero _)))

private abbrev Data (n b : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin b → ℂ)

private theorem closed_relations (d : Fin n → ℝ) (b N : ℕ) :
    IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin b → ℂ) |
      comparable d p.1 p.2.1 p.2.2 N ∧ ∀ i, residue d p.2.1 (p.2.2 i) = 0} := by
  rw [setOf_and]
  refine IsClosed.inter ?_ ?_
  · simp only [comparable,setOf_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le ?_ ?_
    · unfold lower value scale
      fun_prop
    · unfold upper value scale
      fun_prop
  · simp only [setOf_forall]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    unfold residue value scale
    fun_prop

private theorem norm_weights_ne [NeZero n] (hn : NoPole d y) (nz : ∀ j, c j ≠ 0)
    (r : Fin b → ℝ) : weights d c r y ≠ 0 := by
  intro h
  have eq := congrFun h 0
  refine mul_ne_zero (nz 0) (prod_ne_zero_iff.mpr fun i _ => ?_) eq
  rw [factor_eq]
  exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn i 0)) _).ne'

/-- One compact subset of the pole-free chart contains every solution for every
coefficient vector in the given compact set and all exponents in the box. -/
theorem trapped [NeZero n] (hd : Function.Injective d) (first : d 0 = 0)
    {C : Set (Fin n → ℝ)} (compact : IsCompact C) (nz : ∀ c ∈ C, ∀ j, c j ≠ 0)
    (b N : ℕ) :
    ∃ K : Set (Fin b → ℂ), IsCompact K ∧ (∀ y ∈ K, NoPole d y) ∧
      ∀ c ∈ C, ∀ r : Fin b → ℝ, (∀ i, r i ∈ Icc (0 : ℝ) N) →
        ∀ y, NoPole d y → system d c r y = 0 → y ∈ K := by
  let A : Set (Data n b) :=
    (C ×ˢ Metric.sphere 0 1 ×ˢ Metric.closedBall 0 1) ∩
      {p | comparable d p.1 p.2.1 p.2.2 N ∧ ∀ i, residue d p.2.1 (p.2.2 i) = 0}
  have ca : IsCompact A :=
    (compact.prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))).inter_right
      (closed_relations d b N)
  have no (p : Data n b) (hp : p ∈ A) := separated hd (nz _ hp.1.1)
    (show ‖p.2.1‖ = 1 by simpa using hp.1.2.1) hp.2.1 hp.2.2
  have unit (p : Data n b) (hp : p ∈ A) (i : Fin b) : scale (p.2.2 i) ≠ 0 := by
    simpa [first,value] using no p hp i 0
  let f := fun p : Data n b => leave ∘ p.2.2
  have cf : ContinuousOn f A := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun i =>
      (show ContinuousAt (fun q : Data n b => scale (q.2.2 i)) p by unfold scale; fun_prop
        ).inv₀ (unit p hp i) |>.smul (by fun_prop)
  refine ⟨f '' A, ca.image_of_continuousOn cf, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩ i j h
    have v := no p hp i j
    rw [value_leave (unit p hp i),show form (d j) (leave (p.2.2 i)) = 0 from h,
      mul_zero] at v
    exact v rfl
  intro c hc r hr y hn eq
  let w := weights d c r y
  have h : w ≠ 0 := norm_weights_ne hn (nz c hc) r
  refine ⟨(c,‖w‖⁻¹ • w,enter ∘ y),⟨⟨hc,?_,?_⟩,comparable_enter hn c _ hr,?_⟩,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) h
  · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (norm_enter _).le
  · exact fun i => residue_enter (hn i) (congrFun eq i) _
  · exact funext fun i => leave_enter (y i)

end
end Max.Hypotheses.PolyMax.Projective.Compact
