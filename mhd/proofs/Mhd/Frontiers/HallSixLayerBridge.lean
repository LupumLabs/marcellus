import Mhd.Frontiers.HallSixLayerStencil
import Mhd.Frontiers.HallModalSeparation

/-! Relate the six-layer quadratic tests to the actual matrix predicates.
Both modes share the same internal frequency, and the strict interval on
storage is imposed for both conventions on the terminal residual. -/

namespace Mhd.HallSixLayer

open Matrix RankOneKypRecoveryBounds RankOneKypPerspective
open HallContrast (Common Separate Accepted residual generator ratio)

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

theorem modalG_eq (r l : ℝ) (x : Vec) : modalG r l x = generator r l *ᵥ x := by
  funext i
  fin_cases i <;> norm_num [modalG, generator, mulVec, dotProduct, Fin.sum_univ_four] <;>
    unfold ω <;> ring_nf <;> simp

private theorem dot_symm {U : Mat4} (h : U.IsSymm) (x y : Vec) :
    dotProduct x (U *ᵥ y) = dotProduct (U *ᵥ x) y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]

private theorem dot_skew (r l : ℝ) (x y : Vec) :
    dotProduct x (generator r l *ᵥ y) = -dotProduct (generator r l *ᵥ x) y := by
  rw [← modalG_eq, ← modalG_eq]
  simp [dotProduct, Fin.sum_univ_four, modalG]
  ring

private theorem penalty_dot {U : Mat4} (h : U.IsSymm) (x : Vec) :
    dotProduct x (terminalPenalty U *ᵥ x) =
      15/4 * dotProduct (output4 x (U *ᵥ x)) (output4 x (U *ᵥ x)) := by
  let Q : Mat4 := U - (6/5 : ℝ) • 1
  have hQ : Q.IsSymm := by simp [Matrix.IsSymm, Q, h.eq]
  have hl (y : Vec) : dotProduct y (lowerProjector *ᵥ y) =
      dotProduct (diag4 lower y) (diag4 lower y) := by
    simp [lowerProjector, diag4, lower, dotProduct, Fin.sum_univ_four, mulVec_diagonal]
  change dotProduct x (((15/4 : ℝ) • (Q * lowerProjector * Qᵀ)) *ᵥ x) = _
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dot_symm hQ, hQ.eq, hl]
  simp only [output4, Q, sub_mulVec, smul_mulVec, one_mulVec]

theorem terminal4_eq {U : Mat4} (h : U.IsSymm) (r l : ℝ) (x : Vec) :
    star x ⬝ᵥ (residual U r l *ᵥ x) = terminal4 r l x (U *ᵥ x) := by
  have hj : J0 *ᵥ x = diag4 supply x := funext (mulVec_diagonal supply x)
  rw [star_trivial, HallContrast.residual, sub_mulVec, add_mulVec, smul_mulVec, sub_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_sub, dot_symm h, dot_skew r l x (U *ᵥ x), dotProduct_comm (generator r l *ᵥ x),
    penalty_dot h, hj, terminal4, modalG_eq]
  ring

theorem feasible4_iff {U : Mat4} (h : U.IsSymm) (s : Bool) (r l : ℝ) :
    Feasible4 s r l U.mulVec ↔
      (U - (1/2 : ℝ) • 1).PosDef ∧ ((2 : ℝ) • 1 - U).PosDef ∧
        Accepted s (residual U r l) := by
  have hi : (1 : Mat4).IsSymm := by simp [Matrix.IsSymm]
  have lo (x : Vec) :
      star x ⬝ᵥ ((U - (1/2 : ℝ) • 1) *ᵥ x) =
      dotProduct x (U *ᵥ x) - 1/2 * dotProduct x x := by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have up (x : Vec) :
      star x ⬝ᵥ (((2 : ℝ) • 1 - U) *ᵥ x) =
      2 * dotProduct x x - dotProduct x (U *ᵥ x) := by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  constructor
  · intro hf
    refine ⟨PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (h.sub (hi.smul _))) ?_,
      PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ((hi.smul _).sub h)) ?_, ?_⟩
    · intro x hx
      rw [lo]
      exact sub_pos.mpr (hf.bounds x hx).1
    · intro x hx
      rw [up]
      exact sub_pos.mpr (hf.bounds x hx).2
    · cases s
      · apply PosSemidef.of_dotProduct_mulVec_nonneg (HallContrast.residual_symm h r l)
        intro x
        rw [terminal4_eq h]
        exact hf.weak x
      · apply PosDef.of_dotProduct_mulVec_pos (HallContrast.residual_symm h r l)
        intro x hx
        rw [terminal4_eq h]
        exact hf.strong rfl x hx
  · rintro ⟨hlo, hhi, ha⟩
    refine ⟨dot_symm h, ?_, ?_, ?_⟩
    · intro x hx
      have h₁ := hlo.dotProduct_mulVec_pos hx
      have h₂ := hhi.dotProduct_mulVec_pos hx
      rw [lo] at h₁
      rw [up] at h₂
      exact ⟨sub_pos.mp h₁, sub_pos.mp h₂⟩
    · intro x
      rw [← terminal4_eq h]
      have hp : (residual U r l).PosSemidef := by
        cases s
        · exact ha
        · exact (show (residual U r l).PosDef from ha).posSemidef
      exact hp.dotProduct_mulVec_nonneg _
    · rintro rfl x hx
      rw [← terminal4_eq h]
      exact (show (residual U r l).PosDef from ha).dotProduct_mulVec_pos hx

private theorem witness_matrix {s : Bool} {r l : ℝ} {U : Vec → Vec}
    (h : Feasible4 s r l U) : ∃ B : Mat4, B.IsSymm ∧ U = B.mulVec := by
  obtain ⟨B, hB, he⟩ := h.matrix
  exact ⟨B, Matrix.IsSymm.ext (fun i j => hB j i), funext he⟩

theorem physical_common_iff (s : Bool) (c l : ℝ) :
    (0 < l ∧ ∃ U : Vec → Vec, Feasible s c l (pullback (fun _ => U))) ↔
      Common s c l := by
  constructor
  · rintro ⟨hl, U, h⟩
    obtain ⟨h₁, h₂⟩ := (common_iff _ _ _ _).mp h
    obtain ⟨B, hB, rfl⟩ := witness_matrix h₁
    obtain ⟨hlo, hhi, ha⟩ := (feasible4_iff hB _ _ _).mp h₁
    exact ⟨hl, B, hB, hlo, hhi, ha, ((feasible4_iff hB _ _ _).mp h₂).2.2⟩
  · rintro ⟨hl, B, hB, hlo, hhi, h₁, h₂⟩
    exact ⟨hl, B.mulVec, (common_iff _ _ _ _).mpr
      ⟨(feasible4_iff hB _ _ _).mpr ⟨hlo, hhi, h₁⟩,
        (feasible4_iff hB _ _ _).mpr ⟨hlo, hhi, h₂⟩⟩⟩

theorem physical_separate_iff (s : Bool) (c l : ℝ) :
    (0 < l ∧ ∃ A, Feasible s c l A) ↔ Separate s c l := by
  rw [separate_iff]
  constructor
  · rintro ⟨hl, h₁, h₂⟩
    refine ⟨hl, fun r hr => ?_⟩
    obtain ⟨U, hu⟩ : ∃ U, Feasible4 s r l U := by
      rcases hr with rfl | rfl
      · exact h₁
      · exact h₂
    obtain ⟨B, hB, rfl⟩ := witness_matrix hu
    exact ⟨B, hB, (feasible4_iff hB _ _ _).mp hu⟩
  · rintro ⟨hl, h⟩
    have aux (r : ℝ) (hr : r = 1 ∨ r = ratio c) : ∃ U, Feasible4 s r l U := by
      obtain ⟨B, hB, hf⟩ := h r hr
      exact ⟨B.mulVec, (feasible4_iff hB _ _ _).mpr hf⟩
    exact ⟨hl, aux 1 (.inl rfl), aux (ratio c) (.inr rfl)⟩


theorem individual_eq {r l : ℝ} (hr : r ≠ 0) (hl : l ≠ 0) :
    individual r l = (HallContrast.sparse (HallContrast.individual r) l).mulVec := by
  let x := Real.sqrt 3 / 5 / l
  let z := 4/(5*r*l)
  let w := (4/(5*r) - 3*r/10)/l
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hx : 2*(3/10)/(Real.sqrt 3*l) = x := by
    unfold x
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hy : 2*(-3/10)/(Real.sqrt 3*l) = -x := by rw [← hx]; ring
  have hz : 4*(3/(5*r))/(3*l) = z := by unfold z; field_simp
  have hw : (4*(3/(5*r))/3 - 3*r/10)/l = w := by unfold w; ring
  simp only [HallContrast.sparse, HallContrast.individual, hx, hy, hz, hw]
  change sparse x z w = Matrix.mulVec
    (!![6/5, x, z, 0; x, 6/5, 0, w; z, 0, 6/5, -x; 0, w, -x, 6/5] : Mat4)
  funext v i
  fin_cases i <;> simp [sparse, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem Feasible.congr {s : Bool} {c l : ℝ} {A B : State → State}
    (h : Feasible s c l A) (he : ∀ q, OnLive q → B q = A q) : Feasible s c l B where
  image q hq := by rw [he q hq]; exact h.image q hq
  symm q p hq hp := by rw [he q hq, he p hp]; exact h.symm q p hq hp
  bounds q hq hn := by rw [he q hq]; exact h.bounds q hq hn
  weak q hq := by rw [he q hq]; exact h.weak q hq
  strong hs q hq hn := by rw [he q hq]; exact h.strong hs q hq hn

/-- At the same common scale as the modal construction the explicit
range-two extension realizes strict feasibility on every live input. -/
theorem repair_feasible {c l : ℝ} (hc : 0 ≤ c) (hl : 5 * ratio c ≤ l) :
    Feasible true c l (repair (ratio c) l) := by
  have hR : 1 ≤ ratio c := by unfold ratio; linarith
  have hp : 0 < l := by linarith
  suffices h : ∀ k, Feasible4 true (multiplier c k) l (individual (multiplier c k) l) from
    (assemble h).congr (fun _ hq => repair_pullback c l hq)
  intro k
  have hb : 1 ≤ multiplier c k ∧ 5 * multiplier c k ≤ l := by
    constructor <;> fin_cases k <;> simp [multiplier] <;> unfold ratio at * <;> linarith
  have hn : multiplier c k ≠ 0 := by linarith [hb.1]
  obtain ⟨hs, hlo, hhi, hf⟩ :=
    HallContrast.individual_storage hn hp (HallContrast.energy_bound hb.1 hb.2)
  rw [individual_eq hn hp.ne']
  exact (feasible4_iff hs _ _ _).mpr ⟨hlo, hhi, hf⟩

theorem repair_at_one :
    Feasible true 1 16 (stencil (1/40) (1/20) (1/32) (3/100) (-1/800)) := by
  rw [← repair_example, show (5/3 : ℝ) = ratio 1 by norm_num [ratio]]
  exact repair_feasible (by norm_num) (by norm_num [ratio])

end
end Mhd.HallSixLayer
