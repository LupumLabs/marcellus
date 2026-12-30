import Max.Hypotheses.PolyMax.Realization.Arcs
import Max.Hypotheses.PolyMax.Realization.Support

/-! # Splitting a signed family into two zero-mass rules

Put each original site on one meridian and a copy of the common pole
on the other. Use the same strengths in both rules. The copies of the
pole together have zero strength, so all combined moments are unchanged.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Modes Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- A smooth family of signed strengths on one coordinate circle.
Repeated sites are allowed. -/
structure CircleRule (M : ℕ) (j : Fin 3) where
  p : Fin M → Space
  unit : ∀ i, ‖p i‖ = 1
  flat : ∀ i, OnPlane 1 j (p i)
  q : ℝ → Fin M → ℝ
  smooth : ContDiffAt ℝ 2 q 0
  mass : ∀ s, ∑ i, q s i = 0

theorem Family.mix_zero {D N : ℕ} {t : ℝ} (F : Family D N t) (zero : F.mass = 0) (s : ℝ) :
    ∑ i, mix D t F.mass F.w F.v s i = 0 := by
  simp only [mix, zero, zero_smul, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  have pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hk).1
  have h : ∑ i, F.v k i = 0 := by simpa using F.cancels k hk 0 0 pos
  rw [← mul_sum, h, mul_zero]

/-- Both rules have zero total at every scale and together match the
unrestricted mixture in every degree. -/
theorem two_circles (D : ℕ) (t : ℝ) :
    ∃ (N : ℕ) (F : Family D N t) (U : CircleRule N 0) (V : CircleRule N 2),
      F.mass = 0 ∧ ∀ (s : ℝ) (x : Space) (k : ℕ),
        (∑ i, U.q s i * ⟪x,U.p i⟫^k) + (∑ i, V.q s i * ⟪x,V.p i⟫^k) =
          ∑ i, mix D t F.mass F.w F.v s i * ⟪x,F.p i⟫^k := by
  let N := 4 * max D 2
  obtain ⟨p, inj, unit, _, _, _, axes, cover⟩ :=
    arcs (le_max_right D 2) (le_refl N) zero_lt_one
  have cov : Covered p D := fun k hk => cover k
    (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans (le_max_left _ _)⟩)
  obtain ⟨F, rfl, zero⟩ := cov.signed inj unit t
  let e : Space := EuclideanSpace.single 1 1
  let u (i) := if F.p i 2 = 0 then F.p i else e
  let v (i) := if F.p i 2 = 0 then e else F.p i
  have uu (i) : ‖u i‖ = 1 := by simp [u, apply_ite norm, F.unit, e]
  have uv (i) : ‖v i‖ = 1 := by simp [v, apply_ite norm, F.unit, e]
  have fu (i) : OnPlane 1 0 (u i) := by
    intro j h1 h0
    have eq : j = 2 := by omega
    unfold u
    split
    · rwa [eq]
    · simp [e, h1]
  have fv (i) : OnPlane 1 2 (v i) := by
    intro j h1 h2
    have eq : j = 0 := by omega
    unfold v
    split
    · simp [e, h1]
    · rw [eq]
      exact (axes i).resolve_right (by assumption)
  let q := mix D t F.mass F.w F.v
  have smooth : ContDiffAt ℝ 2 q 0 := by unfold q mix; fun_prop
  have mass (s) : ∑ i, q s i = 0 := F.mix_zero zero s
  refine ⟨N, F, ⟨u, uu, fu, q, smooth, mass⟩, ⟨v, uv, fv, q, smooth, mass⟩,
    zero, fun s x k => ?_⟩
  change (∑ i, q s i * ⟪x,u i⟫^k) + (∑ i, q s i * ⟪x,v i⟫^k) =
    ∑ i, q s i * ⟪x,F.p i⟫^k
  calc
    _ = ∑ i, (q s i * ⟪x,F.p i⟫^k + q s i * ⟪x,e⟫^k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold u v
      split
      · rfl
      · exact add_comm _ _
    _ = _ := by rw [sum_add_distrib, ← sum_mul, mass, zero_mul, add_zero]

end
end Max.Hypotheses.PolyMax.Realization
