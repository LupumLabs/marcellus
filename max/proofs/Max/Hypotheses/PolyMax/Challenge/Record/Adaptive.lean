import Max.Hypotheses.PolyMax.Challenge.Record.Adaptive.Sharp
import Max.Hypotheses.PolyMax.Challenge.Record.Stress

/-! # Exact failure count on a record array

Even when the allowed precision grows arbitrarily fast with the site
count, all but one equilibrium on an integral record can fail the
adaptive test. The remaining equilibrium passes at one bit. Counting
only the failures on records of this kind preserves every candidate
polynomial exponent for Maxwell's problem.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

variable {n m L k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    {x : Space} {τ : ℝ}

private theorem weaken (h : Adaptive p q 1 x) (pos : 1 ≤ k) : Adaptive p q k x := by
  obtain ⟨hit,j,hj,gain⟩ := h
  refine ⟨hit,j,hj,fun w => ?_⟩
  have le := div_le_one_of_le₀ ((theta_le_one p x j).trans one_le_two) zero_le_two
  have pow := pow_le_pow_of_le_one (div_nonneg hj.le zero_le_two) le pos
  have hs : 0 ≤ Conditioned.slope p q x :=
    Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (pow_nonneg dist_nonneg _)
  exact (mul_le_mul_of_nonneg_right pow (mul_nonneg hs (norm_nonneg w))).trans (gain w)

/-- One fixed exceptional point works at every precision up to L. -/
theorem Sharp.classify (s : Sharp p q L m) (hn : 0 < n)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ z : Space, ∀ k : ℕ, 1 ≤ k → k ≤ L →
      {x | Adaptive p q k x} = {z} ∧
      {x | UltraFlat p q k x} = equilibria q p \ {z} ∧
      {x | UltraFlat p q k x}.encard = m := by
  obtain ⟨z,y,pass,inj,fail,all⟩ := s
  refine ⟨z,fun k pos le => ?_⟩
  have bound := weaken pass pos
  have test : {x | Adaptive p q k x} = {z} := by
    ext x
    constructor
    · intro good
      have hit : x ∈ equilibria q p := mem_iff.mpr good.1
      rw [all] at hit
      rcases hit with eq|⟨j,rfl⟩
      · exact eq
      exact ((fail j).not_adaptive le good).elim
    rintro rfl
    exact bound
  have lost : {x | UltraFlat p q k x} = equilibria q p \ {z} := by
    rw [← test]
    exact Set.ext fun _ => (ultraFlat_iff hn hp hq).trans (and_congr_left' mem_iff.symm)
  have fresh : z ∉ range y := by
    rintro ⟨j,rfl⟩
    exact (fail j).not_adaptive le bound
  refine ⟨test,lost,?_⟩
  rw [lost,all,insert_sdiff_self_of_notMem fresh,← Set.image_univ,inj.encard_image,Set.encard_univ]
  simp

/-- The same array fails any prescribed ordinary precision everywhere
and every adaptive precision through L except at one root. -/
theorem adaptive_stress (hn : 0 < n) (h L H : ℕ) (prec : 1 ≤ L) (low : 0 < τ) :
    ∃ (a : Fin (n+1) → Space) (r : Fin (n+1) → ℝ),
      Integral h a r ∧ Minimal (n+1) (maxCount n+1) ∧
      (equilibria r a).encard = ↑(maxCount n+1) ∧
      (∃ U, IsPreconnected U ∧ equilibria r a ⊆ U ∧ U ⊆ smallField a r τ) ∧
      (∀ x ∈ equilibria r a, Narrow a r x ∧ ¬ Transverse a r x ∧
        ¬ SlopeResolved a r H x ∧ ¬ Resolved a r H x) ∧
      ∃ z : Space, ∀ k : ℕ, 1 ≤ k → k ≤ L →
        {x | Adaptive a r k x} = {z} ∧
        {x | UltraFlat a r k x} = equilibria r a \ {z} ∧
        {x | UltraFlat a r k x}.encard = maxCount n := by
  let δ := min (1/1024 : ℝ) ((2:ℝ)^H)⁻¹
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨a,r,v,int,all,minimal',sharp⟩ := adaptive_entire hn h L prec pos low
  have small : (2:ℝ)^H * δ ≤ 1 := by
    rw [← le_div_iff₀' (by positivity : 0 < (2:ℝ)^H),one_div]
    exact min_le_right _ _
  refine ⟨a,r,int,minimal',all.count,?_,all.obstructions (min_le_left _ _) small,
    sharp.classify (Nat.succ_pos _) int.1.injective int.1.active⟩
  rw [all.equilibria_eq]
  exact all.together

/-- Count just the ultra-flat subset, only on records having one
one-bit root and operator-norm failure everywhere else. -/
def FlatBound (angle level : ℕ → ℝ) (cutoff precision B : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (_hn : 4 ≤ n) (p : Fin n → Space) (q : Fin n → ℝ),
    Integral (cutoff n) p q → ∀ (i j : Fin n) (m : ℕ) (v : Fin (m+1) → Space),
    Minimal n (m+1) →
    (letI : NeZero n := ⟨by omega⟩
     Exhaustive (angle n) (level n) p q i j v) →
    Sharp p q (precision n) m → {x | UltraFlat p q (precision n) x}.encard ≤ B n

variable {angle level : ℕ → ℝ} {cutoff precision B : ℕ → ℕ}

theorem flatBound_of_bound (h : Bound B) : FlatBound angle level cutoff precision B := by
  intro n hn p q int _ _ _ _ _ _ _
  have gp := int.1
  exact (encard_mono (show {x | UltraFlat p q (precision n) x} ⊆ equilibria q p from
    fun _ hx => mem_iff.mpr hx.1)).trans (h n (by omega) _ _ gp.injective gp.active gp.regular)

theorem FlatBound.shift (h : FlatBound angle level cutoff precision B)
    (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m) (pos : ∀ m, 1 ≤ precision m)
    (hn : 3 ≤ n) : maxCount n ≤ B (n+1) := by
  obtain ⟨a,r,v,int,all,min',sharp⟩ := adaptive_entire (n := n) (by omega)
    (cutoff (n+1)) _ (pos (n+1)) (ang (n+1)) (low (n+1))
  have count := h (n+1) (by omega) a r int _ _ _ v min' all sharp
  obtain ⟨z,good⟩ := sharp.classify (Nat.succ_pos _) int.1.injective int.1.active
  rw [(good _ (pos _) le_rfl).2.2,ENat.coe_le_coe] at count
  exact count

/-- There is no upper growth assumption on the precision function. -/
theorem power_iff_flat (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m)
    (pos : ∀ m, 1 ≤ precision m) (cutoff : ℕ → ℕ) (d : ℕ) :
    (∃ C : ℕ, Bound (fun n => C*n^d)) ↔
      ∃ C : ℕ, FlatBound angle level cutoff precision (fun n => C*n^d) := by
  refine ⟨fun ⟨C,h⟩ => ⟨C,flatBound_of_bound h⟩,?_⟩
  rintro ⟨C,h⟩
  refine ⟨C*4^d,(bound_iff_maxCount _).mpr fun n hn => ?_⟩
  have le : max 3 n + 1 ≤ 4*n := by omega
  refine (maxCount_mono hn (le_max_right 3 n)).trans ((h.shift ang low pos (le_max_left 3 n)).trans ?_)
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le d)

theorem polynomial_iff_flat (ang : ∀ m, 0 < angle m) (low : ∀ m, 0 < level m)
    (pos : ∀ m, 1 ≤ precision m) (cutoff : ℕ → ℕ) :
    PolynomialMaxwell ↔
      ∃ C d : ℕ, FlatBound angle level cutoff precision (fun n => C*n^d) := by
  rw [← Challenge.polynomial_iff]
  unfold PolynomialBound
  rw [exists_comm (α := ℕ),
    exists_comm (p := fun C d : ℕ => FlatBound angle level cutoff precision (fun n => C*n^d))]
  exact exists_congr (power_iff_flat ang low pos cutoff)

end
end Max.Hypotheses.PolyMax.Challenge.Record
