import Mhd.Kyp.Hall.Locality.Dual
import Mathlib.Analysis.Matrix.Normed

/-!
# Weak harmonic tests and storage at the boundary

Nonnegative harmonic costs characterize strict feasibility after every
positive diagonal perturbation. If weak feasibility fails, normalized
storage witnesses yield a nonzero matrix with nonnegative variation.
Excluding such directions is sufficient for exact weak attainment.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Dual
noncomputable section

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {α β i j : Type} [Fintype α] [Fintype β] [Fintype i] [Fintype j]

/-- Add the same scalar to every diagonal coefficient. -/
def regular (p : α → ℝ) (ε : ℝ) : α → ℝ := fun a => p a + ε

private theorem regular_cost (p x : α → ℝ) (ε : ℝ) :
    cost (regular p ε) x = cost p x + ε * ∑ a, (x a)^2 := by
  simp [cost,regular,add_mul,Finset.sum_add_distrib,Finset.mul_sum]

private theorem positive_sum {x : α → ℝ} (hx : x ≠ 0) : 0 < ∑ a, (x a)^2 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨a,Finset.mem_univ _,sq_pos_of_ne_zero ha⟩

private theorem regular_pos {p x : α → ℝ} {q y : β → ℝ} {ε : ℝ} (he : 0 < ε)
    (hc : 0 ≤ cost p x + cost q y) (hn : x ≠ 0 ∨ y ≠ 0) :
    0 < cost (regular p ε) x + cost (regular q ε) y := by
  rw [regular_cost,regular_cost,add_add_add_comm,← mul_add]
  apply add_pos_of_nonneg_of_pos hc (mul_pos he _)
  rcases hn with hx|hy
  · exact add_pos_of_pos_of_nonneg (positive_sum hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (positive_sum hy)

private theorem nonneg_of_regular {p x : α → ℝ} {q y : β → ℝ}
    (h : ∀ ε, 0 < ε → (x ≠ 0 ∨ y ≠ 0) → 0 < cost (regular p ε) x + cost (regular q ε) y) :
    0 ≤ cost p x + cost q y := by
  by_cases hn : x ≠ 0 ∨ y ≠ 0
  · have hc : Continuous fun ε => cost (regular p ε) x + cost (regular q ε) y := by
      simp_rw [regular_cost]
      fun_prop
    have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ cost (regular p ε) x + cost (regular q ε) y :=
      eventually_mem_nhdsWithin.mono fun ε he => (h ε he hn).le
    simpa [regular_cost] using ge_of_tendsto (hc.continuousWithinAt (x := 0)) he
  push Not at hn
  simp [hn.1,hn.2,cost]

variable (A : Matrix i α ℝ) (B : Matrix j α ℝ) (C : Matrix i β ℝ) (D : Matrix j β ℝ)
  (p : α → ℝ) (q : β → ℝ)

omit [Fintype i] [Fintype j] in
/-- Nonnegative costs at all real frequencies and on the state kernel. -/
def HarmonicNonneg : Prop :=
  (∀ (x : α → ℝ) (y : β → ℝ) (w : ℝ), B *ᵥ x = w • (D *ᵥ y) →
    C *ᵥ y = (-w) • (A *ᵥ x) → 0 ≤ cost p x + cost q y) ∧
  (∀ (x : α → ℝ) (y : β → ℝ), A *ᵥ x = 0 → D *ᵥ y = 0 → 0 ≤ cost p x + cost q y)

/-- Storage contribution of a rectangular matrix. -/
def exchange (S : Matrix i j ℝ) (x : α → ℝ) (y : β → ℝ) : ℝ :=
  (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ x)) + (C *ᵥ y) ⬝ᵥ (S *ᵥ (D *ᵥ y))

/-- One rectangular storage matrix valid for all weak tests. -/
def WeakStorage : Prop :=
  ∃ S : Matrix i j ℝ, ∀ x y, 0 ≤ cost p x + cost q y + exchange A B C D S x y

/-- The harmonic boundary is exactly the closure in the diagonal cost direction. -/
theorem weak_iff_approx :
    HarmonicNonneg A B C D p q ↔
    ∀ ε : ℝ, 0 < ε → ∃ S : Matrix i j ℝ, ∀ x y, (x ≠ 0 ∨ y ≠ 0) →
      0 < cost (regular p ε) x + cost (regular q ε) y + exchange A B C D S x y := by
  unfold exchange
  simp_rw [strict_iff]
  constructor
  · rintro ⟨h,k⟩ ε he
    exact ⟨fun x y w hb hc => regular_pos he (h x y w hb hc),
      fun x y ha hd => regular_pos he (k x y ha hd)⟩
  intro h
  exact ⟨fun x y w hb hc => nonneg_of_regular fun ε he => (h ε he).1 x y w hb hc,
    fun x y ha hd => nonneg_of_regular fun ε he => (h ε he).2 x y ha hd⟩

private theorem exchange_smul (S : Matrix i j ℝ) (x : α → ℝ) (y : β → ℝ) (r : ℝ) :
    exchange A B C D (r • S) x y = r * exchange A B C D S x y := by
  simp [exchange,smul_mulVec,dotProduct_smul,mul_add]

/-- Compactify the witnesses by scaling the pair (1,S) to unit norm.
A zero first coordinate in the limit gives a direction of recession. -/
theorem weak_or_recession (h : HarmonicNonneg A B C D p q) :
    WeakStorage A B C D p q ∨
      ∃ S : Matrix i j ℝ, S ≠ 0 ∧ ∀ x y, 0 ≤ exchange A B C D S x y := by
  let K := Metric.sphere (0 : ℝ × Matrix i j ℝ) 1 ∩ {z | 0 ≤ z.1}
  have hc : IsCompact K := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const continuous_fst)
  have limit : ∃ z ∈ K, ∀ x y,
      0 ≤ z.1 * (cost p x + cost q y) + exchange A B C D z.2 x y := by
    by_contra! hn
    have bad : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ K, ∃ x y,
        z.1 * (cost (regular p ε) x + cost (regular q ε) y) + exchange A B C D z.2 x y < 0 := by
      apply hc.eventually_forall_of_forall_eventually
      intro z hz
      obtain ⟨x,y,hxy⟩ := hn z hz
      have ht : Continuous fun u : ℝ × ℝ × Matrix i j ℝ =>
          u.2.1 * (cost (regular p u.1) x + cost (regular q u.1) y) +
            exchange A B C D u.2.2 x y := by
        simp_rw [regular_cost,exchange]
        fun_prop
      have ht0 : z.1 * (cost (regular p 0) x + cost (regular q 0) y) +
          exchange A B C D z.2 x y < 0 := by simpa [regular_cost] using hxy
      exact ((ht.continuousAt (x := (0,z))).eventually (gt_mem_nhds ht0)).mono fun _ hu =>
        ⟨x,y,hu⟩
    obtain ⟨ε,he,hbad⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Set.Ioi 0).and (bad.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨S,hS⟩ := (weak_iff_approx A B C D p q).mp h ε he
    let z : ℝ × Matrix i j ℝ := (1,S)
    let r := ‖z‖⁻¹
    have hr : 0 ≤ r := by unfold r; positivity
    have hz : r • z ∈ K := by
      refine ⟨?_,?_⟩
      · have hnz : z ≠ 0 := fun hzero => one_ne_zero (congrArg Prod.fst hzero)
        simp [r,norm_smul,hnz]
      change 0 ≤ r * 1
      simpa
    obtain ⟨x,y,hxy⟩ := hbad _ hz
    simp only [z,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,exchange_smul,← mul_add] at hxy
    by_cases hne : x ≠ 0 ∨ y ≠ 0
    · exact (mul_nonneg hr (hS x y hne).le).not_gt hxy
    push Not at hne
    simp [hne.1,hne.2,cost,exchange] at hxy
  obtain ⟨⟨t,S⟩,⟨hn,ht⟩,hS⟩ := limit
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with ht|ht
  · subst t
    right
    refine ⟨S,?_,by simpa using hS⟩
    rintro rfl
    simp at hn
  left
  refine ⟨t⁻¹ • S,fun x y => ?_⟩
  rw [exchange_smul,← div_eq_inv_mul,add_div' _ _ _ ht.ne',mul_comm _ t]
  exact div_nonneg (hS x y) ht.le

/-- Absence of a nonzero direction of recession ensures weak attainment. -/
theorem weak_iff_of_no_recession
    (hdir : ∀ S : Matrix i j ℝ, S ≠ 0 → ∃ x y, exchange A B C D S x y < 0) :
    WeakStorage A B C D p q ↔ HarmonicNonneg A B C D p q := by
  constructor
  · rintro ⟨S,hS⟩
    constructor
    · intro x y r hb hc
      have hp := hS x y
      rw [exchange,hb,hc,mulVec_smul,dotProduct_smul,smul_dotProduct,neg_smul,add_neg_cancel,
        add_zero] at hp
      exact hp
    intro x y ha hd
    simpa [exchange,ha,hd] using hS x y
  intro h
  rcases weak_or_recession A B C D p q h with hs|⟨S,hn,hS⟩
  · exact hs
  obtain ⟨x,y,hxy⟩ := hdir S hn
  exact False.elim ((hS x y).not_gt hxy)

end
end Mhd.Kyp.Hall.Model.Cycle.Dual
