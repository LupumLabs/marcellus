import Max.Hypotheses.Electrostatics.PolarInertia
import Max.Hypotheses.Electrostatics.PolarProjection
import Mathlib.Data.Finset.Sort

/-! # Exact support bounds from a band of missing harmonic degrees -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial JetControl Finset
open scoped RealInnerProductSpace

/-- Monic Legendre polynomial for normalized interval measure. -/
def legendre (N : ℕ) := (exists_legendre_quadrature N).choose

theorem legendre_spec (N : ℕ) : (legendre N).natDegree = N ∧ (legendre N).Monic ∧
    Latitude.Circle.Legendre.Eigen N (legendre N) ∧ (legendre N).roots.toFinset.card = N := by
  obtain ⟨_, hd, hm, he, hc, _⟩ := (exists_legendre_quadrature N).choose_spec
  exact ⟨hd, hm, he, hc⟩

/-- Root at a one-based rank from the right. -/
def node (N k : ℕ) (hk : 0 < k ∧ k ≤ N) : ℝ :=
  (legendre N).roots.toFinset.orderEmbOfFin (legendre_spec N).2.2.2 ⟨N-k, by omega⟩

theorem node_le {N k : ℕ} (hk : 0 < k ∧ k ≤ N) {b : ℝ}
    (count : ((legendre N).roots.toFinset.filter fun a => b < a).card < k) :
    node N k hk ≤ b := by
  by_contra! lt
  let e := (legendre N).roots.toFinset.orderEmbOfFin (legendre_spec N).2.2.2
  let i : Fin N := ⟨N-k, by omega⟩
  have sub : (Ici i).image e ⊆ (legendre N).roots.toFinset.filter fun a => b < a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _, lt.trans_le (e.monotone (mem_Ici.mp hj))⟩
  have card := (card_le_card sub).trans_lt count
  rw [card_image_of_injective _ e.injective, Fin.card_Ici] at card
  change N - (N-k) < k at card
  omega

variable {m D N : ℕ} {b : ℝ}

/-- Keep the extra square degree when the usable moment budget is even.
Both tests then fit the same Gaussian rule and their codimensions sum to `m`. -/
theorem legendre_count (hm : m < D) (order : N = (D+m+1)/2)
    (L : ℝ[X] →ₗ[ℝ] ℝ) (mass : L 1 = 1)
    (gap : ∀ d : ℕ, m < d → d ≤ D → ∀ p : ℝ[X], p.natDegree ≤ d →
      Latitude.Circle.Legendre.Eigen d p → L p = 0)
    (square : ∀ f : ℝ[X], 0 ≤ L (f^2))
    (localize : ∀ f : ℝ[X], 0 ≤ L ((C b - X)*f^2)) :
    ((legendre N).roots.toFinset.filter fun a => b < a).card ≤ m := by
  obtain ⟨W, ne, dw, matchL⟩ := exists_density hm.le L mass gap
  obtain ⟨w, _, _, _, card, _, pos, quad⟩ := (exists_legendre_quadrature N).choose_spec
  let s := (legendre N).roots.toFinset
  change s.card = N at card
  let B := 2*N-1-m
  let d := fun a => w a * W.eval a
  have exactL (g : ℝ[X]) (hg : g.natDegree ≤ B) :
      L g = ∑ a ∈ s, d a * g.eval a := by
    rw [matchL g (by omega), quad _ (natDegree_mul_le.trans_lt (by omega))]
    exact sum_congr rfl fun a _ => by rw [eval_mul, mul_comm (g.eval a), ← mul_assoc]
  have first : OnSquares s d (B/2) := by
    intro f hf
    have h := square f
    rw [exactL _ (natDegree_pow_le.trans (by omega))] at h
    simpa only [eval_pow] using h
  have second : OnSquares s (fun a => (b-a)*d a) ((B-1)/2) := by
    intro f hf
    have df : (f^2).natDegree ≤ 2*f.natDegree := natDegree_pow_le
    have dx : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h := localize f
    rw [exactL _ (natDegree_mul_le.trans (by omega))] at h
    simp only [eval_mul, eval_sub, eval_C, eval_X] at h
    simpa only [eval_pow, mul_left_comm (d _) (b-_), mul_assoc] using h
  refine count_above (s := s) first second (by omega) (by omega) (by omega) ?_
  refine (card_le_card (t := W.roots.toFinset) ?_).trans
    (W.roots.toFinset_card_le.trans (W.card_roots'.trans dw))
  intro a ha
  obtain ⟨hs, hz⟩ := mem_filter.mp ha
  exact Multiset.mem_toFinset.mpr ((mem_roots ne).mpr
    ((mul_eq_zero.mp hz).resolve_left (pos a hs).ne'))

variable {ι : Type*} [Fintype ι] {x : ι → UnitNode Ambient} {w : ι → ℝ}

/-- Zero weights impose no support condition in either square test. -/
theorem projection_positive (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i)
    (cap : ∀ i, 0 < w i → ⟪a.val, (x i).val⟫ ≤ b) :
    (∀ f : ℝ[X], 0 ≤ projection a x w (f^2)) ∧
    (∀ f : ℝ[X], 0 ≤ projection a x w ((C b-X)*f^2)) := by
  constructor
  · intro f
    simp only [projection_apply, eval_pow]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  · intro f
    simp only [projection_apply, eval_mul, eval_sub, eval_C, eval_X, eval_pow]
    refine sum_nonneg fun i _ => ?_
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg h.le (mul_nonneg (sub_nonneg.mpr (cap i h)) (sq_nonneg _))

/-- The largest projection among positive weights is attained. -/
theorem active_max (a : UnitNode Ambient) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (x : ι → UnitNode Ambient) :
    ∃ i, 0 < w i ∧ ∀ j, 0 < w j → ⟪a.val, (x j).val⟫ ≤ ⟪a.val, (x i).val⟫ := by
  have active : (Finset.univ.filter fun i => 0 < w i).Nonempty := by
    by_contra h
    have zero : ∀ i, w i = 0 := fun i => le_antisymm
      (le_of_not_gt fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩) (hw i)
    simp [zero] at mass
  obtain ⟨i, hi, largest⟩ := Finset.exists_max_image _ (fun i => ⟪a.val, (x i).val⟫) active
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => largest j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

/-- Every closed upper bound on the active projections reaches the selected root. -/
theorem support (hm : m < D) (order : N = (D+m+1)/2)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (gap : ∀ n < D, m ≤ n → ∀ f, Band.Layer n f → evaluate x w f = 0)
    (a : UnitNode Ambient) (cap : ∀ i, 0 < w i → ⟪a.val, (x i).val⟫ ≤ b) :
    node N (m+1) (by constructor <;> omega) ≤ b := by
  apply node_le
  obtain ⟨square, localize⟩ := projection_positive a hw cap
  exact Nat.lt_succ_of_le (legendre_count hm order (projection a x w)
    (by simpa [projection_apply] using mass) (projection_gap a gap) square localize)

variable {κ : Type*} [Fintype κ] {y : κ → UnitNode Ambient} {v : κ → ℝ} {r : ℝ}

/-- Dropping radial factors preserves a band precisely at coincidence
or when its moments vanish separately. This includes either empty shell. -/
theorem pooled_gap_iff (mom : TwoRadius x y w v r D) :
    (∀ j < D, m ≤ j → ∀ f, Band.Layer j f →
      evaluate (Sum.elim x y) (Sum.elim w v) f = 0) ↔
    r = 1 ∨ ∀ j < D, m ≤ j → ∀ f, Band.Layer j f → evaluate y v f = 0 := by
  have join (f : Ambient → ℝ) : evaluate (Sum.elim x y) (Sum.elim w v) f =
      evaluate x w f + evaluate y v f := by
    rw [evaluate, Fintype.sum_sum_type]
    rfl
  simp only [join]
  constructor
  · intro gap
    rcases mom.radius.2.eq_or_lt with eq | lt
    · exact Or.inl eq
    right
    intro j hj lo f hf
    have small : r^(j+1) < 1 := pow_lt_one₀ mom.radius.1.le lt (by omega)
    apply (mul_eq_zero.mp (show (1-r^(j+1)) * evaluate y v f = 0 by
      linear_combination gap j hj lo f hf - mom.balance j hj f hf)).resolve_left
    exact (sub_pos.mpr small).ne'
  · intro h j hj lo f hf
    have bal := mom.balance j hj f hf
    rcases h with rfl | gap
    · simpa using bal
    · simpa only [gap j hj lo f hf, mul_zero] using bal

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
