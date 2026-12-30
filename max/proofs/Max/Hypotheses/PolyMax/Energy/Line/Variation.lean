import Max.Hypotheses.PolyMax.Curve.Power
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Bounded variation from scalar crossings

Integrate the number of strict crossings of each height in a finite
monotone sample. The sample may skip gaps of the domain. A crossing
must enclose a cut of the positive bases or an isolated zero of the
cleared equation, even when the original observable is undefined there.
-/

namespace Max.Hypotheses.PolyMax.Energy.Line

open Curve MeasureTheory Finset Polynomial
open scoped ENNReal Real Classical

set_option autoImplicit false
noncomputable section

variable {D : Set ℝ} {f : ℝ → ℝ} {m : ℕ}

private def heights (a b : ℝ) := Set.Ioo (min a b) (max a b)

private theorem heights_iff {a b c : ℝ} :
    c ∈ heights a b ↔ (a < c ∧ c < b) ∨ (b < c ∧ c < a) := by
  simp only [heights, Set.mem_Ioo, min_lt_iff, lt_max_iff]
  grind

private theorem crossing_count {u : ℕ → ℝ} (mono : Monotone u) (mem : ∀ i, u i ∈ D)
    (n : ℕ) {c : ℝ} {S : Finset ℝ}
    (hit : ∀ x ∈ D, ∀ y ∈ D, x < y → c ∈ heights (f x) (f y) →
      ∃ z ∈ S, z ∈ Set.Ioo x y) :
    ((range n).filter fun i => c ∈ heights (f (u i)) (f (u (i+1)))).card ≤ S.card := by
  classical
  let T := (range n).filter fun i => c ∈ heights (f (u i)) (f (u (i+1)))
  have ex (i) (hi : i ∈ T) : ∃ z ∈ S, z ∈ Set.Ioo (u i) (u (i+1)) := by
    have cross := (mem_filter.mp hi).2
    refine hit _ (mem i) _ (mem (i+1)) ((mono (Nat.le_succ i)).lt_of_ne ?_) cross
    intro eq
    simp [eq,heights] at cross
  choose! z hz pos using ex
  apply card_le_card_of_injOn z (fun i hi => hz i hi)
  have strict (i j) (hi : i ∈ T) (hj : j ∈ T) (ij : i < j) : z i < z j :=
    (pos i hi).2.trans_le (mono ij) |>.trans (pos j hj).1
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun h => (strict j i hj hi h).ne eq.symm)
    (le_of_not_gt fun h => (strict i j hi hj h).ne eq)

/-- The arctangent of an observable with at most m distinct crossings
of each height has variation at most πm. The domain can be disconnected. -/
private theorem integral_bound (cuts : ∀ c : ℝ, ∃ S : Finset ℝ, S.card ≤ m ∧
    ∀ x ∈ D, ∀ y ∈ D, x < y → c ∈ heights (f x) (f y) → ∃ z ∈ S, z ∈ Set.Ioo x y) :
    eVariationOn (fun x => Real.arctan (f x)) D ≤ m * ENNReal.ofReal π := by
  classical
  apply iSup_le
  rintro ⟨n,u,mono,mem⟩
  let g (x) := Real.arctan (f x)
  let I (i : ℕ) := heights (g (u i)) (g (u (i+1)))
  let J := Set.Ioo (-(π/2)) (π/2)
  let w (i : ℕ) := (I i).indicator (1 : ℝ → ℝ≥0∞)
  have eq (i : ℕ) : edist (g (u (i+1))) (g (u i)) = ∫⁻ c, w i c := by
    unfold w
    rw [edist_dist, Real.dist_eq, lintegral_indicator_one
      (show MeasurableSet (I i) from measurableSet_Ioo)]
    unfold I heights
    rw [Real.volume_Ioo, max_sub_min_eq_abs]
  have point (c : ℝ) : ∑ i ∈ range n, w i c ≤ J.indicator (fun _ => (m : ℝ≥0∞)) c := by
    by_cases hc : c ∈ J
    · obtain ⟨S,size,hit⟩ := cuts (Real.tan c)
      have between (i) : c ∈ I i ↔ Real.tan c ∈ heights (f (u i)) (f (u (i+1))) := by
        have e := Real.arctan_tan hc.1 hc.2
        have compare (x) : g x < c ↔ f x < Real.tan c := by
          rw [← Real.arctan_strictMono.lt_iff_lt (a := f x) (b := Real.tan c), e]
        have compare' (x) : c < g x ↔ Real.tan c < f x := by
          rw [← Real.arctan_strictMono.lt_iff_lt (a := Real.tan c) (b := f x), e]
        simp only [I, heights_iff, compare, compare']
      rw [Set.indicator_of_mem hc]
      simp only [w, Set.indicator_apply, Pi.one_apply, between, sum_boole]
      exact_mod_cast (crossing_count mono mem n hit).trans size
    have sub (i) : I i ⊆ J :=
      Set.Ioo_subset_Ioo (le_min (Real.neg_pi_div_two_lt_arctan _).le
        (Real.neg_pi_div_two_lt_arctan _).le)
        (max_le (Real.arctan_lt_pi_div_two _).le (Real.arctan_lt_pi_div_two _).le)
    have out (i) : c ∉ I i := fun h => hc (sub i h)
    simp [w, out]
  change (∑ i ∈ range n, edist (g (u (i+1))) (g (u i))) ≤ _
  simp_rw [eq]
  rw [← lintegral_finsetSum _ (f := w) (fun _ _ => measurable_one.indicator measurableSet_Ioo)]
  refine (lintegral_mono point).trans ?_
  unfold J
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, show π/2 - -(π/2) = π by ring]

variable {ι : Type*} [Fintype ι] {L : ℝ → ι → ℝ[X]} {B : ι → ℝ[X]} {d : ℕ}

/-- Variation across all components of D. No control on the number of
components is needed. Only the signs at sample points are used. -/
theorem variation_powers
    (hl : ∀ c i, (L c i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d)
    (e : ι → ℝ) (pos : D ⊆ Positive B)
    (eq : ∀ c, ∀ x ∈ D, ∃ w : ℝ, 0 < w ∧
      ∑ i, (L c i).eval x * (B i).eval x ^ e i = w * (c - f x)) :
    let n := Fintype.card ι
    eVariationOn (fun x => Real.arctan (f x)) D ≤
      ((budget d (n*d) n + n*d : ℕ) : ℝ≥0∞) * ENNReal.ofReal π := by
  classical
  intro n
  apply integral_bound
  intro c
  let g (x) := ∑ i, (L c i).eval x * (B i).eval x ^ e i
  let Z := {x ∈ Positive B | Single (fun y => g y = 0) x}
  have bound (T : Finset ℝ) (sub : (T : Set ℝ) ⊆ Z) : T.card ≤ budget d (n*d) n :=
    count_all (hl c) hb e (fun _ h => sub h)
  have fin : Z.Finite := by
    by_contra inf
    obtain ⟨T,sub,size⟩ := Set.Infinite.exists_subset_card_eq inf (budget d (n*d) n + 1)
    exact Nat.not_succ_le_self _ (size.symm.le.trans (bound T sub))
  obtain ⟨P,size,_,gap⟩ := positive_cuts hb
  refine ⟨fin.toFinset ∪ P, (card_union_le _ _).trans
    (Nat.add_le_add (bound _ (fun _ h => fin.mem_toFinset.mp h)) size),?_⟩
  intro x hx y hy lt cross
  by_cases cut : ∃ z ∈ P, z ∈ Set.Ioo x y
  · obtain ⟨z,hz,mem⟩ := cut
    exact ⟨z,mem_union_right _ hz,mem⟩
  have sub : Set.Icc x y ⊆ Positive B :=
    gap _ (pos hx) _ (pos hy) lt fun z hz hp => cut ⟨z,hp,hz⟩
  have an : AnalyticOnNhd ℝ g (Set.Icc x y) :=
    fun _ ht => analytic_powers (L c) e (sub ht)
  have ct : ContinuousOn g (Set.Icc x y) :=
    fun _ ht => (an _ ht).continuousAt.continuousWithinAt
  obtain ⟨a,ha,ex⟩ := eq c x hx
  obtain ⟨b,hb',ey⟩ := eq c y hy
  have opposite : (g x < 0 ∧ 0 < g y) ∨ (g y < 0 ∧ 0 < g x) := by
    unfold g
    rw [ex,ey]
    rcases heights_iff.mp cross with h | h
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hb' (sub_neg.mpr h.2),
        mul_pos ha (sub_pos.mpr h.1)⟩
    exact Or.inl ⟨mul_neg_of_pos_of_neg ha (sub_neg.mpr h.2),
      mul_pos hb' (sub_pos.mpr h.1)⟩
  have hit : 0 ∈ g '' Set.Icc x y := by
    rcases opposite with h | h
    · exact intermediate_value_Icc lt.le ct ⟨h.1.le,h.2.le⟩
    exact intermediate_value_Icc' lt.le ct ⟨h.1.le,h.2.le⟩
  obtain ⟨z,hz,zero⟩ := hit
  have nx : g x ≠ 0 := by rcases opposite with h | h <;> linarith
  have ny : g y ≠ 0 := by rcases opposite with h | h <;> linarith
  have iso := single_of_nonzero isPreconnected_Icc an hz zero
    ⟨x,Set.left_mem_Icc.mpr lt.le,nx⟩
  refine ⟨z,mem_union_left _ (fin.mem_toFinset.mpr ⟨sub hz,iso⟩),?_,?_⟩
  · exact hz.1.lt_of_ne fun e => nx (e.symm ▸ zero)
  exact hz.2.lt_of_ne fun e => ny (e ▸ zero)

end
end Max.Hypotheses.PolyMax.Energy.Line
