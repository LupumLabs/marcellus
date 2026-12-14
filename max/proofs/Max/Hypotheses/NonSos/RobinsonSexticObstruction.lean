import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.NewtonPolytopeHalving
import Max.Hypotheses.Sonc.IntegerAmgmBenchmarks

/-!
# All-Degree Robinson Ternary Sextic Non-SOS Obstruction

Proves via `NewtonPolytopeHalving`, degree-3 homogeneity, and the 10-point zero
locus that Robinson's ternary sextic `R(x, y, z)` is not a sum of squares of any
finite list of ternary real polynomials of any degree (paired with the 6-branch
Schur proof `IntegerAmgmBenchmarks.robinson_nonneg` and 6-square Reznick identity
`IntegerAmgmBenchmarks.robinson_reznick_six_squares`).
-/

namespace Max.Hypotheses.NonSos.RobinsonSexticObstruction

open Max.Hypotheses.NonSos.NewtonPolytopeHalving

set_option autoImplicit false

/-- Robinson ternary sextic in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def robinsonMv : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial (exp3 6 0 0) 1 +
  MvPolynomial.monomial (exp3 0 6 0) 1 +
  MvPolynomial.monomial (exp3 0 0 6) 1 +
  MvPolynomial.monomial (exp3 4 2 0) (-1) +
  MvPolynomial.monomial (exp3 2 4 0) (-1) +
  MvPolynomial.monomial (exp3 0 4 2) (-1) +
  MvPolynomial.monomial (exp3 0 2 4) (-1) +
  MvPolynomial.monomial (exp3 2 0 4) (-1) +
  MvPolynomial.monomial (exp3 4 0 2) (-1) +
  MvPolynomial.monomial (exp3 2 2 2) 3

lemma robinsonMv_eval (x y z : ℝ) :
    MvPolynomial.eval ![x, y, z] robinsonMv =
      Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson x y z := by
  unfold robinsonMv Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson
  simp only [map_add, eval_monomial_exp3]
  ring

private lemma robinsonMv_support_subset {β : Fin 3 →₀ ℕ} (hβ : β ∈ robinsonMv.support) :
    β 0 + β 1 + β 2 = 6 := by
  by_contra hne
  have hnot : ∀ a b c : ℕ, a + b + c = 6 → exp3 a b c ≠ β := by
    intro a b c habc heq
    subst heq
    exact hne habc
  have hc : MvPolynomial.coeff β robinsonMv = 0 := by
    unfold robinsonMv
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
      if_neg (hnot 6 0 0 rfl), if_neg (hnot 0 6 0 rfl), if_neg (hnot 0 0 6 rfl),
      if_neg (hnot 4 2 0 rfl), if_neg (hnot 2 4 0 rfl), if_neg (hnot 0 4 2 rfl),
      if_neg (hnot 0 2 4 rfl), if_neg (hnot 2 0 4 rfl), if_neg (hnot 4 0 2 rfl),
      if_neg (hnot 2 2 2 rfl)]
    ring
  exact MvPolynomial.mem_support_iff.mp hβ hc

/-- Explicit expansion of any homogeneous degree-3 polynomial in `MvPolynomial (Fin 3) ℝ`
as a linear combination of the 10 degree-3 monomials. -/
private lemma eval_homog_deg3 (p : MvPolynomial (Fin 3) ℝ)
    (hdeg : ∀ α ∈ p.support, α 0 + α 1 + α 2 = 3) (x y z : ℝ) :
    MvPolynomial.eval ![x, y, z] p =
      MvPolynomial.coeff (exp3 3 0 0) p * x ^ 3 +
      MvPolynomial.coeff (exp3 0 3 0) p * y ^ 3 +
      MvPolynomial.coeff (exp3 0 0 3) p * z ^ 3 +
      MvPolynomial.coeff (exp3 2 1 0) p * (x ^ 2 * y) +
      MvPolynomial.coeff (exp3 1 2 0) p * (x * y ^ 2) +
      MvPolynomial.coeff (exp3 0 2 1) p * (y ^ 2 * z) +
      MvPolynomial.coeff (exp3 0 1 2) p * (y * z ^ 2) +
      MvPolynomial.coeff (exp3 1 0 2) p * (x * z ^ 2) +
      MvPolynomial.coeff (exp3 2 0 1) p * (x ^ 2 * z) +
      MvPolynomial.coeff (exp3 1 1 1) p * (x * y * z) := by
  let q : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.monomial (exp3 3 0 0) (MvPolynomial.coeff (exp3 3 0 0) p) +
    MvPolynomial.monomial (exp3 0 3 0) (MvPolynomial.coeff (exp3 0 3 0) p) +
    MvPolynomial.monomial (exp3 0 0 3) (MvPolynomial.coeff (exp3 0 0 3) p) +
    MvPolynomial.monomial (exp3 2 1 0) (MvPolynomial.coeff (exp3 2 1 0) p) +
    MvPolynomial.monomial (exp3 1 2 0) (MvPolynomial.coeff (exp3 1 2 0) p) +
    MvPolynomial.monomial (exp3 0 2 1) (MvPolynomial.coeff (exp3 0 2 1) p) +
    MvPolynomial.monomial (exp3 0 1 2) (MvPolynomial.coeff (exp3 0 1 2) p) +
    MvPolynomial.monomial (exp3 1 0 2) (MvPolynomial.coeff (exp3 1 0 2) p) +
    MvPolynomial.monomial (exp3 2 0 1) (MvPolynomial.coeff (exp3 2 0 1) p) +
    MvPolynomial.monomial (exp3 1 1 1) (MvPolynomial.coeff (exp3 1 1 1) p)
  have hpq : p = q := by
    apply MvPolynomial.ext
    intro α
    by_cases hsum : α 0 + α 1 + α 2 = 3
    · have hcase : ∀ a b c : ℕ, α = exp3 a b c →
          ((a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3) ∨
           (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
           (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
           (a = 1 ∧ b = 1 ∧ c = 1)) →
          MvPolynomial.coeff α p = MvPolynomial.coeff α q := by
        rintro a b c rfl (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        · simp only [q, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, exp3_eq_iff]
          norm_num
      have h0 : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 := by omega
      have h1 : α 1 = 0 ∨ α 1 = 1 ∨ α 1 = 2 ∨ α 1 = 3 := by omega
      rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1
      · exact hcase 0 0 3 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 0 1 2 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 0 2 1 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 0 3 0 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 1 0 2 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 1 1 1 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 1 2 0 (exp3_ext h0 h1 (by omega)) (by decide)
      · omega
      · exact hcase 2 0 1 (exp3_ext h0 h1 (by omega)) (by decide)
      · exact hcase 2 1 0 (exp3_ext h0 h1 (by omega)) (by decide)
      · omega
      · omega
      · exact hcase 3 0 0 (exp3_ext h0 h1 (by omega)) (by decide)
      · omega
      · omega
      · omega
    · have hα0 : MvPolynomial.coeff α p = 0 := by
        by_contra hne
        exact hsum (hdeg α (MvPolynomial.mem_support_iff.mpr hne))
      have hnot : ∀ a b c : ℕ, a + b + c = 3 → exp3 a b c ≠ α := by
        intro a b c habc heq
        subst heq
        exact hsum habc
      rw [hα0]
      simp only [q, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial,
        if_neg (hnot 3 0 0 rfl), if_neg (hnot 0 3 0 rfl), if_neg (hnot 0 0 3 rfl),
        if_neg (hnot 2 1 0 rfl), if_neg (hnot 1 2 0 rfl), if_neg (hnot 0 2 1 rfl),
        if_neg (hnot 0 1 2 rfl), if_neg (hnot 1 0 2 rfl), if_neg (hnot 2 0 1 rfl),
        if_neg (hnot 1 1 1 rfl)]
      ring
  have heval_eq : MvPolynomial.eval ![x, y, z] p = MvPolynomial.eval ![x, y, z] q :=
    congrArg (MvPolynomial.eval ![x, y, z]) hpq
  rw [heval_eq]
  simp only [q, map_add, eval_monomial_exp3]
  ring

/-- **All-Degree Robinson Non-SOS Theorem:**
`robinsonMv` is NOT a sum of squares of any finite list of ternary real polynomials
of any degree (paired with our 6-branch Schur proof `robinson_nonneg` and 6-square
Reznick multiplier identity `robinson_reznick_six_squares`). -/
theorem robinson_not_sos (ps : List (MvPolynomial (Fin 3) ℝ)) :
    mvSos ps ≠ robinsonMv := by
  intro heq
  have hdeg : ∀ p ∈ ps, ∀ α ∈ p.support, α 0 + α 1 + α 2 = 3 := by
    have hhi := newton_polytope_sos_half (ps := ps) ![1, 1, 1] 6 fun β hβ => by
      rw [heq] at hβ
      have h6 := robinsonMv_support_subset hβ
      simp only [expWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega
    have hlo := newton_polytope_sos_half (ps := ps) ![-1, -1, -1] (-6) fun β hβ => by
      rw [heq] at hβ
      have h6 := robinsonMv_support_subset hβ
      simp only [expWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega
    intro p hp α hα
    have h1 := hhi p hp α hα
    have h2 := hlo p hp α hα
    simp only [expWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2
    omega
  have heval_sos : ∀ (x y z : ℝ),
      (ps.map (fun p => (MvPolynomial.eval ![x, y, z] p) ^ 2)).sum =
        Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson x y z := by
    intro x y z
    rw [← robinsonMv_eval, ← heq]
    clear heq hdeg
    induction ps with
    | nil => simp [mvSos]
    | cons p ps ih =>
      have hcons : mvSos (p :: ps) = p ^ 2 + mvSos ps := by simp [mvSos]
      rw [hcons, map_add, map_pow, ← ih]
      simp
  have hvan : ∀ (x y z : ℝ),
      Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson x y z = 0 →
      ∀ p ∈ ps, MvPolynomial.eval ![x, y, z] p = 0 := by
    intro x y z hr p hp
    have hs := heval_sos x y z
    rw [hr] at hs
    have hmap :
        (ps.map (fun q => (MvPolynomial.eval ![x, y, z] q) ^ 2)) =
        ((ps.map (fun q => MvPolynomial.eval ![x, y, z] q)).map (fun t => t ^ 2)) := by
      simp [List.map_map]
    rw [hmap] at hs
    exact (list_sum_sq_eq_zero_iff _).mp hs _ (List.mem_map_of_mem hp)
  have hzero_all : ∀ p ∈ ps, MvPolynomial.eval ![1, 0, 0] p = 0 := by
    intro p hp
    have h1 : MvPolynomial.eval ![1, 1, 0] p = 0 :=
      hvan 1 1 0 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h2 : MvPolynomial.eval ![1, -1, 0] p = 0 :=
      hvan 1 (-1) 0 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h3 : MvPolynomial.eval ![1, 0, 1] p = 0 :=
      hvan 1 0 1 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h4 : MvPolynomial.eval ![1, 0, -1] p = 0 :=
      hvan 1 0 (-1) (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h5 : MvPolynomial.eval ![0, 1, 1] p = 0 :=
      hvan 0 1 1 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h6 : MvPolynomial.eval ![0, 1, -1] p = 0 :=
      hvan 0 1 (-1) (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h7 : MvPolynomial.eval ![1, 1, 1] p = 0 :=
      hvan 1 1 1 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h8 : MvPolynomial.eval ![1, 1, -1] p = 0 :=
      hvan 1 1 (-1) (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h9 : MvPolynomial.eval ![1, -1, 1] p = 0 :=
      hvan 1 (-1) 1 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    have h10 : MvPolynomial.eval ![-1, 1, 1] p = 0 :=
      hvan (-1) 1 1 (by unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson; norm_num) p hp
    rw [eval_homog_deg3 p (hdeg p hp)] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
    norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
    linarith
  have h100 := heval_sos 1 0 0
  have hlhs0 : (ps.map (fun p => (MvPolynomial.eval ![1, 0, 0] p) ^ 2)).sum = 0 := by
    have hmap :
        (ps.map (fun p => (MvPolynomial.eval ![1, 0, 0] p) ^ 2)) =
        ((ps.map (fun p => MvPolynomial.eval ![1, 0, 0] p)).map (fun t => t ^ 2)) := by
      simp [List.map_map]
    rw [hmap]
    exact (list_sum_sq_eq_zero_iff _).mpr fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact hzero_all p hp
  rw [hlhs0] at h100
  unfold Max.Hypotheses.Sonc.IntegerAmgmBenchmarks.robinson at h100
  norm_num at h100

end Max.Hypotheses.NonSos.RobinsonSexticObstruction
