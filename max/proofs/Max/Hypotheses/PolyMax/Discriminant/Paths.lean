import Max.Hypotheses.PolyMax.Discriminant.Matrix

/-! # Critical parameter values on rational curves

The global count charges cuts to the n squared distances. Repeating
these bases in many products does not create any additional cuts.
-/

namespace Max.Hypotheses.PolyMax.Discriminant

open Electrostatics Polynomial Curve Filter Topology

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates} {b : ℝ[X]}
  {t : ℝ} {D : Set ℝ}

def critical (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Prop :=
  (∀ k, x ≠ p k) ∧ (fderiv ℝ (field p q) x).det = 0

def numerator (p : Fin n → Space) (q : Fin n → ℝ) (a : Coordinates) (b : ℝ[X]) (t : ℝ) :=
  ∑ v : Fin 3 → Fin n, (mixed (block p q a b) v).eval t *
    (product (square a b p) v).eval t ^ (-(5:ℝ)/2)

theorem numerator_zero (den : b.eval t ≠ 0) (off : ∀ k, rational a b t ≠ p k) :
    numerator p q a b t = 0 ↔ critical p q (rational a b t) := by
  rw [numerator, ← expansion den off, mul_eq_zero,
    or_iff_right (inv_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr den))), critical, and_iff_right off]

theorem numerator_analytic (den : b.eval t ≠ 0) (off : ∀ k, rational a b t ≠ p k) :
    AnalyticAt ℝ (numerator p q a b) t :=
  analytic_powers _ _ (product_positive ((positive_iff den).mpr off))

private theorem degree (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (∀ v, (mixed (block p q a b) v).natDegree ≤ 6*d) ∧
    (∀ v : Fin 3 → Fin n, (product (square a b p) v).natDegree ≤ 6*d) :=
  ⟨fun v => (mixed_degree (block_degree p q ha hb) v).trans (by omega),
    fun v => (product_degree (square_degree ha hb p) v).trans (by omega)⟩

/-- An entire critical arc, or a finite count with no isolation assumption. -/
theorem rational_dichotomy (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (interval : D.OrdConnected) (ok : ∀ t ∈ D, b.eval t ≠ 0 ∧ ∀ i, rational a b t ≠ p i) :
    let Z := {t ∈ D | critical p q (rational a b t)}
    (∀ t ∈ D, critical p q (rational a b t)) ∨
      (Z.Finite ∧ Z.ncard ≤ n^3 + 6*d*(n^9 + n^6)) := by
  intro Z
  obtain ⟨num, base⟩ := degree (p := p) (q := q) ha hb
  have pos : D ⊆ Positive (product (m := 3) (square a b p)) :=
    fun _ h => product_positive ((positive_iff (ok _ h).1).mpr (ok _ h).2)
  rcases power_dichotomy num base (fun _ => -(5:ℝ)/2) interval pos with ident | small
  · exact Or.inl fun t ht => (numerator_zero (ok t ht).1 (ok t ht).2).mp (ident t ht)
  have eq : Z = {t ∈ D | numerator p q a b t = 0} := by
    ext t
    exact and_congr_right fun h => (numerator_zero (ok t h).1 (ok t h).2).symm
  rw [eq]
  exact Or.inr ⟨small.1, small.2.trans_eq (by simp only [Fintype.card_fun, Fintype.card_fin]; ring)⟩

theorem path_dichotomy (ha : ∀ j, (a j).natDegree ≤ d)
    (interval : D.OrdConnected) (ok : ∀ t ∈ D, ∀ i, path a t ≠ p i) :
    let Z := {t ∈ D | critical p q (path a t)}
    (∀ t ∈ D, critical p q (path a t)) ∨
      (Z.Finite ∧ Z.ncard ≤ n^3 + 6*d*(n^9 + n^6)) := by
  simpa using rational_dichotomy (p := p) (q := q) ha (b := 1) (by simp) interval (by simpa using ok)

/-- Isolated hits, simultaneously over every component of the chart. -/
theorem count_rational (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (s : Finset ℝ) (hit : ∀ t ∈ s, Single (fun u =>
      b.eval u ≠ 0 ∧ critical p q (rational a b u)) t) :
    s.card ≤ n^3 + 6*d*(n^9 + n^6) + 2*d*n^4 := by
  obtain ⟨num, base⟩ := degree (p := p) (q := q) ha hb
  obtain ⟨P, size, away, gaps⟩ := positive_cuts (square_degree ha hb p)
  have root (t) (ht : t ∈ s) : t ∈ Positive (square a b p) ∧
      Single (fun u => numerator p q a b u = 0) t := by
    obtain ⟨den, off, _⟩ := (hit t ht).1
    refine ⟨(positive_iff den).mpr off, (hit t ht).congr ?_⟩
    have near : ∀ᶠ u in 𝓝 t, ∀ k, rational a b u ≠ p k :=
      eventually_all.mpr fun k => (rational_continuousAt a den).eventually_ne (off k)
    filter_upwards [(analytic_eval b t).continuousAt.eventually_ne den, near] with u du hu
    rw [numerator_zero du hu, and_iff_right du]
  refine (count_powers num base (fun _ => -(5:ℝ)/2)
    (fun _ => product_positive) away gaps s root).trans ?_
  simp only [Fintype.card_fun, Fintype.card_fin, budget] at size ⊢
  calc
    _ ≤ n^3 * (n*(2*d)+1) + 6*d*((n^3)^3+(n^3)^2) := by gcongr
    _ = _ := by ring

theorem count_path (ha : ∀ j, (a j).natDegree ≤ d) (s : Finset ℝ)
    (hit : ∀ t ∈ s, Single (fun u => critical p q (path a u)) t) :
    s.card ≤ n^3 + 6*d*(n^9 + n^6) + 2*d*n^4 := by
  exact count_rational (p := p) (q := q) ha (b := 1) (by simp) s (by simpa using hit)

end
end Max.Hypotheses.PolyMax.Discriminant
