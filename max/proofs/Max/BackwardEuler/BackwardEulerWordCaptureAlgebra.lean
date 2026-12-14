import Max.BackwardEuler.BackwardEulerCapTransfer

/-! # Rational row equations and exact-flow caps for submitted generators -/

namespace Max.BackwardEulerWordCapture

open Max.LossRelative (exactFlow implicitEuler wordMap)
open Max.RemeshingProjectionPowers (drop)
open scoped BigOperators InnerProductSpace Matrix NNReal

set_option autoImplicit false
noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev LossMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def stateValue (n : ℕ) (a : ℕ → ℤ) (d : ℕ) : Coordinates n :=
  WithLp.toLp 2 (fun i => (a i : ℝ) / d)

def matrixValue (n : ℕ) (a : ℕ → ℤ) (d : ℕ) : LossMatrix n :=
  fun i j => (a (i.val * n + j.val) : ℝ) / d

def durationValue (p q : ℕ) : ℝ≥0 :=
  ⟨(p : ℝ) / q, by positivity⟩

/-- Clearing the three positive denominators recovers the Euler equation,
including a zero numerator for the duration. -/
theorem equation_of_rows {n : ℕ} (x y a : ℕ → ℤ) {dx dy dL p q : ℕ}
    (hx : 0 < dx) (hy : 0 < dy) (hL : 0 < dL) (hq : 0 < q)
    (rows : ∀ i < n, x i * dy * q * dL =
      (dx : ℤ) * (y i * q * dL + (p : ℤ) * ∑ j ∈ Finset.range n, a (i*n+j) * y j)) :
    (1 + (durationValue p q : ℝ) • matrixValue n a dL).toEuclideanLin (stateValue n y dy) =
      stateValue n x dx := by
  apply WithLp.ofLp_injective 2
  funext i
  change ((1 + (durationValue p q : ℝ) • matrixValue n a dL) *ᵥ
    (fun j : Fin n => (y j : ℝ) / dy)) i = (x i : ℝ) / dx
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  change (y i : ℝ) / dy + ((p : ℝ) / q) *
    (∑ j : Fin n, ((a (i.val*n+j.val) : ℝ) / dL) * ((y j : ℝ) / dy)) = (x i : ℝ) / dx
  rw [Fin.sum_univ_eq_sum_range (fun j => ((a (i.val*n+j) : ℝ) / dL) * ((y j : ℝ) / dy))]
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  have row : (x i : ℝ) * dy * q * dL =
      (dx : ℝ) * ((y i : ℝ) * q * dL +
        (p : ℝ) * ∑ j ∈ Finset.range n, (a (i.val*n+j) : ℝ) * (y j : ℝ)) := by
    exact_mod_cast rows i i.isLt
  field_simp
  linear_combination -row

private theorem wordMap_map {α β H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (step : β → Module.End ℝ H) (f : α → β) (v : List α) :
    wordMap step (v.map f) = wordMap (step ∘ f) v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.map_cons, wordMap, ih, Function.comp_apply]

/-- Only the matrices occurring in the submitted sequence need a PSD
certificate. The exact-flow hypothesis varies every duration independently. -/
theorem word_read_sq_le {n : ℕ} (w : List (LossMatrix n × ℝ≥0))
    (psd : ∀ L ∈ w.map Prod.fst, L.PosSemidef)
    (g x : Coordinates n) {c : ℝ} (hc : 0 ≤ c)
    (exactCap : ∀ u : List (LossMatrix n × ℝ≥0), u.map Prod.fst = w.map Prod.fst →
      let A := wordMap (fun k : LossMatrix n × ℝ≥0 => exactFlow k.1 k.2) u
      ⟪g, A x - x⟫_ℝ ^ 2 ≤ c * drop A x) :
    let B := wordMap (fun k : LossMatrix n × ℝ≥0 => implicitEuler k.1 k.2) w
    ⟪g, B x - x⟫_ℝ ^ 2 ≤ c * drop B x := by
  let M := {L : LossMatrix n // L ∈ w.map Prod.fst}
  let v : List (M × ℝ≥0) := w.attach.map fun k =>
    (⟨k.val.1, List.mem_map_of_mem k.property⟩, k.val.2)
  let forget (k : M × ℝ≥0) : LossMatrix n × ℝ≥0 := (k.1.val, k.2)
  have original : v.map forget = w := by
    simpa only [v, forget, List.map_map, Function.comp_def, Prod.mk.eta] using
      List.attach_map_subtype_val w
  have cap := LossRelative.implicitEuler_word_read_sq_le_of_exactCap
    (fun m : M => m.val) (fun m => psd m.val m.property) g x hc v (by
      intro u modes
      have same : (u.map forget).map Prod.fst = w.map Prod.fst := by
        rw [← original]
        simpa only [List.map_map, Function.comp_def, forget] using
          congrArg (List.map Subtype.val) modes
      simpa only [wordMap_map, Function.comp_def, forget] using exactCap (u.map forget) same)
  rw [← original, wordMap_map]
  exact cap

end
end Max.BackwardEulerWordCapture
