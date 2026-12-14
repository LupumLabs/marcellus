import Max.Hypotheses.Electrostatics.ComplexProjection
import Max.Hypotheses.Electrostatics.OrdinaryBoundary

/-! # Finite barycentric coordinates at a fixed potential

Project the polynomial system onto one normalized weight. If infinitely
many values occurred, all but finitely many complex values would occur.
A sequence going to zero would contradict the boundary obstruction.
-/

namespace Max.Hypotheses.Electrostatics.Ordinary

open MvPolynomial Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private abbrev Idx (ι κ : Type*) := κ ⊕ ι ⊕ ι ⊕ ι

private def z (j : κ) : Idx ι κ := .inl j
private def d (i : ι) : Idx ι κ := .inr (.inl i)
private def b (i : ι) : Idx ι κ := .inr (.inr (.inl i))
private def u (i : ι) : Idx ι κ := .inr (.inr (.inr i))

private def equations (p : ι → κ → ℝ) (q : ι → ℝ) (L : ℝ) :
    Set (MvPolynomial (Idx ι κ) ℂ) :=
  Set.range (fun i => X (d i) * X (u i) - 1) ∪
  Set.range (fun i => X (d i) ^ 2 -
    ((∑ j, X (z j) ^ 2) - 2 * ∑ j, X (z j) * C (p i j : ℂ) +
      ∑ j, C (p i j : ℂ) ^ 2)) ∪
  {(∑ i, X (b i)) - 1} ∪
  Set.range (fun j => (∑ i, X (b i) * C (p i j : ℂ)) - X (z j)) ∪
  Set.range (fun e : ι × ι => X (b e.1) * X (d e.1) ^ 3 * C (q e.2 : ℂ) -
    X (b e.2) * X (d e.2) ^ 3 * C (q e.1 : ℂ)) ∪
  {(∑ i, C (q i : ℂ) * X (u i)) - C (L : ℂ)}

private theorem equations_iff (p : ι → κ → ℝ) (q : ι → ℝ) (L : ℝ) (x : Idx ι κ → ℂ) :
    (∀ f ∈ equations p q L, eval x f = 0) ↔
    Solution p q L (x ∘ z) (x ∘ d) (x ∘ b) (x ∘ u) := by
  simp only [equations, Set.mem_union, or_imp, forall_and, Set.forall_mem_range,
    Set.mem_singleton_iff, forall_eq, map_sub, map_mul, map_one, map_pow, map_sum,
    eval_X, eval_C, sub_eq_zero, Prod.forall]
  constructor
  · rintro ⟨⟨⟨⟨⟨unit, sq⟩, total⟩, field⟩, ratio⟩, level⟩
    exact ⟨unit, by simpa [gap] using sq, total, field, ratio, level⟩
  · intro h
    exact ⟨⟨⟨⟨⟨h.unit, by simpa [gap] using h.sq⟩, h.total⟩, h.field⟩, h.ratio⟩, h.level⟩

variable {p : ι → κ → ℝ} {q : ι → ℝ}

private theorem finite_coordinate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (L : ℝ) (l : ι) : (ComplexProjection.values (equations p q L) 1 (X (b l))).Finite := by
  by_contra inf
  let r (n : ℕ) := (n : ℂ)⁻¹
  have inj : Function.Injective r := inv_injective.comp Nat.cast_injective
  have ev : ∀ᶠ n in atTop, r n ∈ ComplexProjection.values (equations p q L) 1 (X (b l)) :=
    (inj.tendsto_cofinite.mono_left atTop_le_cofinite)
      (mem_cofinite.mpr (ComplexProjection.cofinite inf))
  obtain ⟨N, hn⟩ := eventually_atTop.mp ev
  choose x hx _ he using fun n => hn (n + N) (Nat.le_add_left N n)
  have sol (n) := (equations_iff p q L (x n)).mp (hx n)
  apply no_loss hp hq sol (l := l)
  simp only [eval_X] at he
  simp only [Function.comp_apply, he]
  exact tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N)

/-- The entire vector of normalized weights has finite image. -/
theorem finite_weights (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (L : ℝ) :
    {w | ∃ y r s, Solution p q L y r w s}.Finite := by
  apply (Set.Finite.pi' (finite_coordinate hp hq L)).subset
  rintro w ⟨y, r, s, hs⟩ i
  let x : Idx ι κ → ℂ := Sum.elim y (Sum.elim r (Sum.elim w s))
  exact ⟨x, (equations_iff p q L x).mpr hs, by simp, eval_X (b i)⟩

end
end Max.Hypotheses.Electrostatics.Ordinary
