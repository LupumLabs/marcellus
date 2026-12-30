import Max.Hypotheses.PolyMax.Curve.Rational

/-! # Coulomb equilibria on polynomial and rational curves

For arbitrary real strengths, a rationally parametrized curve with
numerators and common denominator of degree at most d contains at most
`max 1 (N + 2*d*(N^3 + 2*N^2))` distinct equilibria isolated on the
curve. Neither the sites nor the distance profiles need be distinct.
The singleton alternative handles constant maps, even with no sites.

The scalar ingredient is `Curve.count_interval` for independent real
powers on a positive interval. `Curve.count_all` pays once for every
base polynomial root and allows identically zero pieces.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology Polynomial Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {q : ι → ℝ} {d : ℕ}

namespace Curve

variable {a : Coordinates} {b : ℝ[X]}

/-- The image of a rational parametrization, omitting undefined parameters. -/
def chart (a : Coordinates) (b : ℝ[X]) : Set Space :=
  rational a b '' {t | b.eval t ≠ 0}

@[simp] theorem chart_one (a : Coordinates) : chart a 1 = Set.range (path a) := by
  simp [chart]

private theorem component (a : Coordinates) {u : ℝ} (hu : b.eval u ≠ 0)
    (j : Fin 3) (x : Space) :
    rational a b u j = x j ↔ (a j).eval u = (C (x j) * b).eval u := by
  simp only [rational, PiLp.smul_apply, smul_eq_mul, path_apply, eval_mul, eval_C]
  rw [mul_comm, ← div_eq_mul_inv, div_eq_iff hu]

private theorem separate_parameters {x y : Space} (diff : y ≠ x)
    (hy : y ∈ chart a b) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, b.eval u ≠ 0 → rational a b u ≠ x := by
  have finite : {u | b.eval u ≠ 0 ∧ rational a b u = x}.Finite := by
    by_contra inf
    obtain ⟨v, hv, rfl⟩ := hy
    apply diff
    ext j
    have h := (a j).eq_of_infinite_eval_eq (C (x j) * b)
      (Set.Infinite.mono (fun u hu => (component a hu.1 j x).mp
        (congrArg (fun z : Space => z j) hu.2)) inf)
    exact (component a hv j x).mpr (by rw [h])
  filter_upwards [(nhdsNE_le_cofinite t) finite.compl_mem_cofinite] with u hu hn eq
  exact hu ⟨hn, eq⟩

/-- A convenient polynomial in the degree and the number of sites. -/
def curveBound (d n : ℕ) : ℕ := max 1 (n + 2*d*(n^3 + 2*n^2))

/-- Count physical points, allowing repetitions in the parametrization.
Isolation here is only relative to the image in space. -/
theorem count_rational (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (s : Finset Space) (sub : (↑s : Set Space) ⊆ chart a b)
    (root : ∀ x ∈ s, Equilibrium p q x ∧
      ∀ᶠ y in 𝓝 x, y ∈ chart a b → Equilibrium p q y → y = x) :
    s.card ≤ curveBound d (Fintype.card ι) := by
  by_cases small : s.card ≤ 1
  · exact small.trans (le_max_left _ _)
  have other (x : s) : ∃ y ∈ chart a b, y ≠ x.val := by
    by_contra! no
    exact small (Finset.card_le_one.mpr fun u hu v hv =>
      (no u (sub hu)).trans (no v (sub hv)).symm)
  have rep (x : s) : ∃ t, b.eval t ≠ 0 ∧ rational a b t = x.val := sub x.property
  choose t den val using rep
  have inj : Function.Injective t := fun x y eq =>
    Subtype.ext ((val x).symm.trans ((congrArg (rational a b) eq).trans (val y)))
  have hroot (u) (hu : u ∈ univ.image t) :
      Single (fun v => b.eval v ≠ 0 ∧ Equilibrium p q (rational a b v)) u := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, ne⟩ := other x
    obtain ⟨eq, iso⟩ := root x x.property
    have cont := rational_continuousAt a (den x)
    rw [ContinuousAt, val x] at cont
    refine ⟨⟨den x, (val x).symm ▸ eq⟩, ?_⟩
    filter_upwards [separate_parameters ne hy (t x),
      (cont.eventually iso).filter_mono nhdsWithin_le_nhds] with v avoid near h
    exact avoid h.1 (near ⟨v, h.1, rfl⟩ h.2)
  have count := count_rational_parameters ha hb _ hroot
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at count
  refine count.trans (le_trans (le_of_eq ?_) (le_max_right _ _))
  unfold budget
  ring

/-- Polynomial parametrizations have no deleted denominator points. -/
theorem count_polynomial (ha : ∀ j, (a j).natDegree ≤ d)
    (s : Finset Space) (sub : (↑s : Set Space) ⊆ Set.range (path a))
    (root : ∀ x ∈ s, Equilibrium p q x ∧
      ∀ᶠ y in 𝓝 x, y ∈ Set.range (path a) → Equilibrium p q y → y = x) :
    s.card ≤ curveBound d (Fintype.card ι) := by
  apply count_rational (p := p) (q := q) ha (b := 1) (by simp) s
  · simpa using sub
  · simpa using root

end Curve

/-- The isolated-locus formulation used in Polynomial Maxwell. -/
theorem polynomial_curve_bound {a : Curve.Coordinates}
    (ha : ∀ j, (a j).natDegree ≤ d)
    (s : Finset Space) (sub : (↑s : Set Space) ⊆ Set.range (Curve.path a))
    (iso : (↑s : Set Space) ⊆ isolatedLocus p q) :
    s.card ≤ Curve.curveBound d (Fintype.card ι) :=
  Curve.count_polynomial (p := p) (q := q) ha s sub fun _ hx =>
    ⟨(iso hx).1, (iso hx).2.mono fun _ h _ => h⟩

end
end Max.Hypotheses.PolyMax
