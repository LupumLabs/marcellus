import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Far
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Exclusion

/-! # The corner subspace and its annihilator

Order the rows as in Apart's numerical search. Their annihilator has dimension at least two.
Using just two forms to test equivalence modulo the corner space requires independence of
all eight rows. The membership criterion below is valid even at a rank drop.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank

open Jet Cone Limits Dipole Far Exclusion Module
set_option autoImplicit false
noncomputable section

variable {x y a b : V} {L : Dual ℝ Two}

/-- Two monopoles, two uniform fields and four dipoles. -/
def rows (x y a b : V) : Fin 8 → Two :=
  ![source x y a, source x y b, uniform (1, 0), uniform (0, 1),
    dipole x y a (1, 0), dipole x y a (0, 1), dipole x y b (1, 0), dipole x y b (0, 1)]

/-- All jets obtainable as real linear combinations of the eight corner jets. -/
def corner (x y a b : V) : Submodule ℝ Two := Submodule.span ℝ (Set.range (rows x y a b))

/-- The space of candidate separating forms. Membership alone is insufficient. -/
def tests (x y a b : V) : Submodule ℝ (Dual ℝ Two) := (corner x y a b).dualAnnihilator

/-- The annihilator consists exactly of forms satisfying eight scalar equations. -/
theorem mem_tests : L ∈ tests x y a b ↔ ∀ i, L (rows x y a b i) = 0 := by
  rw [tests, Submodule.mem_dualAnnihilator]
  constructor
  · exact fun all i => all _ (Submodule.subset_span (Set.mem_range_self i))
  intro h z hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  simp [map_sum, h]

/-- Every certificate annihilates the eight rows. No rank hypothesis is needed. -/
theorem necessary (c : Certificate x y a b L)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    L ∈ tests x y a b := by
  obtain ⟨ma, mb⟩ := marked_zero c ax ay bx by'
  obtain ⟨ax', bx'⟩ := marked_dipole c ax ay bx by' (1, 0)
  obtain ⟨ay', by''⟩ := marked_dipole c ax ay bx by' (0, 1)
  rw [mem_tests]
  intro i
  fin_cases i
  · exact ma
  · exact mb
  · exact uniform_zero (extend c) _
  · exact uniform_zero (extend c) _
  · exact ax'
  · exact ay'
  · exact bx'
  · exact by''

/-- The sign-only certificate is equivalent to the numerical search's linear constraints
plus nonnegativity on the true continuum of sources and nontriviality. -/
theorem certificate_iff (opp : Opposite a b x y) :
    Certificate x y a b L ↔ L ∈ tests x y a b ∧ L ≠ 0 ∧ Nonnegative x y L := by
  obtain ⟨_, ax, ay, bx, by'⟩ := distinct opp
  refine ⟨fun c => ⟨necessary c ax ay bx by', c.ne, extend c⟩, ?_⟩
  rintro ⟨ht, ne, h⟩
  exact ⟨ne, (mem_tests.mp ht 0).le, (mem_tests.mp ht 1).le,
    fun p px py _ _ => h p px py⟩

/-- A single corner adjustment exists exactly when *all* annihilator values agree.
This formulation also covers dimension greater than two. -/
theorem adjust_iff (J K : Two) :
    (∃ c : Fin 8 → ℝ, J + ∑ i, c i • rows x y a b i = K) ↔
      ∀ L ∈ tests x y a b, L J = L K := by
  have adjust : (∃ c : Fin 8 → ℝ, J + ∑ i, c i • rows x y a b i = K) ↔
      K - J ∈ corner x y a b := by
    rw [corner, Submodule.mem_span_range_iff_exists_fun ℝ]
    exact exists_congr fun c => by rw [eq_sub_iff_add_eq, add_comm J]
  rw [adjust, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro h L hl
    exact (sub_eq_zero.mp ((map_sub L K J).symm.trans (h L hl))).symm
  intro h L hl
  rw [map_sub, h L hl, sub_self]

/-- Exact dimension sum for any pair and any marked sites. -/
theorem rank_sum (x y a b : V) :
    finrank ℝ (corner x y a b) + finrank ℝ (tests x y a b) = 10 := by
  rw [tests, Subspace.finrank_add_finrank_dualAnnihilator_eq, dim_two]

/-- The corner space has at most eight dimensions. -/
theorem rank_le (x y a b : V) : finrank ℝ (corner x y a b) ≤ 8 :=
  (finrank_range_le_card (R := ℝ) (rows x y a b)).trans_eq (Fintype.card_fin 8)

/-- In all cases at least two independent forms meet the linear constraints. -/
theorem two_le (x y a b : V) : 2 ≤ finrank ℝ (tests x y a b) := by
  have := rank_sum x y a b
  have := rank_le x y a b
  omega

/-- Exact criterion for the search space to be two-dimensional. -/
theorem two_iff : finrank ℝ (tests x y a b) = 2 ↔ LinearIndependent ℝ (rows x y a b) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change _ ↔ 8 = finrank ℝ (corner x y a b)
  have := rank_sum x y a b
  omega

/-- Degenerate rank requires more than two coordinates. -/
theorem exceptional_iff : 3 ≤ finrank ℝ (tests x y a b) ↔
    ∃ c : Fin 8 → ℝ, (∑ i, c i • rows x y a b i = 0) ∧ ∃ i, c i ≠ 0 := by
  have h : 3 ≤ finrank ℝ (tests x y a b) ↔ finrank ℝ (tests x y a b) ≠ 2 := by
    have := two_le x y a b
    omega
  rw [h, Ne, two_iff, Fintype.linearIndependent_iff]
  push Not
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.Rank
