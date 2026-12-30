import Max.Hypotheses.PolyMax.Annulus.Family
import Max.Hypotheses.PolyMax.ComplexRoots.Peak

/-! # Maximal complex fibers over products of infinite strength sets -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

variable {n B : ℕ} {p : Fin n → Space}

/-- From any maximizing vector, vary just one coordinate. All but finitely
many complex values of that coordinate still attain the maximum. -/
theorem update {a : Fin n → ℂ} (h : Bounded (Lift.system p) B) (ha : a ∈ h.good)
    (i : Fin n) : ∀ᶠ z : ℂ in cofinite, Function.update a i z ∈ h.good := by
  let u (z : ℂ) := a + z • Pi.single i 1
  have good := Bounded.generic (u := u) (t := 0) (h := h) (by simpa [u] using ha)
    (Lift.line p a (Pi.single i 1))
  have inj : Function.Injective (fun z : ℂ => z - a i) := fun _ _ e => sub_left_inj.mp e
  filter_upwards [inj.tendsto_cofinite.eventually good] with z hz
  have eq : Function.update a i z = u (z - a i) := by
    ext j : 1
    by_cases e : j = i
    · subst j
      simp [u]
    simp [u,Function.update_of_ne e,Pi.single_eq_of_ne e]
  rwa [eq]

/-- Even independent arithmetic restrictions on the strengths are
permitted, as long as each label retains infinitely many choices. -/
theorem product (h : Bounded (Lift.system p) B)
    {S : Fin n → Set ℂ} (inf : ∀ i, (S i).Infinite) :
    ∃ a ∈ h.good, ∀ i, a i ∈ S i := by
  suffices ∀ s : Finset (Fin n), ∃ a ∈ h.good, ∀ i ∈ s, a i ∈ S i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := h.good_nonempty
    exact ⟨a,ha,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,old⟩ := ih
    obtain ⟨z,hz,ok⟩ := ((inf i).frequently_cofinite.and_eventually (update h ha i)).exists
    refine ⟨_,ok,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · simpa using hz
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact old j mem

end
end Max.Hypotheses.PolyMax.ComplexDegree
