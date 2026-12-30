import Max.Hypotheses.PolyMax.OneSite
import Max.Hypotheses.PolyMax.Occupancy

/-! # From the signed problem to regular equilibria

A regular count transfers to the isolated locus without changing the
site count, strengths, constant or exponent.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Set
set_option autoImplicit false
noncomputable section

/-- The finite tests in the problem statement count the entire isolated locus. -/
theorem polynomial_iff_ncard :
    PolynomialMaxwell ↔
      ∃ C d : ℕ, ∀ n : ℕ, 0 < n → ∀ (p : Fin n → Space) (q : Fin n → ℝ),
        Function.Injective p → (∀ i, q i ≠ 0) → (isolatedLocus p q).ncard ≤ C * n ^ d := by
  classical
  constructor
  · rintro ⟨C,d,h⟩
    refine ⟨C,d,fun n hn p q hp hq => ?_⟩
    have fin : (isolatedLocus p q).Finite := (isolated_equilibria_finite p q).1
    rw [ncard_eq_toFinset_card _ fin]
    exact h n hn p q hp hq fin.toFinset (by simp)
  · rintro ⟨C,d,h⟩
    refine ⟨C,d,fun n hn p q hp hq S sub => ?_⟩
    have fin : (isolatedLocus p q).Finite := (isolated_equilibria_finite p q).1
    simpa using (ncard_le_ncard sub fin).trans (h n hn p q hp hq)

variable {B : ℕ → ℕ}

theorem IsolatedBound.regular (count : IsolatedBound B) : RegularBound B := by
  classical
  intro I J _ _ _ p q x hp hq hx reg
  let e := (Fintype.equivFin I).symm
  have field_eq : field (p ∘ e) (q ∘ e) = field p q := by
    funext y
    exact e.sum_comp (fun i => weight p q y i • (y - p i))
  have sub : (↑(Finset.univ.image x) : Set Space) ⊆ isolatedLocus (p ∘ e) (q ∘ e) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨⟨fun i => (reg j).1.1 (e i), by rw [field_eq]; exact (reg j).1.2⟩,?_⟩
    filter_upwards [(reg j).isolated] with z hz eq
    exact hz (field_eq ▸ eq.2)
  have bound := count _ Fintype.card_pos _ _ (hp.comp e.injective) (fun i => hq (e i)) _ sub
  rwa [Finset.card_image_of_injective _ hx, Finset.card_univ] at bound

theorem RegularBound.isolated (count : RegularBound B) : IsolatedBound B := by
  classical
  intro n hn p q hp hq S sub
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p',hp',_,_,y,hy,reg⟩ := oneSiteRegularization p q hp hq 0 1 zero_lt_one
  let a : S → isolatedLocus p q := fun x => ⟨x.val,sub x.property⟩
  have inj : Function.Injective a := fun _ _ e => Subtype.ext (congrArg (fun z : isolatedLocus p q => z.val) e)
  simpa using count p' q (y ∘ a) hp' hq (hy.comp inj) (fun j => reg (a j))

/-- Exact transfer for any proposed bound, including a nonmonotone one. -/
theorem isolated_iff_regular (B : ℕ → ℕ) : IsolatedBound B ↔ RegularBound B :=
  ⟨IsolatedBound.regular,RegularBound.isolated⟩

theorem polynomial_iff_regular : PolynomialMaxwell ↔ RegularPolynomialMaxwell :=
  exists_congr fun _ => exists_congr fun _ => isolated_iff_regular _

theorem PolynomialMaxwell.regular (h : PolynomialMaxwell) : RegularPolynomialMaxwell :=
  polynomial_iff_regular.mp h

/-- The loss of four sites comes only from the distant tetrahedron. -/
theorem OccupancyBound.isolated {threshold : ℕ → ℝ}
    (count : OccupancyBound threshold B) (pos : ∀ n, 0 < threshold n) :
    IsolatedBound (fun n => B (n+4)) :=
  RegularBound.isolated (count.regular pos)

theorem isolated_power_iff_occupancy {threshold : ℕ → ℝ} (pos : ∀ n, 0 < threshold n)
    (d : ℕ) :
    (∃ C : ℕ, IsolatedBound (fun n => C * n ^ d)) ↔
      ∃ C : ℕ, OccupancyBound threshold (fun n => C * n ^ d) :=
  Iff.trans (exists_congr fun _ => isolated_iff_regular _) (regular_power_iff_occupancy pos d)

theorem polynomial_iff_occupancy {threshold : ℕ → ℝ} (pos : ∀ n, 0 < threshold n) :
    PolynomialMaxwell ↔ PolynomialOccupancy threshold :=
  polynomial_iff_regular.trans (regular_iff_occupancy pos)

end
end Max.Hypotheses.PolyMax
