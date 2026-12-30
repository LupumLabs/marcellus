import Max.Hypotheses.PolyMax.Genericity.AtRoot
import Max.Hypotheses.PolyMax.OneSite

/-! # Exact reduction to independent distances

For any prescribed nonzero strengths, one can impose regularity and all
the countably many distance exclusions by moving a single site.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics MeasureTheory Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {S : Set ℝ}

namespace OneSite

/-- One displacement meets both the count and the avoidance requirements.
The spatial condition applies even to equilibria outside the chosen neighborhood. -/
theorem regularize_independent {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
    (j : Fin n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    {δ : ℝ} (hd : 0 < δ) {D : Set Space} (near : ∀ x ∈ isolatedLocus p q, D ∈ 𝓝 x)
    (hs : S.Countable) {P : Space → Prop} (good : ∀ᵐ x ∂volume, P x) :
    ∃ h : Space, h ≠ 0 ∧ ‖h‖ < δ ∧ Function.Injective (move p j h) ∧
      (∀ x, Equilibrium (move p j h) q x → Nondegenerate (move p j h) q x ∧ P x ∧
        (3 ≤ n → DistanceIndependent S (move p j h) x)) ∧
      ∃ y : isolatedLocus p q → Space, Function.Injective y ∧
        ∀ a, y a ∈ D ∧ Nondegenerate (move p j h) q (y a) := by
  have indep : ∀ᵐ h ∂volume, ∀ x, Equilibrium (move p j h) q x →
      3 ≤ n → DistanceIndependent S (move p j h) x := by
    by_cases hn : 3 ≤ n
    · filter_upwards [ae_independent j (by simpa using hn) hp hq hs] with h hh x hx _
      exact hh x hx
    exact Eventually.of_forall fun _ _ _ h => (hn h).elim
  obtain ⟨h,ne,lt,inj,⟨hx,hi⟩,reg,keep⟩ :=
    regularize_with hp (hq j) hd near ((ae_all_roots p (hq j) good).and indep)
  exact ⟨h,ne,lt,inj,fun x e => ⟨reg x e,hx x e,hi x e⟩,keep⟩

end OneSite

/-- A bound for any fixed countable set of exclusions suffices without
changing the number of sites, the strengths or the bound. -/
theorem isolated_iff_independent (hs : S.Countable) (B : ℕ → ℕ) :
    IsolatedBound B ↔ IndependentBound S B := by
  classical
  constructor
  · intro count n hn p q hp hq good T roots
    refine count n hn p q hp hq T fun x hx => ?_
    have eq := roots x hx
    exact ⟨eq,((good x eq).1.isolated).mono fun _ h e => h e.2⟩
  intro count n hn p q hp hq T sub
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h,_,_,inj,all,y,hy,roots⟩ := OneSite.regularize_independent 0 hp hq zero_lt_one
    (D := univ) (fun _ _ => univ_mem) hs (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  let a : T → isolatedLocus p q := fun x => ⟨x.val,sub x.property⟩
  have ha : Function.Injective a := fun _ _ e =>
    Subtype.ext (congrArg (fun z : isolatedLocus p q => z.val) e)
  have bound := count n hn _ _ inj hq (fun x e => ⟨(all x e).1,(all x e).2.2⟩)
    (Finset.univ.image (y ∘ a)) (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (roots (a i)).2.1)
  simpa [Finset.card_image_of_injective _ (hy.comp ha)] using bound

theorem polynomial_iff_independent (hs : S.Countable) :
    PolynomialMaxwell ↔ ∃ C d : ℕ, IndependentBound S (fun n => C * n ^ d) :=
  exists_congr fun _ => exists_congr fun _ => isolated_iff_independent hs _

end
end Max.Hypotheses.PolyMax
