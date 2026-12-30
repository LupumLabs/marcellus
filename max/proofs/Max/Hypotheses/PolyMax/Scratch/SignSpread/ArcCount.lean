import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcWitness

/-! # A cubic bound for all ordinary charge-line folds on a rational curve

Fix a label. Each spatial point can use its own demanded strength.
All components of the pole-free chart are counted together. A polar
component contributes through the derivative test. No lower bound on
the slope or the cubic is used. This result concerns exact membership
in the rational image, with no assertion about a tube around it.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCount

open Curve Polynomial Finset ArcCoordinates ArcHeight ArcProjection ArcWitness

set_option autoImplicit false
noncomputable section


variable {n d : ℕ} {a : Coordinates} {b : ℝ[X]}
  {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

def price (n d : ℕ) := max 1 (2*n + 9*d*(n^3 + 2*n^2))

theorem parameters (ha : ∀ k, (a k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (T : Finset ℝ)
    (each : ∀ t ∈ T, b.eval t ≠ 0 ∧ Ordinary p q i (rational a b t) ∧
      ∃ y ∈ chart a b, y ≠ rational a b t) : T.card ≤ price n d := by
  classical
  let P (t : ℝ) := Single (fun y => test a b p q i y = 0) t
  have get (t) (ht : t ∈ T) := parameter (each t ht).1 (each t ht).2.1 (each t ht).2.2
  have left := count_vector (s := T.filter P) (plane_degree ha hb p i)
    (fun j => (square_degree ha hb p j).trans (by omega : 2*d ≤ 3*d)) q (fun _ => -(3:ℝ)/2)
    (fun t ht => ⟨(get t (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
  have right := count_all (s := T.filter fun t => ¬P t) (coeff_degree ha hb p q i)
    (fun j => (square_degree ha hb p j).trans (by omega : 2*d ≤ 6*d)) (fun _ => -(5:ℝ)/2)
    (fun t ht => ⟨(get t (mem_filter.mp ht).1).1,
      (get t (mem_filter.mp ht).1).2.resolve_left (mem_filter.mp ht).2⟩)
  have sum := Nat.add_le_add left right
  rw [card_filter_add_card_filter_not,Fintype.card_fin] at sum
  refine sum.trans (le_trans (le_of_eq ?_) (le_max_right _ _))
  unfold budget
  ring

theorem rational_count (ha : ∀ k, (a k).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (S : Finset Space) (sub : (S : Set Space) ⊆ chart a b)
    (folds : ∀ x ∈ S, Ordinary p q i x) : S.card ≤ price n d := by
  by_cases small : S.card ≤ 1
  · exact small.trans (le_max_left _ _)
  have rep (x : S) : ∃ t, b.eval t ≠ 0 ∧ rational a b t = x.val := sub x.property
  choose t den eq using rep
  have inj : Function.Injective t := fun x y e =>
    Subtype.ext ((eq x).symm.trans ((congrArg (rational a b) e).trans (eq y)))
  rw [← Fintype.card_coe,← card_univ,← card_image_of_injective _ inj]
  apply parameters (p := p) (q := q) (i := i) ha hb
  intro u hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  rw [eq x]
  refine ⟨den x,folds x x.property,?_⟩
  by_contra! no
  exact small (Finset.card_le_one.mpr fun y hy z hz =>
    (no y (sub hy)).trans (no z (sub hz)).symm)

theorem line (c w : Space) (S : Finset Space)
    (sub : (S : Set Space) ⊆ Set.range fun t : ℝ => c + t • w)
    (folds : ∀ x ∈ S, Ordinary p q i x) : S.card ≤ price n 1 := by
  obtain ⟨A,h,e⟩ := exists_affine_path c w
  apply rational_count h (b := 1) (by simp) S _ folds
  rwa [chart_one,e]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcCount
