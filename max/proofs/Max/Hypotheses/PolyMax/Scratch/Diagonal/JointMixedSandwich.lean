import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPrism

/-! # A pair of polynomial tests on the moving Coulomb locus

It suffices that both tests are positive on a given set A and
their joint positive set maps into B. Each connected component
of B meeting A costs one polynomial component in a chart.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSandwich

open Electrostatics Conditioned Packing.Charts Parabolic Set MvPolynomial
open JointMixedForm JointMixedDetector JointMixedPrism
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {A B : Set (ℝ × Space)}
  {c : Chart Space} {T : Finset (ℝ × Space)}

structure Detects (p : Fin n → Space) (A B : Set (ℝ × Space)) (d : ℕ) : Prop where
  domain : ∀ w ∈ A, w.1 ∈ Ioo (0:ℝ) 1 ∧ ∀ i, w.2 ≠ p i
  test : ∀ c : Chart Space, (∃ i, p i = c.center) → ∃ R S : MvPolynomial Coord ℝ,
    R.totalDegree + S.totalDegree ≤ d ∧
    ∀ a : Params, a none ∈ Ioo (0:ℝ) 1 → Domain p c (position c a) →
      (∀ i, dist (position c a) c.center ≤ 2 * dist (position c a) (p i)) →
      ((a none,position c a) ∈ A → 0 < eval a R ∧ 0 < eval a S) ∧
      (0 < eval a R ∧ 0 < eval a S → (a none,position c a) ∈ B)

private theorem same_sign {R S : MvPolynomial Coord ℝ} {K : Set Params} {a b : Params}
    (h : IsPreconnected K) (ha : a ∈ K) (hb : b ∈ K)
    (good : 0 < eval a R ∧ 0 < eval a S) (pos : ∀ z ∈ K, 0 < eval z (R*S)) :
    0 < eval b R ∧ 0 < eval b S := by
  have zero (z) (hz : z ∈ K) : 0 < eval z R * eval z S := by simpa using pos z hz
  have left : 0 < eval b R := by
    by_contra! low
    obtain ⟨z,hz,e⟩ := h.intermediate_value hb ha R.continuous_eval.continuousOn
      (show (0:ℝ) ∈ Icc (eval b R) (eval a R) from ⟨low,good.1.le⟩)
    change eval z R = 0 at e
    exact (ne_of_gt (zero _ hz)) (by rw [e,zero_mul])
  exact ⟨left,pos_of_mul_pos_right (zero _ hb) left.le⟩

theorem local_count (h : Detects p A B d) (center : ∃ i, p i = c.center) (u : Patch)
    (good : ∀ x ∈ u.region c, Domain p c x ∧ ∀ i, dist x c.center ≤ 2 * dist x (p i))
    (mem : ∀ w ∈ T, w.2 ∈ u.region c) (low : ∀ w ∈ T, w ∈ A)
    (sep : InjOn (connectedComponentIn B) (T : Set (ℝ × Space))) :
    T.card ≤ (d+6)^4 := by
  obtain ⟨R,S,deg,detect⟩ := h.test c center
  let U := prism u c ∩ {a | 0 < eval a (R*S)}
  let f (a : Params) := (a none,position c a)
  have cont : Continuous f := by
    have hs : Continuous space := continuous_pi fun j => continuous_apply (some j)
    exact (continuous_apply none).prodMk ((Parabolic.continuous c.center).comp hs)
  have surj (w : T) : ∃ a, f a = w.val := by
    obtain ⟨z,e⟩ := Parabolic.surjective c.center w.val.2
    exact ⟨pack (w.val.1,z),Prod.ext rfl e⟩
  choose z eq using surj
  have inside (w : T) : z w ∈ prism u c := by
    change (f (z w)).1 ∈ Ioo (0:ℝ) 1 ∧ (f (z w)).2 ∈ u.region c
    rw [eq]
    exact ⟨(h.domain _ (low _ w.property)).1,mem _ w.property⟩
  have both (w : T) : 0 < eval (z w) R ∧ 0 < eval (z w) S := by
    obtain ⟨ht,hx⟩ := inside w
    obtain ⟨g,b⟩ := good _ hx
    have ok : f (z w) ∈ A := (eq w).symm ▸ low _ w.property
    exact (detect _ ht g b).1 ok
  have pass (w : T) : 0 < eval (z w) (R*S) := by
    rw [map_mul]
    exact mul_pos (both w).1 (both w).2
  have hu (w : T) : z w ∈ U := ⟨inside w,pass w⟩
  suffices Function.Injective (fun w : T => connectedComponentIn U (z w)) by
    simpa using JointMixedPrism.count u c ((totalDegree_mul ..).trans deg) inside pass this
  intro x y e
  let K := connectedComponentIn U (z x)
  have hx : z x ∈ K := mem_connectedComponentIn (hu x)
  have hy : z y ∈ K := by
    rw [show K = connectedComponentIn U (z y) from e]
    exact mem_connectedComponentIn (hu y)
  have sub : f '' K ⊆ B := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨⟨ht,hm⟩,_⟩ := connectedComponentIn_subset _ _ ha
    obtain ⟨g,b⟩ := good _ hm
    exact (detect a ht g b).2 (same_sign isPreconnected_connectedComponentIn hx ha (both x)
      (fun _ hw => (connectedComponentIn_subset _ _ hw).2))
  have here := (isPreconnected_connectedComponentIn.image f cont.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f hx) sub (mem_image_of_mem f hy)
  rw [eq x,eq y] at here
  exact Subtype.ext (sep x.property y.property (connectedComponentIn_eq here))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSandwich
