import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilent

/-! # Only polynomially many starts can have a silent chart

Each regular start with zero signed moments on a valid chart is
an isolated real zero of the detecting polynomial. This uses a
neighborhood on which the signed expansion is valid even if the
anchor ceases to be nearest. The individual bound is cubic in the
polynomial degree and the union costs just six charts per site.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilentCap

open Electrostatics RaySeriesFrame RayRationalFrame RaySeriesModel JointPolynomial JointProbe
open Resolution.HeightApolloniusJet Resolution.HeightApolloniusZeros
open MvPolynomial Set Filter Topology
open JointSilent
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {f : Chart n}
  {P : Poly} {T : Finset Space}

theorem isolated (root : Nondegenerate p q x) (cone : Fits p f x)
    (zero : Silent p q f x)
    (test : ∀ y, 0 < height p f y → (read P y = 0 ↔ Silent p q f y)) :
    Isolated P P P (vec.symm x) := by
  have atx := (test x cone.pos).mpr zero
  refine ⟨atx,atx,atx,?_⟩
  have ct : Continuous (height p f) := by unfold height; fun_prop
  have ev : ∀ᶠ y in 𝓝 x, read P y = 0 → y = x := by
    filter_upwards [root.isolated,nearby cone q,ct.continuousAt.eventually
      (lt_mem_nhds cone.pos)] with y iso near pos hit
    exact iso (near ((test y pos).mp hit))
  have lim : Tendsto vec (𝓝 (vec.symm x)) (𝓝 x) := by
    simpa only [ContinuousAt,vec.apply_symm_apply] using (vec.continuousAt (x := vec.symm x))
  filter_upwards [lim.eventually ev] with y hy h _ _
  have e := hy (by simpa [JointProbe.read] using h)
  exact vec.injective (e.trans (vec.apply_symm_apply _).symm)

theorem single [NeZero n] (reg : ∀ x ∈ T, Nondegenerate p q x) (f : Chart n)
    (hits : ∀ x ∈ T, Fits p f x ∧ Silent p q f x) :
    T.card ≤ (2*boundDegree n)^3 := by
  obtain ⟨P,deg,test⟩ := detect p q f
  have hd : 0 < boundDegree n := by
    have := NeZero.pos n
    unfold boundDegree
    positivity
  have ok (x : T) := isolated (reg _ x.property) (hits _ x.property).1 (hits _ x.property).2 test
  simpa using Resolution.HeightApolloniusZeros.bound hd deg deg deg
    (fun x : T => vec.symm x.val) (vec.symm.injective.comp Subtype.val_injective) ok

def price (n : ℕ) := 6*n*(2*boundDegree n)^3

theorem all [NeZero n] (reg : ∀ x ∈ T, Nondegenerate p q x)
    (hits : ∀ x ∈ T, ∃ f, Fits p f x ∧ Silent p q f x) :
    T.card ≤ price n := by
  let U (f : Chart n) := T.filter fun x => Fits p f x ∧ Silent p q f x
  have sub : T ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨f,h⟩ := hits x hx
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,h⟩⟩
  have cap (f) (_ : f ∈ Finset.univ) : (U f).card ≤ (2*boundDegree n)^3 :=
    single (fun _ e => reg _ (Finset.mem_filter.mp e).1) f (fun _ e => (Finset.mem_filter.mp e).2)
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum cap).trans_eq
  have eq : Fintype.card (Chart n) = 6*n := by simp [Chart]; ring
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,eq,price]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSilentCap
