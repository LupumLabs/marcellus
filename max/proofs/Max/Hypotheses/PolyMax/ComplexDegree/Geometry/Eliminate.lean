import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Support
import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Quadratic

/-! # Solving the normalized contact equations -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)} {j : Fin n}

private theorem principal (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    {f : Fin n → ℝ} (hf : ∀ i ∈ s, distRow p s f i = 1) : ∑ i ∈ s, f i ≠ 0 := by
  intro z
  have van := gp.constant (by omega) z hf
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have e : distRow p s f i = 0 := Finset.sum_eq_zero fun k hk => by rw [van k hk, zero_mul]
  exact one_ne_zero ((hf i hi).symm.trans e)

private theorem substitution (gp : General p) (lo : 2 ≤ s.card) (hs : s.card ≤ 3)
    {f g : Fin n → ℝ} (hf : ∀ i ∈ s, distRow p s f i = 1)
    (hg : ∀ i ∈ s, distRow p s g i = sep p j i) (z : ℂ) :
    (∃ w, Candidate p j s z w) ↔
      ((∑ i ∈ s, f i : ℝ) : ℂ) * z ^ 2 +
        ((2 - (∑ i ∈ s, g i) - distRow p s f j : ℝ) : ℂ) * z +
        distRow p s g j = 0 := by
  let v (i : Fin n) := z * f i - g i
  have rows (i : Fin n) (hi : i ∈ s) : row p s v i = z - sep p j i := by
    unfold v
    rw [row_affine, hf i hi, hg i hi, Complex.ofReal_one, mul_one]
  have sum : ∑ i ∈ s, v i = z * (∑ i ∈ s, f i : ℝ) - (∑ i ∈ s, g i : ℝ) := by
    simp [v, Finset.sum_sub_distrib, Finset.mul_sum]
  have rj := row_affine p s f g z j
  change row p s v j = _ at rj
  constructor
  · rintro ⟨w,h⟩
    have eq := gp.row_eq lo (by omega) (f := w) (g := v) fun i hi =>
      (h.eqs i hi).trans (rows i hi).symm
    have rwj : row p s w j = row p s v j :=
      Finset.sum_congr rfl fun i hi => by rw [eq i hi]
    have e := h.last
    rw [rwj, Finset.sum_congr rfl eq, rj, sum] at e
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_ofNat]
    linear_combination -e
  · intro h
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_ofNat] at h
    refine ⟨v, rows, ?_⟩
    rw [rj, sum]
    linear_combination -h

/-- Exactly two possible squared distances from the anchor. -/
theorem General.candidates (gp : General p) (weak : j ∉ s)
    (lo : 2 ≤ s.card) (hs : s.card ≤ 3) :
    ∃ S : Finset ℂ, S.card = 2 ∧ ∀ R, R ∈ S ↔ ∃ w, Candidate p j s R w := by
  obtain ⟨f, hf⟩ := gp.solve lo (by omega) (fun _ => 1)
  obtain ⟨g, hg⟩ := gp.solve lo (by omega) (sep p j)
  have eq := substitution gp lo hs hf hg
  obtain ⟨S,card,sub⟩ := quadratic (principal gp lo hs hf)
    (b := 2 - (∑ i ∈ s, g i) - distRow p s f j) (c := distRow p s g j) (by
      intro z hz
      obtain ⟨w, hw⟩ := (eq z).mpr hz
      exact hw.nonreal gp weak lo hs)
  exact ⟨S,card,fun z => (sub z).trans (eq z).symm⟩

/-- Each allowed weak support has two distinct positions. Each one
determines all normalized weights on the support. -/
theorem General.contacts (gp : General p) (weak : j ∉ s)
    (lo : 2 ≤ s.card) (hs : s.card ≤ 3) :
    ∃ T : Finset V, T.card = 2 ∧ ∀ x, x ∈ T ↔ ∃ w, Contact p j s x w := by
  classical
  obtain ⟨S,card,mem⟩ := gp.candidates weak lo hs
  have all (z : S) : ∃ x w, Contact p j s x w ∧ quad x (p j) = z := by
    obtain ⟨w,h⟩ := (mem z).mp z.property
    obtain ⟨x,hx,e⟩ := h.reconstruct gp weak hs
    exact ⟨x,w,hx,e⟩
  choose X W spec using all
  have inj : Function.Injective X := by
    intro z z' e
    apply Subtype.ext
    rw [← (spec z).2, ← (spec z').2, e]
  refine ⟨S.attach.image X, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_attach, card]
  intro x
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨W z,(spec z).1⟩
  · rintro ⟨w,h⟩
    let z : S := ⟨quad x (p j), (mem _).mpr ⟨w, h.candidate⟩⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _,
      (spec z).1.point_unique gp weak lo hs h (spec z).2⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree
