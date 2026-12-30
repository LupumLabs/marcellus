import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRestore

/-! # Isolated equilibria off the span for arbitrary four or five sites

This counts all isolated roots off the affine span of the listed
positions. It imposes no assumptions on strengths or positions, nor
any regularity hypothesis on the equilibria. For any positive number
of labels the same upper bound transfers from the case where every
charge is active and no three labels are collinear.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBound

open Electrostatics Set Filter Topology AffineSubspace BranchCircleGeneric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def outer (p : Fin n → Space) (q : Fin n → ℝ) :=
  Challenge.outside q p ∩ isolatedLocus p q

theorem regularize [NeZero n] (ne : (outer p q).Nonempty) :
    ∃ᶠ r in 𝓝 q, (∑ i, r i) ≠ 0 ∧
      (∀ z, Equilibrium p r z → Nondegenerate p r z) ∧
      ∃ y : outer p q → Space, Function.Injective y ∧ range y ⊆ Challenge.outside r p := by
  have off (x) (h : x ∈ outer p q) : x ∉ affineSpan ℝ (range p) := h.1.2.1
  have nc : ¬Collinear ℝ (range p) := by
    obtain ⟨x,hx⟩ := ne
    exact fun line => off x hx (Axial.isolated_on_span line hx.2)
  let D := (affineSpan ℝ (range p) : Set Space)ᶜ
  have near : ∀ x ∈ outer p q, D ∈ 𝓝 x :=
    fun x h => (affineSpan ℝ (range p)).closed_of_finiteDimensional.isOpen_compl.mem_nhds
      (off x h)
  apply (BranchCircleRestore.perturb nc ne inter_subset_right near).mono
  rintro r ⟨_,total,reg,y,inj,hit⟩
  refine ⟨total,reg,y,inj,?_⟩
  rw [Challenge.outside_eq]
  exact range_subset_iff.mpr fun a => ⟨(hit a).2.1,(hit a).1⟩

theorem general [NeZero n] {m : ℕ∞}
    (h : ∀ (z : Fin n → Space) (r : Fin n → ℝ), (∀ i, r i ≠ 0) →
      (∀ i j k, Good z i j k) → (outer z r).encard ≤ m)
    (p : Fin n → Space) (q : Fin n → ℝ) : (outer p q).encard ≤ m := by
  rcases eq_empty_or_nonempty (outer p q) with empty|ne
  · simp [empty]
  obtain ⟨r,_,reg,y,inj,sub⟩ := (regularize ne).exists
  apply inj.encard_range.trans
  exact BranchCircleSmall.transfer h sub (fun x hx => reg x (Challenge.mem_iff.mp (sub hx).1))

theorem four (p : Fin 4 → Space) (q : Fin 4 → ℝ) : (outer p q).encard ≤ 2 :=
  general (fun _ _ nz _ => BranchCircleOutside.four nz) p q

theorem five (p : Fin 5 → Space) (q : Fin 5 → ℝ) : (outer p q).encard ≤ 8 :=
  general (fun _ _ nz good => BranchCircleOutside.five nz good) p q

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleBound
