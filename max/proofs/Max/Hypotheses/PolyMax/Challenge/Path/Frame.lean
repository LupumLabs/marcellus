import Max.Hypotheses.PolyMax.Challenge.Path.Basic
import Max.Hypotheses.PolyMax.Challenge.Position

/-! # Open maximal-rank conditions for the path

Use the whole family for small supports and any one independent
tetrahedron for large supports. Only that frame has to persist.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space}

def Frame (p : Fin n → Space) : Prop :=
  (∃ e : Fin 4 ↪ Fin n, AffineIndependent ℝ (p ∘ e)) ∨ AffineIndependent ℝ p

theorem Frame.span (h : Frame p) :
    affineSpan ℝ (range p) = ⊤ ∨ AffineIndependent ℝ p := by
  refine h.imp ?_ id
  rintro ⟨e,hi⟩
  have full := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Space])
  exact top_unique (full ▸ affineSpan_mono ℝ (range_comp_subset_range _ _))

theorem Frame.openAt (h : Frame p) : ∀ᶠ a in 𝓝 p, Frame a := by
  rcases h with ⟨e,hi⟩ | hi
  · have cont : Continuous (fun a : Fin n → Space => a ∘ e) :=
      continuous_pi fun i => continuous_apply (e i)
    filter_upwards [(cont.tendsto p).eventually (isOpen_setOf_affineIndependent.mem_nhds hi)]
      with a ha
    exact Or.inl ⟨e,ha⟩
  filter_upwards [isOpen_setOf_affineIndependent.mem_nhds hi] with a ha
  exact Or.inr ha

theorem frequently_frame (p : Fin n → Space) : ∃ᶠ a in 𝓝 p, Frame a := by
  apply (GeneralPosition.frequently_independent p).mono
  intro a h
  rcases le_total 4 n with hi|lo
  · exact Or.inl ⟨Fin.castLEEmb hi,h (by simp) _⟩
  exact Or.inr (h (ι := Fin n) (by simpa) (Function.Embedding.refl _))

end
end Max.Hypotheses.PolyMax.Challenge.Path
