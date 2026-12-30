import Max.Hypotheses.PolyMax.ComplexDegree.Geometry.Reality

/-! # Exact support and nonvanishing of the normalized weights -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {j : Fin n} {x : V} {w : Fin n → ℂ}

namespace Contact

private theorem imag (h : Contact p j s x w) {k : Fin n} (hk : quad x (p k) = 0) :
    distRow p s (fun i => (w i).im) k = (quad x (p j)).im := by
  rw [← row_im, h.row_at hk, Complex.sub_im, Complex.ofReal_im, sub_zero]

/-- A further contact in the two-label case would put its site on the
diameter sphere of the two active sites. -/
theorem pair_clear (h : Contact p j s x w) (gp : General p)
    (weak : j ∉ s) (card : s.card = 2) {k} (hk : k ∉ s) : quad x (p k) ≠ 0 := by
  intro null
  have nz := h.nonreal gp weak card.ge (by omega)
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  have ha := h.imag (h.null a (by simp))
  have hb := h.imag (h.null b (by simp))
  have hc := h.imag null
  simp only [distRow, Finset.sum_pair ab, sep_self, mul_zero, zero_add, add_zero,
    sep_comm p b a] at ha hb hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  apply gp.oblique a b k ab (Ne.symm hk.1) (Ne.symm hk.2)
  apply mul_left_cancel₀ nz
  linear_combination sep p a b * hc - sep p a k * hb - sep p b k * ha

theorem clear (h : Contact p j s x w) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) {k} (hk : k ∉ s) : quad x (p k) ≠ 0 := by
  intro null
  have b := gp.null_card (s := insert k s) (x := x) fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | mem
    · exact null
    · exact h.null i mem
  rw [Finset.card_insert_of_notMem hk] at b
  exact h.pair_clear gp weak (by omega) hk null

theorem nz (h : Contact p j s x w) (gp : General p)
    (weak : j ∉ s) (lo : 2 ≤ s.card) (i) (hi : i ∈ s) : w i ≠ 0 := by
  intro zero
  have hs := gp.null_card h.null
  have smaller : Contact p j (s.erase i) x w := by
    refine ⟨fun k hk => h.null k (Finset.mem_of_mem_erase hk), ?_⟩
    have b := h.balance
    rw [← Finset.add_sum_erase s (fun k => w k • arm p x k) hi, zero,
      zero_smul, zero_add] at b
    exact b
  have size := Finset.card_erase_of_mem hi
  by_cases many : 2 ≤ (s.erase i).card
  · exact smaller.clear gp (fun h => weak (Finset.mem_of_mem_erase h))
      many (Finset.notMem_erase _ _) (h.null i hi)
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (show (s.erase i).card = 1 by omega)
  rw [hk] at smaller
  have e := smaller.imag (smaller.null k (by simp))
  apply h.nonreal gp weak lo hs
  simpa [distRow] using e.symm

end Contact

end
end Max.Hypotheses.PolyMax.ComplexDegree
