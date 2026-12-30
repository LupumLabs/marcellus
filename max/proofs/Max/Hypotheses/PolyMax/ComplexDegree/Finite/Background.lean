import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Basic
import Max.Hypotheses.PolyMax.ComplexDegree.Site.Basic

/-! # Limits of the background force at a site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Flow

variable {n : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}
  {u : Ultrafilter ℂ} {z : ℂ → Lift.Point n}
  {i : Fin n} {A : V}

/-- The contribution from all labels other than the site being tested. -/
def background (p : Fin n → Space) (j : Fin n) (a : Fin n → ℂ)
    (z : ℂ → Lift.Point n) (i : Fin n) (t : ℂ) :=
  ∑ k ∈ Finset.univ.erase i, weights j a z t k • arm p (pos (z t)) k

theorem site_other (hp : Function.Injective p) {k : Fin n} (ne : k ≠ i) :
    quad (embed (p i)) (p k) ≠ 0 := by
  rw [quad_eq]
  exact Site.square_ne hp ne

theorem background_limit (h : Flow p j a u z) (hp : Function.Injective p)
    (hx : Tendsto (fun t => pos (z t)) u (𝓝 (embed (p i)))) :
    ∃ A : V, Tendsto (background p j a z i) u (𝓝 A) ∧ (i ≠ j → square A ≠ 0) := by
  let I := Finset.univ.erase i
  have regular (k) (hk : k ∈ I) := h.regular_radius hx (site_other hp (Finset.mem_erase.mp hk).1)
  choose! v nz lim using regular
  let f (k : Fin n) := ((if k = j then 1 else 0) * v k ^ 3) • Site.vector p i k
  refine ⟨∑ k ∈ I, f k, ?_, ?_⟩
  · exact tendsto_finsetSum I fun k hk =>
      ((h.strength_limit k).mul ((lim k hk).pow 3)).smul (hx.sub_const (embed (p k)))
  intro ne
  have hj : j ∈ I := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  rw [Finset.sum_eq_single_of_mem j hj (fun k _ nk => by simp [f,nk])]
  simp only [f, if_true, one_mul, square_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (nz j hj))) (Site.square_ne hp ne.symm)

theorem isolate (h : Flow p j a u z) (i : Fin n) :
    ∀ᶠ t in u, weights j a z t i • arm p (pos (z t)) i = -background p j a z i t := by
  filter_upwards [h.balance] with t ht
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem fourth (h : Flow p j a u z) (i : Fin n) :
    ∀ᶠ t in u, square (background p j a z i t) =
      strengths j a t i ^ 2 * invDist (z t) i ^ 4 := by
  filter_upwards [h.isolate i,h.aux i] with t hi hr
  have eq := congrArg square hi
  rw [square_smul, arm, ← quad_eq,
    show square (-background p j a z i t) = square (background p j a z i t) by
      simp [square]] at eq
  rw [← eq, weights, mul_pow, mul_assoc,
    show (invDist (z t) i ^ 3) ^ 2 = invDist (z t) i ^ 4 * invDist (z t) i ^ 2 by ring,
    mul_assoc, hr, mul_one]

theorem weak_site (h : Flow p j a u z) (hx : Tendsto (fun t => pos (z t)) u
    (𝓝 (embed (p i)))) (hb : Tendsto (background p j a z i) u (𝓝 A)) : i ≠ j := by
  rintro rfl
  have sq := lim_quad hx (p i)
  rw [quad_eq, sub_self, show square 0 = 0 by simp [square]] at sq
  have eq : square A * (0 : ℂ) ^ 2 = (if i = i then (1 : ℂ) else 0) ^ 2 := by
    apply tendsto_nhds_unique_of_eventuallyEq ((lim_square hb).mul (sq.pow 2))
      ((h.strength_limit i).pow 2)
    filter_upwards [h.fourth i,h.aux i] with t ht aux
    rw [ht, mul_assoc, show invDist (z t) i ^ 4 = (invDist (z t) i ^ 2)^2 by ring,
      ← mul_pow, aux, one_pow, mul_one]
  norm_num at eq

end Flow

end
end Max.Hypotheses.PolyMax.ComplexDegree
