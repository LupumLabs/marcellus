import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Additive
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Leading

/-! # A positive-group zero estimate for two additive coordinates

The group operation adds the two rational plane coordinates and multiplies the
positive rational coordinate. A nonzero sparse polynomial cannot vanish on the
entire triple product under the displayed projection bounds. The last test uses
the number of distinct additive projections, so repeated multiplicative fibres
cannot inflate it. No ordering of the monomial support or normalization of its
least exponent is needed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.PositiveGroup

open MvPolynomial ThreeLogZeroAndDeterminantHypotheses Filtration Triangle
open Interpolate Translation Orbit Leading

set_option autoImplicit false
noncomputable section

abbrev Site := Point × ℚ

def combine (a b : Site) : Site := (a.1 + b.1, a.2 * b.2)

def positive (s : Finset Site) : Prop := ∀ a ∈ s, 0 < a.2

def additive (s : Finset Site) : Finset Point := s.image Prod.fst

def multiplicative (s : Finset Site) : Finset ℚ := s.image Prod.snd

variable {r K L : ℕ} {Q : Fin r → Plane} {k : Fin r → ℕ} {s t u : Finset Site}

def value (Q : Fin r → Plane) (k : Fin r → ℕ) (x : Site) : ℚ :=
  ∑ j, atPoint x.1 (Q j) * x.2 ^ k j

theorem nodes (h : r ≤ (multiplicative s).card) :
    ∃ w : Fin r → Site, (∀ i, w i ∈ s) ∧ Function.Injective (fun i => (w i).2) := by
  obtain ⟨e⟩ : Nonempty (Fin r ↪ ↥(multiplicative s)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hs (i : Fin r) : ∃ a ∈ s, a.2 = (e i).val := Finset.mem_image.mp (e i).2
  choose w hw he using hs
  refine ⟨w, hw, ?_⟩
  intro i j h
  exact e.injective (Subtype.ext ((he i).symm.trans (h.trans (he j))))

/-- At a common translated zero the vector of multiplicative powers is nonzero
and annihilated by the evaluated elimination matrix. -/
theorem eliminates (hr : 0 < r) (w : Fin r → Site) (x : Site) (hx : x.2 ≠ 0)
    (hz : ∀ i, value Q k (combine (w i) x) = 0) :
    atPoint x.1 (coeffElimMatrix Q k (fun i => (w i).1) (fun i => (w i).2)).det = 0 := by
  rw [RingHom.map_det]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun j => x.2 ^ k j, fun h => pow_ne_zero _ hx (congrFun h ⟨0, hr⟩), ?_⟩
  ext i
  rw [Pi.zero_apply, ← hz i]
  simp only [Matrix.mulVec, dotProduct, value]
  refine Finset.sum_congr rfl fun j _ => ?_
  change atPoint x.1 (translate2 (w i).1 (Q j) * C ((w i).2 ^ k j)) * x.2 ^ k j =
    atPoint ((w i).1 + x.1) (Q j) * ((w i).2 * x.2) ^ k j
  rw [map_mul, eval_shift, add_comm x.1, mul_pow, mul_assoc]
  simp [atPoint]

/-- Simultaneous vanishing implies the degree-squared bound for this
elimination argument. The second and third sets need only nonzero last coordinates. -/
theorem projection_bound (hr : 0 < r) (hq : ∀ j, Q j ≠ 0) (hk : Function.Injective k)
    (hs : positive s) (ht : ∀ b ∈ t, b.2 ≠ 0) (hu : ∀ c ∈ u, c.2 ≠ 0)
    (hn : r ≤ (multiplicative s).card) (hw : Wide (additive t) (degreeSum Q))
    (hz : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, value Q k (combine a (combine b c)) = 0) :
    (additive u).card ≤ (degreeSum Q) ^ 2 := by
  obtain ⟨w, mem, inj⟩ := nodes hn
  obtain ⟨nz, deg⟩ := det_degree hq hk (fun i => (w i).1) inj (fun i => hs _ (mem i))
  rw [← deg] at hw ⊢
  refine Additive.bound nz hw ?_
  intro x hx y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
  exact eliminates hr w (combine b c) (mul_ne_zero (ht b hb) (hu c hc))
    (fun i => hz _ (mem i) b hb c hc)

/-- Positive rational group theorem with the actual total degree of the determinant. -/
theorem nonvanishing (hr : 0 < r) (hq : ∀ j, Q j ≠ 0) (hk : Function.Injective k)
    (hs : positive s) (ht : positive t) (hu : positive u)
    (hn : r ≤ (multiplicative s).card) (hw : Wide (additive t) (degreeSum Q))
    (hb : (degreeSum Q) ^ 2 < (additive u).card) :
    ∃ a ∈ s, ∃ b ∈ t, ∃ c ∈ u, value Q k (combine a (combine b c)) ≠ 0 := by
  by_contra! bad
  exact hb.not_ge (projection_bound hr hq hk hs (fun b h => (ht b h).ne')
    (fun c h => (hu c h).ne') hn hw bad)

/-- Under the strict bidegree bounds the last projection threshold is L²(K−1)². -/
theorem box (hr : 0 < r) (hq : ∀ j, Q j ≠ 0) (hk : Function.Injective k)
    (dQ : ∀ j, (Q j).totalDegree < K) (dk : ∀ j, k j < L)
    (hs : positive s) (ht : positive t) (hu : positive u)
    (hn : L ≤ (multiplicative s).card) (hw : Wide (additive t) (L * (K - 1)))
    (hb : L ^ 2 * (K - 1) ^ 2 < (additive u).card) :
    ∃ a ∈ s, ∃ b ∈ t, ∃ c ∈ u, value Q k (combine a (combine b c)) ≠ 0 := by
  have sub : Finset.univ.image k ⊆ Finset.range L := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (dk i)
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hk, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at le
  have bound := degree_bound dQ le
  rw [← mul_pow] at hb
  exact nonvanishing hr hq hk hs ht hu (le.trans hn) (Additive.wide_mono hw bound)
    ((Nat.pow_le_pow_left bound 2).trans_lt hb)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.PositiveGroup
