import Navier.CyclicTail.Scan
import Navier.CyclicTail.Edge

/-! Transfer the nonnegative octant scan to each directed edge of the full lattice. -/

namespace Navier.CyclicTail

set_option autoImplicit false

private def Spectral (a b R Z p : ℝ) : Prop :=
  let c := 2 * a * b * p / 30000
  let t := (a * b + 1) * R + (a ^ 3 + b ^ 3) * Z
  t ≤ 2 * a * b * c ^ 2 ∧ t * c ^ 2 ≤ a * b * c ^ 4 + (R + a * b * Z) ^ 2

private theorem rescale (a b r z p : ℕ)
    (h : let ab := a * b
         let trace := (ab + 1) * r * r + (a * a * a + b * b * b) * z * z
         let minor := r * r + ab * z * z
         let scaled := 2 * ab * p
         let lam := scaled * scaled
         trace * 900000000 ≤ 2 * ab * lam ∧
         trace * 900000000 * lam ≤ ab * lam * lam + minor * minor * 900000000 * 900000000) :
    Spectral a b ((r : ℝ) ^ 2) ((z : ℝ) ^ 2) p := by
  have ht := (Nat.cast_le (α := ℝ)).mpr h.1
  have hd := (Nat.cast_le (α := ℝ)).mpr h.2
  push_cast at ht hd
  unfold Spectral
  dsimp only
  exact ⟨by linarith only [ht], by linarith only [hd]⟩

private theorem abs_sq (x : ℤ) : (x.natAbs : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem transverse_coords (k : Wave) (j : Fin 3) (s : Bool) :
    neighbor k j s (j + 1) = k (j + 1) ∧ neighbor k j s (j + 2) = k (j + 2) :=
  ⟨if_neg ((by decide : ∀ i : Fin 3, i + 1 ≠ i) j),
   if_neg ((by decide : ∀ i : Fin 3, i + 2 ≠ i) j)⟩

private theorem reflected (k : Wave) (j : Fin 3) (s : Bool) (p : ℕ)
    (h : Fits (k j).natAbs (neighbor k j s j).natAbs (k (j+1)).natAbs (k (j+2)).natAbs p) :
    Spectral (weight k) (weight (neighbor k j s))
      ((((k j + neighbor k j s j) * k (j+1) : ℤ) : ℝ) ^ 2) ((k (j+2) : ℝ) ^ 2) p := by
  let x := (k j).natAbs
  let w := (neighbor k j s j).natAbs
  let y := (k (j + 1)).natAbs
  let z := (k (j + 2)).natAbs
  have hs := rescale (x*x + (y*y + z*z)) (w*w + (y*y + z*z)) ((x+w)*y) z p h
  have hr : x + w = (k j + neighbor k j s j).natAbs := by
    simp only [x, w, neighbor, if_true]
    cases s <;> simp only [sign] <;> omega
  rw [hr, ← Int.natAbs_mul (k j + neighbor k j s j) (k (j+1))] at hs
  simp only [x, y, w, z, Nat.cast_add, Nat.cast_mul] at hs
  simp only [← sq, abs_sq] at hs
  rw [weight_cyclic k j, weight_cyclic (neighbor k j s) j, (transverse_coords k j s).1,
    (transverse_coords k j s).2]
  exact hs

def EdgeBound (k : Wave) (j : Fin 3) (s : Bool) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ u v, transverse k u → transverse (neighbor k j s) v →
    |(edge k j s u v + edge (neighbor k j s) j (!s) v u) / 2| ≤ c * ‖u‖ * ‖v‖

private theorem tail_coord (k : Wave) (j : Fin 3) (hk : tail k)
    (hy : (k (j+1)).natAbs < 3) (hz : (k (j+2)).natAbs < 3) : 3 ≤ (k j).natAbs := by
  obtain ⟨i, hi⟩ := hk
  rcases (by decide : ∀ i j : Fin 3, i = j ∨ i = j+1 ∨ i = j+2) i j with rfl | rfl | rfl <;>
    omega

theorem covered (k : Wave) (j : Fin 3) (s : Bool) (p : ℕ)
    (h : Covers (k j).natAbs (neighbor k j s j).natAbs (k (j+1)).natAbs (k (j+2)).natAbs p) :
    EdgeBound k j s (p / 10000) := by
  refine ⟨by positivity, ?_⟩
  intro u v hu hv
  by_cases inside : tail k ∧ tail (neighbor k j s)
  · obtain ⟨hk, hl⟩ := inside
    rcases h with ⟨hor, hy, hz⟩ | hf
    · have hx := tail_coord k j hk hy hz
      have hw := tail_coord _ j hl ((transverse_coords k j s).1.symm ▸ hy)
        ((transverse_coords k j s).2.symm ▸ hz)
      omega
    have hs := reflected k j s p hf
    have ha : 0 < (weight k : ℝ) := by exact_mod_cast (show 0 < weight k by linarith [tail_weight hk])
    have hb : 0 < (weight (neighbor k j s) : ℝ) := by
      exact_mod_cast (show 0 < weight (neighbor k j s) by linarith [tail_weight hl])
    let c := 2 * (weight k : ℝ) * (weight (neighbor k j s) : ℝ) * p / 30000
    have scale : 3 * c / (2 * (weight k : ℝ) * (weight (neighbor k j s) : ℝ)) = p / 10000 := by
      unfold c
      field_simp
      ring
    rw [← scale]
    exact signed_edge k j s u v hu hv hk hl c (by unfold c; positivity) hs.1 hs.2
  · have rev : ¬(tail (neighbor k j s) ∧ tail k) := mt And.symm inside
    simp only [edge, neighbor_reverse, if_neg inside, if_neg rev, add_zero, zero_div, abs_zero]
    positivity

theorem orientation (k : Wave) (j : Fin 3) :
    ∃ s, (neighbor k j s j).natAbs = inward (k j).natAbs ∧
      (neighbor k j (!s) j).natAbs = (k j).natAbs + 1 := by
  by_cases h : 0 ≤ k j
  · refine ⟨true, ?_⟩
    simp [neighbor, sign, inward]
    split_ifs <;> omega
  · refine ⟨false, ?_⟩
    simp [neighbor, sign, inward]
    split_ifs <;> omega

private theorem pair_bounds (k : Wave) (j : Fin 3) (p : ℕ)
    (h : PairBound (k j).natAbs (k (j+1)).natAbs (k (j+2)).natAbs p) :
    ∃ f : Bool → ℝ, (∀ s, EdgeBound k j s (f s)) ∧ ∑ s, f s = p / 10000 := by
  obtain ⟨lo, hi, hlo, hhi, rfl⟩ := h
  obtain ⟨s, hin, hout⟩ := orientation k j
  rw [← hin] at hlo
  rw [← hout] at hhi
  have left := covered k j s lo hlo
  have right := covered k j (!s) hi hhi
  refine ⟨fun t => if t = s then lo / 10000 else hi / 10000, ?_, ?_⟩
  · intro t
    by_cases ht : t = s
    · simpa only [ht, if_true] using left
    · simp only [if_neg ht]
      have opp : t = !s := (by decide : ∀ a b : Bool, a ≠ b → a = !b) t s ht
      rw [opp]
      exact right
  · cases s <;> simp [add_div, add_comm]

theorem row_bounds (k : Wave) (budget : ℕ)
    (h : RowBound (k 0).natAbs (k 1).natAbs (k 2).natAbs budget) :
    ∃ f : Fin 3 → Bool → ℝ, (∀ j s, EdgeBound k j s (f j s)) ∧
      ∑ j, ∑ s, f j s ≤ budget / 10000 := by
  obtain ⟨p, q, r, hp, hq, hr, hs⟩ := h
  obtain ⟨a, ha, sa⟩ := pair_bounds k 0 p hp
  obtain ⟨b, hb, sb⟩ := pair_bounds k 1 q hq
  obtain ⟨c, hc, sc⟩ := pair_bounds k 2 r hr
  refine ⟨![a, b, c], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  · change ∑ j, ∑ s, (![a, b, c] : Fin 3 → Bool → ℝ) j s ≤ _
    rw [Fin.sum_univ_three]
    change (∑ s, a s) + (∑ s, b s) + (∑ s, c s) ≤ _
    rw [sa, sb, sc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hs) (by norm_num)

end Navier.CyclicTail
