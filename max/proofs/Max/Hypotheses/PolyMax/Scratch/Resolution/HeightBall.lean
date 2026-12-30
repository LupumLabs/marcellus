import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightQuantile
import Max.Hypotheses.PolyMax.Conditioned.Directional.BlockCount

/-! # Gain per octave for roots clustered about one point

A site-free ball with centre c gives a directional block with empty
inside set. A root x other than c pays for all the octaves between
its distance to c and the closest site to c, with a sixteen-bit margin.
The derivative cutoff may grow individually with this number of octaves.
The count uses one common approximant across all these scales.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBall

open Electrostatics Conditioned WeakSite Directional

set_option autoImplicit false
noncomputable section

variable {n k g d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y c : Space} {r : ℝ}

theorem local_bound (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (pos : 0 < r)
    (clear : ∀ i, r ≤ dist x (p i)) (near : dist x y ≤ r/64) :
    ‖field p q y‖ ≤ slope p q x * r := by
  have rem := field_remainder (q := q) pos clear (x := x) (y := y) (by linarith)
  rw [root.2, sub_zero, fderiv_field root.1] at rem
  have fac : 512 * (dist x y / r) ≤ 8 := by
    rw [← mul_div_assoc, div_le_iff₀ pos]
    linarith
  have sp := slope_pos live root.1
  have err := rem.trans (mul_le_mul_of_nonneg_left fac (by positivity))
  have le := jacobian_bound q root.1 (y-x)
  rw [← dist_eq_norm, dist_comm y x] at le
  have tri := norm_le_norm_sub_add (field p q y) (jacobian p q x (y-x))
  linarith only [tri, err, le, mul_le_mul_of_nonneg_left near sp.le, mul_pos sp pos]

theorem projected (live : ∃ i, q i ≠ 0) (resolved : SlopeResolved p q k x) (pos : 0 < r)
    (clear : ∀ i, r ≤ dist x (p i)) : Test p q x r 0 k := by
  have h := resolved.nondegenerate live
  refine ⟨h, pos, fun i => by linarith [clear i], Nat.zero_le _, ?_⟩
  intro b y near
  have small : dist x y ≤ r/64 := by rw [dist_comm]; norm_num at near; exact near
  obtain ⟨v,eq⟩ := h.2.2 (field p q y)
  have low := resolved.gain v
  rw [eq] at low
  have high := local_bound live h.1 pos clear small
  have small' : ‖v‖ ≤ (2:ℝ)^k * r := by
    apply le_of_mul_le_mul_left _ (slope_pos live h.1.1)
    exact low.trans ((mul_le_mul_of_nonneg_left high (by positivity)).trans_eq (by ring))
  rw [← eq, ← Real.norm_eq_abs]
  exact ((b.comp (fderiv ℝ (field p q) x)).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_left small' (norm_nonneg _)).trans_eq (by ring))

def deep (p : Fin n → Space) (c x : Space) (g : ℕ) : Prop :=
  ∀ i, (2:ℝ)^(g+16) * dist x c ≤ dist c (p i)

def block (n : ℕ) (c : Space) : Block n := ⟨c, ∅⟩

theorem covers (live : ∃ i, q i ≠ 0) (resolved : SlopeResolved p q k x)
    (ne : x ≠ c) (inside : deep p c x g) (price : k ≤ d*(g+1)) :
    (block n c).Covers p q d x := by
  have pos := dist_pos.mpr ne
  have gap : (block n c).Gap p (dist x c) (g+14) := by
    refine ⟨pos, fun i hi => (Finset.notMem_empty i hi).elim, fun i _ => ?_⟩
    change 4 * (2^(g+14) * dist x c) ≤ dist c (p i)
    have e := inside i
    rw [show g+16 = g+14+2 by omega, pow_add _ _ 2] at e
    linarith
  have clear (i : Fin n) : dist x c ≤ dist x (p i) := by
    have big := inside i
    have two := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ g+16)
    rw [pow_one] at two
    have tri := dist_triangle c x (p i)
    rw [dist_comm c x] at tri
    linarith [mul_le_mul_of_nonneg_right two pos.le]
  exact ⟨_, 0, k, g, projected live resolved pos clear, gap, rfl, by simpa [cost] using price⟩

theorem count (live : ∃ i, q i ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, x = c ∨
      ∃ g k, deep p c x g ∧ SlopeResolved p q k x ∧ k ≤ d*(g+1)) :
    T.card ≤ Directional.budget n d + 1 := by
  classical
  have bound : (T.erase c).card ≤ Directional.budget n d := by
    apply Block.count (s := block n c) (p := p) (q := q)
    intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, _, inside, resolved, price⟩ := (good x mem).resolve_left ne
    exact covers live resolved ne inside price
  have le := Finset.card_le_card (show T ⊆ insert c (T.erase c) from fun x hx =>
    Finset.mem_insert.mpr ((em (x = c)).elim Or.inl fun h => .inr (Finset.mem_erase.mpr ⟨h,hx⟩)))
  exact le.trans ((Finset.card_insert_le ..).trans (Nat.add_le_add_right bound _))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBall
