import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetLive
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMenu
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPay
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetSelect

/-! # Selecting a usable radius from the first n signed coefficients

The outer test radius is the clearance divided by 768nD. If m wins
there and the centre is an equilibrium, one order k between 1 and m
dominates at an explicitly bounded radius. A real transverse test
priced at most D for this one order gives a shared chart. No price
test is imposed on any other order in this implication.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPick

open Electrostatics BranchJetMeasure BranchJetSelect BranchJetExpansion BranchJetMenu
open BranchJetPrimitive BranchJetFit
open SplitScale (gap gap_pos)

set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {D t r : ℝ}

def outer (p : Fin n → Space) (c : Space) (D : ℝ) := gap p c / (768*n*D)

theorem positive (off : ∀ i, c ≠ p i) (dp : 0 < D) : 0 < outer p c D := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have := gap_pos off
  unfold outer
  positivity

def Wins (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (D : ℝ) (m : ℕ) : Prop :=
  Best (amp p q c 1) n (outer p c D) m

theorem winner (inj : Function.Injective p) (live : ∃ i, q i ≠ 0)
    (off : ∀ i, c ≠ p i) (dp : 0 < D) : ∃ m, Wins p q c D m :=
  BranchJetSelect.choose (BranchJetLive.exists_order inj live off) (positive off dp)

omit [NeZero n] in
theorem identity (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (tp : 0 < t) (k : ℕ) : amp p q c t k = t^k * amp p q c 1 k := by
  simpa only [mul_one] using BranchJetMeasure.scale p q c 1 tp.le k

structure Picked (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (D : ℝ) (m k : ℕ)
    (r : ℝ) : Prop where
  pos : 0 < r
  upper : 192*r ≤ outer p c D
  lower : outer p c D ≤ (16*D)^(2*m-1)*(192*r)
  order : 0 < k
  limit : k ≤ m
  best : Best (amp p q c 1) n (192*r) k
  large : ∀ j < n, j ≠ k → 16*D * amp p q c (192*r) j ≤ amp p q c (192*r) k

theorem pick (root : Equilibrium p q c) (dp : 1 ≤ D) (w : Wins p q c D m) :
    ∃ k r, Picked p q c D m k r := by
  have zero := start root.2 1
  obtain ⟨u,l,up,le,ge,lk,b,large⟩ := BranchJetSelect.select
    (fun j _ => nonneg p q c 1 j) zero (show 1 ≤ 16*D by linarith)
    (positive root.1 (zero_lt_one.trans_le dp)) w
  refine ⟨l,u/192,by positivity,?_,?_,?_,lk,?_,?_⟩
  · rwa [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0)]
  · rwa [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0)]
  · by_contra! no
    have a := b.pos
    simp [Nat.eq_zero_of_le_zero no,zero] at a
  · rwa [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0)]
  intro j hj ne
  rw [mul_div_cancel₀ _ (by norm_num : (192:ℝ) ≠ 0),identity p q c up,identity p q c up]
  exact large j hj ne

theorem Picked.active (h : Picked p q c D m k r) : 0 < amp p q c 1 k :=
  pos_of_mul_pos_right h.best.pos (pow_nonneg (mul_nonneg (by norm_num) h.pos.le) _)

theorem Picked.small (h : Picked p q c D m k r) (dp : 1 ≤ D) (off : ∀ i, c ≠ p i) :
    384*D * ratio p c r ≤ 1 ∧ 8*n*(192*r) ≤ gap p c := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have dd := zero_lt_one.trans_le dp
  have le := (le_div_iff₀ (by positivity : 0 < 768*n*D)).mp h.upper
  have rp := h.pos
  constructor
  · rw [ratio,← mul_div_assoc,div_le_iff₀ (gap_pos off)]
    linarith only [le]
  have low := mul_le_mul_of_nonneg_left dp (show 0 ≤ 768*n*(192*r) by positivity)
  linarith only [low,le,gap_pos off]

theorem Picked.witness (h : Picked p q c D m k r) (off : ∀ i, c ≠ p i)
    (dp : 1 ≤ D) (price : Priced p q c k D) :
    ∃ F B, Witness p q c r (amp p q c (192*r) k) (8*D)⁻¹ k F (form p q c r k) B := by
  have dd := zero_lt_one.trans_le dp
  have rp := h.pos
  have top (j) (hj : j < n) : amp p q c (192*r) j ≤ amp p q c (192*r) k := by
    simp only [identity p q c (by positivity : 0 < 192*r)]
    exact h.best.upper j hj
  obtain ⟨F,B,pair,cap⟩ := scaled price h.pos
  obtain ⟨small,room⟩ := h.small dp off
  refine ⟨F,B,⟨off,rp,nonneg ..,room,initial off top⟩,by positivity,
    inv_le_one_of_one_le₀ (by linarith),h.best.index,homogeneous ..,gradient off q r h.order,
    pair,BranchJetPay.paid dd (BranchJetResultant.Resolves.nonneg pair) small cap h.large⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPick
