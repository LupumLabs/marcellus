import Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelLimit

/-! # One open region for the original field and every event tube

Choose one connected compact network before making the pair large.
An open product neighborhood then works for both the small-field and
all strict event inequalities. None of these regions counts its own
occupants or bounds the motion of the paths between observations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelRegion

open Electrostatics Challenge Record Set Filter Topology CancelScore CancelSplit Conditioned

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n B : ℕ} {τ : ℝ} {K : Set Space}

def region {n : ℕ} [NeZero n] (τ : ℝ) (B : ℕ) (A : P n) :=
  smallField A.1 A.2 τ ∩ {x | accepts B A x}

theorem stable [NeZero n] {A : P n}
    (compact : IsCompact K) (con : IsPreconnected K) (mem : K.Nonempty)
    (pass : K ⊆ region τ B A) :
    ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ K ⊆ U ∧
      ∀ᶠ C in 𝓝 A, U ⊆ region τ B C := by
  have op : IsOpen {w : P n × Space | w.2 ∈ region τ B w.1} :=
    (isOpen_smallField n τ).inter (opened B n)
  obtain ⟨V,W,v,w,va,kw,sub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := A)) compact op
      (by rintro ⟨C,y⟩ ⟨rfl : C = A,hy⟩; exact pass hy)
  obtain ⟨x,hx⟩ := mem
  refine ⟨connectedComponentIn W x,w.connectedComponentIn,isPreconnected_connectedComponentIn,
    con.subset_connectedComponentIn hx kw,?_⟩
  filter_upwards [v.mem_nhds (va rfl)] with C hc u hu
  exact sub (show (C,u) ∈ V ×ˢ W from ⟨hc,connectedComponentIn_subset _ _ hu⟩)

theorem shared (A : P n) (j : Fin n) (B : ℕ) (pos : 0 < τ)
    (compact : IsCompact K) (con : IsPreconnected K) (mem : K.Nonempty)
    (off : ∀ y ∈ K, ∀ k, y ≠ A.1 k) :
    ∀ᶠ s in atTop, ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧ K ⊆ U ∧
      ∀ᶠ C in 𝓝 (add A j s), U ⊆ region τ B C := by
  have fixed (s) : field (duplicate A.1 j) (split A.2 j s) =
      field (duplicate A.1 j) (split A.2 j 0) :=
    (same ..).trans (same ..).symm
  have low := compact_smallField compact (fun y hy => duplicate_off (off y hy) j)
    fixed ⟨0,split_zero A.2 j⟩ pos
  filter_upwards [low,CancelLimit.uniform A j B compact off] with s a b
  exact stable (A := add A j s) compact con mem (fun y hy => ⟨a hy,b y hy⟩)

theorem far {E : Type*} [Finite E] (p : Fin n → Space) (j : Fin n) (z : E → Space) :
    ∃ w : Space, (∀ k, w ≠ p k) ∧ ∀ e, dist (z e) (p j) / 8 < dist (z e) w := by
  obtain ⟨a,ha⟩ := (finite_range fun i => ‖p i‖).bddAbove
  obtain ⟨b,hb⟩ := (finite_range fun e => ‖z e‖ + dist (z e) (p j) / 8).bddAbove
  obtain ⟨w,hw⟩ := NormedSpace.exists_lt_norm ℝ Space (max a b)
  refine ⟨w,fun k e => ?_,fun e => ?_⟩
  · rw [e] at hw
    exact hw.not_ge ((ha (mem_range_self k)).trans (le_max_left _ _))
  have le : ‖z e‖ + dist (z e) (p j) / 8 < ‖w‖ :=
    (hb (mem_range_self e)).trans_lt ((le_max_right _ _).trans_lt hw)
  rw [dist_comm (z e) w,dist_eq_norm w]
  linarith [norm_sub_norm_le w (z e)]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.CancelRegion
