import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedDrift

/-! # Fixed lengths for all transported clusters

A plan fixes seven lengths per ordered pair of sites, irrespective of
the number of transports or the number of scales between their endpoints.
The nearest site, threshold and comparison mode may vary at every point.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedSlots

open Electrostatics RaySignedPlan RaySignedOrders RayCrossover RayLengths Finset RayAtlas
open RayDipoleMenu (Slot pair tags)
open RayDipoleOrders (order)
open RaySplit (Layout)
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {ι : Type} {n l : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Plan n l}
  {x : Space} {M B : ℝ} {i j : Fin n} {L : Fin n → ι → ℝ}

def lengths (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l)
    (i : Fin n) (u : Slot n) :=
  if u.2 = 0 then dist (p i) (p u.1) else
    RayPowers.cross order (envelope p q T (p i) (group p i u.1)) (pair u.2).1 (pair u.2).2

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (T : Plan n l) (i : Fin n) (u : Slot n) :
    0 ≤ lengths p q T i u := by
  unfold lengths
  split
  · exact dist_nonneg
  exact cut_nonneg _ (RaySignedOrders.nonneg ..) (RaySignedOrders.nonneg ..)

theorem at_most_one {r d : ℝ} (rp : 0 < r) : tail r d ≤ 1 := by
  rcases le_total d r with lo|lo
  · exact (min_le_right ..).trans ((div_le_one rp).mpr lo)
  exact (min_le_left ..).trans ((div_le_one (rp.trans_le lo)).mpr lo)

theorem fits (h : Layout p x (p i) (group p i j))
    (b : Budget p q T x (p i) (group p i j) M) (hf : ‖field p (add q T) x‖ ≤ M) :
    RayGaugeArea.Fits p (add q T) (lengths p q T) x M := by
  let f (u : Slot n) := tail (dist x (p i)) (lengths p q T i u)
  obtain ⟨u,_,best⟩ := exists_max_image univ f ⟨(i,0),mem_univ _⟩
  have cuts (a b : Fin 4) (sm : order a < order b) :
      tail (dist x (p i)) (RayPowers.cross order
        (envelope p q T (p i) (group p i j)) a b) ≤ f u := by
    obtain ⟨k,hk,eq⟩ := tags a b sm
    have le := best (j,k) (mem_univ _)
    change tail _ (lengths p q T i (j,k)) ≤ _ at le
    simpa only [lengths,hk,if_false,eq] using le
  have all (l : Fin n) : tail (dist x (p i)) (dist (p i) (p l)) ≤ f u :=
    best (l,0) (mem_univ _)
  have ep := RayCrossover.nonneg h.pos.le (nonneg p q T i u)
  have one := at_most_one (d := lengths p q T i u) h.pos
  obtain ⟨k,low⟩ := RaySignedDrift.pay h b hf ep all cuts
  refine ⟨i,u,k,nonneg ..,low,fun v small => ?_⟩
  linarith only [RaySignedDrift.side h b ep one all small,(norm_nonneg _).trans hf]

variable [NeZero n] [Fintype ι] [Nonempty ι]

theorem paid (d : x ∈ Domain p (add q T))
    (inc : ∀ i a, ∃ v, L i v = RaySignedMenu.adjust (lengths p q T i a))
    (h : Layout p x (p i) (group p i j)) (one : 1 ≤ B)
    (b : Budget p q T x (p i) (group p i j) (B * ‖field p (add q T) x‖)) :
    (ENNReal.ofReal B ^ 2)⁻¹ ≤ RaySignedFee.weight p (add q T) L x :=
  RaySignedMenu.benefit d inc one (fits h b
    (le_mul_of_one_le_left (norm_nonneg _) one))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedSlots
