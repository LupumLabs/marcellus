import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayGaugeArea
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrders

/-! # Seven physical lengths per ordered pair of labels

The six transitions between increasing orders and the distance between
two sites give 672n² fixed affine-ratio probes. The same list works
for every observation, with no summation over intermediate scales.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleMenu

open Electrostatics RaySplit RayLengths RayCrossover RayDipoleOrders RayDipoleBounds Finset
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i j : Fin n} {M : ℝ}

abbrev Slot (n : ℕ) := Fin n × Fin 7

def pair : Fin 7 → Fin 4 × Fin 4 :=
  ![(0,0),(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem tags (a b : Fin 4) :
    order a < order b → ∃ k : Fin 7, k ≠ 0 ∧ pair k = (a,b) := by
  fin_cases a <;> fin_cases b <;> decide

def lengths (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Slot n) :=
  if u.2 = 0 then dist (p i) (p u.1) else
    RayPowers.cross order (envelope p q (p i) (group p i u.1)) (pair u.2).1 (pair u.2).2

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (u : Slot n) :
    0 ≤ lengths p q i u := by
  unfold lengths
  split
  · exact dist_nonneg
  exact cut_nonneg _ (RayDipoleOrders.nonneg ..) (RayDipoleOrders.nonneg ..)

theorem fits (h : Layout p x (p i) (group p i j))
    (b : Budget p q x (p i) (group p i j) M) (hf : ‖field p q x‖ ≤ M) :
    RayGaugeArea.Fits p q (lengths p q) x M := by
  let f (u : Slot n) := tail (dist x (p i)) (lengths p q i u)
  obtain ⟨u,_,best⟩ := exists_max_image univ f ⟨(i,0),mem_univ _⟩
  have cuts (a b : Fin 4) (sm : order a < order b) :
      tail (dist x (p i)) (RayPowers.cross order
        (envelope p q (p i) (group p i j)) a b) ≤ f u := by
    obtain ⟨k,hk,eq⟩ := tags a b sm
    have le := best (j,k) (mem_univ _)
    change tail _ (lengths p q i (j,k)) ≤ _ at le
    simpa only [lengths,hk,if_false,eq] using le
  have all (l : Fin n) : tail (dist x (p i)) (dist (p i) (p l)) ≤ f u :=
    best (l,0) (mem_univ _)
  obtain ⟨k,low⟩ := pay h b hf (RayCrossover.nonneg h.pos.le (nonneg p q i u)) all cuts
  refine ⟨i,u,k,nonneg ..,low,fun v small => ?_⟩
  linarith only [angular h b small,(norm_nonneg _).trans hf]

theorem select (off : x ≠ p i) (near : ∀ l, dist x (p i) ≤ dist x (p l))
    (hf : ‖field p q x‖ ≤ M)
    (ok : ∀ j, Layout p x (p i) (group p i j) → Budget p q x (p i) (group p i j) M) :
    RayGaugeArea.Fits p q (lengths p q) x M := by
  obtain ⟨j,h⟩ := layout off near
  exact fits h (ok j h) hf

def price (n : ℕ) := 2^52 * (672*n^2 * (4*RayLines.cost n))

theorem cast (n : ℕ) : RayGaugeArea.price n (Fintype.card (Slot n)) = price n := by
  simp only [Slot,Fintype.card_prod,Fintype.card_fin,RayGaugeArea.price,price]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleMenu
