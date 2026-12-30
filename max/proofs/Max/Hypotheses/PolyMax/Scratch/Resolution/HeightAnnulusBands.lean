import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentGrid
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCases

/-! # Occupied bands without a minimum site separation

Charge a uniformly short family only for the ratio between its
largest and smallest occupied radii. The local input is an estimate
in boxes around sample points. It can be reused for other derivative
criteria if they give the same local estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBands

open Electrostatics SplitScale HeightMomentBox HeightMomentGrid HeightAnnulusCases
open BranchSpectrum BranchChartPlane LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {n L K k : ℕ} [NeZero n] {p : Fin n → Space}
  {q : Fin n → ℝ} {c x : Space} {S T : Finset Space}

theorem cover (P : ι → Space → Prop) (hit : ∀ x ∈ S, ∃ i, P i x)
    (each : ∀ i, ∀ T ⊆ S, (∀ x ∈ T, P i x) → T.card ≤ k) :
    S.card ≤ Fintype.card ι * k := by
  classical
  let V (i : ι) := S.filter (P i)
  have sub : S ⊆ univ.biUnion V := by
    intro x hx
    obtain ⟨i,hi⟩ := hit x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  have le (i : ι) (_ : i ∈ univ) : (V i).card ≤ k :=
    each i _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)
  exact ((card_le_card sub).trans card_biUnion_le).trans
    ((sum_le_sum le).trans_eq (by rw [sum_const,card_univ,smul_eq_mul]))

def price (K : ℕ) := 4*(K+53)

def grid (L K : ℕ) := 2^(3*(L+25))*price K

def short (L K : ℕ) := (2*depth L+1)*grid L K

def Boxes (p : Fin n → Space) (L K : ℕ) (S : Finset Space) : Prop :=
  ∀ c ∈ S, ∀ T ⊆ S, (∀ x ∈ T, near p c L 2 x) → T.card ≤ price K

theorem Boxes.mono (boxes : Boxes p L K S) (sub : T ⊆ S) : Boxes p L K T :=
  fun c hc U hu => boxes c (sub hc) U (hu.trans sub)

theorem first (live : ∃ i, q i ≠ 0) (roots : ∀ x ∈ S, Equilibrium p q x)
    (strong : ∀ x ∈ S, ¬ Flat p q x L)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) : Boxes p L K S := by
  intro c hc T sub close
  have root := roots c hc
  obtain ⟨e,axis,trans⟩ := (alternative root.1 q L).resolve_left (strong c hc)
  obtain ⟨B,inv⟩ := exists_inverse live root.1 axis trans
  by_contra! many
  obtain ⟨U,inc,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have sm : U.card ≤ 2^(K+53+3) := by
    rw [size,price,pow_add]
    have := Nat.lt_two_pow_self (n := K+53)
    norm_num
    omega
  have bd := HeightMomentBox.count live root inv (fun x hx => roots x (sub (inc hx)))
    (fun x hx => close x (inc hx)) (fun x hx => low x (sub (inc hx))) sm
    (by omega : K+22+(K+53+3) ≤ 2*(K+53))
  unfold price at size
  omega

theorem dyadic (boxes : Boxes p L K S) {R : ℝ} (pos : 0 < R)
    (hit : ∀ x ∈ S, R ≤ gap p x ∧ dist x c < 2*R) : S.card ≤ grid L K := by
  have bd : S.card ≤ Fintype.card (Grid L 2) * price K := by
    apply cover (fun w => box c R w)
    · exact fun x hx => HeightMomentGrid.find L 2 pos (hit x hx).2
    intro w T sub mem
    rcases T.eq_empty_or_nonempty with eq|⟨x,hx⟩
    · simp [eq]
    exact boxes x (sub hx) T sub fun y hy =>
      HeightMomentGrid.close pos (mem x hx) (mem y hy) (hit x (sub hx)).1
  simpa [grid,Grid,← pow_mul,Nat.mul_comm] using bd

theorem choose {R r : ℝ} (pos : 0 < R) (low : R ≤ r) (hi : r ≤ 2^k*R) :
    ∃ j : Fin (k+1), 2^j.val*R ≤ r ∧ r < 2*(2^j.val*R) := by
  induction k with
  | zero => exact ⟨0,by simpa,by simpa using show r < 2*R by norm_num at hi; linarith⟩
  | succ k ih =>
    by_cases lt : r ≤ 2^k*R
    · obtain ⟨j,h⟩ := ih lt
      exact ⟨j.castSucc,h⟩
    by_cases stop : r = 2^(k+1)*R
    · refine ⟨⟨k+1,by omega⟩,stop.ge,?_⟩
      change r < 2*(2^(k+1)*R)
      linarith [show 0 < 2^(k+1)*R by positivity]
    refine ⟨⟨k,by omega⟩,le_of_not_ge lt,?_⟩
    change r < 2*(2^k*R)
    have strict := lt_of_le_of_ne hi stop
    rw [pow_succ] at strict
    linarith

theorem bands (boxes : Boxes p L K S) (same : ∀ x ∈ S, gap p x = dist x c)
    (pos : ∀ x ∈ S, 0 < dist x c)
    (spread : ∀ x ∈ S, ∀ y ∈ S, dist x c ≤ 2^(2*depth L)*dist y c) :
    S.card ≤ short L K := by
  rcases S.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  obtain ⟨a,ha,lo⟩ := exists_min_image S (fun x => dist x c) ne
  let R (j : Fin (2*depth L+1)) := 2^j.val * dist a c
  have hit (x) (hx : x ∈ S) : ∃ j, R j ≤ dist x c ∧ dist x c < 2*R j :=
    choose (pos a ha) (lo x hx) (spread x hx a ha)
  unfold short
  rw [← Fintype.card_fin (2*depth L+1)]
  refine cover _ hit ?_
  intro j T sub h
  refine dyadic (boxes.mono sub) (c := c) (R := R j) (mul_pos (by positivity) (pos a ha)) ?_
  intro x hx
  rw [same x (sub hx)]
  exact h x hx

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusBands
