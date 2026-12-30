import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAnnulusCover

/-! # Separate scales for source separation and chart size

Use L for the ratio which separates the two source groups, and D for
the grid inside each short band. A single label records a landmark
or a nested near set together with its balance type. This keeps the
cost of the stronger separation test linear in L even at a coarser D.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBands

open HeightAnnulusSplit HeightAnnulusCases HeightAnnulusCover HeightAnnulusSpread
open HeightAnnulusBands Electrostatics SplitScale LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {n L D J : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Space} {S : Finset Space}

def charge (L D J : ℕ) := (2*depth L+1) * grid D J

theorem family (boxes : Boxes p D J S) (rad : ∀ x ∈ S, gap p x = dist x c)
    (pos : ∀ x ∈ S, 0 < dist x c)
    (spread : ∀ x ∈ S, ∀ y ∈ S, dist x c ≤ 2^(2*depth L)*dist y c) :
    S.card ≤ charge L D J := by
  rcases S.eq_empty_or_nonempty with eq|ne
  · simp [eq]
  obtain ⟨a,ha,lo⟩ := exists_min_image S (fun x => dist x c) ne
  let R (j : Fin (2*depth L+1)) := 2^j.val * dist a c
  have hit (x) (hx : x ∈ S) : ∃ j, R j ≤ dist x c ∧ dist x c < 2*R j :=
    HeightAnnulusBands.choose (pos a ha) (lo x hx) (spread x hx a ha)
  unfold charge
  rw [← Fintype.card_fin (2*depth L+1)]
  refine cover _ hit ?_
  intro j T sub h
  refine dyadic (boxes.mono sub) (c := c) (R := R j) (mul_pos (by positivity) (pos a ha)) ?_
  intro x hx
  rw [rad x (sub hx)]
  exact h x hx

abbrev Tag (n : ℕ) := Fin n ⊕ Fin (n+1) × Fin 4

def describes (p : Fin n → Space) (q : Fin n → ℝ) (c : Space)
    (L : ℕ) : Tag n → Space → Prop
  | .inl i, x => edge p c L i x
  | .inr (r,j), x => code p c x = r ∧ Split (group p c x) p c x (tol L) ∧
      casesAt (group p c x) p q c L j x

theorem hit {x : Space} (test : Test p q L x) (pos : 0 < dist x c) (rad : gap p x = dist x c) :
    ∃ tag, describes p q c L tag x := by
  by_cases edge : ∃ i, edge p c L i x
  · obtain ⟨i,hi⟩ := edge
    exact ⟨.inl i,hi⟩
  have split := separated pos edge
  have has : ∃ j, casesAt (group p c x) p q c L j x := by
    rcases test _ rad _ split with a|a|a|a
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
    · exact ⟨2,a⟩
    exact ⟨3,a⟩
  obtain ⟨j,hj⟩ := has
  exact ⟨.inr (code p c x,j),rfl,split,hj⟩

theorem piece (tag : Tag n) (boxes : Boxes p D J S) (rad : ∀ x ∈ S, gap p x = dist x c)
    (roots : ∀ x ∈ S, Equilibrium p q x) (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|)
    (desc : ∀ x ∈ S, describes p q c L tag x) : S.card ≤ charge L D J := by
  have pos (x) (hx : x ∈ S) : 0 < dist x c := by
    rw [← rad x hx]
    exact gap_pos (roots x hx).1
  rcases tag with i|⟨r,j⟩
  · apply family boxes rad pos
    intro x hx y hy
    exact ratio ((mul_le_mul_of_nonneg_left (desc x hx).1 (positive L).le).trans (desc y hy).2)
  rcases S.eq_empty_or_nonempty with eq|⟨a,ha⟩
  · simp [eq]
  have h (x) (hx : x ∈ S) : casesAt (group p c a) p q c L j x := by
    rw [same ((desc a ha).1.trans (desc x hx).1.symm)]
    exact (desc x hx).2.2
  fin_cases j
  · apply family boxes rad pos
    intro x hx y hy
    exact HeightAnnulusSpread.inner (pos x hx) (pos y hy) (h x hx).1 (h y hy).2.1 (h x hx).2.2
  · apply family boxes rad pos
    intro x hx y hy
    exact middle (pos x hx) (pos y hy) (h x hx).1 (h x hx).2.1 (h y hy).2.2
  · apply family boxes rad pos
    intro x hx y hy
    exact outer (pos y hy) (h x hx).1 (h x hx).2.1 (h y hy).2.2
  have sp (x) (hx : x ∈ S) : Split (group p c a) p c x (tol L) := by
    rw [same ((desc a ha).1.trans (desc x hx).1.symm)]
    exact (desc x hx).2.1
  apply (HeightAnnulusStretch.count sp h roots low).trans
  unfold charge grid HeightAnnulusBands.price
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem count (boxes : Boxes p D J S) (roots : ∀ x ∈ S, Equilibrium p q x)
    (test : ∀ x ∈ S, Test p q L x) (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^J * |relative p q x|) :
    S.card ≤ 9*n^2*charge L D J := by
  let P (a : Fin n × Tag n) (x) := gap p x = dist x (p a.1) ∧ describes p q (p a.1) L a.2 x
  have select (x) (hx : x ∈ S) : ∃ a, P a x := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty fun i => dist x (p i)
    obtain ⟨tag,h⟩ := hit (test x hx) (dist_pos.mpr ((roots x hx).1 i)) hi
    exact ⟨(i,tag),hi,h⟩
  have each (a : Fin n × Tag n) (T) (sub : T ⊆ S) (h : ∀ x ∈ T, P a x) :
      T.card ≤ charge L D J :=
    piece a.2 (boxes.mono sub) (fun x hx => (h x hx).1) (fun x hx => roots x (sub hx))
      (fun x hx => low x (sub hx)) (fun x hx => (h x hx).2)
  apply (cover _ select each).trans
  apply Nat.mul_le_mul_right
  simp only [Tag,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  have := NeZero.pos n
  nlinarith

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveBands
