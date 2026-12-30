import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveWedge

/-! # Counting the nearby-label incidences at a fixed nearest site

A row with more than b intermediate labels contributes at least b+1
incidences. For a fixed label all incident rows occupy at most 33 dyadic
shells. The direct balls in these shells clear every label. Rows with at
most b intermediate labels need only the lower rank bins and one fixed
direction grid.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRows

open Electrostatics SplitScale HeightMomentGrid HeightMomentBox HeightAdaptiveZone
open HeightAdaptiveWedge HeightAnnulusBands Finset

set_option autoImplicit false
noncomputable section

variable {n b K L : ℕ} [NeZero n] {p : Fin n → Space} {c : Space} {S : Finset Space}

def Shared (p : Fin n → Space) (b L : ℕ) (T : Finset Space) : Prop :=
  (∃ y ∈ T, ∀ x ∈ T, near p y L 2 x) ∨ ∃ c, Joint p c b T

def Limit (p : Fin n → Space) (b L K : ℕ) (S : Finset Space) : Prop :=
  ∀ T ⊆ S, Shared p b L T → T.card ≤ K

theorem Limit.mono (lim : Limit p b L K S) {T} (sub : T ⊆ S) : Limit p b L K T :=
  fun _ inc => lim _ (inc.trans sub)

theorem one (lim : Limit p b L K S) {R : ℝ} (pos : 0 < R)
    (hit : ∀ x ∈ S, R ≤ gap p x ∧ dist x c < 2*R) :
    S.card ≤ 2^(3*(L+25))*K := by
  have le : S.card ≤ Fintype.card (Grid L 2) * K := by
    apply cover (fun w => box c R w)
    · exact fun x hx => HeightMomentGrid.find L 2 pos (hit x hx).2
    intro w T sub mem
    rcases T.eq_empty_or_nonempty with eq|⟨x,hx⟩
    · simp [eq]
    exact lim _ sub (.inl ⟨x,hx,fun y hy =>
      close pos (mem x hx) (mem y hy) (hit x (sub hx)).1⟩)
  simpa [Grid,← pow_mul,Nat.mul_comm] using le

theorem incident (lim : Limit p b L K S)
    (rad : ∀ x ∈ S, gap p x = dist x c) (pos : ∀ x ∈ S, 0 < dist x c)
    {i : Fin n} (hit : ∀ x ∈ S, i ∈ middle p c x) :
    S.card ≤ 33 * (2^(3*(L+25))*K) := by
  rcases S.eq_empty_or_nonempty with eq|⟨y,hy⟩
  · simp [eq]
  let R := dist c (p i) / 65536
  have rp : 0 < R := by unfold R; linarith only [pos y hy,(edge (hit y hy)).2]
  have get (x) (hx : x ∈ S) : ∃ j : Fin 33,
      2^j.val*R ≤ dist x c ∧ dist x c < 2*(2^j.val*R) := by
    obtain ⟨a,d⟩ := edge (hit x hx)
    exact HeightAnnulusBands.choose (k := 32) rp (by unfold R; linarith only [a])
      (by unfold R; norm_num; linarith only [d])
  rw [← Fintype.card_fin 33]
  apply cover _ get
  intro j T sub mem
  refine one (lim.mono sub) (c := c) (R := 2^j.val * R) (by positivity) ?_
  intro x hx
  rw [rad x (sub hx)]
  exact mem x hx

theorem heavy (lim : Limit p b L K S)
    (rad : ∀ x ∈ S, gap p x = dist x c) (pos : ∀ x ∈ S, 0 < dist x c)
    (many : ∀ x ∈ S, b < (middle p c x).card) :
    (b+1)*S.card ≤ n * (33 * (2^(3*(L+25))*K)) := by
  let T (i) := S.filter fun x => i ∈ middle p c x
  have le (i : Fin n) : (T i).card ≤ 33 * (2^(3*(L+25))*K) :=
    incident (lim.mono (filter_subset ..)) (fun x hx => rad _ (mem_filter.mp hx).1)
      (fun x hx => pos _ (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
  calc
    _ = ∑ _x ∈ S, (b+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ S, (middle p c x).card := sum_le_sum many
    _ = ∑ i, (T i).card := by
      simp only [T,card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [sum_boole]; simp
    _ ≤ ∑ _i : Fin n, 33 * (2^(3*(L+25))*K) := sum_le_sum fun i _ => le i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem light (lim : Limit p b L K S) (pos : ∀ x ∈ S, 0 < dist x c)
    (few : ∀ x ∈ S, (middle p c x).card ≤ b) :
    S.card ≤ (n/(b+1)+1)*(2^75*K) := by
  rw [← Fintype.card_fin (n/(b+1)+1)]
  apply cover (fun j x => index p c b x = j) (fun _ _ => ⟨_,rfl⟩)
  intro j T sub equal
  have le : T.card ≤ Fintype.card (Grid 0 2) * K := by
    apply cover (fun w x => box 0 1 w (ray c x))
    · intro x hx
      exact HeightMomentGrid.find 0 2 (by norm_num) (by
        rw [dist_zero_right,unit (pos x (sub hx))]; norm_num)
    intro g U inc cell
    rcases U.eq_empty_or_nonempty with eq|ne
    · simp [eq]
    let ss := inc.trans sub
    exact lim U ss (.inr ⟨c,joint (eligible (fun x hx => pos x (ss hx)) ne
      (fun x hx => few x (ss hx)) (fun x hx y hy =>
        (equal x (inc hx)).trans (equal y (inc hy)).symm)) ne cell⟩)
  simpa only [Grid,Fintype.card_fun,Fintype.card_fin,← pow_mul] using le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRows
