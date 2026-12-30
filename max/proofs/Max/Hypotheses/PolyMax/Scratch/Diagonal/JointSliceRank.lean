import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharge

/-! # Pricing trajectories with a sparse spatial observation

The rank counts events strictly before the observation and at or
before it. This isolates event times, including a birth or death
exactly at an observation. On each occupied rank we use the smallest
closed interval containing the observations of that rank.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRank

open Set JointSlicePanel JointSliceDouble JointSliceSweep JointSliceNetwork JointSliceCharge
open scoped Classical
set_option autoImplicit false
noncomputable section

def rank (B : Finset ℝ) (s : ℝ) :=
  (B.filter (· < s)).card + (B.filter (· ≤ s)).card

theorem small (B : Finset ℝ) (s : ℝ) : rank B s ∈ Finset.range (2*B.card + 1) :=
  Finset.mem_range.mpr <| Nat.lt_succ_of_le <| by
    rw [two_mul]
    exact Nat.add_le_add (Finset.card_filter_le ..) (Finset.card_filter_le ..)

theorem clear {B : Finset ℝ} {s t : ℝ} (le : s ≤ t) (eq : rank B s = rank B t) :
    (Icc s t).Subsingleton ∨ Disjoint (Icc s t) (B : Set ℝ) := by
  rcases le.eq_or_lt with rfl|lt
  · simp
  right
  have a : B.filter (· < s) ⊆ B.filter (· < t) :=
    fun _ h => Finset.mem_filter.mpr ((Finset.mem_filter.mp h).imp_right fun e => e.trans lt)
  have b : B.filter (· ≤ s) ⊆ B.filter (· ≤ t) :=
    fun _ h => Finset.mem_filter.mpr ((Finset.mem_filter.mp h).imp_right fun e => e.trans le)
  have ia := Finset.card_le_card a
  have ib := Finset.card_le_card b
  unfold rank at eq
  have ea := Finset.eq_of_subset_of_card_le a (by omega)
  have eb := Finset.eq_of_subset_of_card_le b (by omega)
  apply disjoint_left.mpr
  intro u hu h
  have mem : u ∈ B.filter (· ≤ t) := Finset.mem_filter.mpr ⟨h,hu.2⟩
  rw [← eb] at mem
  have mem' : u ∈ B.filter (· < t) :=
    Finset.mem_filter.mpr ⟨h,((Finset.mem_filter.mp mem).2).trans_lt lt⟩
  rw [← ea] at mem'
  exact hu.1.not_gt (Finset.mem_filter.mp mem').2

def price (m r D k : ℕ) := (2 * events m r D + 1) * (m * D^r * (k+k))

variable {X σ ι α : Type*} [TopologicalSpace X] [T2Space X] [Fintype σ] [Fintype ι]
  {D k : ℕ} {J : Set ℝ} {C : α → Region X} {Y : ℝ → Set X} {T : Finset α} {w : α → ℝ × X}

omit [T2Space X] in
theorem from_events {W : Region X} {m : ℕ} (B : Finset ℝ)
    (iv : Convex ℝ J) (o : Observations T C w W Y J k)
    (cover : ∀ I ⊆ J, IsCompact I → Convex ℝ I → I.Nonempty →
      (I.Subsingleton ∨ Disjoint I (B : Set ℝ)) →
      ∃ F : Finset (Region X), F.card ≤ m ∧ Network W I F) :
    T.card ≤ (2*B.card+1) * (m * (k+k)) := by
  let t (a : α) := (w a).1
  let r (a) := rank B (t a)
  have one (U : Finset α) (su : U ⊆ T) (same : ∀ a ∈ U, ∀ b ∈ U, r a = r b) :
      U.card ≤ m * (k+k) := by
    rcases U.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨a,ha,lo⟩ := U.exists_min_image t ne
    obtain ⟨b,hb,hi⟩ := U.exists_max_image t ne
    have ab := lo b hb
    let I := Icc (t a) (t b)
    have inc : I ⊆ J := iv.ordConnected.out (o.time a (su ha)) (o.time b (su hb))
    obtain ⟨F,size,net⟩ := cover I inc isCompact_Icc (convex_Icc ..)
      ⟨_,left_mem_Icc.mpr ab⟩ (clear ab (same _ ha _ hb))
    have u := o.restrict su
    have s : Observations U C w (W) Y I k := by
      refine ⟨u.con,?_,fun c hc _ h => u.cover c hc ⟨h.1,inc h.2⟩,
        fun t ht => u.inside t (inc ht),fun c hc => ⟨lo c hc,hi c hc⟩,u.point,u.few⟩
      intro c hc
      obtain ⟨z,hz,early⟩ := u.early c hc
      exact ⟨z,hz,fun t ht => early t (inc ht)⟩
    exact (interval s (convex_Icc ..) net).trans (Nat.mul_le_mul_right _ size)
  have map : (T : Set α).MapsTo r (Finset.range (2*B.card+1)) := fun _ _ => small ..
  rw [Finset.card_eq_sum_card_fiberwise map]
  refine (Finset.sum_le_sum (g := fun _ => m * (k+k)) (fun j _ => one _ (Finset.filter_subset ..)
    (fun _ ha _ hb => (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))).trans ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

theorem count (P : ι → Panel σ X D) (hd : 0 < D)
    (fit : ∀ i j, Compatible (P i) (P j)) (iv : Convex ℝ J) (sub : J ⊆ UnitTime)
    (o : Observations T C w (area P) Y J k) :
    T.card ≤ price (Fintype.card ι) (Fintype.card σ) D k := by
  obtain ⟨B,bd,cover⟩ := construct P hd fit
  refine (from_events (m := Fintype.card ι * D ^ Fintype.card σ) B iv o
    (fun I inc cp => cover I (inc.trans sub) cp.isClosed)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ bd) _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRank
