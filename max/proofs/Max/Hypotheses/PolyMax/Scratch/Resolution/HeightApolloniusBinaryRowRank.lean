import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySigned
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRankDrop

/-! # Rank of a fixed signed comparison

A nonzero polynomial pair gives a dense nonzero row for every
fixed sign. This uses nonsquareness on the ambient space only.
Consequently independent perturbations of the observation labels
can give a full comparison at the smaller, unsigned degree r.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowRank

open HeightApolloniusBinarySigned HeightApolloniusRestriction HeightApolloniusRatio
open HeightApolloniusBinary (Bits support)
open Filter Topology Module Finset

set_option autoImplicit false
noncomputable section

variable {n r m : ℕ} {p : Fin n → Space} {w : Bits n} {x : Fin m → Space}
  {s : Finset (Fin m)} {i : Fin m} {σ : Fin m → Bool}

theorem polynomial (inj : Function.Injective p) (live : (support w).Nonempty)
    {A : Pair r} (ne : A ≠ 0) :
    cleared p (support w) A.1.val A.2.val ≠ 0 := by
  intro zero
  have q : A.2.val = 0 := by
    by_contra nq
    obtain ⟨z,hz⟩ := (HeightApolloniusBinaryRankDrop.nonzero nq 0).exists
    exact HeightApolloniusAmbient.ambient inj.injOn live
      ⟨z,(HeightApolloniusForm.zero_iff 0).mpr rfl z,_,_,hz,
        fun y _ => (relation p (support w) A.1.val A.2.val y).mp (by rw [zero,map_zero])⟩
  have a : A.1.val = 0 := sq_eq_zero_iff.mp (by simpa [cleared,q] using zero)
  exact ne (Prod.ext (Subtype.ext a) (Subtype.ext q))

theorem dense (inj : Function.Injective p) (live : (support w).Nonempty)
    {A : Pair r} (ne : A ≠ 0) (sign : Bool) (z : Space) :
    ∃ᶠ y in 𝓝 z, row r p w sign y A ≠ 0 := by
  refine (HeightApolloniusBinaryRankDrop.nonzero (polynomial inj live ne) z).mono ?_
  exact fun _ h e => h ((relation ..).mpr (clear e))

def rows (r : ℕ) (p : Fin n → Space) (w : Bits n) (σ : Fin m → Bool)
    (s : Finset (Fin m)) (x : Fin m → Space) :=
  grid r p w (fun i : s => σ i) (fun i : s => x i)

theorem mem {A : Pair r} : A ∈ LinearMap.ker (rows r p w σ s x) ↔
    ∀ i ∈ s, row r p w (σ i) (x i) A = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

theorem drop (hi : i ∉ s) {A : Pair r} (h : A ∈ LinearMap.ker (rows r p w σ s x))
    {y : Space} (ne : row r p w (σ i) y A ≠ 0) :
    LinearMap.ker (rows r p w σ (insert i s) (Function.update x i y)) <
      LinearMap.ker (rows r p w σ s x) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro Q zero
    apply mem.mpr
    intro j hj
    have e := mem.mp zero j (mem_insert_of_mem hj)
    rwa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] at e
  · intro back
    have e := mem.mp (back h) i (mem_insert_self ..)
    rw [Function.update_self] at e
    exact ne e

theorem thin (inj : Function.Injective p) (live : (support w).Nonempty)
    (r : ℕ) (σ : Fin m → Bool) (s : Finset (Fin m)) (x : Fin m → Space) :
    ∃ᶠ y in 𝓝 x, finrank ℝ (LinearMap.ker (rows r p w σ s y)) ≤ width r - s.card := by
  induction s using Finset.induction_on with
  | empty =>
    apply Eventually.frequently
    exact Eventually.of_forall fun y =>
      by simpa [width] using (LinearMap.ker (rows r p w σ ∅ y)).finrank_le
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,← frequently_frequently_nhds]
    refine ih.mono fun y hy => ?_
    by_cases zero : LinearMap.ker (rows r p w σ s y) = ⊥
    · have sub : LinearMap.ker (rows r p w σ (insert i s) y) ≤ LinearMap.ker (rows r p w σ s y) :=
        fun _ h => mem.mpr fun _ hj => mem.mp h _ (mem_insert_of_mem hj)
      have eq := Submodule.finrank_eq_zero.mpr (bot_unique (sub.trans_eq zero))
      exact frequently_iff.mpr fun h => ⟨y,mem_of_mem_nhds h,eq.trans_le (Nat.zero_le _)⟩
    obtain ⟨A,hA,nz⟩ := (Submodule.ne_bot_iff _).mp zero
    have lim : Tendsto (Function.update y i) (𝓝 (y i)) (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).update i
        (show Tendsto id (𝓝 (y i)) (𝓝 (y i)) from tendsto_id)
    refine lim.frequently ((dense inj live nz (σ i) (y i)).mono fun z hz => ?_)
    have lt := Submodule.finrank_lt_finrank_of_lt (drop hi hA hz)
    omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowRank
