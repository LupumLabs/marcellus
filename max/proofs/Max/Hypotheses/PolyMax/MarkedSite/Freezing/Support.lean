import Max.Hypotheses.PolyMax.MarkedSite.Freezing.Limit

/-! # The entire contact section has one scale

The nonzero limiting residues give at least four sites. If one of the
other gaps on their section decayed more slowly, it would dominate
three gaps on that same section, contradicting interpolation.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite.Freezing

open Electrostatics Electrostatics.SevenSystem Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : OrthonormalBasis κ ℝ Space} {p : ι → Space} {q : ι → ℝ}
  {r : Key κ → ℂ} {z : ι → ℂ} {R : ℕ → Key κ → ℂ} {Z : ℕ → ι → ℂ}

private theorem State.four (h : State e p q r z) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) :
    4 ≤ (Finset.univ.filter fun i => z i ≠ 0).card := by
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (h.norm.trans_ne one_ne_zero)
  have nw : (fun i => z i ^ 3 / (q i : ℂ)^2) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact fun eq => div_ne_zero (pow_ne_zero _ hi)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i))) (congrFun eq i)
  apply (support_four hp h.balance nw).trans
  apply Finset.card_le_card
  exact Finset.monotone_filter_right _ fun i _ hi zi => hi (by simp [zi])

theorem State.charged (h : State e p q r z)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (seq : ∀ n, State e p q (R n) (Z n)) (nz : ∀ n i, Z n i ≠ 0)
    (ne : ∀ n i, gap e (R n) (p i) ≠ 0) (hz : Tendsto Z atTop (𝓝 z))
    {A : Finset ι} (mem : ∀ i, i ∈ A ↔ gap e r (p i) = 0) (nonempty : A.Nonempty) :
    ChargedRound p q A ∧ ∀ i ∈ A, z i ≠ 0 := by
  classical
  have nr : r ≠ 0 := norm_ne_zero_iff.mp (h.unit.trans_ne one_ne_zero)
  have van (x) (hx : x ∈ p '' (A : Set ι)) : gap e r x = 0 := by
    obtain ⟨i,hi,rfl⟩ := hx
    exact (mem i).mp hi
  have round : Round p A := by
    by_cases ha : r none = 0
    · exact .inl (h.null.collinear e nr ha van)
    exact .inr (h.null.concyclic e ha van)
  let B := Finset.univ.filter fun i => z i ≠ 0
  have incl : B ⊆ A := by
    obtain ⟨j,hj⟩ := nonempty
    intro i hi
    have eq := h.cross j i
    rw [(mem j).mp hj,mul_zero] at eq
    exact (mem i).mpr ((mul_eq_zero.mp eq).resolve_left
      (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq j)))
        (pow_ne_zero _ (Finset.mem_filter.mp hi).2)))
  have four : 4 ≤ B.card := h.four hp hq
  have all (i) (hi : i ∈ A) : z i ≠ 0 := by
    intro zi
    apply round.no_escape e hp incl (by omega) hi (fun n => ne n i)
    intro j hj
    have nj : z j ≠ 0 := (Finset.mem_filter.mp hj).2
    have lim := (((hz.apply_nhds i).pow 2).const_mul ((q j : ℂ)^2)).div
      (((hz.apply_nhds j).pow 2).const_mul ((q i : ℂ)^2))
      (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i))) (pow_ne_zero _ nj))
    rw [zi,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at lim
    exact lim.congr' (Eventually.of_forall fun n => ((seq n).ratio hq (nz n) (ne n i)).symm)
  have large := four.trans (Finset.card_le_card incl)
  refine ⟨⟨large,round,?_,_,h.balance,?_,z,?_,h.zero⟩,all⟩
  · intro C sub shape
    exact Finset.Subset.antisymm (fun i hi => (mem i).mpr
      (shape.determine e hp sub (by omega) (fun j => (mem j).mp) i hi)) sub
  · intro i
    rw [div_ne_zero_iff, and_iff_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i)))]
    exact ⟨fun hi => incl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun eq => hi (by rw [eq]; norm_num)⟩),fun hi => pow_ne_zero _ (all i hi)⟩
  · intro i
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hq i)))).symm

end
end Max.Hypotheses.PolyMax.MarkedSite.Freezing
