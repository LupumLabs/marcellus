import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCluster
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExponent

/-! # Large companion subfamilies with uniform static tests

At e = floor(n/(64d)) the full original table is unchanged. Lose at
most 2^(e/4) rows for the marker assignment. For any start and any
affordable tube labels there are then over 2^(e/4) companions close
to this start in those tubes and using one marker per tested column.
The start need not itself use these markers. The total test degree
b may grow up to 2^(e/128) and the column count t must pay at most
2^(e/8) for max(1,b)^t. The tube labels and tested columns can differ.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRich

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness SignSpread.ArcRate
open HeightApolloniusBlocks HeightApolloniusPanel HeightApolloniusCluster
open HeightApolloniusExponent Filter

set_option autoImplicit false
noncomputable section

variable {n d b e : ℕ} {A : Table n} {U V : Finset Space}
  {D : Option (Fin n) → Set Space} {J : Finset (Option (Fin n))}

def Fits (e b t : ℕ) := (max 1 b)^t ≤ 2^(e/8)

def Marked (A : Table n) (e b : ℕ) :=
  ∃ V ⊆ A.T, (A.T \ V).card ≤ 2^(e/4) ∧ Panel A (layer A) b V

def Common (A : Table n) (e b : ℕ) :=
  ∃ V ⊆ A.T, (A.T \ V).card ≤ 2^(e/4) ∧
    ∃ R : Finset Space, (R : Set Space) ⊆ occupied A ∧ R.card ≤ max 1 b ∧
      ∀ j ∈ cols A, ∀ x ∈ V, ∃ z ∈ R, United (occupied A) b (read A j x) z

def Companions (A : Table n) (e b : ℕ) :=
  ∀ x ∈ A.T, ∀ S ⊆ A.L, TubeWidth.Fits n e S.card →
    ∀ J ⊆ cols A, Fits e b J.card →
    ∃ W ⊆ A.T, 2^(e/4) < W.card ∧ ArcJoint.Shared A e x S W ∧
      ArcJoint.Separate A W ∧ Cluster A (layer A) b J W

theorem cut (he : 2048 ≤ e) (many : 2^(e/2) < U.card) (sub : U ⊆ A.T)
    (few : (A.T \ V).card ≤ 2^(e/4)) (fit : Fits e b J.card) :
    2^(e/4)*(max 1 b)^J.card < (U ∩ V).card := by
  have cap : (U \ V).card ≤ 2^(e/4) :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl _))).trans few
  have bound : 2^(e/4) + 2^(e/4)*(max 1 b)^J.card ≤ 2^(e/2) := by
    calc
      _ ≤ 2^(e/4+e/8) + 2^(e/4)*2^(e/8) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.mul_le_mul_left _ fit)
      _ = 2^(e/4+e/8+1) := by rw [← pow_add,← mul_two,pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := Finset.card_sdiff_add_card_inter U V
  omega

theorem companions (he : 2048 ≤ Rates.depth n d) (m : Marked A (Rates.depth n d) b)
    (r : Rich A d) : Companions A (Rates.depth n d) b := by
  obtain ⟨V,_,few,p⟩ := m
  intro x hx S inc fit J js fee
  obtain ⟨U,sub,_,many,close,sep⟩ := r x hx S inc fit
  obtain ⟨W,sw,cw,cluster⟩ :=
    group p Finset.inter_subset_right js (cut he many sub few fee)
  have wu : W ⊆ U := sw.trans Finset.inter_subset_left
  exact ⟨W,wu.trans sub,cw,fun i hi y hy => close i hi y (wu hy),
    fun y hy z hz => sep y (wu hy) z (wu hz),cluster⟩

variable [NeZero n]

theorem mark (hard : Hard A d) (he : 2048 ≤ Rates.depth n d)
    (hn : n ≤ 2^(Rates.depth n d/128)) (hb : b ≤ 2^(Rates.depth n d/128)) :
    Marked A (Rates.depth n d) b ∧ Common A (Rates.depth n d) b := by
  have fee := HeightApolloniusExponent.pay he hn
    (show A.L.card ≤ n by simpa using Finset.card_le_univ A.L) hb
  obtain ⟨V,sub,cost,p⟩ := columns hard b
  obtain ⟨U,inc,small,q⟩ := joint hard b
  exact ⟨⟨V,sub,cost.trans fee,p⟩,U,inc,small.trans fee,q⟩

theorem necessary (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], DeleteRate.Jump n d →
      ∃ A : Table n, Hard A d ∧ Rich A d ∧ (∃ k, DeleteThree.Uniform A d k) ∧
        ∀ b ≤ 2^(Rates.depth n d/128), Marked A (Rates.depth n d) b ∧
          Common A (Rates.depth n d) b ∧ Companions A (Rates.depth n d) b := by
  filter_upwards [ArcRate.necessary hd,eventually_pay hd] with n get h
  intro inst jump
  obtain ⟨T,hard,r,u⟩ := get jump
  refine ⟨T,hard,r,u,?_⟩
  intro j hj
  obtain ⟨m,c⟩ := mark hard h.1 h.2 hj
  exact ⟨m,c,companions h.1 m r⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRich
