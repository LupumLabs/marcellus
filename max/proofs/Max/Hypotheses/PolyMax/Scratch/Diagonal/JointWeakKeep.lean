import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakWindow
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointPathCell

/-! # Removing expensive rows from the original witness

Once the array is fixed, choose a tolerance and model menu before
asking for any subset of starts. This single deletion retains at
least seven eighths of every previously named companion packet of
size at least 2^(8L). Every earlier cell constraint and assignment
continues to hold on the intersection. The old bearing need not
avoid the new exceptional set. New bearings are chosen separately.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakKeep

open Electrostatics RaySurface JointWeak JointWeakFloor JointWeakEntry JointWeakRate
open JointWeakDebit JointWeakUse JointBitBudget JointExponent JointColumns JointPacking
open SignSpread SignSpread.DeleteWitness SignSpread.ArcJoint JointCompanions
open RaySignedPlan Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n L d : ℕ} [NeZero n] {A : Table n} {τ : ℝ}
  {T U V : Finset Space} {κ : Type} {I : Finset κ} {g : κ → Space → Space}

abbrev saved (A : Table n) (τ : ℝ) (L : ℕ) (T : Finset Space) :=
  JointWeakDebit.keep A.p A.q τ (cut L) L T

omit [NeZero n] in
theorem fraction (hl : 1 ≤ L) (loss : T.card ≤ 2^(5*L) + U.card)
    (sub : U ⊆ T) (v : V ⊆ T) (many : 2^(8*L) ≤ V.card) :
    7 * V.card ≤ 8 * (V ∩ U).card := by
  have cap := JointWeakRate.eighth hl many
  have le := Finset.card_le_card (Finset.union_subset v sub)
  have eq := Finset.card_union_add_card_inter V U
  omega

theorem retain (h : Hard A d) (hn : 2 ≤ n) (floor : Floor A.p A.q τ)
    (pay : Affordable n L) (sub : T ⊆ A.T) :
    let U := saved A τ L T
    U ⊆ T ∧ T.card ≤ 2^(5*L)+U.card ∧
      ∀ x ∈ U, x ∉ weak A.p A.q τ (cut L) ∧ safe A.p A.q τ (cut L) L x :=
  JointWeakRate.retain hn floor pay fun x hx => (h.2.2.2.2.2.2.2 x (sub hx)).1

theorem family (h : Hard A d) (hn : 2 ≤ n) (hl : 1 ≤ bits n d)
    (floor : Floor A.p A.q τ) (pay : Affordable n (bits n d)) (sub : T ⊆ A.T)
    (rich : Richer A d I T g) :
    let e := Rates.depth n d
    let U := saved A τ (bits n d) T
    ∀ x ∈ U, ∀ S ⊆ A.L, TubeWidth.Fits n e S.card →
      ∃ V ⊆ T, x ∈ V ∩ U ∧ 2^(e/4) < V.card ∧
        7 * V.card ≤ 8 * (V ∩ U).card ∧
        Shared A e x S V ∧ Separate A V ∧ Distinct A.p g I V ∧
        Shared A e x S (V ∩ U) ∧ Separate A (V ∩ U) ∧ Distinct A.p g I (V ∩ U) := by
  obtain ⟨inc,len,_⟩ := retain h hn floor pay sub
  intro e U x hx S si fits
  obtain ⟨V,v,hit,num,cells,sep,unique⟩ := rich x (inc hx) S si fits
  have many : 2^(8*bits n d) ≤ V.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 8*bits n d ≤ e/4 by
      unfold e bits; omega)).trans num.le
  have old : V ∩ U ⊆ V := Finset.inter_subset_left
  exact ⟨V,v,Finset.mem_inter.mpr ⟨hit,hx⟩,num,fraction hl len inc v many,cells,sep,unique,
    fun i hi y hy => cells i hi y (old hy),fun y hy z hz => sep y (old hy) z (old hz),
    fun y hy z hz => unique y (old hy) z (old hz)⟩

theorem common (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      let L := bits n d
      ∃ τ M, Floor A.p A.q τ ∧ Valid A.p A.q (cut L) M ∧
        ∀ T ⊆ A.T, let U := saved A τ L T
          U ⊆ T ∧ T.card ≤ 2^(5*L) + U.card ∧
          (∀ x ∈ U, x ∉ weak A.p A.q τ (cut L) ∧ safe A.p A.q τ (cut L) L x) ∧
          (∀ V ⊆ T, 2^(8*L) ≤ V.card → 7 * V.card ≤ 8 * (V ∩ U).card) ∧
          ∀ V ⊆ U, 2^L * volume (omitted A.p A.q τ (cut L) V) ≤ (V.card : ℝ≥0∞) := by
  filter_upwards [afford hd,JointExponent.eventually_small hd 0,eventually_ge_atTop 2]
    with n pay sizes hn
  intro inst A hard L
  obtain ⟨τ,floor⟩ := exists_floor hard.1.inj hard.1.active (JointWitness.net hn hard)
  obtain ⟨M,models⟩ := menu A.p A.q (cut L)
  refine ⟨τ,M,floor,models,?_⟩
  intro T sub U
  obtain ⟨us,len,ok⟩ := retain hard hn floor pay sub
  exact ⟨us,len,ok,fun _ v => fraction (le_trans (by decide) sizes.1) len us v,
    fun _ v => later (fun x hx => (ok x hx).2) v⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakKeep
