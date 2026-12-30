import Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyRecord

/-! # The entire path obstruction on a strict one-site record

Every original incidence, even in a table of a true maximizer, can
be retained on a prepared array with exactly one additional root.
The same opposite pair dominates at every equilibrium, including
the new one. The all-time derivative conclusion concerns the region
of the prescribed paths. It need not include the new equilibrium.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyUpgrade

open Electrostatics Challenge Filter Topology StableTip StableTable CancelSplit CancelTable

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open JourneyTransfer JourneyQuiet JourneyRecord CancelProfile

variable {n : ℕ} {A : P n} {R E : Type*} [Finite R] [Finite E]
  {x : R → Space} {i : E → Fin n} {y : E → Tip} {L : R → E → Prop}
  {j : Fin n} {τ δ : ℝ}

def Preserves (δ τ : ℝ) (B K D : ℕ) (j : Fin n) (A : P (n+1)) (x : R → Space)
    (i : E → Fin (n+1)) (y : E → Tip) (L : R → E → Prop) : Prop :=
  ∀ test : P (n+1) → (R → Space) → (E → Tip) → Prop,
    (∀ᶠ a : P (n+1) × (R → Space) × (E → Tip) in 𝓝 (A,x,y), test a.1 a.2.1 a.2.2) →
    ∃ᶠ C in 𝓝 A, ∃ u v, Winner δ τ j C ∧ Copy τ B K D C u i v L ∧ test C u v

theorem upgrade (h : Table A x i y L) (used : ∀ e, ∃ r, L r e)
    (data : Prepared.Data A.1 A.2) (full : DeleteStart.Full A.1 A.2)
    (total : (∑ l, A.2 l) ≠ 0) (hn : 3 ≤ n) (spare : ∀ e, i e ≠ j)
    (ang : 0 < δ) (low : 0 < τ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ B in atTop, ∀ D, ∀ᶠ s in atTop,
      Preserves δ τ B K D j (add A j s) x (up i) y L := by
  obtain ⟨c,fee⟩ := CancelCost.large
  filter_upwards [CancelProfile.both h spare] with K pay
  filter_upwards [eventually_ge_atTop (2*K+c)] with B room
  intro D
  filter_upwards [JourneyRecord.dense (A := A) data full total hn j ang low,
    eventually_protected h spare low B D,pay K] with s win safe small
  intro test extra
  let S := add A j s
  have table : Table S x (up i) y L := CancelTable.lift h (fun e => .inl (spare e))
  have keep := safe.and ((CancelProfile.stable table small).and extra)
  obtain ⟨f,g,hf,hg,cf,cg,travel⟩ := StableTable.transport table used
  have converge : Tendsto (fun C => (C,f C,g C)) (𝓝 S) (𝓝 (S,x,y)) := by
    rw [← hf,← hg]
    exact continuousAt_id.prodMk_nhds (cf.prodMk_nhds cg)
  apply (win.and_eventually (travel.and (converge.eventually keep))).mono
  rintro C ⟨w,t,paths,strict,other⟩
  have joint : CancelCommon.Joint τ B C (f C) (up i) (g C) L := by
    obtain ⟨U,op,con,covers,_,all⟩ := paths t
    exact ⟨w.data,w.position,w.chamber,t,U,op,con,covers,fun z hz => (all z hz).1⟩
  have modes := profile t strict (fun e => (Fin.succ_ne_zero (i e)).symm)
  exact ⟨_,_,w,⟨⟨joint,strict,fee joint room,modes⟩,paths t⟩,other⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.JourneyUpgrade
