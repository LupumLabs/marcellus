import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryDensity
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryOpenTest
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # A nonempty open set of physical arrays

One site per observation is enough in addition to the k references.
The fitted observations may move with the sites and strengths. Full
spatial polynomial rank is imposed before choosing any subsequent
subset, support or polynomial test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNeighborhood

open Electrostatics Challenge HeightApolloniusBinaryOpenTest HeightApolloniusBinaryRepeat
open HeightApolloniusBinaryDensity Topology Filter

set_option autoImplicit false
noncomputable section

variable {k m r : ℕ} {ε : ℝ}

def zone (k r m : ℕ) (ε : ℝ) : Set (Path.P (count k 0 m)) :=
  {A | Function.Injective A.1 ∧ (∀ i, 0 < A.2 i) ∧
    ∃ x, Test k r m ε A.1 x ∧ ∀ i, Nondegenerate A.1 A.2 (x i)}

theorem inhabit (kp : 0 < k) (r m : ℕ) (ep : 0 < ε) : (zone k r m ε).Nonempty := by
  obtain ⟨p,x,inj,ok⟩ := start k r m ep
  let a : Fin (k*(0+1)) → Space := p ∘ Fin.castAdd (m+1)
  have ha : Function.Injective a := inj.comp (Fin.castAdd_injective ..)
  have ap : 0 < k*(0+1) := by simpa using kp
  have ev : ∀ᶠ y in 𝓝 x, Test k r m ε p y :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (stable ok)
  obtain ⟨y,⟨q,b,fixed,sep,pos,reg⟩,still⟩ :=
    ((tuple ap ha (b := fun _ => 1) (fun _ => one_pos) x).and_eventually ev).exists
  exact ⟨(q,b),sep,pos,y,replace still (fun i => (fixed i).1),reg⟩

theorem opened (k r m : ℕ) (ε : ℝ) : IsOpen (zone k r m ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨inj,pos,x,test,reg⟩
  choose g base ct live using fun i => regular_branch (reg i)
  have p : ∀ᶠ B in 𝓝 A, Function.Injective B.1 := continuousAt_fst.eventually (separated inj)
  have q : ∀ᶠ B in 𝓝 A, ∀ i, 0 < B.2 i :=
    eventually_all.mpr fun i =>
      (((continuous_apply i).comp continuous_snd).tendsto A).eventually (lt_mem_nhds (pos i))
  have lim : Tendsto (fun B i => g i B) (𝓝 A) (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => (base i) ▸ (ct i).tendsto
  have keep := (continuousAt_fst.tendsto.prodMk_nhds lim).eventually (stable test)
  filter_upwards [p,q,keep,eventually_all.mpr live] with B bp bq bx bg
  exact ⟨bp,bq,_,bx,bg⟩

theorem prepared (hn : 4 ≤ count k 0 m) {A} (a : A ∈ zone k r m ε) :
    ∃ᶠ B in 𝓝 A, B ∈ zone k r m ε ∧ SignSpread.Prepared.Data B.1 B.2 ∧
      GeneralPosition B.1 ∧ Chamber.AllGood (Height.parameters B.1 B.2) := by
  exact ((SignSpread.GenericDense.full hn A).and_eventually
    ((opened ..).eventually_mem a)).mono fun _ h => h.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryNeighborhood
