import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowExact

/-! # Full signed rank through the physical insertion neighborhoods

An arbitrarily close observation tuple adds the open signed-rank
condition to the earlier clearance test. Inserting the last m+1
sources leaves all supported radii unchanged.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowZone

open Electrostatics Challenge HeightApolloniusBinaryOpenTest HeightApolloniusBinaryRepeat
open HeightApolloniusBinaryDensity Topology Filter HeightApolloniusBinaryRowOpen
open HeightApolloniusBinaryRowRank HeightApolloniusBinarySigned HeightApolloniusBinaryError
open HeightApolloniusBinary (Bits support)
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k m r : ℕ} {ε : ℝ} {x : Fin (m+1) → Space} {p a : Fin (count k 0 m) → Space}

theorem move (h : All k r m p x)
    (eq : ∀ i : Fin (k*(0+1)), a (i.castAdd (m+1)) = p (i.castAdd (m+1))) :
    All k r m a x := by
  rintro ⟨⟨w,wc⟩,σ,s⟩ nz enough
  have er (y : Space) : radius a w y = radius p w y := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show a j = p j from eq ⟨j.val,left wc hj⟩]
  have e : rows r a w σ s x = rows r p w σ s x := by
    apply LinearMap.ext
    intro A
    funext i
    change HeightApolloniusRestriction.read (x i.val) A.1.val -
      factor a w (σ i.val) (x i.val) * HeightApolloniusRestriction.read (x i.val) A.2.val =
      HeightApolloniusRestriction.read (x i.val) A.1.val -
      factor p w (σ i.val) (x i.val) * HeightApolloniusRestriction.read (x i.val) A.2.val
    simp only [HeightApolloniusBinarySigned.factor,er]
  change Function.Injective (rows r a w σ s x)
  rw [e]
  exact h (⟨w,wc⟩,σ,s) nz enough

def patch (k r m : ℕ) (ε : ℝ) : Set (Path.P (count k 0 m)) :=
  {A | Function.Injective A.1 ∧ (∀ i, 0 < A.2 i) ∧
    ∃ x, Test k r m ε A.1 x ∧ All k r m A.1 x ∧ ∀ i, Nondegenerate A.1 A.2 (x i)}

theorem inhabit (kp : 0 < k) (r m : ℕ) (ep : 0 < ε) : (patch k r m ε).Nonempty := by
  obtain ⟨p,x,inj,ok⟩ := start k r m ep
  let a : Fin (k*(0+1)) → Space := p ∘ Fin.castAdd (m+1)
  have ha : Function.Injective a := inj.comp (Fin.castAdd_injective ..)
  have ap : 0 < k*(0+1) := by simpa using kp
  have ev : ∀ᶠ y in 𝓝 x, Test k r m ε p y :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (HeightApolloniusBinaryOpenTest.stable ok)
  obtain ⟨z,hz,test⟩ := ((HeightApolloniusBinaryRowOpen.choose inj r x).and_eventually ev).exists
  have stay : ∀ᶠ y in 𝓝 z, Test k r m ε p y ∧ All k r m p y :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually
      ((HeightApolloniusBinaryOpenTest.stable test).and (opened hz))
  obtain ⟨y,⟨q,b,fixed,sep,pos,reg⟩,still,rank⟩ :=
    ((tuple ap ha (b := fun _ => 1) (fun _ => one_pos) z).and_eventually stay).exists
  exact ⟨(q,b),sep,pos,y,replace still (fun i => (fixed i).1),move rank (fun i =>
    (fixed i).1),reg⟩

theorem patch_open (k r m : ℕ) (ε : ℝ) : IsOpen (patch k r m ε) := by
  rw [isOpen_iff_mem_nhds]
  rintro A ⟨inj,pos,x,test,rank,reg⟩
  choose g base ct live using fun i => regular_branch (reg i)
  have p : ∀ᶠ B in 𝓝 A, Function.Injective B.1 := continuousAt_fst.eventually (separated inj)
  have q : ∀ᶠ B in 𝓝 A, ∀ i, 0 < B.2 i :=
    eventually_all.mpr fun i =>
      (((continuous_apply i).comp continuous_snd).tendsto A).eventually (lt_mem_nhds (pos i))
  have lim : Tendsto (fun B i => g i B) (𝓝 A) (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i => (base i) ▸ (ct i).tendsto
  have keep := (continuousAt_fst.tendsto.prodMk_nhds lim).eventually
    ((HeightApolloniusBinaryOpenTest.stable test).and (opened rank))
  filter_upwards [p,q,keep,eventually_all.mpr live] with B bp bq bx bg
  exact ⟨bp,bq,_,bx.1,bx.2,bg⟩

theorem prepared (hn : 4 ≤ count k 0 m) {A} (a : A ∈ patch k r m ε) :
    ∃ᶠ B in 𝓝 A, B ∈ patch k r m ε ∧ SignSpread.Prepared.Data B.1 B.2 ∧
      GeneralPosition B.1 ∧ Chamber.AllGood (Height.parameters B.1 B.2) := by
  exact ((SignSpread.GenericDense.full hn A).and_eventually
    ((patch_open ..).eventually_mem a)).mono fun _ h => h.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowZone
