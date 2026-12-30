import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRecord
import Max.Hypotheses.PolyMax.Discriminant

/-! # Every maximizing nonzero fiber is globally regular

Any extra off-site preimage, even a singular one, can be moved to a nearby
regular point by varying the target. The line through any one site and the
extra preimage has only finitely many critical parameters by the library
discriminant theorem. Existing selected inverse images persist separately.
All nonzero targets have the same record, so a maximizing sample is exhaustive.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelPeak

open Electrostatics Level LevelRecord Filter Topology
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x c : Space}
  {z : Fin m → Space}

theorem dense (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (i : Fin n) (off : ∀ j, x ≠ p j) :
    ∃ᶠ y in 𝓝 x, Regular p q (field p q y) y := by
  let f (t : ℝ) := p i + t • (x-p i)
  have ct : Tendsto f (𝓝[≠] (1:ℝ)) (𝓝 x) := by
    have cont : Continuous f := by unfold f; fun_prop
    have h : f 1 = x := by simp [f]
    exact h ▸ cont.continuousWithinAt.tendsto
  let Z := {t : ℝ | Discriminant.critical p q (f t)}
  have fin : Z.Finite := (Discriminant.site_line hp hq i (x-p i)).1
  have clear : ∀ᶠ t in 𝓝[≠] (1:ℝ), t ∉ Z := by
    have z : (1:ℝ) ∈ (Z \ {1})ᶜ := by simp
    have near := (fin.sdiff (t := {(1:ℝ)})).isClosed.isOpen_compl.mem_nhds z
    filter_upwards [mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin] with t h ne
    exact fun ht => h ⟨ht,ne⟩
  have away : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ p j :=
    eventually_all.mpr fun j => eventually_ne_nhds (off j)
  apply ct.frequently
  exact (clear.and (ct.eventually away)).frequently.mono fun t ht =>
    ⟨ht.2,rfl,(det_ne_iff_bijective _).mp (fun e => ht.1 ⟨ht.2,e⟩)⟩

theorem increase (hn : 0 < n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q c z) (off : ∀ j, x ≠ p j) (val : field p q x = c)
    (extra : ∀ j, x ≠ z j) :
    ∃ᶠ y in 𝓝 x, ∃ w : Option (Fin m) → Space,
      w none = y ∧ Sample p q (field p q y) w := by
  obtain ⟨g,base,cont,reg⟩ := LevelBranch.persist hp hq s
  let a (y : Space) := (p,q,field p q y)
  have ct : Tendsto a (𝓝 x) (𝓝 (p,q,c)) := by
    rw [← val]
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (hasStrictFDerivAt_field off).continuousAt)
  have sep : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ g (a y) j := by
    refine eventually_all.mpr fun j => ?_
    have cy : ContinuousAt (fun y => g (a y) j) x := by
      simpa only [ContinuousAt,Function.comp_def,a,val] using
        (continuousAt_pi.mp cont j).tendsto.comp ct
    exact (continuousAt_id.ne_iff_eventually_ne cy).mp (by simpa [a,val,base] using extra j)
  apply ((dense hp hq ⟨0,hn⟩ off).and_eventually (sep.and (ct.eventually reg))).mono
  rintro y ⟨new,distinct,_,_,old,_⟩
  refine ⟨LevelEscape.join y (g (a y)),rfl,?_,?_⟩
  · rintro (_|i) (_|j) eq
    · rfl
    · exact (distinct j eq).elim
    · exact (distinct i eq.symm).elim
    exact congrArg some (old.inj eq)
  rintro (_|i)
  · exact new
  exact old.reg i

/-- An exhaustive list of all off-site preimages, each regular. -/
structure Exact (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (z : Fin m → Space) :
    Prop extends Sample p q c z where
  all : ∀ x, (∀ i, x ≠ p i) → field p q x = c → ∃ j, z j = x

theorem complete (hn : 0 < n) (hc : c ≠ 0) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) (eq : m = maximum c n) : Exact p q c z := by
  refine ⟨s,?_⟩
  intro x off val
  by_contra! extra
  have nz := (hasStrictFDerivAt_field (q := q) off).continuousAt.eventually_ne
    (val.trans_ne hc)
  have more := increase hn hp hq s off val (fun j => (extra j).symm)
  obtain ⟨y,⟨w,_,hit⟩,live⟩ := (more.and_eventually nz).exists
  have bad := LevelRecord.le hn live (member hp hq hit)
  rw [Fintype.card_option,Fintype.card_fin,any_target live hc] at bad
  omega

theorem chamber (hn : 0 < n) (hc : c ≠ 0) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q c z) (eq : m = maximum c n) :
    ∃ g : LevelBranch.Param (Fin n) → Fin m → Space, g (p,q,c) = z ∧
      ContinuousAt g (p,q,c) ∧ ∀ᶠ t in 𝓝 (p,q,c), Function.Injective t.1 ∧
        (∀ i, 0 < q i * t.2.1 i) ∧ t.2.2 ≠ 0 ∧ Exact t.1 t.2.1 t.2.2 (g t) ∧
        ∀ j, 0 < (fderiv ℝ (field p q) (z j)).det *
          (fderiv ℝ (field t.1 t.2.1) (g t j)).det := by
  obtain ⟨g,base,cont,near⟩ := LevelBranch.persist hp hq s
  have nz : ∀ᶠ t in 𝓝 (p,q,c), t.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne hc
  refine ⟨g,base,cont,?_⟩
  filter_upwards [near,nz] with t h live
  exact ⟨h.1,h.2.1,live,complete hn live h.1
    (fun i => right_ne_zero_of_mul (h.2.1 i).ne') h.2.2.1
    (eq.trans (any_target hc live n)),h.2.2.2⟩

theorem realize (hn : 0 < n) (hc : c ≠ 0) :
    ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin (maximum c n) → Space),
      Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ Exact p q c z := by
  obtain ⟨a,b,y,ha,hb,s⟩ := LevelRecord.attain hn hc
  exact ⟨a,b,y,ha,hb,complete hn hc ha hb s rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelPeak
