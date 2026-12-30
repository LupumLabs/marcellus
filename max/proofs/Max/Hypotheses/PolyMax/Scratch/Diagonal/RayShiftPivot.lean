import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftAnchor

/-! # Selecting a nonzero signed pivot, also at a zero of the field

Every shift works at nonzero field. At zero field one selected
shift suffices when some location has nonzero net strength. The
maximum includes all three physical anchor coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPivot

open Finset Electrostatics RayRationalFrame RayShiftFrame RayShiftMoment RayShiftChoice
open RayShiftGrid Resolution.SplitScale RayShiftNodes
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Label (n : ℕ) := Fin 3 ⊕ Row n

abbrev Key (n : ℕ) := Chart n × Fin (width n) × Label n × Bool

def entry {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (β : ℝ) :
    Label n → Space → ℝ
  | .inl k => RayShiftAnchor.anchor p q f k
  | .inr r => moment p q f β r

def shift {n : ℕ} (a : Key n) := point a.2.1

def pivot {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (x : Space) :=
  RayDial.sign a.2.2.2 * entry p q a.1 (shift a) a.2.2.1 x

structure Ready {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (x : Space) : Prop where
  cone : Fits p a.1 x
  pos : 0 < pivot p q a x
  high : ∀ i, |entry p q a.1 (shift a) i x| ≤ pivot p q a x

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {f : Chart n} {β B : ℝ} {a : Key n}

def group (p : Fin n → Space) (i : Fin n) := univ.filter fun j => p j = p i

def Live (p : Fin n → Space) (q : Fin n → ℝ) := ∃ i, (∑ j ∈ group p i, q j) ≠ 0

theorem injective (hp : Function.Injective p) (active : ∃ i, q i ≠ 0) : Live p q := by
  obtain ⟨i,hi⟩ := active
  have eq : group p i = {i} := by ext; simp [group,hp.eq_iff]
  exact ⟨i,by simpa [eq] using hi⟩

theorem signal (nz : field p q x ≠ 0) : Live p q := by
  by_contra dead
  unfold Live at dead
  push Not at dead
  apply nz
  have sub (i) (_ : i ∈ univ) : p i ∈ univ.image p := mem_image_of_mem _ (mem_univ _)
  rw [field,← sum_fiberwise_of_maps_to sub]
  apply sum_eq_zero
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  change ∑ j ∈ group p i, (q j / dist x (p j)^3) • (x-p j) = 0
  trans ∑ j ∈ group p i, (q j / dist x (p i)^3) • (x-p i)
  · exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [← sum_smul,← sum_div,dead,zero_div,zero_smul]

theorem max_eq (h : Ready p q a x) :
    pivot p q a x = |entry p q a.1 (shift a) a.2.2.1 x| := by
  rw [← abs_of_pos h.pos,pivot,abs_mul,show |RayDial.sign a.2.2.2| = 1 by
    unfold RayDial.sign; split <;> norm_num,one_mul]

theorem ceiling (h : Ready p q a x) :
    Ceiling p q a.1 (shift a) x (pivot p q a x) :=
  fun r => h.high (.inr r)

theorem base (h : Ready p q a x) (k : Fin 3) :
    |RayShiftAnchor.anchor p q a.1 k x| ≤ pivot p q a x := h.high (.inl k)

variable [NeZero n]

theorem positive (h : Fits p f x) (choice : Chosen p f x β)
    (live : Live p q) (top : Ceiling p q f β x B) : 0 < B := by
  obtain ⟨i,hi⟩ := live
  have sep (j) (hj : j ∈ univ \ group p i) : p i ≠ p j :=
    fun eq => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)
  have zero : RayShiftCluster.toll p q x i (group p i) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [(mem_filter.mp hj).2,dist_self,mul_zero,zero_div]
  have test := RayShiftCluster.cluster h choice top
    (show i ∈ group p i from mem_filter.mpr ⟨mem_univ _,rfl⟩)
  rw [zero,mul_zero,add_zero] at test
  have g : 0 < gap p x := (RayShiftTransport.nearest_eq h).symm ▸ rpos h f.1
  exact lt_of_lt_of_le (mul_pos
    (div_pos (mul_pos g (abs_pos.mpr hi)) (mul_pos (by norm_num) (pow_pos (rpos h i) _)))
    (RayShiftMask.live h sep)) test

theorem silent (h : Fits p f x) (sm : Small β)
    (flat : ∀ r, entry p q f β r x = 0) : field p q x = 0 := by
  ext k
  rw [RayShiftAnchor.vanish h sm (fun r => flat (.inr r))]
  exact flat (.inl k)

theorem choose (h : Fits p f x) (j : Fin (width n))
    (hit : field p q x ≠ 0 ∨ Live p q ∧ Chosen p f x (point j)) :
    ∃ a, Ready p q a x ∧ a.1 = f ∧ a.2.1 = j := by
  obtain ⟨r,_,top⟩ := exists_max_image univ
    (fun r => |entry p q f (point j) r x|) univ_nonempty
  let a : Key n := (f,j,r,RayDial.slot (entry p q f (point j) r x))
  have eq : pivot p q a x = |entry p q f (point j) r x| := RayDial.signed _
  have high (i) : |entry p q f (point j) i x| ≤ pivot p q a x :=
    (top i (mem_univ _)).trans_eq eq.symm
  refine ⟨a,⟨h,?_,high⟩,rfl,rfl⟩
  rcases hit with nz|⟨live,choice⟩
  · by_contra! bad
    exact nz (silent h (RayShiftGrid.small j)
      (fun i => abs_nonpos_iff.mp ((high i).trans bad)))
  exact positive h choice live (fun r => high (.inr r))

theorem select (h : Fits p f x) (live : Live p q) :
    ∃ a, Ready p q a x ∧ a.1 = f ∧ Chosen p f x (shift a) := by
  obtain ⟨j,choice⟩ := common h
  obtain ⟨a,ready,eq,tag⟩ := choose h j (Or.inr ⟨live,choice⟩)
  exact ⟨a,ready,eq,by rwa [shift,tag]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftPivot
