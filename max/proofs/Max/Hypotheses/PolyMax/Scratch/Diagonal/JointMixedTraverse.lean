import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedForm

/-! # Repeat a bounded-time locus polynomially

Every traversal of the open time interval gives a separate copy
of every component. The halfway slice is excluded, so no connected
set can join the two sides of a new traversal.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTraverse

open Set JointMixedForm
open scoped Classical

set_option autoImplicit false
noncomputable section

abbrev Point := ℝ × Space

def project (w : Point) : Point := (foldTime w.1,w.2)
def pull (k : ℕ) (A : Set Point) := {w : Point | (clock k w.1,w.2) ∈ A}
def Within (A : Set Point) := ∀ w ∈ A, w.1 ∈ Ioo (0:ℝ) 1

variable {A B : Set Point} {x y : Point}

theorem within (h : Within A) (k : ℕ) : Within (pull k A) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro w hw
    have pos : 0 < 4*w.1*(1-w.1) := (ih (project w) hw).1
    constructor <;> nlinarith [sq_nonneg w.1,(sq_nonneg (w.1-1))]

theorem cont : Continuous project := by unfold project foldTime; fun_prop

theorem separated (outer : Within B) (hx : x ∈ project ⁻¹' B) (hy : y ∈ project ⁻¹' B)
    (eq : connectedComponentIn (project ⁻¹' B) x = connectedComponentIn (project ⁻¹' B) y) :
    connectedComponentIn B (project x) = connectedComponentIn B (project y) ∧
    ¬ (x.1 < 1/2 ∧ 1/2 < y.1) := by
  have ax := mem_connectedComponentIn hx
  have ay : y ∈ connectedComponentIn (project ⁻¹' B) x := by
    rw [eq]
    exact mem_connectedComponentIn hy
  constructor
  · exact connectedComponentIn_eq
      (connectedComponentIn_mono _ (image_preimage_subset project B)
        (cont.mapsTo_connectedComponentIn hx ay))
  rintro ⟨l,r⟩
  obtain ⟨w,mem,atMid⟩ := isPreconnected_connectedComponentIn.intermediate_value ax ay
    continuous_fst.continuousOn (show (1/2:ℝ) ∈ Icc x.1 y.1 from ⟨l.le,r.le⟩)
  have bad : foldTime w.1 < 1 := (outer (project w) (connectedComponentIn_subset (project ⁻¹' B) x mem)).2
  rw [atMid,foldTime] at bad
  norm_num at bad

theorem both (h : x.1 ∈ Ioo (0:ℝ) 1) :
    ∃ u v : Point, project u = x ∧ project v = x ∧ u.1 < 1/2 ∧ 1/2 < v.1 := by
  have hf : Continuous foldTime := by unfold foldTime; fun_prop
  have a : foldTime 0 = 0 := by norm_num [foldTime]
  have b : foldTime (1/2) = 1 := by norm_num [foldTime]
  have c : foldTime 1 = 0 := by norm_num [foldTime]
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) hf.continuousOn
    (show x.1 ∈ Icc (foldTime 0) (foldTime (1/2)) by rw [a,b]; exact ⟨h.1.le,h.2.le⟩)
  obtain ⟨t,ht,f⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 1) hf.continuousOn
    (show x.1 ∈ Icc (foldTime 1) (foldTime (1/2)) by rw [c,b]; exact ⟨h.1.le,h.2.le⟩)
  refine ⟨(s,x.2),(t,x.2),Prod.ext e rfl,Prod.ext f rfl,hs.2.lt_of_ne ?_,ht.1.lt_of_ne ?_⟩
  · rintro rfl
    exact h.2.ne (e.symm.trans b)
  rintro rfl
  exact h.2.ne (f.symm.trans b)

theorem twice (inner : Within A) (outer : Within B) (sub : A ⊆ B)
    {ι : Type} {f : ι → Point} (mem : ∀ i, f i ∈ A)
    (sep : Function.Injective fun i => connectedComponentIn B (f i)) :
    ∃ g : Bool × ι → Point, (∀ i, g i ∈ project ⁻¹' A) ∧
      Function.Injective fun i => connectedComponentIn (project ⁻¹' B) (g i) := by
  choose u v left right early late using fun i => both (inner (f i) (mem i))
  let g : Bool × ι → Point := fun i => if i.1 then v i.2 else u i.2
  have back (i) : project (g i) = f i.2 := by unfold g; split <;> simp [left,right]
  have inside (i) : g i ∈ project ⁻¹' A := by rw [mem_preimage,back]; exact mem _
  have high (i) : g i ∈ project ⁻¹' B := sub (inside i)
  refine ⟨g,inside,?_⟩
  intro i j eq
  have same := (separated outer (high i) (high j) eq).1
  rw [back,back] at same
  refine Prod.ext ?_ (sep same)
  rcases i with ⟨_|_,a⟩ <;> rcases j with ⟨_|_,b⟩
  · rfl
  · exact ((separated outer (high (false,a)) (high (true,b)) eq).2 ⟨early a,late b⟩).elim
  · exact ((separated outer (high (false,b)) (high (true,a)) eq.symm).2 ⟨early b,late a⟩).elim
  rfl

theorem copies (inner : Within A) (outer : Within B) (sub : A ⊆ B)
    (T : Finset Point) (mem : ∀ x ∈ T, x ∈ A)
    (sep : InjOn (connectedComponentIn B) (T : Set Point)) (k : ℕ) :
    ∃ U : Finset Point, U.card = 2^k*T.card ∧ (∀ x ∈ U, x ∈ pull k A) ∧
      InjOn (connectedComponentIn (pull k B)) (U : Set Point) := by
  induction k with
  | zero => exact ⟨T,by simp,mem,sep⟩
  | succ k ih =>
    obtain ⟨U,sz,hU,distinct⟩ := ih
    obtain ⟨g,inside,inj⟩ := twice (within inner k) (within outer k) (fun _ h => sub h)
      (fun x : U => hU _ x.property) (fun _ _ e => Subtype.ext (distinct
        (Subtype.property _) (Subtype.property _) e))
    have gi : Function.Injective g := fun _ _ e => inj (congrArg _ e)
    refine ⟨Finset.univ.image g,?_,?_,?_⟩
    · rw [Finset.card_image_of_injective _ gi,Finset.card_univ,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_coe,sz,pow_succ']
      ring
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact inside i
    intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (inj e)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTraverse
