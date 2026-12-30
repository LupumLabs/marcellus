import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorRows

/-! # Preserving the start and all requested markers

For any family of at most 2^(e/8) affordable tests, retain every
start but a 2^(−floor(e/8)) fraction. Each retained start belongs
to all its own requested companion sets. Each set lies in the same
retained population, has strict angular separation between rows,
keeps the required tubes, and matches the start's preassigned
markers at all tested columns.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchors

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness
open HeightApolloniusWord HeightApolloniusCluster HeightApolloniusAnchorRows
open HeightApolloniusRich HeightApolloniusPanel Finset

set_option autoImplicit false
noncomputable section

variable {n d b e : ℕ} {A : Table n} {V U : Finset Space}
  {D : Option (Fin n) → Set Space} {f : Tags n} {E : Finset (Test n)}

def Anchored (A : Table n) (e b : ℕ) (D : Option (Fin n) → Set Space)
    (f : Tags n) (E : Finset (Test n)) (U : Finset Space) :=
  ∀ x ∈ U, ∀ a ∈ E, ∃ W ⊆ U, x ∈ W ∧ 2^(e/4) < W.card ∧
    ArcJoint.Shared A e x a.1 W ∧ ArcJoint.Separate A W ∧ Cluster A D b a.2 W ∧
    ∀ j ∈ a.2, ∀ y ∈ W, f j y = f j x

def Keeps (A : Table n) (e b : ℕ) (D : Option (Fin n) → Set Space) (V : Finset Space)
    (f : Tags n) :=
  Tagging A V D b f ∧ ∀ E : Finset (Test n), Family A e b E →
    ∃ U ⊆ V, 2^(e/8)*(A.T \ U).card ≤ A.T.card ∧ Anchored A e b D f E U

def Local (A : Table n) (e b : ℕ) :=
  ∃ V ⊆ A.T, (A.T \ V).card ≤ 2^(e/4) ∧ ∃ f : Tags n, Keeps A e b (layer A) V f

def Global (A : Table n) (e b : ℕ) :=
  ∃ V ⊆ A.T, (A.T \ V).card ≤ 2^(e/4) ∧
    ∃ (R : Finset Space) (f : Tags n), (R : Set Space) ⊆ occupied A ∧ R.card ≤ max 1 b ∧
      (∀ j ∈ cols A, ∀ x ∈ V, f j x ∈ R) ∧ Keeps A e b (fun _ => occupied A) V f

variable [NeZero n]

theorem thin (h : Hard A d) (sub : V ⊆ A.T) (inc : U ⊆ V)
    (angle : 2^(e/4)*ArcConflict.loss n ≤ 2^(e/2))
    (tag : Tagging A V D b f) (fam : Family A e b E) (ok : Together A e f E U) :
    Anchored A e b D f E U := by
  intro x hx a ha
  obtain ⟨Y,ys,xy,big,eq⟩ := ok x hx a ha
  obtain ⟨W,ws,xw,num,sep⟩ := ArcJoint.thin h ((ys.trans inc).trans sub) xy
  have room := lt_of_mul_lt_mul_right ((angle.trans_lt big).trans_le num) (Nat.zero_le _)
  have match' (y) (hy : y ∈ W) := eq y (ws hy)
  have wv := (ws.trans ys).trans inc
  exact ⟨W,ws.trans ys,xw,room,cells h (wv.trans sub) (fam.2 a ha) match',sep,
    cluster tag wv xw (fam.2 a ha) match',
    fun _ hj y hy => TubeWords.same (congrArg Prod.snd (match' y hy)) hj⟩

theorem keep (h : Hard A d) (he : 8 ≤ Rates.depth n d)
    (angle : 2^(Rates.depth n d/4)*ArcConflict.loss n ≤ 2^(Rates.depth n d/2))
    (sub : V ⊆ A.T) (few : (A.T \ V).card ≤ 2^(Rates.depth n d/4)) (tag : Tagging A V D b f) :
    Keeps A (Rates.depth n d) b D V f := by
  refine ⟨tag,?_⟩
  intro E fam
  obtain ⟨U,inc,pay,all⟩ := retain he h.2.2.2.1.le h.2.2.2.2.2.1.joint sub few tag fam
  exact ⟨U,inc,pay,thin h sub inc angle tag fam all⟩

theorem preserve (h : Hard A d) (he : 8 ≤ Rates.depth n d)
    (angle : 2^(Rates.depth n d/4)*ArcConflict.loss n ≤ 2^(Rates.depth n d/2))
    (local' : Marked A (Rates.depth n d) b) (global : Common A (Rates.depth n d) b) :
    Local A (Rates.depth n d) b ∧ Global A (Rates.depth n d) b := by
  constructor
  · obtain ⟨V,sub,few,p⟩ := local'
    obtain ⟨g,tag⟩ := assign p
    exact ⟨V,sub,few,g,keep h he angle sub few tag⟩
  obtain ⟨V,sub,few,R,inR,num,p⟩ := global
  choose! g mem rep using p
  refine ⟨V,sub,few,R,g,inR,num,mem,keep h he angle sub few ?_⟩
  intro j hj
  refine ⟨(card_le_card ?_).trans num,fun x hx => ⟨inR (mem j hj x hx),rep j hj x hx⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem j hj x hx

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchors
