import Max.Hypotheses.PolyMax.LocalDegree

/-! # Cut bounds in a directed multigraph

An edge has its own name even if both vertices are repeated. A
balanced set of names admits a permutation taking the end of each
edge to the beginning of the next. If every head occurs as a tail,
there is a nonempty such set.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCut

open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {E V : Type*} {s t : E → V} {F G : Finset E} {b : ℕ}

def count (s : E → V) (F : Finset E) (P : V → Prop) := (F.filter fun e => P (s e)).card

def Budget (s t : E → V) (F : Finset E) (b : ℕ) :=
  ∀ P : V → Prop, count s F P ≤ count t F P + b

def Balanced (s t : E → V) (F : Finset E) :=
  ∀ P : V → Prop, count s F P = count t F P

def signal (P : V → Prop) (x : V) : ℝ := if P x then 1 else -1

theorem net (P : V → Prop) (s : E → V) (F : Finset E) :
    ∑ e ∈ F, signal P (s e) = 2*(count s F P : ℝ) - F.card := by
  have eq := card_filter_add_card_filter_not (s := F) (fun e => P (s e))
  have sum : (count s F P : ℝ) + (F.filter (fun e => ¬ P (s e))).card = F.card := by
    exact_mod_cast eq
  simp only [signal,sum_ite,sum_const,nsmul_eq_mul,mul_one,mul_neg]
  unfold count at *
  linarith

theorem budget (h : ∀ P : V → Prop,
    ∑ e ∈ F, (signal P (s e) - signal P (t e)) ≤ b) :
    Budget s t F b := by
  intro P
  have le := h P
  rw [sum_sub_distrib,net,net] at le
  suffices (count s F P : ℝ) ≤ count t F P + (b : ℝ) by exact_mod_cast this
  linarith [Nat.cast_nonneg (α := ℝ) b]

theorem Balanced.permutation (h : Balanced s t F) :
    ∃ next : ↥F ≃ ↥F, ∀ e, s (next e) = t e := by
  let f := fun e : ↥F => t e
  let g := fun e : ↥F => s e
  have eq (v : V) : Fintype.card {e // f e = v} = Fintype.card {e // g e = v} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have total (u : E → V) : (univ.filter fun e : ↥F => u e = v).card =
        count u F (· = v) := by
      refine card_bij (fun e _ => e.val)
        (fun e he => mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) ?_
      intro e he
      exact ⟨⟨e,(mem_filter.mp he).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩,rfl⟩
    exact (total t).trans ((h _).symm.trans (total s).symm)
  let a (v : V) := Fintype.equivOfCardEq (eq v)
  exact ⟨Equiv.ofFiberEquiv a,Equiv.ofFiberEquiv_map a⟩

theorem circuit [DecidableEq V] (nonempty : F.Nonempty) (sub : F.image t ⊆ F.image s) :
    ∃ G ⊆ F, G.Nonempty ∧ Balanced s t G := by
  have step (e : E) : ∃ a, e ∈ F → a ∈ F ∧ s a = t e := by
    by_cases mem : e ∈ F
    · obtain ⟨a,h⟩ := mem_image.mp (sub (mem_image_of_mem t mem))
      exact ⟨a,fun _ => h⟩
    exact ⟨e,fun m => (mem m).elim⟩
  choose f next using step
  let A := F.powerset.filter fun G => G.Nonempty ∧ G.image f ⊆ G
  have live : F ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl F),nonempty,?_⟩
    rintro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (next e he).1
  obtain ⟨G,hG,low⟩ := A.exists_min_image card ⟨F,live⟩
  obtain ⟨le,ne,cl⟩ := mem_filter.mp hG
  have home := mem_powerset.mp le
  have image : G.image f ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (cl.trans home),ne.image f,image_mono f cl⟩
  have same : G.image f = G := eq_of_subset_of_card_le cl (low _ image)
  have inj : Set.InjOn f G := card_image_iff.mp (congrArg card same)
  refine ⟨G,home,ne,fun P => Eq.symm ?_⟩
  refine card_bij (fun e _ => f e) ?_ ?_ ?_
  · intro e he
    obtain ⟨mem,hit⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨cl (mem_image_of_mem f mem),by rw [(next _ (home mem)).2]; exact hit⟩
  · exact fun _ a _ b eq => inj (mem_filter.mp a).1 (mem_filter.mp b).1 eq
  intro e he
  obtain ⟨mem,hit⟩ := mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (show e ∈ G.image f by rwa [same])
  exact ⟨a,mem_filter.mpr ⟨ha,by rwa [← (next _ (home ha)).2]⟩,rfl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCycleCut
