import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTerminal

/-! # Compare orientations along a target path

Count starts with noncompact regular components separately for each
determinant sign. The difference between the exact endpoint populations
is bounded by twice the number of such starts of either one sign. On a
path avoiding zero these starts are exactly the ones reaching singularities.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCount

open Electrostatics Level LevelPeak RayChart RayEnd Finset
set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v : unitInterval → Space}
  {z : Fin m → Space} {w : Fin k → Space}

def side (b : Bool) (r : ℝ) : Prop := if b then 0 < r else r < 0

def starts (v : unitInterval → Space) (s : Sample p q (v 0) z) (j : Fin m) : locus p q v :=
  ⟨(0,z j),s.reg j⟩

def group (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space) (b : Bool) :=
  univ.filter fun j => side b (LevelBalance.volume p q z j)

def lost (v : unitInterval → Space) (s : Sample p q (v 0) z) (b : Bool) :=
  (group p q z b).filter fun j => ¬IsCompact (arc (starts v s j))

def reached (v : unitInterval → Space) (s : Sample p q (v 0) z) (b : Bool) :=
  (group p q z b).filter fun j => Stops (starts v s j)

theorem side_transport {a b : locus p q v} {d : Bool} (h : b ∈ connectedComponent a)
    (init : side d (volume a)) : side d (volume b) := by
  cases d <;> simp only [side,Bool.false_eq_true,if_false,if_true] at init ⊢
  · exact neg_of_mul_pos_right (orientation h) init.le
  exact pos_of_mul_pos_right (orientation h) init.le

theorem compare (cv : Continuous v) (s : Sample p q (v 0) z) (e : Exact p q (v 1) w)
    (b : Bool) :
    (group p q z b).card ≤ (group p q w b).card + (lost v s b).card := by
  let K := (group p q z b).filter fun j => IsCompact (arc (starts v s j))
  have assign (j : K) : ∃ i : group p q w b, ∃ u ∈ connectedComponent (starts v s j),
      time u = 1 ∧ point u = w i := by
    obtain ⟨mem,cp⟩ := mem_filter.mp j.property
    obtain ⟨u,hu,t⟩ := top cv rfl cp
    have r := reg u
    rw [t] at r
    obtain ⟨i,eq⟩ := e.all _ r.off r.value
    have sig := side_transport (d := b) hu (mem_filter.mp mem).2
    have inside : i ∈ group p q w b := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [LevelBalance.volume,eq]
      exact sig
    exact ⟨⟨i,inside⟩,u,hu,t,eq.symm⟩
  choose f u join timeU pointU using assign
  have inj : Function.Injective f := by
    intro j l eq
    have pair : u j = u l := Subtype.ext (Prod.ext ((timeU j).trans (timeU l).symm)
      ((pointU j).trans ((congrArg (fun i => w i.val) eq).trans (pointU l).symm)))
    have same := same_start cv (a := starts v s j) (b := starts v s l) rfl
      (join j) (pair.symm ▸ join l)
    exact Subtype.ext (s.inj (congrArg point same))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  have sum : K.card + (lost v s b).card = (group p q z b).card :=
    card_filter_add_card_filter_not _
  omega

theorem difference (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (first : v 0 ≠ 0) (last : v 1 ≠ 0)
    (s : Exact p q (v 0) z) (e : Exact p q (v 1) w) (b : Bool) :
    m ≤ k + 2 * (lost v s.toSample b).card := by
  have init := LevelBalance.counts first hp hq s
  have final := LevelBalance.counts last hp hq e
  have le := compare cv s.toSample e b
  cases b <;> simp only [group,side,Bool.false_eq_true,if_false,if_true] at le <;>
    unfold LevelBalance.pos LevelBalance.neg at init final <;> omega

theorem avoid (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (nz : ∀ t, v t ≠ 0) (s : Sample p q (v 0) z) (b : Bool) :
    lost v s b = reached v s b := by
  unfold lost reached
  apply filter_congr
  intro j _
  rw [classify hp hq cv]
  exact ⟨fun h => h.resolve_right (fun ⟨t,ht,_⟩ => nz t ht),Or.inl⟩

theorem lower (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (cv : Continuous v) (nz : ∀ t, v t ≠ 0)
    (s : Exact p q (v 0) z) (e : Exact p q (v 1) w) (b : Bool) :
    m ≤ k + 2 * (reached v s.toSample b).card := by
  rw [← avoid hp hq cv nz]
  exact difference hp hq cv (nz _) (nz _) s e b

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCount
