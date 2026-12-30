import Max.Hypotheses.PolyMax.Challenge.Folds
import Max.Hypotheses.PolyMax.Challenge.Path.Generic

/-! # Moving the sites through a prescribed range of counts -/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology Gluing Folds

set_option autoImplicit false
noncomputable section

variable {n k l m : ℕ} {path : ℝ → P n} {c : ℝ}

structure Motion (path : ℝ → P n) (c : ℝ) (k l : ℕ) : Prop where
  pos : 0 < c
  ct : Continuous path
  good : ∀ t ∈ Icc 0 c, Good (path t)
  start : AtCount (path 0) k
  finish : AtCount (path c) l
  change : ∀ t ∈ Icc 0 c, Window path t

theorem Motion.of_simple (pos : 0 < c) (sm : ContDiff ℝ 2 path)
    (start : AtCount (path 0) k) (finish : AtCount (path c) l)
    (generic : ∀ t ∈ Icc 0 c, Good (path t) ∧ Simple path t) :
    Motion path c k l := by
  refine ⟨pos,sm.continuous,fun t ht => (generic t ht).1,start,finish,fun t ht => ?_⟩
  obtain ⟨ok,simple⟩ := generic t ht
  obtain ⟨i,h⟩ := simple.local_count sm ok
  refine ⟨i,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨reg,j,count,size⟩ := hs
  exact ⟨j,⟨reg,count⟩,size⟩

theorem Motion.attain (h : Motion path c k l) (lo : l ≤ m) (hi : m ≤ k)
    (parity : (m+1)%2 = n%2) : ∃ t ∈ Icc 0 c, AtCount (path t) m :=
  intermediate h.pos h.ct h.good h.start h.finish h.change lo hi parity

/-- One vector of strengths and one segment suffice for the entire interval.
The strengths keep their individual signs and the sign of their sum. -/
theorem descend (A : Sample n k) :
    ∃ q : Fin n → ℝ, (∀ i, 0 < A.q i * q i) ∧ 0 < (∑ i, A.q i) * (∑ i, q i) ∧
      ∃ l ≤ n-1, ∃ c path, Straight path q ∧ Motion path c k l := by
  obtain ⟨l,le,c,pos,f,sm,⟨q,h⟩,first,last,through⟩ := generic_path A
  have signs := (through 0 (left_mem_Icc.mpr pos.le)).2.2
  obtain ⟨p,v,eq⟩ := h
  rw [eq] at signs
  exact ⟨q,signs.1,signs.2,l,le,c,f,⟨p,v,eq⟩,
    Motion.of_simple pos sm first last fun t ht => ⟨(through t ht).1,(through t ht).2.1⟩⟩

theorem realize (A : Sample n k) (lo : n-1 ≤ m) (hi : m ≤ k) (parity : (m+1)%2 = n%2) :
    ∃ B : Sample n m, (∀ i, 0 < A.q i * B.q i) ∧ 0 < (∑ i, A.q i) * (∑ i, B.q i) := by
  obtain ⟨q,signs,mass,l,le,c,path,⟨p,v,eq⟩,move⟩ := descend A
  obtain ⟨t,ht,h⟩ := move.attain (le.trans lo) hi parity
  obtain ⟨B,_,same⟩ := h.sample (move.good t ht)
  rw [eq] at same
  exact ⟨B,by rw [same]; exact signs,by rw [same]; exact mass⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
