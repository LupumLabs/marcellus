import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesEstimate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalCost

/-! # Selecting a positive signed moment on a physical cone

The first n positive powers of the n defects suffice. If every one
of these vector moments vanished, so would the full physical field.
The signed pivot is a single rational reading on a fixed half-space.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFrame

open Electrostatics RayRationalFrame RaySeriesPower RayRationalSource
open Conditioned.InvCube Finset
set_option autoImplicit false
noncomputable section

abbrev Row (n : ℕ) := Fin 3 × Fin n
abbrev Key (n : ℕ) := Chart n × Row n × Bool

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Chart n}
  {x : Space} {a : Key n}

def factor (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n)
    (k : Fin 3) (j : Fin n) (x : Space) :=
  q j * (x-p j) k / lengthAt p f j x ^ 3

def moment (p : Fin n → Space) (q : Fin n → ℝ) (f : Chart n) (r : Row n) :=
  term univ (defect p f) (factor p q f r.1) (r.2.val+1)

def pivot (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (x : Space) :=
  RayDial.sign a.2.2 * moment p q a.1 a.2.1 x

structure Ready (p : Fin n → Space) (q : Fin n → ℝ) (a : Key n) (x : Space) : Prop where
  cone : Fits p a.1 x
  pos : 0 < pivot p q a x
  high : ∀ r, |moment p q a.1 r x| ≤ pivot p q a x

theorem expand (q : Fin n → ℝ) (pos : 0 < height p f x) (off : ∀ i, x ≠ p i)
    (k : Fin 3) :
    field p q x k = ∑ j, factor p q f k j x * value (defect p f j x) := by
  rw [field,WithLp.ofLp_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply,smul_eq_mul,weight,factor,value_eq pos (off i)]
  have live := length_pos pos i
  field_simp

theorem silent (cone : Fits p f x) (flat : ∀ r, moment p q f r x = 0) :
    field p q x = 0 := by
  have off (i) := dist_pos.mp (cone.pos.trans_le (cone.lower.trans (cone.near i)))
  ext k
  rw [expand q cone.pos off]
  refine RaySeriesEstimate.zero (fun i _ => ⟨(inside cone i).1,
    (inside cone i).2.trans_lt (by norm_num)⟩) ?_
  intro j hj
  rw [card_univ,Fintype.card_fin] at hj
  exact flat (k,⟨j,hj⟩)

theorem choose [NeZero n] (off : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    ∃ a, Ready p q a x := by
  obtain ⟨g,cone⟩ := select off
  obtain ⟨r,_,top⟩ := exists_max_image univ (fun r => |moment p q g r x|) univ_nonempty
  let b := RayDial.slot (moment p q g r x)
  have eq : pivot p q (g,r,b) x = |moment p q g r x| := RayDial.signed _
  refine ⟨(g,r,b),cone,?_,fun s => (top s (mem_univ _)).trans_eq eq.symm⟩
  rw [eq]
  by_contra! bad
  exact nz (silent cone (fun s => abs_nonpos_iff.mp ((top s (mem_univ _)).trans bad)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySeriesFrame
