import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBlock
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinSites

/-! # Summing the right-hand sources and changing one actual charge

The anchored background is evaluated before choosing a moving index.
Updating that index on the library path adds exactly one source of
strength minus twice the indicated reversal time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChange

open TwinBlock TwinLayout TwinRows TwinSites TwinModel ReplaySites Electrostatics

set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} {s c : ℝ} {g : Fin m}

def data {n : ℕ} (p : Fin n → Space) (q : Fin n → ℝ) (s : ℝ) :=
  ∑ i, single (point s) (p i) (q i)

theorem rightward (h : s < c) (q : ℝ) :
    Form (single (point s) (point c) q) (-(q/(c-s)^2)) 0 := by
  have p := sub_pos.mpr h
  have a := axial q (sub_ne_zero.mpr h.ne)
  rw [abs_sub_comm,abs_of_pos p] at a
  convert a using 1
  field_simp
  ring

def farData (k : ℕ) (s ε : ℝ) := single (point s) (point 2) (1+ε) +
  ∑ j : Fin k, single (point s) (point (label j)) 1

theorem distant (k : ℕ) (ε : ℝ) (a : s < 2) :
    Form (farData k s ε) (-poles k s ε) 0 := by
  have b := Form.sum (S := Finset.univ) fun (j : Fin k) _ => rightward (a.trans (right j)) 1
  rw [Finset.sum_const_zero,Finset.sum_neg_distrib] at b
  have f := (rightward a (1+ε)).add b
  rwa [zero_add,← neg_add] at f

theorem combine (x p : Space) (a b : ℝ) :
    single x p (a+b) = single x p a + single x p b := by
  apply Prod.ext
  · simp only [single,Prod.fst_add,add_div,add_smul]
  funext v
  simp only [single,Prod.snd_add,Pi.add_apply,mul_add,add_div,add_mul,add_smul]
  abel

theorem update (p : Fin n → Space) (q : Fin n → ℝ) (s : ℝ) (i : Fin n)
    (one : q i = 1) (t : unitInterval) :
    data p (Transport.move q i t) s =
      data p q s + single (point s) (p i) (-2*(t:ℝ)) := by
  have step (j : Fin n) : single (point s) (p j) (Transport.move q i t j) =
      single (point s) (p j) (q j) +
        if j = i then single (point s) (p i) (-2*(t:ℝ)) else 0 := by
    rw [Transport.move,Function.update_apply]
    split
    · rename_i e
      subst j
      rw [one,← combine]
      congr 1
      ring
    exact (add_zero _).symm
  simp only [data,step,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinChange
