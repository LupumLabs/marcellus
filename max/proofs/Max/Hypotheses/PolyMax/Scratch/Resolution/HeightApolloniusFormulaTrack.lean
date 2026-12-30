import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormula
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackRadius

/-! # Clearing arbitrary polynomial secants with one common radius product

At a multiplication gate the unweighted value of one factor
already has the promised degree cost. Consequently the two secants
can share the original denominator. Its degree b is independent
of how many times a particular radius appears in the expression.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTrack

open HeightApolloniusFormula HeightApolloniusTrack HeightApolloniusSpace
open HeightApolloniusCost Finset

set_option autoImplicit false
noncomputable section

variable {b d e : ℕ} {J : Type*} {r : Fin b → Space} {y : Space} {x : J → Space}
  {M : J → ℝ} {f g : Space → ℝ}

def factor (r : Fin b → Space) (x : J → Space) (y : Space) (i : Fin b) (z : J) :=
  dist (x z) (r i) + dist y (r i)

def weight (r : Fin b → Space) (x : J → Space) (y : Space) (z : J) :=
  ∏ i, factor r x y i z

theorem positive (off : Off r y) (z : J) : 0 < weight r x y z :=
  prod_pos fun i _ => add_pos_of_nonneg_of_pos dist_nonneg (dist_pos.mpr (off i))

theorem simple (r : Fin b → Space) (x : J → Space) (y : Space) (i : Fin b) :
    Cost r x 1 (factor r x y i) :=
  plus (HeightApolloniusRadii.radius i) (HeightApolloniusCost.fixed (dist y (r i)))

theorem low (r : Fin b → Space) (x : J → Space) (y : Space) :
    Cost r x b (weight r x y) := by
  have h := product univ (F := factor r x y) fun i _ => simple r x y i
  rwa [card_univ,Fintype.card_fin,mul_one] at h

theorem radius (off : Off r y) (i : Fin b) :
    Track r x y (weight r x y) (b+1) (fun t => dist t (r i)) := by
  let T := univ.erase i
  have h := product T (F := factor r x y) fun j _ => simple r x y j
  have len : T.card + 1 = b := by simpa [T] using card_erase_add_one (s := univ) (mem_univ i)
  rw [show b+1 = 2+T.card*1 by omega]
  exact (HeightApolloniusTrackRadius.radius (x := x) off i).adjust h
    fun z => (mul_prod_erase _ _ (mem_univ i)).symm

theorem multiply (hf : Track r x y M (b+d) f) (hg : Track r x y M (b+e) g)
    (val : Cost r x d (fun z => f (x z))) :
    Track r x y M (b+(d+e)) (fun t => f t * g t) := by
  obtain ⟨L,s,a,u⟩ := hf.forms
  obtain ⟨K,t,c,w⟩ := hg.forms
  have base := times val hg.value
  rw [Nat.add_left_comm] at base
  refine ⟨enlarge hf.weight (by omega),change base (fun _ => mul_left_comm ..),
    fun z => f (x z) • K z + g y • L z,?_,?_,?_⟩
  · intro z
    rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,s,t,smul_eq_mul,smul_eq_mul]
    ring
  · intro z eq
    dsimp only
    rw [eq]
    exact (a z eq).fun_mul (c z eq)
  intro v
  have main := times val (w v)
  rw [Nat.add_left_comm] at main
  refine change (plus main (HeightApolloniusCost.scale (g y) (enlarge (u v) (by omega))))
    fun z => ?_
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem all (off : Off r y) (h : Built r d f) :
    Track r x y (weight r x y) (b+d) f := by
  induction h with
  | const c => exact Track.const (low r x y) c
  | coord k =>
    have h : Track r x y (fun _ => 1) 1 (fun t => t k) := by
      simpa only [sub_zero] using!
        HeightApolloniusTrackRing.translated (p := r) (x := x) (y := y) 0 k
    rw [Nat.add_comm]
    exact h.adjust (low r x y) fun _ => (one_mul _).symm
  | radius i => exact radius off i
  | add _ _ hf hg => exact hf.add hg
  | mul a _ hf hg => exact multiply hf hg (a.cost _)
  | raise _ le hf => exact hf.raise (Nat.add_le_add_left le b)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaTrack
