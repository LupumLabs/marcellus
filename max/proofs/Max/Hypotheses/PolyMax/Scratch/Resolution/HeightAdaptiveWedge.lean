import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveZone
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCount

/-! # A common frame for all the rows in a direction cell

An occupied direction cell determines one orthogonal frame. Every row
in that cell admits the same direct and reciprocal scales. The common
exceptional set survives the frame change without enlargement.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveWedge

open HeightAdaptiveZone HeightMomentGrid HeightMomentFrame HeightLaurentCount Finset

set_option autoImplicit false
noncomputable section

variable {n b : ℕ} {p : Fin n → Space} {c x : Space} {S : Finset Space}
  {U V : ℝ} {A : Frame}

def ray (c x : Space) := (dist x c)⁻¹ • (x-c)

theorem unit (pos : 0 < dist x c) : ‖ray c x‖ = 1 := by
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    ← dist_eq_norm,inv_mul_cancel₀ pos.ne']

theorem narrow (pos : 0 < dist x c) (low : 8*U ≤ dist x c) (high : 8*dist x c ≤ V)
    (small : dist (A (ray c x)) axis ≤ 1/4096) :
    Region (A c) U V 2 (A x) := by
  let v := A (ray c x)
  have coord (k : Fin 3) : |v k - axis k| ≤ 1/4096 := by
    rw [← PiLp.sub_apply,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (dist_eq_norm (A (ray c x)) axis ▸ small)
  have fst := abs_le.mp (coord 0)
  rw [show axis 0 = 1 by simp [axis]] at fst
  have span : 1/2 ≤ v 0 ∧ v 0 ≤ 2 := by constructor <;> linarith
  have zero : 0 < v 0 := by linarith
  refine ⟨dist x c * v 0,(v 0)⁻¹ • v,mul_pos pos zero,?_,?_,?_,?_,?_⟩
  · rw [PiLp.smul_apply,smul_eq_mul,inv_mul_cancel₀ zero.ne']
  · intro k hk
    have t := coord k
    rw [show axis k = 0 by simp [axis,hk],sub_zero] at t
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr zero),
      inv_mul_eq_div,div_le_iff₀ zero]
    linarith
  · linarith only [low,mul_le_mul_of_nonneg_left span.1 pos.le]
  · linarith only [high,mul_le_mul_of_nonneg_left span.2 pos.le]
  rw [smul_smul,mul_inv_cancel_right₀ zero.ne',show v = A (ray c x) from rfl,
    ← map_smul,ray,smul_inv_smul₀ pos.ne',map_sub,add_sub_cancel]

def Joint (p : Fin n → Space) (c : Space) (b : ℕ) (T : Finset Space) : Prop :=
  ∃ (A : Frame) (U V : ℝ), 0 < U ∧ 0 < V ∧
    (∀ x ∈ T, Region (A c) U V 2 (A x)) ∧
    ∃ E : Finset (Fin n), E.card ≤ 2*b ∧
      ∀ i ∉ E, dist (A c) (A (p i)) ≤ U/1024 ∨ 128*V ≤ dist (A c) (A (p i))

theorem joint (eligible : Eligible p c b S) (ne : S.Nonempty)
    {g : Grid 0 2} (cell : ∀ x ∈ S, box 0 1 g (ray c x)) : Joint p c b S := by
  obtain ⟨U,V,up,vp,band,E,card,clear⟩ := eligible
  obtain ⟨a,ha⟩ := ne
  obtain ⟨A,eq⟩ := place (unit (show 0 < dist a c by linarith [(band a ha).1]))
  refine ⟨A,U,V,up,vp,?_,E,card,fun i hi => ?_⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := band x hx
    refine narrow (by linarith) lo hi ?_
    rw [← eq,A.isometry.dist_eq]
    exact (diameter (by norm_num) (cell x hx) (cell a ha)).trans
      (by norm_num [HeightMomentGrid.width])
  rw [A.isometry.dist_eq]
  exact clear i hi

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveWedge
