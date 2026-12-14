import Mhd.Kyp.Hall.Locality.PhysicalAffineMode
import Mhd.Kyp.Hall.Locality.PhysicalProjection
import Mhd.Kyp.Hall.Locality.RadiusCost

/-!
# Extracting a finite affine test

The symbols of a single kernel have to work at all the live modes of
one real wave basis. Only four entries matter. The correction in the
velocity cross entry is incorporated at displacement zero.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
noncomputable section

open Matrix Mhd.HallCycle Topology Filter

variable {m R : ℕ} [NeZero (2*m)] {K : Kernel m}

/-- A rate-free test on four signed kernels in physical coordinates. -/
def Check (w : Waves m) (R : ℕ) : Prop :=
  ∃ K : Kernel m, Local R K ∧ Matched K ∧ ∀ i, w.s i ≠ 0 →
    let U := symbol K w i
    positive (w.s i) (U 0 1) (U 0 2) (U 1 3) (U 2 3)

private def scale (K : Kernel m) (l d : ℝ) : Kernel m := fun a b t =>
  l * (K a b t - if a = 1 ∧ b = 3 ∧ t = 0 then d else 0)

private theorem local_scale (h : Local R K) (l d : ℝ) : Local R (scale K l d) := by
  intro a b t ht
  have hn : t ≠ 0 := by rintro rfl; simp [distance] at ht
  simp [scale,h _ _ _ ht,hn]

private theorem matched_scale (h : Matched K) (l d : ℝ) : Matched (scale K l d) := by
  constructor
  · intro a b t ht
    rw [scale,h.support _ _ _ ht]
    split
    · next e => obtain ⟨rfl,rfl,rfl⟩ := e; norm_num [sign,alt,Fin.ext_iff] at ht
    ring
  intro a b t
  simp only [scale,h.reverse,neg_eq_zero]
  split
  · next e => obtain ⟨rfl,rfl,rfl⟩ := e; norm_num [sign,Fin.ext_iff]
  ring

private theorem scaled (w : Waves m) (i : Site m) (l d : ℝ) (a b : Fin 4) :
    symbol (scale K l d) w i a b =
      l * (symbol K w i a b - if a = 1 ∧ b = 3 then d else 0) := by
  simp only [symbol,Matrix.of_apply,scale,mul_assoc,sub_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib]
  by_cases e : a = 1 ∧ b = 3
  · obtain ⟨rfl,rfl⟩ := e
    have hw : wave w i 1 = wave w i 3 := rfl
    have hs : RadiusBound.shift (wave w i 3) 0 = wave w i 3 := by ext; simp [RadiusBound.shift]
    simp [ite_mul,hs,hw,wave_norm]
  have he (t : Site m) : ¬(a = 1 ∧ b = 3 ∧ t = 0) := fun h => e ⟨h.1,h.2.1⟩
  simp [he,e]

theorem check_of_weak (w : Waves m) (hm : 3 ≤ m)
    (h : (localWeakRates m R).Nonempty) : Check w R := by
  obtain ⟨l,hl,inst,B,hr,hs,hw⟩ := h
  obtain ⟨A,hA,hc,hf⟩ := projected hm hr hs hw
  have all : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, w.s i ≠ 0 →
      let U := symbol A w i
      ModeTrial (w.s i) (2*l) (Recovery.block (U 0 1/2) (U 0 2/2) ((U 1 3-d)/2) (U 2 3/2)) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : w.s i = 0
    · simp [hi]
    obtain ⟨hs,hp⟩ := hf w i hi
    filter_upwards [perturb ((w.nonneg i).lt_of_ne (Ne.symm hi)) (w.range hm i hi).2 hl
      (Recovery.project hs hp)] with d hd
    exact fun _ => hd
  obtain ⟨d,hd⟩ := all.exists
  refine ⟨scale A l d,local_scale hA _ _,matched_scale hc _ _,?_⟩
  intro i hi
  have hp := necessary (hd i hi)
  have half (x : ℝ) : 2*l*(x/2) = l*x := by ring
  simp only [half] at hp
  norm_num [scaled,Fin.ext_iff]
  exact hp

end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine
