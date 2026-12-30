import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentSource

/-! # A physical divided difference across the whole annulus

Use compressed coordinates for the inner sources and ordinary
coordinates for the outer sources. Both formulas send the actual
spatial chord to the exact field difference. The two formulas have
the same physical diagonal regardless of how the classes are chosen.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentChord

open HeightLaurentPoint HeightLaurentSecant HeightLaurentScale HeightLaurentSource
open HeightMomentKernel HeightMomentSecant Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T : ℝ} {c a : Space}

def transfer (c a : Space) (U T : ℝ) (v : ι → Space) (z : ι → ℝ) (b i : ι) : Mat :=
  if dist c a ≤ U/1024 then
    Matrix.of (compress (chord (inner c a U v z b) (1/256) (narrow c a U v z) b i)
      (inner c a U v z b) U (z i) (z b))
  else chord (point c T v b - a) T (outer v) b i

theorem off (h : Cone v z U T) {b : ι} (ok : point c T v b ≠ a) :
    inner c a U v z b ≠ 0 := by
  intro bad
  have e := inside h c a b
  rw [bad,smul_zero] at e
  exact ok (sub_eq_zero.mp e)

theorem diagonal (h : Cone v z U T) {b : ι} (ok : point c T v b ≠ a) (j k : Fin 3) :
    transfer c a U T v z b b j k = base (point c T v b - a) j k := by
  rw [transfer]
  split
  · rw [Matrix.of_apply,inside h]
    exact HeightLaurentScale.diagonal (off h ok) h.lower (h.at_time b)
      (h.ratio b) (base_eq _ _ _ _) j k
  exact base_eq ..

theorem normalized (c a : Space) (U : ℝ) (v : ι → Space) (z : ι → ℝ) (b i : ι) :
    inner c a U v z i = inner c a U v z b +
      (2*(1/256:ℝ)) • delta (narrow c a U v z) b i := by
  rw [chart c a U v z i,chart c a U v z b]
  exact (HeightMomentIsolation.step b i).symm

theorem increment (h : Cone v z U T) {b : ι} (ok : point c T v b ≠ a)
    (i : ι) (j : Fin 3) :
    ∑ k, transfer c a U T v z b i j k * (point c T v i k - point c T v b k) =
      field (point c T v i - a) j - field (point c T v b - a) j := by
  simp only [transfer]
  split
  · rw [inside h,inside h]
    apply HeightLaurentScale.action h.lower (h.at_time i) (h.at_time b) (h.ratio i)
      (h.ratio b) j (fun k => point c T v i k - point c T v b k)
    · intro k
      have eq (l) := congrArg (fun y : Space => y k) (inside h c a l)
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at eq
      linarith only [eq i,eq b]
    · rw [axial,axial]
      ring
    exact HeightLaurentSource.step (off h ok) b i (normalized c a U v z b i) j
  have move : point c T v i - a = point c T v b - a + (2*T) • delta (outer v) b i := by
    rw [outside,outside,sub_add_eq_add_sub]
    exact congrArg (· - a) (HeightMomentIsolation.step b i).symm
  have act := HeightLaurentSource.step (sub_ne_zero.mpr ok) b i move j
  simpa only [PiLp.sub_apply,sub_sub_sub_cancel_right] using act

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentChord
