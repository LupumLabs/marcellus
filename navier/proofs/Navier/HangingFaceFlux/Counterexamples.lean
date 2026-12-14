import Navier.HangingFaceFlux.Analytic

namespace Navier.HangingFaceFlux

noncomputable section

private def Pressure.swapAxes (p : Pressure) : Pressure where
  constant := p.constant
  x := p.y
  y := p.x
  xx := p.yy
  xy := p.xy
  yy := p.xx
  xxx := p.yyy
  xxy := p.xyy
  xyy := p.xxy
  yyy := p.xxx

private theorem Pressure.swapAxes_value (p : Pressure) (x y : ℝ) :
    p.swapAxes.value x y = p.value y x := by
  simp only [Pressure.swapAxes, Pressure.value]
  ring

private theorem Pressure.secondDeriv_x (p : Pressure) (x y : ℝ) :
    deriv (fun r => deriv (fun s => p.value s y) r) x =
      2 * (p.xx + p.xxy * y) + 6 * p.xxx * x := by
  have hx (r : ℝ) := (p.hasDerivAt_x r y).deriv
  simp_rw [hx]
  have hid := hasDerivAt_id x
  have h := ((hasDerivAt_const x (p.x + p.xy * y + p.xyy * y ^ 2)).add
    (hid.const_mul (2 * (p.xx + p.xxy * y)))).add
    ((hid.pow 2).const_mul (3 * p.xxx))
  convert h.deriv using 1
  all_goals first | rfl | (norm_num [id]; ring)

def Pressure.laplacian (p : Pressure) (x y : ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => p.value s y) t) x +
    deriv (fun t => deriv (fun s => p.value x s) t) y

theorem Pressure.laplacian_eq (p : Pressure) (x y : ℝ) :
    p.laplacian x y = 2 * (p.xx + p.yy) + (6 * p.xxx + 2 * p.xyy) * x +
      (2 * p.xxy + 6 * p.yyy) * y := by
  have swapped : (fun s => p.value x s) = (fun s => p.swapAxes.value s x) :=
    funext fun s => (p.swapAxes_value s x).symm
  unfold Pressure.laplacian
  rw [swapped, p.secondDeriv_x, p.swapAxes.secondDeriv_x]
  simp only [Pressure.swapAxes]
  ring

def Pressure.harmonic (p : Pressure) : Prop := ∀ x y, p.laplacian x y = 0

def firstThree (m : FiveMeans ℝ) : ℝ × ℝ × ℝ := (m.coarse, m.lower, m.upper)

/-- The combination of the common and differential harmonic quadratic null modes. -/
def harmonicNull (common differential : ℝ) : Pressure where
  constant := -common / 3
  x := 2 * common / 3
  y := -differential / 2
  xx := common
  xy := differential
  yy := -common

theorem harmonicNull_harmonic (common differential : ℝ) :
    (harmonicNull common differential).harmonic := by
  intro x y
  simp [Pressure.laplacian_eq, harmonicNull]

theorem harmonicNull_threeMeans (common differential : ℝ) :
    firstThree (trueSquareMeans (harmonicNull common differential) 1) = (0, 0, 0) := by
  rw [trueSquareMeans_eq _ one_pos]
  norm_num [firstThree, squareMeansAt, onFiveSquares, Pressure.boxMoment, harmonicNull,
    momentOne, momentTwo, momentThree, Prod.mk.injEq]
  repeat' constructor
  all_goals ring

theorem harmonicNull_lower (common differential : ℝ) :
    (harmonicNull common differential).faceMean 1 (-1) 0 =
      differential / 2 - 2 * common / 3 := by
  rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num)]
  norm_num [Pressure.normalMoment, harmonicNull, momentOne, momentTwo]
  ring

theorem harmonicNull_upper (common differential : ℝ) :
    (harmonicNull common differential).faceMean 1 0 1 =
      -differential / 2 - 2 * common / 3 := by
  rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num)]
  norm_num [Pressure.normalMoment, harmonicNull, momentOne, momentTwo]
  ring

/-- On the three-mean kernel the two physical averages can take arbitrary prescribed
values, even among harmonic degree-two pressures. -/
theorem threeMeanKernel_realizes_pair (lower upper : ℝ) :
    ∃ p : Pressure, p.degreeLETwo ∧ p.harmonic ∧
      firstThree (trueSquareMeans p 1) = (0, 0, 0) ∧
      p.faceMean 1 (-1) 0 = lower ∧ p.faceMean 1 0 1 = upper := by
  let common := -3 * (lower + upper) / 4
  let differential := lower - upper
  refine ⟨harmonicNull common differential, ⟨rfl, rfl, rfl, rfl⟩,
    harmonicNull_harmonic _ _, harmonicNull_threeMeans _ _, ?_, ?_⟩
  · rw [harmonicNull_lower]
    dsimp [common, differential]
    ring
  · rw [harmonicNull_upper]
    dsimp [common, differential]
    ring

/-- An exact total still leaves opposite upper signs possible from identical local data.
The claim concerns local measurements, with no common exterior boundary data assumed. -/
theorem threeMeansAndTotal_opposite :
    ∃ p q : Pressure, p.degreeLETwo ∧ q.degreeLETwo ∧ p.harmonic ∧ q.harmonic ∧
      firstThree (trueSquareMeans p 1) = firstThree (trueSquareMeans q 1) ∧
      p.faceMean 1 (-1) 0 + p.faceMean 1 0 1 = q.faceMean 1 (-1) 0 + q.faceMean 1 0 1 ∧
      p.faceMean 1 0 1 < 0 ∧ 0 < q.faceMean 1 0 1 := by
  obtain ⟨p, hp, hpH, hpM, hpL, hpU⟩ := threeMeanKernel_realizes_pair (1/2) (-1/2)
  obtain ⟨q, hq, hqH, hqM, hqL, hqU⟩ := threeMeanKernel_realizes_pair (-1/2) (1/2)
  refine ⟨p, q, hp, hq, hpH, hqH, hpM.trans hqM.symm, ?_, ?_, ?_⟩
  · norm_num [hpL, hpU, hqL, hqU]
  · norm_num [hpU]
  · norm_num [hqU]

def cubicCommon (t : ℝ) : Pressure where
  constant := 3*t/4
  x := -t
  xx := -3*t/4
  yy := 3*t/4
  xxx := t
  xyy := -3*t

def cubicDifferential (t : ℝ) : Pressure where
  y := 5*t/2
  xy := -6*t
  xxy := 3*t
  yyy := -t

def zeroMeans : FiveMeans ℝ := ⟨0, 0, 0, 0, 0⟩

theorem cubicCommon_harmonic (t : ℝ) : (cubicCommon t).harmonic := by
  intro x y
  simp only [Pressure.laplacian_eq, cubicCommon]
  ring

theorem cubicDifferential_harmonic (t : ℝ) : (cubicDifferential t).harmonic := by
  intro x y
  simp only [Pressure.laplacian_eq, cubicDifferential]
  ring

theorem cubicCommon_zeroMeans (t : ℝ) : trueSquareMeans (cubicCommon t) 1 = zeroMeans := by
  rw [trueSquareMeans_eq _ one_pos]
  unfold squareMeansAt onFiveSquares zeroMeans
  congr 1 <;> norm_num [Pressure.boxMoment, cubicCommon, momentOne, momentTwo, momentThree] <;> ring

theorem cubicDifferential_zeroMeans (t : ℝ) :
    trueSquareMeans (cubicDifferential t) 1 = zeroMeans := by
  rw [trueSquareMeans_eq _ one_pos]
  unfold squareMeansAt onFiveSquares zeroMeans
  congr 1 <;>
    norm_num [Pressure.boxMoment, cubicDifferential, momentOne, momentTwo, momentThree] <;> ring

theorem cubicCommon_faces (t : ℝ) :
    ((cubicCommon t).faceMean 1 (-1) 0, (cubicCommon t).faceMean 1 0 1) =
      (2*t, 2*t) := by
  rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num : (-1 : ℝ) < 0),
    Pressure.faceMean_eq_normalMoment _ _ (by norm_num : (0 : ℝ) < 1)]
  norm_num [Pressure.normalMoment, cubicCommon, momentOne, momentTwo, Prod.mk.injEq]
  all_goals ring

theorem cubicDifferential_faces (t : ℝ) :
    ((cubicDifferential t).faceMean 1 (-1) 0, (cubicDifferential t).faceMean 1 0 1) =
      (-3*t, 3*t) := by
  rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num : (-1 : ℝ) < 0),
    Pressure.faceMean_eq_normalMoment _ _ (by norm_num : (0 : ℝ) < 1)]
  norm_num [Pressure.normalMoment, cubicDifferential, momentOne, Prod.mk.injEq]
  all_goals ring

/-- Identical five true cell averages can hide either sign beyond degree two. -/
theorem cubic_opposite_with_equal_means :
    ∃ p q : Pressure, p.harmonic ∧ q.harmonic ∧
      trueSquareMeans p 1 = trueSquareMeans q 1 ∧
      p.faceMean 1 0 1 < 0 ∧ 0 < q.faceMean 1 0 1 := by
  refine ⟨cubicDifferential (-1), cubicDifferential 1, cubicDifferential_harmonic _,
    cubicDifferential_harmonic _, (cubicDifferential_zeroMeans _).trans
      (cubicDifferential_zeroMeans _).symm, ?_, ?_⟩
  · have h := congrArg Prod.snd (cubicDifferential_faces (-1))
    norm_num at h
    norm_num [h]
  · have h := congrArg Prod.snd (cubicDifferential_faces 1)
    norm_num at h
    norm_num [h]

def centreSamples (p : Pressure) : FiveMeans ℝ :=
  ⟨p.value (-1) 0, p.value (1/2) (-1/2), p.value (1/2) (1/2),
    p.value (3/2) (-1/2), p.value (3/2) (1/2)⟩

def centreNull : Pressure where
  constant := -3
  x := -2
  xx := 1
  yy := 15

theorem centreNull_facts :
    centreNull.degreeLETwo ∧ centreSamples centreNull = zeroMeans ∧
      centreNull.faceMean 1 (-1) 0 = 2 ∧ centreNull.faceMean 1 0 1 = 2 := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · unfold centreSamples zeroMeans
    congr 1 <;> norm_num [Pressure.value, centreNull]
  · rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num)]
    norm_num [Pressure.normalMoment, centreNull]
  · rw [Pressure.faceMean_eq_normalMoment _ _ (by norm_num)]
    norm_num [Pressure.normalMoment, centreNull]

end

end Navier.HangingFaceFlux
