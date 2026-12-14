import Navier.Grid3.VortexStretching.TriadFourierMode

/-! The mean stretching of the real three-mode velocity on the periodic cube.
Only the two conjugate groups of resonant triples survive integration. Their
six ordered contractions give a single translation-invariant product of amplitudes. -/

namespace Navier.Grid3.VortexStretching.TriadPhaseInvariant

open MeasureTheory TriadContinuum TriadFourierMode

set_option autoImplicit false

noncomputable section

abbrev Vec3 := Fin 3 → ℝ

private def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The order M, N, -L has wavevector sum zero. -/
def waves : Fin 3 → Vec3 := ![wavevector 1, wavevector 2, -wavevector 0]

def polarizations (a b : ℝ) : Fin 3 → Vec3 :=
  ![polarization a b 1, polarization a b 2, polarization a b 0]

/-- One contraction after removing the three derivative factors. -/
def contraction {ι : Type*} (k p : ι → Vec3) (i j l : ι) : ℝ :=
  dot (cross (k i) (p i)) (p j) * dot (cross (k l) (p l)) (k j)

abbrev Triple (ι : Type*) := ι × ι × ι

private def orders : List (Triple (Fin 3)) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

private def mapTriple {ι κ : Type*} (f : ι → κ) (t : Triple ι) : Triple κ :=
  (f t.1, f t.2.1, f t.2.2)

def orderedContractions (k p : Fin 3 → Vec3) : List ℝ :=
  orders.map fun t => contraction k p t.1 t.2.1 t.2.2

theorem sum_contractions (a b : ℝ) :
    (orderedContractions waves (polarizations a b)).sum = 2 * a := by
  simp [orderedContractions, orders, waves, polarizations, contraction, dot, cross, wavevector, polarization]
  ring

private theorem contraction_neg (k p : Fin 3 → Vec3) (i j l : Fin 3) :
    contraction (fun mode => -k mode) p i j l = -contraction k p i j l := by
  simp [contraction, dot, cross]
  ring

theorem sum_contractions_neg (k p : Fin 3 → Vec3) :
    (orderedContractions (fun mode => -k mode) p).sum = -(orderedContractions k p).sum := by
  simp [orderedContractions, orders, contraction_neg]
  ring

/-- The signed wavevectors are finite integer data, in the two conjugate groups. -/
def waveWords : Fin 6 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![0, 0, 1], ![-1, -1, -1], ![-1, -1, 0], ![0, 0, -1], ![1, 1, 1]]

theorem waveWords_agree (mode i : Fin 3) :
    (waveWords (mode.castLE (by decide : 3 ≤ 6)) i : ℝ) = waves mode i ∧
      (waveWords (mode.natAdd 3) i : ℝ) = -(waves mode i) := by
  fin_cases mode <;> fin_cases i <;>
    norm_num [waveWords, waves, wavevector, Fin.castLE, Fin.natAdd] <;>
    first | rfl | exact ⟨rfl, rfl⟩

def resonances : List (Triple (Fin 6)) :=
  orders.map (mapTriple (Fin.castAdd 3)) ++ orders.map (mapTriple (Fin.natAdd 3))

/-- These are the only ordered resonant triples among the six signed modes. -/
theorem zero_mode_iff (i j l : Fin 6) :
    (∀ d, waveWords i d + waveWords j d + waveWords l d = 0) ↔ (i, j, l) ∈ resonances := by
  revert i j l
  decide +kernel

def signedTriple (zM zN zL : ℂ) : ℂ := zM * zN * star zL

/-- A spatial translation multiplies the last mode by the product of the first two phases. -/
theorem signedTriple_translate (zM zN zL phaseM phaseN : ℂ)
    (unitM : phaseM * star phaseM = 1) (unitN : phaseN * star phaseN = 1) :
    signedTriple (phaseM * zM) (phaseN * zN) ((phaseM * phaseN) * zL) =
      signedTriple zM zN zL := by
  calc
    _ = (phaseM * star phaseM) * (phaseN * star phaseN) * signedTriple zM zN zL := by
      simp only [signedTriple, star_mul]
      ring
    _ = _ := by rw [unitM, unitN, one_mul, one_mul]

private def weightedContractions (a b : ℝ) (zM zN zL : ℂ) : ℂ :=
  let positive := (orderedContractions waves (polarizations a b)).sum
  let negative := (orderedContractions (fun mode => -waves mode) (polarizations a b)).sum
  let triple := signedTriple zM zN zL
  (positive : ℂ) * triple + (negative : ℂ) * star triple

/-- The constant Fourier coefficient from the two signed groups.
The three derivatives contribute `-I * theta^3`. -/
def resonantMean (a b : ℝ) (zM zN zL : ℂ) : ℝ :=
  theta ^ 3 * ((-Complex.I) * weightedContractions a b zM zN zL).re

theorem resonantMean_eq (a b : ℝ) (zM zN zL : ℂ) :
    resonantMean a b zM zN zL = 4 * a * theta ^ 3 * (signedTriple zM zN zL).im := by
  simp [resonantMean, weightedContractions, sum_contractions_neg, sum_contractions, Complex.mul_re,
    Complex.mul_im, Complex.add_im]
  ring

/-- At the original phase relation the coefficient agrees with the integrated mean. -/
theorem original_phase (a b : ℝ) :
    resonantMean a b 1 1 ⟨Real.cos theta, -Real.sin theta⟩ = continuumMean a b := by
  rw [resonantMean_eq, continuumMean_eq]
  simp [signedTriple]

def modePowers (zM zN zL : ℂ) : Fin 3 → ℝ :=
  ![Complex.normSq zM, Complex.normSq zN, Complex.normSq zL]

theorem flip_last (a b : ℝ) (zM zN zL : ℂ) :
    modePowers zM zN (-zL) = modePowers zM zN zL ∧
      resonantMean a b zM zN (-zL) = -resonantMean a b zM zN zL := by
  simp [modePowers, Complex.normSq_neg, resonantMean_eq, signedTriple, star_neg, mul_neg]
  ring

/-- Negating both polarization parameters changes precisely the L contribution. -/
theorem velocity_flip_L (a b : ℝ) (p : Point) (i : Fin 3) :
    velocity (-a) (-b) p i = 2 * (-(polarization a b 0 i * Real.cos (phaseL p)) +
      polarization a b 1 i * Real.cos (phaseM p) + polarization a b 2 i * Real.cos (phaseN p)) := by
  rw [velocity_apply]
  fin_cases i <;> simp [polarization]
  ring

/-- The flipped coefficient is the integrated stretching of the field with reversed L mode. -/
theorem original_flipped_phase (a b : ℝ) :
    resonantMean a b 1 1 (-(⟨Real.cos theta, -Real.sin theta⟩ : ℂ)) =
      continuumMean (-a) (-b) := by
  rw [(flip_last a b 1 1 _).2, original_phase, continuumMean_eq, continuumMean_eq]
  ring

private theorem sum_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ s, f s = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) := by
  rw [Fin.sum_univ_add (a := 3) (b := 3), Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

/-- The signed modes are M, N, -L and their conjugates. -/
def signedAmplitude (zM zN zL : ℂ) : Fin 6 → ℂ :=
  ![zM, zN, star zL, star zM, star zN, zL]

def signedPolarization (a b : ℝ) (s : Fin 6) : Vec3 :=
  polarizations a b (![0, 1, 2, 0, 1, 2] s)

def signedWave (s : Fin 6) (d : Fin 3) : ℝ := waveWords s d

/-- Twice the real part of the three positive Fourier modes gives the real velocity. -/
def fieldVelocity (a b : ℝ) (zM zN zL : ℂ) (p : Point) (i : Fin 3) : ℝ :=
  2 * ((polarization a b 1 i : ℂ) * zM * character (waveWords 0) p +
    (polarization a b 2 i : ℂ) * zN * character (waveWords 1) p +
    (polarization a b 0 i : ℂ) * zL * character (waveWords 5) p).re

/-- The original phase specialization recovers the continuum velocity pointwise. -/
theorem fieldVelocity_original (a b : ℝ) :
    fieldVelocity a b 1 1 ⟨Real.cos theta, -Real.sin theta⟩ = velocity a b := by
  funext p i
  have m : angle (waveWords 0) p = phaseM p := by
    unfold angle phaseM
    congr 1
    simp [waveWords]
    ring
  have n : angle (waveWords 1) p = phaseN p := by simp [angle, waveWords, phaseN]
  have l : angle (waveWords 5) p = phaseM p + phaseN p := by
    simp [angle, waveWords, phaseM, phaseN]
    ring
  have shifted : ((⟨Real.cos theta, -Real.sin theta⟩ : ℂ) * character (waveWords 5) p).re =
      Real.cos (phaseL p) := by
    simp only [character, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, l, phaseL, Real.cos_sub]
    ring
  simp only [fieldVelocity, mul_one, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
    shifted, velocity_apply]
  simp only [character, Complex.exp_ofReal_mul_I_re, m, n]
  ring

theorem fieldVelocity_flip_L (a b : ℝ) (zM zN zL : ℂ) :
    fieldVelocity a b zM zN (-zL) = fieldVelocity (-a) (-b) zM zN zL := by
  funext p i
  have hp : polarization (-a) (-b) 0 i = -(polarization a b 0 i) := by
    fin_cases i <;> simp [polarization]
    ring
  simp only [fieldVelocity, hp, Complex.ofReal_neg, neg_mul, mul_neg]
  rfl

theorem fieldVelocity_periodic (a b : ℝ) (zM zN zL : ℂ) (p : Point) (j : Fin 3) :
    fieldVelocity a b zM zN zL (p + (6 : ℝ) • Pi.single j (1 : ℝ)) =
      fieldVelocity a b zM zN zL p := by
  funext i
  simp only [fieldVelocity, character_periodic]

theorem fieldVelocity_signed (a b : ℝ) (zM zN zL : ℂ) (p : Point) (i : Fin 3) :
    (fieldVelocity a b zM zN zL p i : ℂ) = ∑ s, (signedPolarization a b s i : ℂ) *
      signedAmplitude zM zN zL s * character (waveWords s) p := by
  have hM : waveWords 3 = -waveWords 0 := by decide
  have hN : waveWords 4 = -waveWords 1 := by decide
  have hL : waveWords 2 = -waveWords 5 := by decide
  rw [fieldVelocity, ← Complex.add_conj, sum_six, hM, hN, hL]
  simp [signedPolarization, polarizations, signedAmplitude, character_neg]
  ring

/-- Coordinate derivatives of the physical real velocity. -/
def fieldGradient (a b : ℝ) (zM zN zL : ℂ) (p : Point) (i j : Fin 3) : ℝ :=
  deriv (fun t : ℝ => fieldVelocity a b zM zN zL (p + t • Pi.single j (1 : ℝ)) i) 0

def differentiatedMode (zM zN zL : ℂ) (p : Point) (s : Fin 6) : ℂ :=
  (theta * Complex.I) * signedAmplitude zM zN zL s * character (waveWords s) p

theorem fieldGradient_fourier (a b : ℝ) (zM zN zL : ℂ) (p : Point) (i j : Fin 3) :
    (fieldGradient a b zM zN zL p i j : ℂ) = ∑ s,
      ((signedPolarization a b s i * signedWave s j : ℝ) : ℂ) * differentiatedMode zM zN zL p s := by
  have term (s : Fin 6) : HasDerivAt (fun t : ℝ => (signedPolarization a b s i : ℂ) *
      signedAmplitude zM zN zL s * character (waveWords s) (p + t • Pi.single j (1 : ℝ)))
      (((signedPolarization a b s i * signedWave s j : ℝ) : ℂ) * differentiatedMode zM zN zL p s) 0 := by
    rw [show ((signedPolarization a b s i * signedWave s j : ℝ) : ℂ) * differentiatedMode zM zN zL p s =
      ((signedPolarization a b s i : ℂ) * signedAmplitude zM zN zL s) *
        ((theta * Complex.I * waveWords s j) * character (waveWords s) p) by
      unfold differentiatedMode signedWave
      push_cast
      ring]
    exact (character_line_hasDerivAt (waveWords s) p j).const_mul _
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 6))) (fun s _ => term s)
  simp_rw [← fieldVelocity_signed] at h
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] at hreal
  rw [fieldGradient, hreal.deriv]
  exact hreal.ofReal_comp.unique h

/-- The right-handed Cartesian curl is formed from the coordinate derivatives. -/
def fieldCurl (a b : ℝ) (zM zN zL : ℂ) (p : Point) : Vec3 :=
  let G := fieldGradient a b zM zN zL p
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

theorem fieldCurl_fourier (a b : ℝ) (zM zN zL : ℂ) (p : Point) (i : Fin 3) :
    (fieldCurl a b zM zN zL p i : ℂ) = ∑ s,
      (cross (signedWave s) (signedPolarization a b s) i : ℂ) * differentiatedMode zM zN zL p s := by
  fin_cases i <;>
    simp [fieldCurl, cross, fieldGradient_fourier, ← Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro s _ <;> ring

def fieldDensity (a b : ℝ) (zM zN zL : ℂ) (p : Point) : ℝ :=
  VortexStretching.contraction (fieldCurl a b zM zN zL p) (fieldGradient a b zM zN zL p)

/-- The Cartesian cube average of the physical vorticity stretching. -/
def fieldMean (a b : ℝ) (zM zN zL : ℂ) : ℝ :=
  (∫ p in cube, fieldDensity a b zM zN zL ![p.1, p.2.1, p.2.2]) / (6 : ℝ) ^ 3

private theorem product_three_sums {ι : Type*} [Fintype ι] (f g h : ι → ℂ) :
    (∑ i, f i) * (∑ j, g j) * (∑ l, h l) = ∑ t : Triple ι, f t.1 * g t.2.1 * h t.2.2 := by
  rw [Fintype.sum_mul_sum f g, Finset.sum_mul]
  simp only [Fintype.sum_prod_type, Fintype.sum_mul_sum]

private theorem sum_components {ι : Type*} [Fintype ι] (f : Fin 3 → Fin 3 → ι → ℂ) :
    (∑ x, ∑ y, ∑ t, f x y t) = ∑ t, ∑ x, ∑ y, f x y t := by
  calc
    _ = ∑ x, ∑ t, ∑ y, f x y t := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private def tripleWord (t : Triple (Fin 6)) : Word :=
  waveWords t.1 + waveWords t.2.1 + waveWords t.2.2

private def tripleCoefficient (a b : ℝ) (zM zN zL : ℂ) (t : Triple (Fin 6)) : ℂ :=
  let A := signedAmplitude zM zN zL
  (theta * Complex.I) ^ 3 * (contraction signedWave (signedPolarization a b) t.1 t.2.1 t.2.2 : ℂ) *
    (A t.1 * A t.2.1 * A t.2.2)

/-- Expanding the two physical curls and one gradient produces every ordered signed triple. -/
private theorem fieldDensity_fourier (a b : ℝ) (zM zN zL : ℂ) (p : Point) :
    (fieldDensity a b zM zN zL p : ℂ) = ∑ t, tripleCoefficient a b zM zN zL t *
      character (tripleWord t) p := by
  simp only [fieldDensity, VortexStretching.contraction, Complex.ofReal_sum, Complex.ofReal_mul,
    fieldCurl_fourier, fieldGradient_fourier, product_three_sums, sum_components]
  apply Finset.sum_congr rfl
  rintro ⟨i, j, l⟩ _
  simp only [Fin.sum_univ_three, tripleCoefficient, contraction, dot, tripleWord, ← character_mul,
    differentiatedMode, Complex.ofReal_mul, Complex.ofReal_add]
  ring

private theorem sum_list {ι : Type*} [DecidableEq ι] (u : List ι) (h : u.Nodup) (f : ι → ℂ) :
    ∑ i ∈ u.toFinset, f i = (u.map f).sum := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [List.nodup_cons] at h
    simp [h.1, ih h.2]

/-- The six orders share the same product of amplitudes. -/
private theorem group_coefficient (a b : ℝ) (zM zN zL : ℂ) (e : Fin 3 → Fin 6) :
    ((orders.map (mapTriple e)).map (tripleCoefficient a b zM zN zL)).sum =
      (theta * Complex.I) ^ 3 *
        ((orderedContractions (fun s => signedWave (e s)) (fun s => signedPolarization a b (e s))).sum : ℂ) *
        (signedAmplitude zM zN zL (e 0) * signedAmplitude zM zN zL (e 1) * signedAmplitude zM zN zL (e 2)) := by
  simp [orders, mapTriple, tripleCoefficient, orderedContractions, contraction]
  ring

private theorem constant_coefficient (a b : ℝ) (zM zN zL : ℂ) :
    (∑ t, if ∀ d, tripleWord t d = 0 then tripleCoefficient a b zM zN zL t else 0) =
      (theta * Complex.I) ^ 3 * weightedContractions a b zM zN zL := by
  classical
  have zeroWords : Finset.univ.filter (fun t => ∀ d, tripleWord t d = 0) = resonances.toFinset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, tripleWord,
      Pi.add_apply, zero_mode_iff]
  rw [← Finset.sum_filter, zeroWords, sum_list _ (by decide : resonances.Nodup), resonances,
    List.map_append, List.sum_append, group_coefficient, group_coefficient]
  have kPos (s : Fin 3) : signedWave (s.castAdd 3) = waves s :=
    funext fun d => (waveWords_agree s d).1
  have kNeg (s : Fin 3) : signedWave (s.natAdd 3) = -waves s :=
    funext fun d => (waveWords_agree s d).2
  have pPos (s : Fin 3) : signedPolarization a b (s.castAdd 3) = polarizations a b s := by
    fin_cases s <;> rfl
  have pNeg (s : Fin 3) : signedPolarization a b (s.natAdd 3) = polarizations a b s := by
    fin_cases s <;> rfl
  simp_rw [kPos, kNeg, pPos, pNeg]
  simp [weightedContractions, signedAmplitude, signedTriple, star_mul, Fin.natAdd, Fin.castAdd]
  ring

/-- The amplitude law is the normalized integral of the real velocity's stretching density. -/
theorem fieldMean_eq_resonantMean (a b : ℝ) (zM zN zL : ℂ) :
    fieldMean a b zM zN zL = resonantMean a b zM zN zL := by
  have expanded : (fieldMean a b zM zN zL : ℂ) =
      (theta * Complex.I) ^ 3 * weightedContractions a b zM zN zL := by
    rw [fieldMean, Complex.ofReal_div, ← integral_complex_ofReal]
    simp_rw [fieldDensity_fourier]
    rw [integral_sum, constant_coefficient]
    push_cast
    ring
  rw [← Complex.ofReal_re (fieldMean a b zM zN zL), expanded]
  simp only [resonantMean, mul_pow, pow_succ Complex.I 2, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow]
  rw [mul_assoc, Complex.re_ofReal_mul]

theorem original_fields_opposite_sign (b : ℝ) :
    let phase : ℂ := ⟨Real.cos theta, -Real.sin theta⟩
    modePowers 1 1 phase = modePowers 1 1 (-phase) ∧
      0 < continuumMean 1 b ∧ continuumMean (-1) (-b) < 0 := by
  dsimp only
  obtain ⟨powers, flip⟩ := flip_last 1 b 1 1 ⟨Real.cos theta, -Real.sin theta⟩
  rw [original_flipped_phase, original_phase] at flip
  exact ⟨powers.symm, continuumMean_positive b, flip ▸ neg_lt_zero.mpr (continuumMean_positive b)⟩

/-- Reversing the L mode preserves all powers and negates the physical mean at every amplitude. -/
theorem fieldMean_flip_last (a b : ℝ) (zM zN zL : ℂ) :
    modePowers zM zN (-zL) = modePowers zM zN zL ∧
      fieldMean a b zM zN (-zL) = -fieldMean a b zM zN zL := by
  simpa only [fieldMean_eq_resonantMean] using flip_last a b zM zN zL

/-- Two fields with the same mode powers have opposite integrated stretching signs. -/
theorem mode_powers_miss_stretching_sign (b : ℝ) :
    let phase : ℂ := ⟨Real.cos theta, -Real.sin theta⟩
    modePowers 1 1 phase = modePowers 1 1 (-phase) ∧
      0 < fieldMean 1 b 1 1 phase ∧ fieldMean 1 b 1 1 (-phase) < 0 := by
  dsimp only
  rw [fieldMean_eq_resonantMean, fieldMean_eq_resonantMean, original_phase, original_flipped_phase]
  exact original_fields_opposite_sign b

end

end Navier.Grid3.VortexStretching.TriadPhaseInvariant

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.zero_mode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.zero_mode_iff

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.resonantMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.resonantMean_eq

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.original_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.original_phase

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.fieldMean_eq_resonantMean'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.fieldMean_eq_resonantMean

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.fieldMean_flip_last'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.fieldMean_flip_last

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.original_fields_opposite_sign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.original_fields_opposite_sign

/-- info: 'Navier.Grid3.VortexStretching.TriadPhaseInvariant.mode_powers_miss_stretching_sign'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.VortexStretching.TriadPhaseInvariant.mode_powers_miss_stretching_sign
