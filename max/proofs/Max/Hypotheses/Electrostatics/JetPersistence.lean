import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-! # Persistence and separation of rescaled zeros

A regular zero persists along a local branch. Finitely many such branches
remain distinct after rescaling by powers of a small positive parameter.
-/

namespace Max.Hypotheses.Electrostatics.JetPersistence

set_option autoImplicit false

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Persistence

variable [CompleteSpace V] {F : ℝ → V → V} {x : V}

/-- A regular zero gives a locally unique branch for Banach-space parameters. -/
theorem persistence_unique_at {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {F : P → V → V} {p : P}
    (hf : ContDiffAt ℝ 1 (Function.uncurry F) (p, x))
    (hx : F p x = 0) (hb : Function.Bijective (fderiv ℝ (F p) x)) :
    ∃ g : P → V, g p = x ∧ ContinuousAt g p ∧
      (∀ᶠ t in 𝓝 p, F t (g t) = 0 ∧ Function.Bijective (fderiv ℝ (F t) (g t))) ∧
      ∀ᶠ z : P × V in 𝓝 (p, x), F z.1 z.2 = 0 ↔ g z.1 = z.2 := by
  have hd : fderiv ℝ (F p) x =
      fderiv ℝ (Function.uncurry F) (p, x) ∘L ContinuousLinearMap.inr ℝ P V := by
    have hi := (hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id x)
    exact ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x hi).fderiv
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
  have hinv : (fderiv ℝ (Function.uncurry F) (p, x) ∘L
      ContinuousLinearMap.inr ℝ P V).IsInvertible := by
    rw [← hd]
    exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, hu.unit_spec⟩
  let g := hf.implicitFunction one_ne_zero hinv
  have hg : g p = x := hf.implicitFunction_apply_self one_ne_zero hinv
  have hc : ContDiffAt ℝ 1 g p := hf.contDiffAt_implicitFunction one_ne_zero hinv
  refine ⟨g, hg, hc.continuousAt, ?_, ?unique⟩
  case unique =>
    filter_upwards [hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with z hz
    rw [← hx]
    exact hz
  have hJ : ContinuousAt (fun t => fderiv ℝ (F t) (g t)) p := by
    have hf' : ContDiffAt ℝ 1 (Function.uncurry F) (p, g p) := hg.symm ▸ hf
    exact (hf'.fderiv (hc.of_le (m := 0) (by simp)) (by simp)).continuousAt
  have he : ∀ᶠ t in 𝓝 p, IsUnit (fderiv ℝ (F t) (g t)) :=
    hJ.eventually (Units.isOpen.eventually_mem (by simpa only [hg, Set.mem_setOf_eq] using hu))
  filter_upwards [hf.eventually_apply_implicitFunction one_ne_zero hinv, he] with t ht hut
  exact ⟨ht.trans hx, ContinuousLinearMap.isUnit_iff_bijective.mp hut⟩

theorem persistence_at (hf : ContDiffAt ℝ 1 (Function.uncurry F) (0, x))
    (hx : F 0 x = 0) (hb : Function.Bijective (fderiv ℝ (F 0) x)) :
    ∃ g : ℝ → V, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝 0, F t (g t) = 0 ∧ Function.Bijective (fderiv ℝ (F t) (g t)) := by
  obtain ⟨g, hg, hc, he, _⟩ := persistence_unique_at hf hx hb
  exact ⟨g, hg, hc, he⟩

theorem persistence (hf : ContDiff ℝ 1 (Function.uncurry F))
    (hx : F 0 x = 0) (hb : Function.Bijective (fderiv ℝ (F 0) x)) :
    ∃ g : ℝ → V, g 0 = x ∧ ContinuousAt g 0 ∧
      ∀ᶠ t in 𝓝 0, F t (g t) = 0 ∧ Function.Bijective (fderiv ℝ (F t) (g t)) :=
  persistence_at hf.contDiffAt hx hb

end Persistence

private theorem separated {f g : ℝ → V} {m n : ℕ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (hn : f 0 ≠ 0) (hle : m ≤ n) (hd : m = n → f 0 ≠ g 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ m • f t ≠ t ^ n • g t := by
  have hc : ContinuousAt (fun t : ℝ => t ^ (n - m) • g t) 0 :=
    (continuousAt_id.pow _).smul hg
  have h0 : f 0 ≠ (0 : ℝ) ^ (n - m) • g 0 := by
    rcases hle.eq_or_lt with h | h
    · simpa [h] using hd h
    · simpa [zero_pow (Nat.sub_pos_of_lt h).ne'] using hn
  have hne := (hf.ne_iff_eventually_ne hc).mp h0
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hp
  intro he
  apply ht
  apply smul_right_injective V (pow_ne_zero m (ne_of_gt (show 0 < t from hp)))
  dsimp only
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hle]
  exact he

theorem scale_separation {ι : Type*} [Finite ι] {e : ι → ℕ} {g : ι → ℝ → V}
    (hc : ∀ i, ContinuousAt (g i) 0) (hn : ∀ i, g i 0 ≠ 0)
    (hd : ∀ i j, e i = e j → g i 0 = g j 0 → i = j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun i => t ^ e i • g i t) := by
  suffices ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, t ^ e i • g i t = t ^ e j • g j t → i = j from
    this.mono fun _ ht _ _ => ht _ _
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  rcases le_total (e i) (e j) with h | h
  · exact (separated (hc i) (hc j) (hn i) h (fun he heq => hij (hd i j he heq))).mono
      fun _ ht he => (ht he).elim
  · exact (separated (hc j) (hc i) (hn j) h (fun he heq => hij (hd j i he heq).symm)).mono
      fun _ ht he => (ht he.symm).elim

end Max.Hypotheses.Electrostatics.JetPersistence
