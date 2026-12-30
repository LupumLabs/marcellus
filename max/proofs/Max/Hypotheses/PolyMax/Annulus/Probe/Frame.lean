import Max.Hypotheses.PolyMax.Annulus.Probe.Append
import Max.Hypotheses.PolyMax.Annulus.Survival.Anchor
import Max.Hypotheses.PolyMax.Annulus.WeakCore.Scale

/-! # A uniformly conditioned auxiliary configuration for a marked core -/

namespace Max.Hypotheses.PolyMax.Annulus.Probe

open Distance WeakCore

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {M : ℝ} {p : Fin n → Space} {o : Fin n}

/-- The ten integer nodes belong to a single frame for the whole core. -/
structure Frame (p : Fin n → Space) (o : Fin n) (M : ℝ) (t : Fin 10 → ℕ) : Prop where
  far : ∀ i, 3*M ≤ (t i:ℝ)
  cap : ∀ i, (t i:ℝ) ≤ M^10
  inj : Function.Injective t
  scale : Scale (Fin.append p (curve ∘ t)) (o.castAdd 10) (M^14000)

private theorem room (large : 8 ≤ M) (size : (n:ℝ) ≤ M) {k : ℕ} (hk : k < 10) :
    3*M + 1 + 9 * (((n+k : ℕ):ℝ)+1)^3 ≤ M^10 := by
  have one : 1 ≤ M := by linarith
  have side : ((n+k : ℕ):ℝ)+1 ≤ 3*M := by
    have : (k:ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
    push_cast
    linarith
  calc
    _ ≤ 3*M + 1 + 9 * (3*M)^3 := by gcongr
    _ ≤ 247 * M^3 := by
      linarith [le_self_pow₀ one (show 3 ≠ 0 by decide),one_le_pow₀ (n := 3) one]
    _ ≤ M^7 * M^3 := by
      gcongr
      exact le_trans (by norm_num : (247:ℝ) ≤ 8^7) (by gcongr)
    _ = _ := by ring

private theorem construct (scale : Scale p o M) (k : ℕ) (hk : k ≤ 10) :
    ∃ t : Fin k → ℕ, (∀ i, 3*M ≤ (t i:ℝ)) ∧ (∀ i, (t i:ℝ) ≤ M^10) ∧
      Marked (Fin.append p (curve ∘ t)) (M * ((M^10)^130)^k) (o.castAdd k) := by
  have large := scale.large
  have one : 1 ≤ M := by linarith
  have big := large.trans (le_self_pow₀ one (show 10 ≠ 0 by decide))
  induction k with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
    rw [pow_zero,mul_one,Fin.append_right_nil _ _ rfl]
    exact scale.mark
  | succ k ih =>
    obtain ⟨t,lo,hi,mark⟩ := ih (by omega)
    obtain ⟨u,far,cap,sep⟩ := choose (Fin.append p (curve ∘ t)) big (by positivity)
      (room large scale.size hk)
    refine ⟨Fin.snoc t u,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases <;> simp [far,lo]
    · intro i
      cases i using Fin.lastCases <;> simp [cap,hi]
    have eq : curve ∘ (Fin.snoc t u : Fin (k+1) → ℕ) =
        Fin.snoc (curve ∘ t) (curve u) := by
      ext i : 1
      cases i using Fin.lastCases <;> simp
    rw [eq,Fin.append_snoc,pow_succ,← mul_assoc]
    exact sep.append big cap mark (one_le_mul_of_one_le_of_one_le one
      (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ one))))

theorem exists_frame (scale : Scale p o M) : ∃ t, Frame p o M t := by
  obtain ⟨t,far,cap,mark⟩ := construct scale 10 le_rfl
  have large := scale.large
  have one : 1 ≤ M := by linarith
  have mark' : Marked (Fin.append p (curve ∘ t)) (M^14000) (o.castAdd 10) := by
    apply mark.mono
    rw [← pow_mul,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  have pos : 0 ≤ M^14000 := by positivity
  refine ⟨t,far,cap,?_,large.trans (le_self_pow₀ one (by decide)),?_,?_,mark'⟩
  · intro i j eq
    by_contra ne
    have h := Survival.pair_separation pos mark' (i := Fin.natAdd n i) (j := Fin.natAdd n j)
      (fun e => ne (by simpa using e))
    norm_num [eq] at h
  · push_cast
    exact le_trans (b := M^2) (by nlinarith [scale.size]) (pow_le_pow_right₀ one (by decide))
  intro i
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact (scale.sites _).trans (le_self_pow₀ one (by decide))
  | right j =>
    rw [Fin.append_right]
    refine (curve_upper (large.trans (le_self_pow₀ one (by decide))) (cap j)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ one (by decide)

end
end Max.Hypotheses.PolyMax.Annulus.Probe
