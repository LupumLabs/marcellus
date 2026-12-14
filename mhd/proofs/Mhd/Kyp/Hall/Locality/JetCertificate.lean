import Mhd.Kyp.Hall.Locality.EnvelopeJet
import Mhd.Kyp.Hall.Locality.FrequencyScale

/-!
# A uniform ninth-order enclosure for the normalized squared rate

Use a fourth-order trial harmonic. The lower test evaluates the quartic
there. The upper test pays for its slope error by completing a square.
In v = s/√21, all sign checks have rational coefficients.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope
noncomputable section

namespace Jet

def trial (v : ℝ) := 1/7-5*v/14+17*v^2/56+3*v^3/4+911*v^4/896

def error (v : ℝ) := 21^5*v^10/100

private def value (v a g : ℝ) :=
  343*g^2*(21*v*a+21*a^2-1)^2 -
    14*g*(7*441*v^3*a+19*441*v^2*a^2-7*21*v^2+14*441*v*a^3-34*21*v*a-28*21*a^2+20) +
    4*21*v^2*(5*21*v*a+7*21*a^2-10)

private def grad (v a g : ℝ) :=
  686*g^2*(21*v*a+21*a^2-1)*(v+2*a) -
    14*g*(7*21*v^3+38*21*v^2*a+42*21*v*a^2-34*v-56*a) + 4*21*v^2*(5*v+14*a)

private theorem rescale {r : ℝ} (hr : r^2 = 21) (v a g : ℝ) :
    quartic (r*v) (r*a) g = value v a g ∧ slope (r*v) (r*a) g = r*grad v a g := by
  unfold quartic value slope grad
  constructor <;> ring_nf <;>
    simp only [hr,show r^3 = 21*r by rw [pow_succ,hr],show r^4 = 441 by
      rw [show r^4 = (r^2)^2 by ring,hr]; norm_num] <;> ring

variable {v : ℝ}

private theorem power_step (hv : 0 < v) (hu : v ≤ 2/9) (k : ℕ) :
    v^k*v ≤ v^k*(2/9) :=
  mul_le_mul_of_nonneg_left hu (pow_nonneg hv.le k)

theorem lower {r : ℝ} (hr : r^2 = 21) (hv : 0 < v) (hu : v ≤ 2/9) :
    quartic (r*v) (r*trial v) (jet v-error v) < 0 := by
  rw [(rescale hr _ _ _).1]
  have h := power_step hv hu
  unfold value trial jet error
  linarith only [h 10,h 11,h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,
    h 20,h 21,h 22,h 23,h 24,h 25,h 26,h 27,h 28,h 29,h 30,h 31,h 32,h 33,h 34,
    h 35,h 36,pow_pos hv 37]

private theorem budget (hv : 0 < v) (hu : v ≤ 2/9) :
    4 < (4+21*v^2)*(jet v+error v) := by
  have h := power_step hv hu
  unfold jet error
  linarith only [h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,h 12,pow_pos hv 13]

private theorem branch (hv : 0 < v) (hu : v ≤ 2/9) :
    0 < shift v (trial v) (jet v+error v) := by
  have h := power_step hv hu
  unfold shift trial jet error
  linarith only [hu,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10,h 11,h 12,h 13,h 14,
    pow_pos hv 15]

private theorem bound (hv : 0 < v) (hu : v ≤ 2/9) :
    let a := trial v
    let g := jet v+error v
    0 < 28*(shift v a g)^2*value v a g - (grad v a g)^2 := by
  have h := power_step hv hu
  dsimp only
  unfold shift trial jet error value grad
  linarith only [h 10,h 11,h 12,h 13,h 14,h 15,h 16,h 17,h 18,h 19,
    h 20,h 21,h 22,h 23,h 24,h 25,h 26,h 27,h 28,h 29,h 30,h 31,h 32,h 33,h 34,
    h 35,h 36,h 37,h 38,h 39,h 40,h 41,h 42,h 43,h 44,h 45,pow_pos hv 46]

theorem upper {r : ℝ} (hp : 0 < r) (hr : r^2 = 21) (hv : 0 < v) (hu : v ≤ 2/9) (z : ℝ) :
    0 < quartic (r*v) z (jet v+error v) := by
  let a := trial v
  let g := jet v+error v
  have e : shift (r*v) (r*a) g = r*shift v a g := by unfold shift; ring
  apply upper_test (by positivity) _ (show 0 < shift (r*v) (r*a) g from
    e.symm ▸ mul_pos hp (branch hv hu))
  · rw [margin,e,(rescale hr _ _ _).1,(rescale hr _ _ _).2]
    linarith only [mul_pos (sq_pos_of_pos hp) (show 0 < 28*(shift v a g)^2*value v a g -
      (grad v a g)^2 from bound hv hu)]
  rw [div_lt_iff₀ (by positivity),mul_pow,hr,mul_comm]
  exact budget hv hu

end Jet

/-- Uniform error bound throughout the positive spatial frequency range. -/
theorem IsContact.jet_bound {s t g : ℝ} (h : IsContact s t g) (hs : 0 < s) (hu : s ≤ 1) :
    |g - jet (s / Real.sqrt 21)| < s^10/100 := by
  let v := s / Real.sqrt 21
  have hr : 0 < Real.sqrt 21 := by positivity
  have hr' : (Real.sqrt 21)^2 = 21 := Real.sq_sqrt (by norm_num)
  obtain ⟨hv,hv'⟩ := Modal.param_bounds hs hu
  have he : Real.sqrt 21*v = s := mul_div_cancel₀ _ hr.ne'
  have herr : s^10/100 = Jet.error v := by
    rw [show s^10 = (s^2)^5 by ring,Modal.param_sq s,mul_pow,← pow_mul]
    rfl
  have hlo := Jet.lower hr' hv hv'
  have hhi := Jet.upper hr hr' hv hv'
  change quartic (Real.sqrt 21*v) (Real.sqrt 21*Jet.trial v) (jet v-Jet.error v) < 0 at hlo
  change ∀ z, 0 < quartic (Real.sqrt 21*v) z (jet v+Jet.error v) at hhi
  rw [he] at hlo hhi
  change |g-jet v| < _
  rw [abs_lt,herr,neg_lt_sub_iff_lt_add,sub_lt_iff_lt_add']
  constructor
  · by_contra! bad
    rcases (show g ≤ jet v-Jet.error v by linarith only [bad]).eq_or_lt with eq|lt
    · rw [← eq] at hlo
      exact hlo.not_ge (h.nonneg hs _)
    exact hlo.not_ge (h.above hs hu lt _).le
  have hp : 0 < jet v+Jet.error v := by
    have := Jet.budget hv hv'
    exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ) < 4) this) (by positivity)
  obtain ⟨a,b,hc,hle⟩ := contact_below hs hu hp.le (fun z _ => (hhi z).le)
  have eq := (h.unique hs hu hc).2
  apply (eq.le.trans hle).lt_of_ne
  exact fun e => (hhi t).ne' (e ▸ h.zero)

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope
