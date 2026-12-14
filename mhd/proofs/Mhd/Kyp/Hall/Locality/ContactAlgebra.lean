import Mhd.Kyp.Hall.Locality.Envelope
import Mhd.Kyp.Hall.Locality.FirstMode
import Mathlib.Tactic.LinearCombination

/-!
# The free entry of the Hall mode at harmonic contact

Write `k = 2/(7*g)`. The quartic becomes monic after multiplication by
`k^2/28`. Measure each storage entry in units of `8*l*s/15` and divide the
performance blocks by `16*(l*s)^2/15`. At contact each block has a fixed
null vector. Three entries are affine in the fourth entry `e`. The two
remaining tests are concave quadratics in `e`, with a common strictly
positive value at their intersection.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

def poly (s t k : ℝ) :=
  (s*t+t^2-1)^2 -
    k/7*(7*s^3*t+19*s^2*t^2-7*s^2+14*s*t^3-34*s*t-28*t^2+20) +
    k^2/7*s^2*(5*s*t+7*t^2-10)

def grad (s t k : ℝ) :=
  2*(s*t+t^2-1)*(s+2*t) -
    k/7*(7*s^3+38*s^2*t+42*s*t^2-34*s-56*t) + k^2/7*s^2*(5*s+14*t)

variable {s t k g : ℝ}

theorem root (hg : 0 < g) (hp : quartic s t g = 0) (hd : slope s t g = 0) :
    poly s t (2/(7*g)) = 0 ∧ grad s t (2/(7*g)) = 0 := by
  constructor
  · rw [show poly s t (2/(7*g)) = quartic s t g / (343*g^2) by
      unfold poly quartic
      field_simp
      ring,hp,zero_div]
  · rw [show grad s t (2/(7*g)) = slope s t g / (343*g^2) by
      unfold grad slope
      field_simp
      ring,hd,zero_div]

def den (s t k : ℝ) := 2-s*t+k*s^2
def mix (s t k : ℝ) := -(s+2*t)/den s t k
def span (s k : ℝ) := 4+s^2+2*k*s^2
def num (s t k : ℝ) := 1-s*t-t^2+k*s*(s+t)
def balance (s t k : ℝ) := -s^2*num s t k/span s k

def edge02 (s t y e : ℝ) := s+t+y-e*y
def edge13 (s t y e : ℝ) := -(1-s*t)*y-t-t*e
def edge01 (s t k y e : ℝ) :=
  (-5*k*s^2/7-t*edge02 s t y e-y*edge13 s t y e+s*(s+t+y))/2

def first (s k e : ℝ) := k*s^2+2*e-e^2
def second (s t k y e : ℝ) := k*s^2-2*s*edge02 s t y e-2*e-e^2

private def excess (s t k : ℝ) :=
  (t+s/2-k*s/2)^2 - (7*k^2*s^2-4*k*s^2-56*k+7*s^2+28)/28

private theorem tilt (hd : grad s t k = 0) :
    2*(t+s/2-k*s/2)*excess s t k = k*s*(4+s^2-14*k)/7 := by
  unfold excess
  unfold grad at hd
  linear_combination hd/2

private theorem margin (hp : poly s t k = 0) (hd : grad s t k = 0) :
    k*(span s k)^2-2*num s t k*span s k-s^2*(num s t k)^2 =
      2*(den s t k)^2*excess s t k := by
  unfold span num den excess
  unfold poly at hp
  unfold grad at hd
  linear_combination s^2*hp+s*(2-s*t+k*s^2)*hd

theorem balanced (hs : 0 < s) (hk : 0 < k) (hguard : 14*k < 4+s^2)
    (ht : 0 < t+s/2-k*s/2) (hden : 0 < den s t k)
    (hp : poly s t k = 0) (hd : grad s t k = 0) :
    0 < first s k (balance s t k) ∧
      0 < second s t k (mix s t k) (balance s t k) := by
  have hsp : 0 < span s k := by unfold span; positivity
  have he : 0 < excess s t k := by
    apply pos_of_mul_pos_right _ (mul_pos (show (0:ℝ) < 2 by norm_num) ht).le
    rw [tilt hd]
    have := sub_pos.mpr hguard
    positivity
  have hf : 0 < first s k (balance s t k) := by
    apply pos_of_mul_pos_right _ (sq_nonneg (span s k))
    rw [show (span s k)^2*first s k (balance s t k) =
        s^2*(k*(span s k)^2-2*num s t k*span s k-s^2*(num s t k)^2) by
      unfold first balance
      field_simp
      ring,margin hp hd]
    positivity
  refine ⟨hf,?_⟩
  suffices second s t k (mix s t k) (balance s t k) = first s k (balance s t k) by
    rwa [this]
  unfold first second edge02 mix balance
  field_simp
  unfold span num den
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
