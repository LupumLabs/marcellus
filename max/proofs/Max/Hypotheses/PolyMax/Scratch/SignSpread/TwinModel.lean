import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinLayout

/-! # Regularizing the physical axis before any root is selected

Only the cluster under study is divided out explicitly. The other
clusters remain separated from it in this chart. On the face δ = 0
the full time function reduces to a constant minus a positive multiple
of one fixed profile.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinModel

open TwinJet TwinShape TwinLayout ReplaySites Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {m k : ℕ}

def atRow (g : Fin m) (x : TwinJet.Box) := location g x.1 x.2.2

def offset (h : Fin m) (s δ : ℝ) := s - center h + δ

def sideDist (h : Fin m) (s δ : ℝ) := Real.sqrt ((s-center h)^2 + δ^2)

def remote (k : ℕ) (h : Fin m) (s δ : ℝ) :=
  δ^2*mass k h * (offset h s δ / |offset h s δ|^3 +
    2*(s-center h)/sideDist h s δ^3)

def poles (k : ℕ) (s ε : ℝ) :=
  (1+ε)/(2-s)^2 + ∑ j : Fin k, 1/(label j-s)^2

def start (k : ℕ) (g : Fin m) (x : TwinJet.Box) :=
  mass k g * (profile x.2.2 + 1) - poles k (atRow g x) x.2.1 +
    ∑ h ∈ univ.erase g, remote k h (atRow g x) x.1

def turn (g : Fin m) (j : Fin k) (x : TwinJet.Box) :=
  -((label j-atRow g x)^2/2) * start k g x

def weight (g : Fin m) (j : Fin k) := (label j-center g)^2/2 * mass k g

theorem weight_pos (g : Fin m) (j : Fin k) : 0 < weight g j := by
  have a : 0 < label j-center g := by linarith [right j,nonpos g]
  have b := pos k g
  unfold weight
  positivity

theorem position (g : Fin m) (ε u : ℝ) : atRow g (0,ε,u) = center g := by
  simp [atRow,location]

theorem face (k : ℕ) (g : Fin m) (ε u : ℝ) :
    start k g (0,ε,u) = mass k g * profile u - ε/(2-center g)^2 := by
  simp only [start,position,remote,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sum_const_zero,add_zero]
  unfold mass poles
  ring

theorem limit (g : Fin m) (j : Fin k) (ε : ℝ) :
    slice (turn g j) 0 ε = fun u => level g j ε - weight g j * profile u := by
  funext u
  rw [slice,turn,face,position,level,weight,div_pow]
  ring

theorem at_zero (g : Fin m) (j : Fin k) (ε : ℝ) :
    turn g j (0,ε,0) = level g j ε := by
  change slice (turn g j) 0 ε 0 = _
  simp only [limit,value,mul_zero,sub_zero]

theorem tangent (g : Fin m) (j : Fin k) (ε : ℝ) :
    rate (turn g j) (0,ε,0) = 0 := by
  change deriv (slice (turn g j) 0 ε) 0 = 0
  rw [limit,((flat.const_mul (weight g j)).const_sub (level g j ε)).deriv]
  ring

theorem bend (g : Fin m) (j : Fin k) (ε : ℝ) :
    rate (rate (turn g j)) (0,ε,0) = -(weight g j * 6) := by
  change deriv (deriv (slice (turn g j) 0 ε)) 0 = _
  rw [limit]
  apply HasDerivAt.deriv
  refine (second.const_mul (weight g j)).neg.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with u hu
  have d := (TwinShape.first (by linarith : 1+u ≠ 0)).differentiableAt.hasDerivAt
  exact ((d.const_mul (weight g j)).const_sub (level g j ε)).deriv

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinModel
