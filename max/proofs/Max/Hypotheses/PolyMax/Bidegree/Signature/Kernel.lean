import Max.Hypotheses.PolyMax.Bidegree.Signature.Rank
import Max.Hypotheses.PolyMax.Bidegree.Pair

/-! # A real kernel on finite interpolation weights

Only the values at pairs of grid nodes need to be extended. All degree
bounds stay in the original spaces of real polynomial functions. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
abbrev Kernel (α β : Type) := Point α β → Point α β → ℝ

namespace Grid

variable (G : Grid α β h)

def pair (K : Kernel α β) (a b : G.Weight) : ℂ :=
  ∑ i, ∑ j, a i * b j * K (G.node i) (G.node j)

def bar (a : G.Weight) : G.Weight := fun i => conj (a i)

@[simp] theorem bar_bar (a : G.Weight) : G.bar (G.bar a) = a := by
  funext i
  simp [bar]

@[simp] theorem bar_atom (x : Point α β) : G.bar (G.atom x) = G.atom x := by
  funext i
  simp [bar,atom]

theorem bar_pair (K : Kernel α β) (a b : G.Weight) :
    G.pair K (G.bar a) (G.bar b) = conj (G.pair K a b) := by
  simp [bar,pair]

theorem pair_add (K L : Kernel α β) (a b : G.Weight) :
    G.pair (K+L) a b = G.pair K a b + G.pair L a b := by
  simp [pair,mul_add,sum_add_distrib]

theorem pair_pure (f g : Form α β) (a b : G.Weight) :
    G.pair (fun x y => f x * g y) a b = G.test a f * G.test b g := by
  simp only [pair,test,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_mul,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_atom {c d : Degree} {K : Kernel α β} (bound : PairBound c d K) (le : d ≤ h)
    (x y : Point α β) : G.pair K (G.atom x) (G.atom y) = K x y := by
  induction bound with
  | zero => simp [pair]
  | add _ _ i j => rw [pair_add,i,j]; simp
  | @pure r s f g hf hg sizes =>
    have lt : r+s ≤ h := left_le_add.trans (sizes.trans le)
    rw [pair_pure,G.test_atom x (mono (left_le_add.trans lt) hf),
      G.test_atom y (mono (right_le_add.trans lt) hg)]
    simp

theorem pair_zero {cost total d : Degree} {K : Kernel α β} (bound : PairBound cost total K)
    (split : ∀ a b : Degree, a+b+cost ≤ total → a ≤ d ∨ b ≤ d)
    (a : G.Weight) (rel : ∀ f ∈ level α β d, G.test a f = 0) :
    G.pair K a a = 0 := by
  induction bound with
  | zero => simp [pair]
  | add _ _ u v => rw [pair_add,u,v,add_zero]
  | @pure r s f g hf hg le =>
    rw [pair_pure]
    rcases split r s le with l|r
    · rw [rel f (mono l hf),zero_mul]
    · rw [rel g (mono r hg),mul_zero]

theorem pair_linear (K : Kernel α β) (a b c : G.Weight) (u v : ℂ) :
    G.pair K (u • a + v • b) c = u * G.pair K a c + v * G.pair K b c := by
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem linear_pair (K : Kernel α β) (a b c : G.Weight) (u v : ℂ) :
    G.pair K c (u • a + v • b) = u * G.pair K c a + v * G.pair K c b := by
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Grid

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
