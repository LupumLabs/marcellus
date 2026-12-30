import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

/-! # A compact boundary for the two complex field equations

Write Zᵢ = z − aᵢ and Wᵢ = w − bᵢ. The second variable w can escape to
infinity while z approaches a pole. Homogenize w and normalize the two
lists of force components Xᵢ = uᵢ Zᵢ, Yᵢ = uᵢ Wᵢ together. Their limiting
sums are zero and Xᵢ Wᵢ = Yᵢ Zᵢ.

For the lift uᵢᵏ Zᵢˡ Wᵢˡ = cᵢ the threshold k < 2l leaves a monomial
which contains both Xᵢ and Wᵢ. At z = aⱼ this monomial vanishes for j,
hence for every i if cⱼ ≠ 0. Consequently X can be supported only at a
zero of W, and then Y only at a zero of Z. Both supports have size at
most one. Their zero sums contradict the joint normalization.
-/

namespace Max.Hypotheses.PolyMax.PlanarFinite

set_option autoImplicit false
noncomputable section

open Set

variable {ι : Type*} [Fintype ι]

/-- The joint equations on two independent complex coordinates. -/
structure Lift (a b c : ι → ℂ) (k l : ℕ) (z w : ℂ) (u : ι → ℂ) : Prop where
  power : ∀ i, u i ^ k * (z-a i) ^ l * (w-b i) ^ l = c i
  first : ∑ i, u i * (z-a i) = 0
  second : ∑ i, u i * (w-b i) = 0

namespace Boundary

abbrev Frame (ι : Type*) [Fintype ι] :=
  Metric.sphere (0 : ℂ × ℂ) 1 × Metric.sphere (0 : (ι → ℂ) × (ι → ℂ)) 1

def gap (v : ℂ × ℂ) (d : ℂ) := v.1 - v.2 * d

def term (k l : ℕ) (x y z w : ℂ) :=
  x^(k-k/2) * y^(k/2) * z^(l-(k-k/2)) * w^(l-k/2)

def Contact (a b c : ι → ℂ) (k l : ℕ) (j : ι) (z : ℂ)
    (v : ℂ × ℂ) (X Y : ι → ℂ) : Prop :=
  (∑ i, X i) = 0 ∧ (∑ i, Y i) = 0 ∧
    (∀ i, X i * gap v (b i) = Y i * (z-a i)) ∧
    ∀ i, c j * term k l (X i) (Y i) (z-a i) (gap v (b i)) =
      c i * term k l (X j) (Y j) (z-a j) (gap v (b j))

def envelope (a b c : ι → ℂ) (k l : ℕ) (j : ι) : Set ℂ :=
  Prod.fst '' {r : ℂ × Frame ι |
    Contact a b c k l j r.1 r.2.1.val r.2.2.val.1 r.2.2.val.2}

theorem closed (a b c : ι → ℂ) (k l : ℕ) (j : ι) : IsClosed (envelope a b c k l j) := by
  apply isClosedMap_fst_of_compactSpace
  simp only [Contact,gap,term,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter
    (isClosed_iInter fun i => ?_) (isClosed_iInter fun i => ?_)))
  all_goals apply isClosed_eq <;> fun_prop

variable {a b c : ι → ℂ} {k l : ℕ} {j : ι}

private theorem vanish {x y z w : ℂ} (hk : 0 < k) (hl : k < 2*l) (h : x*w = 0) :
    term k l x y z w = 0 := by
  rcases mul_eq_zero.mp h with rfl|rfl
  · simp [term,zero_pow (by omega : k - k/2 ≠ 0)]
  · simp [term,zero_pow (by omega : l - k/2 ≠ 0)]

private theorem zero_of_sparse {X : ι → ℂ} (zero : ∑ i, X i = 0)
    (sparse : ∀ i j, X i ≠ 0 → X j ≠ 0 → i = j) : X = 0 := by
  classical
  funext i
  by_contra hi
  rw [Finset.sum_eq_single i (fun r _ ne =>
    by_contra fun live => ne (sparse r i live hi)) (by simp)] at zero
  exact hi zero

omit [Fintype ι] in
private theorem unique {v : ℂ × ℂ} (unit : ‖v‖ = 1) (hb : Function.Injective b)
    {i j : ι} (hi : gap v (b i) = 0) (hj : gap v (b j) = 0) : i = j := by
  have eq := (sub_eq_zero.mp hi).symm.trans (sub_eq_zero.mp hj)
  have ne : v.2 ≠ 0 := by
    intro h
    have e : v = 0 := Prod.ext (by simpa [gap,h] using hi) h
    simp [e] at unit
  exact hb (mul_left_cancel₀ ne eq)

private theorem impossible {v : ℂ × ℂ} {X Y : ι → ℂ} (unit : ‖v‖ = 1)
    (ha : Function.Injective a) (hb : Function.Injective b) (act : c j ≠ 0)
    (hk : 0 < k) (hl : k < 2*l) (h : Contact a b c k l j (a j) v X Y) :
    (X,Y) = (0 : (ι → ℂ) × (ι → ℂ)) := by
  obtain ⟨sx,sy,link,ratio⟩ := h
  have at_site := vanish hk hl (y := Y j) (z := a j-a j)
    (show X j * gap v (b j) = 0 by rw [link,sub_self,mul_zero])
  have support (i) (live : X i ≠ 0) : gap v (b i) = 0 := by
    by_contra hw
    have ne := mul_ne_zero live hw
    rw [link] at ne
    obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp ne
    have eq := ratio i
    rw [at_site,mul_zero] at eq
    exact (mul_ne_zero act (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ live) (pow_ne_zero _ hy))
        (pow_ne_zero _ hz)) (pow_ne_zero _ hw))) eq
  have left := zero_of_sparse sx fun i r hi hr => unique unit hb (support i hi) (support r hr)
  have only (i) (hy : Y i ≠ 0) : j = i := by
    have eq := (link i).symm
    rw [left,Pi.zero_apply,zero_mul] at eq
    exact ha (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hy))
  exact Prod.ext left (zero_of_sparse sy fun i r hi hr => (only i hi).symm.trans (only r hr))

theorem misses (ha : Function.Injective a) (hb : Function.Injective b) (act : c j ≠ 0)
    (hk : 0 < k) (hl : k < 2*l) : a j ∉ envelope a b c k l j := by
  rintro ⟨⟨_,v,w⟩,h,rfl⟩
  have unit : ‖v.val‖ = 1 := by simp
  have nonzero : ‖w.val‖ = 1 := by simp
  have eq : w.val = 0 := impossible unit ha hb act hk hl h
  simp [eq] at nonzero

end Boundary
end
end Max.Hypotheses.PolyMax.PlanarFinite
