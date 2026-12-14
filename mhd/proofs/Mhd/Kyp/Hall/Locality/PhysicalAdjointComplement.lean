import Mhd.Kyp.Hall.Locality.PhysicalAdjointMoments
import Mhd.Kyp.Hall.Locality.SampledComplementGrid

/-!
# Complementary polynomials for the four columns

Each degree budget counts the permitted coefficients of the primal
column. A saturated column forces the corresponding complement to zero.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
noncomputable section

open Polynomial Sampled Finset Mhd.Kyp.Hall.Locality.CosineExchange
open Mhd.Certificates.Polynomial.SignedMoments.Exchange

structure Complement (m R : ℕ) where
  u : ℝ[X]
  p : ℝ[X]
  w : ℝ[X]
  v : ℝ[X]
  hu : u = 0 ∨ u.natDegree + (R+1)/2 + 1 ≤ m/2
  hp : p = 0 ∨ p.natDegree + (R/2+1) + 1 ≤ m/2
  hw : w = 0 ∨ w.natDegree + (R/2+1) + 1 ≤ m/2
  hv : v = 0 ∨ v.natDegree + (R+1)/2 + 1 ≤ m/2

variable {m R : ℕ}

def Complement.atNode (h : Complement m R) (i : Fin (m/2)) : Columns :=
  let t := topWeight m i / 4
  let y := gap (m := m) i
  ⟨t*h.u.eval y,t*h.p.eval y,t*h.w.eval y,t*h.v.eval y⟩

/-- Both blocks are multiplied by the same positive sample y. -/
def scaled (y : ℝ) (a : Columns) (b f : ℝ) : Multiplier :=
  ⟨⟨y*(a.p+a.w+f),b,f-b+a.v⟩,⟨y*(a.u+a.p+(1-y)*a.w+f-b),-y*a.w-b,f⟩⟩

theorem topWeight_gap {q : ℝ[X]} (hq : q.natDegree < m/2) :
    ∑ i, topWeight m i * q.eval (gap (m := m) i) = q.eval 0 := by
  let x := Polynomial.C (1/2:ℝ)*(1-X)
  have hx : x.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  have hn : m/2-1+1 = m/2 := by omega
  have h : (q.comp x).natDegree < m/2-1+1 := by
    rw [hn]
    exact (natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hx).trans
      (Nat.mul_one _).le)).trans_lt hq
  have he := reproduce_polynomial (topWeight_moments hn) h
  simp only [x,eval_comp,eval_mul,eval_C,eval_sub,eval_one,eval_X,sub_self,mul_zero] at he
  simpa only [gap,div_eq_inv_mul,mul_one] using he

private theorem cancel {j k : ℕ} {q : ℝ[X]} (hq : q = 0 ∨ q.natDegree + k + 1 ≤ m/2)
    (hk : ∀ d : ℕ, 2*d+j ≤ R → d < k) :
    Annihilates m R j (fun i => topWeight m i / 4 * q.eval (gap (m := m) i)) := by
  intro f hf
  rcases hq with rfl|hq
  · simp
  have hd : (X*q*f).natDegree < m/2 := by
    have hx : (X*q).natDegree ≤ 1+q.natDegree := by
      simpa only [natDegree_X] using (natDegree_mul_le (p := X) (q := q))
    exact natDegree_mul_le.trans_lt (by have := hk _ hf; omega)
  calc
    _ = ∑ i, topWeight m i * (X*q*f).eval (gap (m := m) i) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [eval_mul,eval_X]
      ring
    _ = 0 := by rw [topWeight_gap hd]; simp

theorem Complement.moments (h : Complement m R) : Moments m R h.atNode :=
  ⟨cancel h.hu (by intros; omega),cancel h.hp (by intros; omega),
    cancel h.hw (by intros; omega),cancel h.hv (by intros; omega)⟩

private def divide (P : Block) (y : ℝ) : Block := ⟨P.a/y,P.b/y,P.c/y⟩

private theorem divide_psd {P : Block} (hp : P.PSD) {y : ℝ} (hy : 0 < y) :
    (divide P y).PSD := by
  refine ⟨div_nonneg hp.1 hy.le,div_nonneg hp.2.1 hy.le,?_⟩
  dsimp only [divide]
  rw [div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right hp.2.2 (sq_nonneg _)

def displayed (y : ℝ) (a : Columns) (b f : ℝ) : Multiplier :=
  ⟨divide (scaled y a b f).U y,divide (scaled y a b f).V y⟩

theorem displayed_psd {y : ℝ} {a : Columns} {b f : ℝ} (hy : 0 < y)
    (hz : (scaled y a b f).PSD) : (displayed y a b f).PSD :=
  ⟨divide_psd hz.1 hy,divide_psd hz.2 hy⟩

theorem displayed_adjoint {y : ℝ} (hy : 0 < y) (a : Columns) (b f : ℝ) :
    (displayed y a b f).adjoint y = a := by
  cases a
  simp only [displayed,divide,scaled,Multiplier.adjoint,Columns.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem displayed_constant {y : ℝ} (hy : 0 < y) (a : Columns) (b f : ℝ) :
    (displayed y a b f).constant y =
      -(a.u+2*a.p+2*a.w)+y*a.w+2/5*(2*f-b)+7/5*a.v := by
  simp only [displayed,divide,scaled,Multiplier.constant]
  field_simp
  ring

def Multiplier.normalizedTrace (z : Multiplier) (y : ℝ) :=
  z.U.a+y*z.U.c+z.V.a+y*z.V.c

def normalizedTrace (m : ℕ) (Z : Fin (m/2) → Multiplier) :=
  ∑ i, (Z i).normalizedTrace (gap (m := m) i)

theorem gap_le_one (i : Fin (m/2)) : gap (m := m) i ≤ 1 := by
  unfold gap node
  linarith only [Real.neg_one_le_cos (angle m i)]

theorem normalizedTrace_le {Z : Fin (m/2) → Multiplier} (hz : ∀ i, (Z i).PSD) :
    normalizedTrace m Z ≤ totalTrace m Z := by
  refine sum_le_sum fun i _ => ?_
  unfold Multiplier.normalizedTrace Multiplier.trace Block.trace
  linarith only [mul_nonneg (sub_nonneg.mpr (gap_le_one i))
    (add_nonneg (hz i).1.2.1 (hz i).2.2.1)]

theorem displayed_trace {y : ℝ} (hy : 0 < y) (a : Columns) (b f : ℝ) :
    (displayed y a b f).normalizedTrace y =
      a.u+2*a.p+2*a.w-y*a.w+a.v+2*(2*f-b) := by
  simp only [displayed,divide,scaled,Multiplier.normalizedTrace]
  field_simp
  ring

namespace Complement

variable (h : Complement m R) (b f : Fin (m/2) → ℝ)

def tuple (i : Fin (m/2)) :=
  displayed (gap (m := m) i) (h.atNode i) (b i) (f i)

theorem tuple_columns : columns m (h.tuple b f) = h.atNode :=
  funext fun i => displayed_adjoint (gap_pos i) _ _ _

private theorem reproduce {q : ℝ[X]} {k : ℕ} (hq : q = 0 ∨ q.natDegree+k+1 ≤ m/2) :
    ∑ i, topWeight m i / 4 * q.eval (gap (m := m) i) = q.eval 0 / 4 := by
  rcases hq with rfl|hd
  · simp
  rw [← topWeight_gap (show q.natDegree < m/2 by omega),sum_div]
  exact sum_congr rfl fun _ _ => by ring

private theorem w_zero : ∑ i, gap (m := m) i * (h.atNode i).w = 0 := by
  have hw := h.moments.w 1 (by simp)
  simp only [eval_one,mul_one,mul_left_comm ((h.atNode _).w) 4,← mul_sum] at hw
  simp_rw [mul_comm (gap (m := m) _)]
  linarith only [hw]

theorem tuple_constant :
    constant m (h.tuple b f) = -(h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      2/5*(∑ i, (2*f i-b i)) + 7/5*(h.v.eval 0/4) := by
  simp only [constant,tuple,displayed_constant (gap_pos _),sum_add_distrib,
    sum_neg_distrib,← mul_sum,h.w_zero]
  simp only [atNode,reproduce h.hu,reproduce h.hp,reproduce h.hw,reproduce h.hv]
  ring

theorem tuple_trace :
    normalizedTrace m (h.tuple b f) = (h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      h.v.eval 0/4 + 2*(∑ i, (2*f i-b i)) := by
  simp only [normalizedTrace,tuple,displayed_trace (gap_pos _),sum_add_distrib,
    sum_sub_distrib,← mul_sum,h.w_zero]
  simp only [atNode,reproduce h.hu,reproduce h.hp,reproduce h.hw,reproduce h.hv]
  ring

/-- The rational trace check handles equality in the constant test. -/
theorem obstruction_of_trace (hm : 3 ≤ m) (b f : Fin (m/2) → ℝ)
    (hz : ∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD)
    (ht : 0 < (h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      h.v.eval 0/4 + 2*(∑ i, (2*f i-b i)))
    (hc : -(h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      2/5*(∑ i, (2*f i-b i)) + 7/5*(h.v.eval 0/4) ≤ 0) :
    ¬(localWeakRates m R).Nonempty := by
  have hp (i) : (h.tuple b f i).PSD := displayed_psd (gap_pos i) (hz i)
  apply exact_obstruction hm hp
  · apply lt_of_lt_of_le _ (normalizedTrace_le hp)
    rwa [tuple_trace]
  · rw [tuple_columns]
    exact h.moments
  rwa [tuple_constant]

theorem closed_obstruction
    (hz : ∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD)
    (hc : -(h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      2/5*(∑ i, (2*f i-b i)) + 7/5*(h.v.eval 0/4) < 0) :
    ¬ClosedFits m R := by
  apply exact_closed (Z := h.tuple b f) (fun i => displayed_psd (gap_pos i) (hz i))
  · rw [tuple_columns]
    exact h.moments
  rwa [tuple_constant]

theorem obstruction (hm : 3 ≤ m) (b f : Fin (m/2) → ℝ)
    (hz : ∀ i, (scaled (gap (m := m) i) (h.atNode i) (b i) (f i)).PSD)
    (hc : -(h.u.eval 0+2*h.p.eval 0+2*h.w.eval 0)/4 +
      2/5*(∑ i, (2*f i-b i)) + 7/5*(h.v.eval 0/4) < 0) :
    ¬(localWeakRates m R).Nonempty :=
  fun hw => h.closed_obstruction b f hz hc (ClosedFits.of_fits ((weak_iff hm).mp hw))

end Complement
end
end Mhd.Kyp.Hall.Model.Cycle.Physical.Affine.Adjoint
