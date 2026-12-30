import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic

/-! # Real separation rank certificates

A certificate writes a function of two arguments as a finite sum of
products of functions of one argument. On arbitrary finite samples its
length bounds the ordinary real matrix rank. We record upper bounds rather
than minima, so composition works for infinite domains as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Separation

open Finset
set_option autoImplicit false
noncomputable section

variable {X Y Z W ι : Type*} {k l : ℕ} {K L : X → Y → ℝ}

/-- A separated expansion with at most k terms. -/
def Fits (k : ℕ) (K : X → Y → ℝ) : Prop :=
  ∃ d : ℕ, d ≤ k ∧ ∃ (a : X → Fin d → ℝ) (b : Y → Fin d → ℝ),
    ∀ x y, K x y = ∑ i, a x i * b y i

theorem change (h : Fits k K) (eq : ∀ x y, K x y = L x y) : Fits k L := by
  rwa [← show K = L from funext fun x => funext (eq x)]

theorem enlarge (h : Fits k K) (le : k ≤ l) : Fits l K := by
  obtain ⟨d,hd,rest⟩ := h
  exact ⟨d,hd.trans le,rest⟩

theorem precomp (h : Fits k K) (f : Z → X) (g : W → Y) :
    Fits k (fun z w => K (f z) (g w)) := by
  obtain ⟨d,hd,a,b,H⟩ := h
  exact ⟨d,hd,a ∘ f,b ∘ g,fun z w => H _ _⟩

theorem family [Fintype ι] (a : X → ι → ℝ) (b : Y → ι → ℝ)
    (eq : ∀ x y, K x y = ∑ i, a x i * b y i) : Fits (Fintype.card ι) K := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_,le_rfl,fun x => a x ∘ e,fun y => b y ∘ e,fun x y =>
    (eq x y).trans (e.sum_comp (fun i => a x i * b y i)).symm⟩

theorem matrix [Fintype W] (h : Fits k K) (f : Z → X) (g : W → Y) :
    (Matrix.of (fun i j => K (f i) (g j))).rank ≤ k := by
  obtain ⟨d,hd,a,b,H⟩ := h
  let A := Matrix.of (fun i s => a (f i) s)
  let B := Matrix.of (fun s j => b (g j) s)
  have eq : Matrix.of (fun i j => K (f i) (g j)) = A * B := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply]
    exact H _ _
  rw [eq]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simpa using hd))

theorem zero : Fits 0 (fun (_ : X) (_ : Y) => (0 : ℝ)) :=
  ⟨0,le_rfl,0,0,by simp⟩

theorem simple (a : X → ℝ) (b : Y → ℝ) : Fits 1 (fun x y => a x * b y) :=
  ⟨1,le_rfl,fun x _ => a x,fun y _ => b y,by simp⟩

theorem left (a : X → ℝ) : Fits 1 (fun x (_ : Y) => a x) := by
  simpa using simple a (fun _ : Y => 1)

theorem right (b : Y → ℝ) : Fits 1 (fun (_ : X) y => b y) := by
  simpa using simple (fun _ : X => 1) b

theorem add (h : Fits k K) (g : Fits l L) : Fits (k+l) (fun x y => K x y + L x y) := by
  obtain ⟨c,hc,a,b,h₁⟩ := h
  obtain ⟨d,hd,f,g,h₂⟩ := g
  have bound : Fintype.card (Fin c ⊕ Fin d) ≤ k+l := by simpa using Nat.add_le_add hc hd
  refine enlarge (family (fun x => Sum.elim (a x) (f x))
    (fun y => Sum.elim (b y) (g y)) ?_) bound
  intro x y
  simp only [h₁,h₂,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem neg (h : Fits k K) : Fits k (fun x y => -K x y) := by
  obtain ⟨d,hd,a,b,H⟩ := h
  refine ⟨d,hd,fun x i => -a x i,b,fun x y => ?_⟩
  simp only [H,neg_mul,sum_neg_distrib]

theorem sub (h : Fits k K) (g : Fits l L) : Fits (k+l) (fun x y => K x y - L x y) := by
  simpa only [sub_eq_add_neg] using add h (neg g)

theorem mul (h : Fits k K) (g : Fits l L) : Fits (k*l) (fun x y => K x y * L x y) := by
  obtain ⟨c,hc,a,b,h₁⟩ := h
  obtain ⟨d,hd,f,g,h₂⟩ := g
  have bound : Fintype.card (Fin c × Fin d) ≤ k*l := by simpa using Nat.mul_le_mul hc hd
  refine enlarge (family (ι := Fin c × Fin d) (fun x ij => a x ij.1 * f x ij.2)
    (fun y ij => b y ij.1 * g y ij.2) ?_) bound
  intro x y
  simp only [h₁,h₂,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scale (c : ℝ) (h : Fits k K) : Fits k (fun x y => c * K x y) := by
  simpa only [one_mul] using mul (left (fun _ => c)) h

theorem total (S : Finset ι) (F : ι → X → Y → ℝ)
    (h : ∀ i ∈ S, Fits k (F i)) :
    Fits (S.card*k) (fun x y => ∑ i ∈ S, F i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (X := X) (Y := Y))
  | @insert i S hi ih =>
    simp only [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul]
    rw [Nat.add_comm]
    exact add (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

theorem product (S : Finset ι) (F : ι → X → Y → ℝ)
    (h : ∀ i ∈ S, Fits k (F i)) :
    Fits (k^S.card) (fun x y => ∏ i ∈ S, F i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (left (X := X) (Y := Y) (fun _ => 1))
  | @insert i S hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul (h _ (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Separation
