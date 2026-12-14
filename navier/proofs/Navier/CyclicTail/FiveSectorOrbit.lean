import Navier.CyclicTail.FiveSectorSymmetry

/-! The eight reflection characters, their signed columns and Fourier inversion. -/

namespace Navier.CyclicTail.Lattice.Five

open SquareSymmetry

set_option autoImplicit false

noncomputable section

def reflect (e : Sector) (u : Key) := moved 0 e u

theorem reflect_coord (e : Sector) (u : Key) (i : Fin 3) :
    (reflect e u).1 i = sign (e i) * u.1 i := by simp [reflect, moved, mode]

def translate (e : Sector) : Equiv.Perm Sector where
  toFun f i := decide (e i = f i)
  invFun f i := decide (e i = f i)
  left_inv f := by
    funext i
    exact (by decide : ∀ a b : Bool, decide (a = decide (a = b)) = b) (e i) (f i)
  right_inv f := by
    funext i
    exact (by decide : ∀ a b : Bool, decide (a = decide (a = b)) = b) (e i) (f i)

theorem reflect_translate (e f : Sector) (u : Key) :
    reflect (translate e f) u = reflect e (reflect f u) := by
  refine Prod.ext (funext fun i => ?_) (by simp [reflect, moved])
  simp only [reflect_coord, show translate e f i = decide (e i = f i) from rfl]
  cases e i <;> cases f i <;> simp [sign]

private def bit (s : Bool) : ℤ := if s then 1 else 0

private def parity (z : ℤ) : ℝ := if z % 2 = 0 then 1 else -1

private theorem parity_add (x y : ℤ) : parity (x + y) = parity x * parity y := by
  unfold parity
  split_ifs <;> first | omega | norm_num

private theorem parity_sum (f : Fin 3 → ℤ) :
    parity (∑ i, f i) = ∏ i, parity (f i) := by
  rw [Fin.sum_univ_three, Fin.prod_univ_three, parity_add, parity_add]

private theorem phase_prod (e : Sector) (k : Wave) :
    phase e k = ∏ i, if e i then 1 else parity (k i + k (i - 1)) := by
  let a (i : Fin 3) := if e i then (0 : ℤ) else k i
  let b (i : Fin 3) := if e i then (0 : ℤ) else k (i - 1)
  have h (i : Fin 3) : parity (mask e i * k i) = parity (a i + b (i + 1)) := by
    simp only [mask, a, b, add_sub_cancel_right]
    cases e i <;> cases e (i + 1) <;> simp [parity]
    omega
  change parity (∑ i, mask e i * k i) = _
  rw [parity_sum]
  simp only [h, parity_add (a _) (b _), Finset.prod_mul_distrib]
  rw [show (∏ i, parity (b (i + 1))) = ∏ i, parity (b i) from
    Equiv.prod_comp (Equiv.addRight 1) (fun i => parity (b i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← parity_add]
  cases he : e i <;> simp [a, b, he, parity]

private def weightSign (u : Key) (i : Fin 3) : ℤ :=
  u.1 i + u.1 (i - 1) + (if u.2 = i then 1 else 0)

private theorem twist_prod (e : Sector) (u : Key) :
    twist e u = ∏ i, if e i then 1 else parity (weightSign u i) := by
  have hs : (sign (e u.2) : ℝ) =
      ∏ i, if u.2 = i then (sign (e i) : ℝ) else 1 := by
    rw [Finset.prod_ite_eq, if_pos (Finset.mem_univ _)]
  rw [twist, phase_prod, hs, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [weightSign, parity_add _ (if u.2 = i then 1 else 0)]
  cases e i <;> by_cases hi : u.2 = i <;> simp [hi, sign, parity]

theorem twist_reflect (e f : Sector) (u : Key) : twist e (reflect f u) = twist e u := by
  rw [twist_prod, twist_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [weightSign, reflect_coord, show (reflect f u).2 = u.2 by simp [reflect, moved]]
  have h (j : Fin 3) : parity (sign (f j) * u.1 j) = parity (u.1 j) := by
    cases f j <;> simp [sign, parity]
  simp only [parity_add, h]

private def unitSign (s b : Bool) : ℝ := if b then 1 else parity (bit s)

def char (σ e : Sector) : ℝ := ∏ i, unitSign (σ i) (e i)

def amp (σ e : Sector) (u : Key) : ℝ := char σ e * twist e u

private theorem amp_prod (σ e : Sector) (u : Key) :
    amp σ e u = ∏ i, if e i then 1 else parity (weightSign u i + bit (σ i)) := by
  rw [amp, char, twist_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases e i <;> simp [unitSign, parity_add, mul_comm]

theorem amp_translate (σ e f : Sector) (u : Key) :
    amp σ (translate e f) u = amp σ e u * amp σ f u := by
  simp only [amp_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show translate e f i = decide (e i = f i) from rfl]
  cases e i <;> cases f i <;> simp [parity]
  split <;> norm_num

theorem twist_sq (e : Sector) (u : Key) : twist e u * twist e u = 1 := by
  rw [twist, mul_mul_mul_comm, phase]
  cases e u.2 <;> split <;> norm_num [sign]

private theorem orthogonality (g : Bool → Bool → ℝ)
    (hg : ∀ s b, (∑ d, g s d * g b d) = if s = b then 2 else 0) (σ τ : Sector) :
    (∑ e : Sector, (∏ i, g (σ i) (e i)) * (∏ i, g (τ i) (e i))) =
      if σ = τ then 8 else 0 := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i d => g (σ i) d * g (τ i) d)]
  simp only [hg]
  split
  · subst τ
    norm_num
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem char_orth (σ τ : Sector) :
    (∑ e : Sector, char σ e * char τ e) = if σ = τ then 8 else 0 := by
  refine orthogonality unitSign ?_ σ τ
  intro s b
  cases s <;> cases b <;> norm_num [Fintype.sum_bool, unitSign, bit, parity]

private theorem char_dual (e f : Sector) :
    (∑ σ : Sector, char σ e * char σ f) = if e = f then 8 else 0 := by
  refine orthogonality (fun b s => unitSign s b) ?_ e f
  intro s b
  cases s <;> cases b <;> norm_num [Fintype.sum_bool, unitSign, bit, parity]

theorem amp_fixed {σ e : Sector} {u : Key} (hu : valid σ u) (he : reflect e u = u) :
    amp σ e u = 1 := by
  rw [amp_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  have hi := congrFun (congrArg Prod.fst he) i
  rw [reflect_coord] at hi
  cases hei : e i
  · simp [sign, hei] at hi
    have hz : u.1 i = 0 := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, parity, weightSign, hz, zero_add, bit,
      hu.2 i hz]
  · rfl

/-- A normalized orbit sum counts every distinct signed site once. -/
def column (σ : Sector) (u : Key) : Lattice :=
  ((mult u.1 : ℝ) / 8) • ∑ e : Sector, amp σ e u • impulse (reflect e u)

theorem column_zero {σ : Sector} {u : Key} (hu : inCore u.1) (h : ¬valid σ u) :
    column σ u = 0 := by
  have bad := mt (And.intro hu) h
  push Not at bad
  obtain ⟨i, hz, hn⟩ := bad
  let e : Sector := fun j => decide (i ≠ j)
  have he : reflect e u = u := by
    refine Prod.ext (funext fun j => ?_) (by simp [reflect, moved])
    rw [reflect_coord]
    by_cases h : i = j
    · subst j
      simp [hz]
    · simp [e, h, sign]
  have ha : amp σ e u = -1 := by
    rw [amp_prod, Finset.prod_eq_single i]
    · simp [e, parity, weightSign, hz, bit, hn]
    · intro j _ hj
      simp [e, Ne.symm hj]
    · simp
  let z := fun f : Sector => amp σ f u • impulse (reflect f u)
  have hneg (f : Sector) : z (translate e f) = -z f := by
    have hc : translate e f = translate f e := by
      funext j
      change decide (e j = f j) = decide (f j = e j)
      simp [eq_comm]
    simp only [z, amp_translate, ha, hc, reflect_translate, he, mul_neg_one, neg_smul]
  have hzsum : ∑ f : Sector, z f = 0 := by
    have eq := Equiv.sum_comp (translate e) z
    simp only [hneg, Finset.sum_neg_distrib] at eq
    have htwo : (2 : ℝ) • (∑ f, z f) = 0 := by
      rw [two_smul]
      exact (congrArg (fun v : Lattice => v + ∑ f, z f) eq.symm).trans (neg_add_cancel _)
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact (congrArg (fun v : Lattice => ((mult u.1 : ℝ) / 8) • v) hzsum).trans (smul_zero _)

theorem column_inversion (d : Sector) (u : Key) :
    (∑ σ : Sector, char σ d • column σ u) =
      ((mult u.1 : ℝ) * twist d u) • impulse (reflect d u) := by
  simp only [column, Finset.smul_sum, smul_smul, amp]
  rw [Finset.sum_comm]
  have term (e : Sector) :
      (∑ σ, (char σ d * ((mult u.1 : ℝ) / 8 * (char σ e * twist e u))) •
        impulse (reflect e u)) =
      ((if d = e then (8 : ℝ) else 0) * ((mult u.1 : ℝ) / 8 * twist e u)) •
        impulse (reflect e u) := by
    rw [← char_dual, Finset.sum_mul, ← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp only [term]
  rw [Finset.sum_eq_single d]
  · simp
    congr 1
    ring
  · intro e _ he
    simp [Ne.symm he]
  · simp

end
end Navier.CyclicTail.Lattice.Five
