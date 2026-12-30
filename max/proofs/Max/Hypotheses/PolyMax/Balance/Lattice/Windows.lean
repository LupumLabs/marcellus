import Max.Hypotheses.PolyMax.Balance.Lattice.Faces
import Max.Hypotheses.PolyMax.Splitting.Planar.Rectangle.Robust

/-! # Simultaneous strict rectangles for the amplitude map

Use a shear of the second equation. Over a site it subtracts the first
moment relative to that site. Over a gap the reference point moves from
the left site to the right site. The two vertical signs then reverse.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Set Filter Topology

set_option autoImplicit false
noncomputable section

abbrev Window (m : ℕ) := Fin m ⊕ Fin (m-1)

variable {m : ℕ}

def index : Window m → ℕ
  | .inl i => 2*i.val
  | .inr i => 2*i.val+1

def center (i : Window m) : ℝ := (index i : ℝ) / 2

private def sense : Window m → ℝ
  | .inl _ => 1
  | .inr _ => -1

def inside (i : Window m) : Set (ℝ × ℝ) :=
  Ioo (center i-1/4) (center i+1/4) ×ˢ Ioo (1/1000) ((m : ℝ)+1)

private def closed (i : Window m) : Set (ℝ × ℝ) :=
  Icc (center i-1/4) (center i+1/4) ×ˢ Icc (1/1000) ((m : ℝ)+1)

theorem height {i : Window m} {z : ℝ × ℝ} (h : z ∈ inside i) : 0 < z.2 :=
  lt_trans (by norm_num : (0 : ℝ) < 1/1000) h.2.1

theorem same_window {i j : Window m} {z w : ℝ × ℝ}
    (hi : z ∈ inside i) (hj : w ∈ inside j) (eq : z.1 = w.1) : i = j := by
  have bound (k l : Window m) (le : center l-1/4 < center k+1/4) :
      index l ≤ index k := by
    have : (index l : ℝ) < index k + 1 := by unfold center at le; linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  have same := Nat.le_antisymm (bound _ _ (by linarith [hi.1.1,hj.1.2]) : index i ≤ index j)
    (bound _ _ (by linarith [hj.1.1,hi.1.2]))
  cases i <;> cases j <;> simp only [index] at same <;> first
    | omega
    | congr 1; exact Fin.ext (by omega)

private def test (i : Window m) (p : ℝ × ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let f := target m p.1 z
  (f.2 - p.2.2 + sense i * (z.1 - center i) * (p.2.1 - f.1), p.2.1 - f.1)

private theorem vertical (i : Window m) (Z : ℝ) :
    (test i (0,1,0) (center i-1/4,Z)).1 * (test i (0,1,0) (center i+1/4,Z)).1 < 0 := by
  cases i with
  | inl i =>
    have e : center (.inl i : Window m) = (i : ℝ) := by simp [center,index]
    simp only [test,e,target_zero,sense]
    apply mul_neg_of_neg_of_pos
    · linarith [left m i Z]
    · linarith [right m i Z]
  | inr i =>
    have l : center (.inr i : Window m)-1/4 = (i : ℝ)+1/4 := by
      simp [center,index]; ring
    have r : center (.inr i : Window m)+1/4 = ((i.val+1 : ℕ) : ℝ)-1/4 := by
      simp [center,index]; ring
    simp only [l,r,test,target_zero,sense]
    apply mul_neg_of_pos_of_neg
    · linear_combination right m i Z - (1 - mass m ((i : ℝ)+1/4,Z)) * l
    · linear_combination left m (i.val+1) Z + (1 - mass m (((i.val+1 : ℕ) : ℝ)-1/4,Z)) * r

private theorem horizontal (i : Window m) (Y : ℝ)
    (h : Y ∈ Icc (center i-1/4) (center i+1/4)) :
    (test i (0,1,0) (Y,1/1000)).2 * (test i (0,1,0) (Y,m+1)).2 < 0 := by
  simp only [test,target_zero]
  refine mul_neg_of_neg_of_pos (sub_neg.mpr ?_) (sub_pos.mpr (high m Y))
  cases i with
  | inl i =>
    exact above_site i (by simpa [center,index] using h)
  | inr i =>
    let j : Fin m := ⟨i,by omega⟩
    let k : Fin m := ⟨i.val+1,by omega⟩
    apply above_gap (i := j) (j := k) rfl
    simp only [mem_Icc,center,index,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    simp only [mem_Icc,j,k,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [h.1,h.2]

/-- The spatial derivative normal to the common bisector at a root. -/
def slope (s : ℝ) (u z : ℝ × ℝ) : ℝ :=
  4 * u.1 / near s z ^ 5 - 2 * amplitude s u / far s z ^ 5

private theorem continuous_test (i : Window m) (p : ℝ × ℝ × ℝ) {z : ℝ × ℝ}
    (hz : 0 < z.2) : ContinuousAt (Function.uncurry (test i)) (p,z) := by
  have h : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ => target m x.1.1 x.2) (p,z) :=
    (joint m p.1 hz.ne').continuousAt.comp (f := fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ => (x.1.1,x.2)) (x := (p,z))
      (by fun_prop)
  change ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ => test i x.1 x.2) (p,z)
  simp only [test]
  have g : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ =>
      x.1.2.1 - (target m x.1.1 x.2).1) (p,z) := ContinuousAt.sub (by fun_prop) h.fst
  exact ((h.snd.sub (by fun_prop)).add (ContinuousAt.mul (by fun_prop) g)).prodMk g

private theorem slope_pos (z : ℝ × ℝ) :
    ∀ᶠ x : (ℝ × ℝ × ℝ) × ℝ × ℝ in 𝓝 ((0,1,0),z), 0 < slope x.1.1 x.1.2 x.2 := by
  have c : Continuous (fun x : (ℝ × ℝ × ℝ) × ℝ × ℝ => slope x.1.1 x.1.2 x.2) := by
    unfold slope amplitude near far
    fun_prop (disch := intros; positivity)
  exact c.continuousAt.eventually (lt_mem_nhds (by norm_num [slope,amplitude]))

theorem reach (i : Window m) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), ∃ z ∈ inside i,
      target m p.1 z = p.2 ∧ 0 < slope p.1 p.2 z := by
  have v : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), ∀ y ∈ Icc (1/1000) ((m : ℝ)+1),
      (test i p (center i-1/4,y)).1 * (test i p (center i+1/4,y)).1 < 0 := by
    apply Rectangle.on_compact isCompact_Icc
    intro y hy
    rw [← nhds_prod_eq]
    have c (a : ℝ) : ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ => test i x.1 (a,x.2))
        ((0,1,0),y) := (continuous_test i (0,1,0) (z := (a,y))
        (lt_of_lt_of_le (by norm_num) hy.1)).comp (x := ((0,1,0),y))
          (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1,a,x.2)) (by fun_prop)
    exact ((c _).fst.mul (c _).fst).eventually (gt_mem_nhds (vertical i y))
  have h : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), ∀ y ∈ Icc (center i-1/4) (center i+1/4),
      (test i p (y,1/1000)).2 * (test i p (y,m+1)).2 < 0 := by
    apply Rectangle.on_compact isCompact_Icc
    intro y hy
    rw [← nhds_prod_eq]
    have c (a : ℝ) (ha : 0 < a) :
        ContinuousAt (fun x : (ℝ × ℝ × ℝ) × ℝ => test i x.1 (x.2,a)) ((0,1,0),y) :=
      (continuous_test i (0,1,0) (z := (y,a)) ha).comp (x := ((0,1,0),y))
        (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1,x.2,a)) (by fun_prop)
    exact ((c (1/1000) (by norm_num)).snd.mul (c (m+1) (by positivity)).snd).eventually
      (gt_mem_nhds (horizontal i y hy))
  have normal : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,1,0), ∀ z ∈ closed i, 0 < slope p.1 p.2 z := by
    apply Rectangle.on_compact (isCompact_Icc.prod isCompact_Icc)
    intro z _
    rw [← nhds_prod_eq]
    exact slope_pos z
  filter_upwards [v,h,normal] with p vp hp sp
  have ct : ContinuousOn (test i p) (closed i) := by
    intro z hz
    exact ((continuous_test i p (z := z) (lt_of_lt_of_le (by norm_num) hz.2.1)).comp
      (f := fun x => (p,x)) (x := z) (by fun_prop)).continuousWithinAt
  obtain ⟨z,hz,eq⟩ := Rectangle.miranda (by linarith) (by linarith) ct vp hp
  refine ⟨z,hz,?_,sp z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩⟩
  have e := congrArg Prod.fst eq
  have f := congrArg Prod.snd eq
  simp only [test,Prod.fst_zero,Prod.snd_zero] at e f
  rw [f,mul_zero,add_zero] at e
  exact Prod.ext (sub_eq_zero.mp f).symm (sub_eq_zero.mp e)

end
end Max.Hypotheses.PolyMax.Balance.Lattice
