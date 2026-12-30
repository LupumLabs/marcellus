import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGeneric

/-! # A constant distance excludes every nontrivial tie in general position

A large sample can place at most one site at the centre of its common
sphere. If a distinct pair also shares a distance profile, the two
endpoints and this centre are collinear. General position excludes
this as soon as there is a fourth label.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCenter

open Challenge HeightApolloniusForm HeightApolloniusTransfer HeightApolloniusProfiles Finset
open scoped Matrix RealInnerProductSpace Classical

set_option autoImplicit false
noncomputable section

def sphere (u : Space) (r : ℝ) : Form := (1,(-2:ℝ) • u,‖u‖^2-r^2)

variable {n K : ℕ} {p : Fin n → Space} {S : Set Space} {x u v : Space}
  {i j k : Fin n} {s r : ℝ}

theorem present (h : profile S x u = 1) : Holds S (sphere u (dist x u)) := by
  intro y hy
  have e : dist y u / dist x u = 1 := congrFun h ⟨y,hy⟩
  have d := div_eq_one_iff_eq (a := dist y u) (b := dist x u)
  have ne : dist x u ≠ 0 := fun z => by rw [z,div_zero] at e; exact zero_ne_one e
  have sq := congrArg (fun t : ℝ => t^2) ((d ne).mp e)
  simp only [dist_eq_norm,norm_sub_sq_real] at sq
  simp only [sphere,value,real_inner_smul_left,dist_eq_norm,norm_sub_sq_real]
  rw [real_inner_comm y u]
  linarith

theorem live (u : Space) (r : ℝ) : sphere u r ≠ 0 :=
  fun e => one_ne_zero (congrArg Prod.fst e : (1:ℝ) = 0)

theorem unique (price : Limited S K) (many : K < S.encard)
    (a : profile S x u = 1) (b : profile S x v = 1) : u = v := by
  obtain ⟨t,_,h⟩ := HeightApolloniusTransfer.unique price many
    (live _ _) (live _ _) (present a) (present b)
  have lead : 1 = t*(1:ℝ) := congrArg Prod.fst h
  have eq : (-2:ℝ) • u = t • ((-2:ℝ) • v) := congrArg (fun A : Form => A.2.1) h
  rw [mul_one] at lead
  rw [← lead,one_smul] at eq
  ext j
  have h := congrArg (fun y : Space => y j) eq
  simp only [PiLp.smul_apply,smul_eq_mul] at h
  linarith

theorem independent (gp : GeneralPosition p) (e : Fin 4 ↪ Fin n) :
    ¬Same (ratio (p (e 1)) (p (e 0)) s) (sphere (p (e 2)) r) := by
  rintro ⟨a,_,h⟩
  have lead : 1-s = a*1 := congrArg Prod.fst h
  let c : Fin 3 → ℝ := ![1,-a,0]
  have zero : c ᵥ* edges p e = 0 := by
    funext j
    have h' := congrArg (fun A : Form => A.2.1 j) h
    simp only [ratio,sphere,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Prod.smul_snd,
      Prod.smul_fst] at h'
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three,c,edges,Matrix.cons_val_two]
    linear_combination -1/2 * h' - (p (e 0) j) * lead
  have bad := congrFun (Matrix.eq_zero_of_vecMul_eq_zero (gp e) zero) 0
  norm_num [c] at bad

theorem disjoint (hn : 4 ≤ n) (gp : GeneralPosition p)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬Same (ratio (p i) (p j) s) (sphere (p k) r) := by
  have small : ({i,j,k} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    simp [ij,ik,jk,show 3 < n by omega]
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_singleton,not_or] at hl
  let e : Fin 4 ↪ Fin n := ⟨![j,i,k,l],by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      simp_all [Matrix.cons_val_two,Matrix.cons_val_three,Ne.symm]⟩
  exact independent gp e

theorem injective (price : Limited S K) (many : K < S.encard) (hn : 4 ≤ n)
    (gp : GeneralPosition p) (inj : Function.Injective p) (hx : x ∈ S)
    (off : ∀ i, x ≠ p i) (const : profile S x (p k) = 1) :
    Function.Injective fun i => profile S x (p i) := by
  intro i j h
  by_contra ij
  change profile S x (p i) = profile S x (p j) at h
  have ik : i ≠ k := fun e => ij (inj (unique price many
    (by rw [e,const]) (h.symm.trans (by rw [e,const]))))
  have jk : j ≠ k := fun e => ij (inj (unique price many
    (h.trans (by rw [e,const])) (by rw [e,const])))
  obtain ⟨s,hs⟩ := repeated hx (off i) (off j) h
  exact disjoint hn gp ij ik jk (HeightApolloniusTransfer.unique price many
    (ratio_ne (inj.ne ij) s) (live _ _) (fun y hy => by rw [ratio_value,hs y hy,sub_self])
    (present const))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCenter
