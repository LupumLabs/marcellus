import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCone

/-! # Linear precision cost throughout one long annulus

In a narrow cone satisfying the exterior matrix and mass tests, use
the axial interval [4U,T/4]. At most 2(K+53) distinct equilibria can
have absolute relative determinant at least 2^−K. This estimate is
independent of the number of sources and of T/U. In particular no
bound on the aspect ratio is hidden in the cardinality cutoff.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCount

open HeightLaurentPoint HeightLaurentCone HeightLaurentIsolation
open Electrostatics LiftProject Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {v : ι → Space} {z : ι → ℝ} {U T β G : ℝ} {c : Space}
  {n g m K t : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {B : HeightMomentSecant.Mat}
  {S : Finset Space}

def Region (c : Space) (U T : ℝ) (g : ℕ) (x : Space) :=
  ∃ s : ℝ, ∃ w : Space, 0 < s ∧ w 0 = 1 ∧ (∀ k, k ≠ 0 → |w k| ≤ 1/1024) ∧
    2^g*U ≤ s ∧ 2^g*s ≤ T ∧ x = c + s • w

theorem coordinates (up : 0 < U) (tp : 0 < T) {x : ι → Space}
    (inside : ∀ i, Region c U T g (x i)) :
    ∃ v z, Cone v z U T ∧ point c T v = x ∧
      ∀ i, max |z i| |v i 0| ≤ ((2:ℝ)^g)⁻¹ := by
  choose s w sp unit small lo hi same using inside
  let v : ι → Space := fun i => WithLp.toLp 2 fun j =>
    if j = 0 then s i / T else 1024 * w i j
  let z : ι → ℝ := fun i => U / s i
  have first (i) : v i 0 = s i/T := by simp [v]
  have speed (i) : time T v i = s i := by rw [time,first,mul_div_cancel₀ _ tp.ne']
  have slope (i) : dir (v i) = w i := by
    ext j
    by_cases eq : j = 0
    · simp [dir,eq,unit]
    simp [dir,v,eq]
  have bd (i) : max |z i| |v i 0| ≤ ((2:ℝ)^g)⁻¹ := by
    rw [first,abs_of_pos (div_pos (sp i) tp),abs_of_pos (show 0 < z i from div_pos up (sp i)),
      ← one_div,max_le_iff]
    unfold z
    rw [div_le_div_iff₀ (sp i) (by positivity),div_le_div_iff₀ tp (by positivity)]
    constructor <;> linarith only [lo i,hi i]
  have one : ((2:ℝ)^g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨v,z,⟨up,tp,?_,?_,?_,?_⟩,?_,bd⟩
  · intro i
    rw [first]
    exact div_pos (sp i) tp
  · intro i j
    by_cases eq : j = 0
    · subst j
      exact (le_max_right ..).trans ((bd i).trans one)
    simp only [v,if_neg eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1024)]
    linarith [small i j eq]
  · exact fun i => (le_max_left ..).trans ((bd i).trans one)
  · intro i
    rw [first]
    unfold z
    have := sp i
    field_simp
  funext i
  rw [point,speed,slope,← same]

theorem selected (up : 0 < U) (tp : 0 < T) (ctrl : Control p q c U T β G B)
    (roots : ∀ x ∈ S, Equilibrium p q x) (inside : ∀ x ∈ S, Region c U T g x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|)
    (size : S.card ≤ 2^t) (price : K+52+t ≤ g*m) : S.card ≤ 2*m := by
  obtain ⟨v,z,h,eq,bd⟩ := coordinates up tp (x := fun i : S => i.val)
    (fun i => inside _ i.property)
  have all (i : S) : Equilibrium p q (point c T v i) := eq.symm ▸ roots _ i.property
  have inj : Function.Injective (point c T v) := by rw [eq]; exact Subtype.val_injective
  rw [← Fintype.card_coe]
  apply weighted h ctrl.separated ctrl.mass ctrl.live inj all (fit h ctrl all)
    (b := fun _ => 2^K)
  · intro i
    rw [eq]
    exact low _ i.property
  have cmp := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      ((abs_nonneg _).trans (le_max_left ..)) (bd i) m) (show (0:ℝ) ≤ 2^K by positivity)
  apply (mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^52 by positivity)).trans
  have card : (S.card : ℝ) ≤ 2^t := by exact_mod_cast size
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,inv_pow]
  have pay := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) price
  rw [pow_add _ _ t,pow_add _ _ 52,pow_mul] at pay
  field_simp
  linarith only [pay, mul_le_mul_of_nonneg_left card (by positivity : (0:ℝ) ≤ 2^K*2^52)]

theorem count (up : 0 < U) (tp : 0 < T) (ctrl : Control p q c U T β G B)
    (roots : ∀ x ∈ S, Equilibrium p q x) (inside : ∀ x ∈ S, Region c U T 2 x)
    (low : ∀ x ∈ S, 1 ≤ (2:ℝ)^K * |relative p q x|) : S.card ≤ 2*(K+53) := by
  by_contra! many
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt many)
  have le : A.card ≤ 2^((K+53)+1) := by
    rw [size,pow_succ]
    have := Nat.lt_two_pow_self (n := K+53)
    omega
  have few := selected up tp ctrl (fun x hx => roots x (sub hx)) (fun x hx => inside x (sub hx))
    (fun x hx => low x (sub hx)) le (by omega : K+52+(K+53+1) ≤ 2*(K+53))
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCount
