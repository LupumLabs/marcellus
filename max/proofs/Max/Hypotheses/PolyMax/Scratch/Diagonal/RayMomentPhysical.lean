import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSignal

/-! # Actual grouped-fold angular estimate on a whole ball

The same universal shift b that localizes the radial band suffices
for the derivative inequalities on a ball of level L+b. The estimate
counts all angular sheets on that ball in the supplied atlas. Neighboring
points need not pass any signal test, or use the selected transport plan.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPhysical

open Electrostatics Resolution Resolution.SplitScale Resolution.BranchCuspImplicit
open RayMomentActual RayMomentSignal RayMomentLocal RaySignedPlan RaySplit RayAtlas
open Metric Set
open scoped ENNReal Resolution.BranchCuspTensor
set_option autoImplicit false
noncomputable section

variable {n l L b : ℕ} [NeZero n] {p : Fin n → Space} {x y c e : Space}
  {q : Fin n → ℝ} {a : Plan n l} {C S K r : ℝ} {s : Finset (Fin n)}

structure Budget (C : ℝ) (b : ℕ) : Prop where
  cap : Constants C
  shift : 4096*C^2 ≤ 2^b

theorem universal : ∃ C b, Budget C b := by
  obtain ⟨C,u⟩ := RayMomentActual.universal
  obtain ⟨b,ok⟩ := pow_unbounded_of_one_lt (4096*C^2) (by norm_num : (1:ℝ) < 2)
  exact ⟨C,b,u,ok.le⟩

theorem pay (h : Budget C b) (rp : 0 < r) (sp : 0 < S) (rise : S ≤ 2^L*(r*K)) :
    let R := r / (262144*(2:ℝ)^(L+b))
    16*R*(32*C*S/r) ≤ S/(4*2^L) ∧ 8*(64*C*S/r^2*R) ≤ K := by
  have cp := h.cap.first.one
  have c : C ≤ 2^b := by nlinarith only [cp,h.shift]
  have small : 8*(64*C*S/r^2*(r/(262144*(2:ℝ)^(L+b)))) ≤ S/(2^L*r) := by
    rw [pow_add]
    field_simp
    linarith only [c,cp]
  constructor
  · rw [pow_add]
    field_simp
    linarith only [c,cp]
  exact small.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [rise]))

theorem window (off : ∀ i, x ≠ p i) (eq : gap p x = dist x c)
    (hy : y ∈ closedBall x (reach p x L)) : dist x y ≤ dist x c/2 := by
  rw [mem_closedBall,dist_comm] at hy
  linarith only [hy,tight off L,eq,reach_pos off L]

theorem variation (bnd : Constants C) (h : Layout p x c s) (eq : gap p x = dist x c)
    (hy : y ∈ closedBall x (reach p x L)) (q : Fin n → ℝ) (a : Plan n l) :
    ‖H p (add q a) y - H p (add q a) x‖ ≤
      64*C*RayMomentBase.gauge p q a x c s / dist x c^2 * reach p x L := by
  have off (i) := dist_pos.mp (h.pos.trans_le (h.least i))
  have rp := h.pos
  have sp := RayMomentBase.gauge_nn p q a x c s
  have cp := zero_lt_one.trans_le bnd.first.one
  have ch := (convex_closedBall x (reach p x L)).norm_image_sub_le_of_norm_fderiv_le
    (f := H p (add q a)) (C := 64*C*RayMomentBase.gauge p q a x c s / dist x c^2)
    (fun z hz => (analyticAt_field (RayFoldChord.inside off hz)
      (add q a)).fderiv.fderiv.differentiableAt)
    (fun z hz => (le_div_iff₀ (by positivity)).mpr
      ((mul_comm ..).le.trans (tri bnd h (window off eq hz) q a)))
    (mem_closedBall_self (reach_pos off L).le) hy
  rw [← dist_eq_norm y x] at ch
  exact ch.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (by positivity))

theorem control (budget : Budget C b) (h : eligible p q a L x) :
    ∃ (e : Space) (k : ℕ) (g M : ℝ),
      Control p (add q a) x e k (reach p x (L+b)) g M := by
  have off := (critical h).1
  obtain ⟨i,j,e,layout,eq,v⟩ := h
  have rp := layout.pos
  have sp := positive budget.cap layout v
  have cp := zero_lt_one.trans_le budget.cap.first.one
  obtain ⟨k,old⟩ := RayMomentSignal.old off v sp
  have rise := v.rise
  rw [eq] at rise
  obtain ⟨small,lo⟩ := pay budget rp sp rise
  let S := RayMomentBase.gauge p q a x (p i) (RayLengths.group p i j)
  refine ⟨e,k,S/(4*2^L),32*C*S/dist x (p i),old,reach_pos off _,by positivity,
    by positivity,?_,?_,fun _ hz => RayFoldChord.inside off hz,?_,?_⟩
  · have w := width v
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold S
    linarith only [w]
  · rwa [reach,eq]
  · intro y hy
    exact (le_div_iff₀ rp).mpr ((mul_comm ..).le.trans
      (hess budget.cap layout (window off eq hy) q a))
  intro y hy
  apply (mul_le_mul_of_nonneg_left
    (variation budget.cap layout eq hy q a) (by norm_num : (0:ℝ) ≤ 8)).trans
  rwa [reach,eq]

theorem mass (budget : Budget C b) (h : eligible p q a L x) {V : Set Space}
    (legal : V ⊆ Domain p (add q a)) (A : Atlas V) :
    RaySpatial.mass p (add q a) A (closedBall x (reach p x (L+b))) ≤ 24576 := by
  obtain ⟨e,k,g,M,w⟩ := control budget h
  exact RayMomentChord.mass w legal A

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentPhysical
