import Navier.Endpoint.JointGuard.NonlinearReplay.AcceptedReplay

/-! Supremum-norm comparison for a nonlinear finite-volume primitive on a shared face. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison

open Set
noncomputable section

/-- The two volumes and physical coefficients for one internal face. -/
structure Face where
  leftWidth : ℝ
  rightWidth : ℝ
  source : ℝ
  lambda : ℝ
  left_pos : 0 < leftWidth
  right_pos : 0 < rightWidth
  source_mem : source ∈ Icc 0 (1/8)
  lambda_mem : lambda ∈ Icc (1/40) (1/20)

/-- The neighboring primitive values that determine the two incoming densities. -/
structure Nodes where
  left : ℝ
  center : ℝ
  right : ℝ

def leftDeviation (f : Face) (z : Nodes) := (z.center-z.left)/f.leftWidth-1
def rightDeviation (f : Face) (z : Nodes) := (z.right-z.center)/f.rightWidth-1

def Tube (f : Face) (z : Nodes) : Prop :=
  |leftDeviation f z| ≤ 57/100 ∧ |rightDeviation f z| ≤ 57/100

structure Elapsed (f : Face) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  left_cfl : s/f.leftWidth ≤ 3/2
  right_cfl : s/f.rightWidth ≤ 3/2

def blend (t a b : ℝ) := (1-t)*a+t*b

private theorem abs_blend {t K a b : ℝ} (ht : t ∈ Icc 0 1) (ha : |a| ≤ K) (hb : |b| ≤ K) :
    |blend t a b| ≤ K := by
  calc
    _ ≤ (1-t)*|a|+t*|b| := by
      simpa only [blend,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] using
        abs_add_le ((1-t)*a) (t*b)
    _ ≤ (1-t)*K+t*K := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)
    _ = _ := by ring

def flux (f : Face) (z : Nodes) := f.source + laxFriedrichsAdditional f.lambda f.source
  (1+leftDeviation f z) (1+rightDeviation f z)

def node (f : Face) (s : ℝ) (z : Nodes) := z.center - s*flux f z

def leftSpeed (f : Face) (z w : Nodes) :=
  f.lambda*(1/4 + f.source*(leftDeviation f z+leftDeviation f w)/2)

def rightSpeed (f : Face) (z w : Nodes) :=
  f.lambda*(1/4 - f.source*(rightDeviation f z+rightDeviation f w)/2)

private theorem speed_bounds (f : Face) {a b : ℝ} (ha : |a| ≤ 57/100) (hb : |b| ≤ 57/100) :
    f.lambda * (1/4 + f.source*(a+b)/2) ∈ Icc (143/32000) (257/16000) := by
  have havg : |(a+b)/2| ≤ 57/100 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [abs_add_le a b,ha,hb]
  have hp : |f.source*((a+b)/2)| ≤ (1/8:ℝ)*(57/100) := by
    rw [abs_mul,abs_of_nonneg f.source_mem.1]
    exact mul_le_mul f.source_mem.2 havg (abs_nonneg _) (by norm_num)
  rw [abs_le] at hp
  have hlo : (143/800:ℝ) ≤ 1/4+f.source*(a+b)/2 := by linarith only [hp.1]
  have hhi : 1/4+f.source*(a+b)/2 ≤ (257/800:ℝ) := by linarith only [hp.2]
  constructor
  · exact (by norm_num : (143/32000:ℝ) = 1/40*(143/800)) ▸
      mul_le_mul f.lambda_mem.1 hlo (by norm_num) (by linarith [f.lambda_mem.1])
  · exact (mul_le_mul f.lambda_mem.2 hhi (by linarith) (by norm_num)).trans (by norm_num)

theorem secant_speeds {f : Face} {z w : Nodes} (hz : Tube f z) (hw : Tube f w) :
    leftSpeed f z w ∈ Icc (143/32000) (257/16000) ∧
    rightSpeed f z w ∈ Icc (143/32000) (257/16000) := by
  refine ⟨speed_bounds f hz.1 hw.1,?_⟩
  have hr := speed_bounds f (a := -rightDeviation f z) (b := -rightDeviation f w)
    (by simpa only [abs_neg] using hz.2) (by simpa only [abs_neg] using hw.2)
  convert hr using 1
  unfold rightSpeed
  ring

theorem secant_flux (f : Face) (z w : Nodes) : flux f z-flux f w =
    leftSpeed f z w*(leftDeviation f z-leftDeviation f w) -
      rightSpeed f z w*(rightDeviation f z-rightDeviation f w) := by
  unfold flux laxFriedrichsAdditional leftSpeed rightSpeed
  ring

def row (f : Face) (s : ℝ) (z w : Nodes) : Nodes :=
  let l := s/f.leftWidth * leftSpeed f z w
  let r := s/f.rightWidth * rightSpeed f z w
  ⟨l,1-l-r,r⟩

theorem row_sum (f : Face) (s : ℝ) (z w : Nodes) :
    (row f s z w).left + (row f s z w).center + (row f s z w).right = 1 := by
  unfold row; dsimp; ring

theorem row_bounds {f : Face} {z w : Nodes} {s : ℝ} (hs : Elapsed f s) (hz : Tube f z) (hw : Tube f w) :
    let r := row f s z w
    r.left ∈ Icc 0 (771/32000) ∧ 15229/16000 ≤ r.center ∧ r.right ∈ Icc 0 (771/32000) := by
  obtain ⟨hl,hr⟩ := secant_speeds hz hw
  have bound {a c : ℝ} (hc : 0 ≤ c) (hC : c ≤ 3/2) (ha : a ∈ Icc (143/32000:ℝ) (257/16000)) :
      c*a ∈ Icc 0 (771/32000) := ⟨mul_nonneg hc (by linarith [ha.1]),
        (mul_le_mul hC ha.2 (by linarith [ha.1]) (by norm_num)).trans (by norm_num)⟩
  have bl := bound (div_nonneg hs.nonneg f.left_pos.le) hs.left_cfl hl
  have br := bound (div_nonneg hs.nonneg f.right_pos.le) hs.right_cfl hr
  exact ⟨bl,by dsimp [row]; linarith only [bl.2,br.2],br⟩

theorem node_secant (f : Face) (s : ℝ) (z w : Nodes) :
    let r := row f s z w
    node f s z - node f s w = r.left*(z.left-w.left) + r.center*(z.center-w.center) +
      r.right*(z.right-w.right) := by
  have h : node f s z-node f s w = z.center-w.center-s*(flux f z-flux f w) := by unfold node; ring
  rw [h,secant_flux]
  unfold row leftDeviation rightDeviation
  dsimp
  ring

def nodalError (z w : Nodes) := max |z.left-w.left| (max |z.center-w.center| |z.right-w.right|)

theorem node_nonexpansive {f : Face} {z w : Nodes} {s : ℝ}
    (hs : Elapsed f s) (hz : Tube f z) (hw : Tube f w) : |node f s z-node f s w| ≤ nodalError z w := by
  let r := row f s z w
  obtain ⟨hl,hc,hr⟩ := row_bounds hs hz hw
  have h₀ : 0 ≤ r.center := by dsimp [r]; linarith
  let E := nodalError z w
  have el : |z.left-w.left| ≤ E := le_max_left ..
  have ec : |z.center-w.center| ≤ E := (le_max_left ..).trans (le_max_right ..)
  have er : |z.right-w.right| ≤ E := (le_max_right ..).trans (le_max_right ..)
  rw [node_secant]
  calc
    _ ≤ (r.left*|z.left-w.left| + r.center*|z.center-w.center|) + r.right*|z.right-w.right| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
      · rw [abs_mul,abs_mul,abs_of_nonneg hl.1,abs_of_nonneg h₀]
      · rw [abs_mul,abs_of_nonneg hr.1]
    _ ≤ r.left*E+r.center*E+r.right*E := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left el hl.1) (mul_le_mul_of_nonneg_left ec h₀))
      (mul_le_mul_of_nonneg_left er hr.1)
    _ = _ := by rw [← add_mul,← add_mul,row_sum,one_mul]

theorem interpolated_error {t x y u v : ℝ} (ht : t ∈ Icc 0 1) :
    |blend t x y - blend t u v| ≤ max |x-u| |y-v| := by
  rw [show blend t x y - blend t u v = blend t (x-u) (y-v) by unfold blend; ring]
  exact abs_blend ht (le_max_left ..) (le_max_right ..)

/-- The integer nearest to the scaled flux, with even parity resolving an exact tie. -/
def nearestEven (x : ℝ) : ℤ :=
  let k := ⌊x⌋
  if x-k<1/2 ∨ x-k=1/2 ∧ Even k then k else k+1

theorem nearestEven_error (x : ℝ) : |(nearestEven x:ℝ)-x| ≤ 1/2 := by
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  unfold nearestEven
  dsimp only
  split
  · rename_i h
    exact abs_le.mpr ⟨by rcases h with h | ⟨h,_⟩ <;> linarith,by linarith⟩
  · rename_i h
    have hmid : 1/2 ≤ x-⌊x⌋ := le_of_not_gt fun l => h (Or.inl l)
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩

def roundedFlux (bits : ℕ) (g : ℝ) := (nearestEven ((2:ℝ)^bits*g):ℝ)/(2:ℝ)^bits
def roundingAllowance (bits : ℕ) : ℝ := 1/(2:ℝ)^(bits+1)

theorem roundedFlux_error (bits : ℕ) (g : ℝ) : |roundedFlux bits g-g| ≤ roundingAllowance bits := by
  have hs : 0 < (2:ℝ)^bits := by positivity
  have he : roundedFlux bits g-g =
      ((nearestEven ((2:ℝ)^bits*g):ℝ)-(2:ℝ)^bits*g)/(2:ℝ)^bits := by
    unfold roundedFlux
    field_simp
  rw [he,abs_div,abs_of_pos hs]
  calc
    _ ≤ (1/2)/(2:ℝ)^bits := div_le_div_of_nonneg_right (nearestEven_error _) hs.le
    _ = _ := by rw [roundingAllowance,pow_succ]; ring

def roundedNode (bits : ℕ) (f : Face) (s : ℝ) (z : Nodes) := z.center-s*roundedFlux bits (flux f z)

theorem rounded_node_nonexpansive {f : Face} {z w : Nodes} {s : ℝ} (bits : ℕ)
    (hs : Elapsed f s) (hz : Tube f z) (hw : Tube f w) :
    |roundedNode bits f s z-node f s w| ≤ nodalError z w+s*roundingAllowance bits := by
  have he : roundedNode bits f s z-node f s w =
      (node f s z-node f s w)+s*(flux f z-roundedFlux bits (flux f z)) := by
    unfold roundedNode node; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (node_nonexpansive hs hz hw) ?_)
  rw [abs_mul,abs_of_nonneg hs.nonneg,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (roundedFlux_error ..) hs.nonneg

/-- Cumulative physical mass at a mesh face. -/
def primitive (mesh : VolumeMesh) (v : mesh.Cell → ℝ) (i : mesh.Face) : ℝ :=
  ∑ j : Fin i.val, let c : mesh.Cell := ⟨j.val,by have := i.isLt; have := j.isLt; omega⟩
    mesh.volume c*v c

theorem primitive_succ (mesh : VolumeMesh) (v : mesh.Cell → ℝ) (i : mesh.Cell) :
    primitive mesh v i.succ = primitive mesh v i.castSucc + mesh.volume i*v i := by
  let F (j : Fin (i.val+1)) := mesh.volume ⟨j.val,by have := i.isLt; omega⟩ *
    v ⟨j.val,by have := i.isLt; omega⟩
  change (∑ j, F j) = _
  rw [Fin.sum_univ_castSucc]
  rfl

/-- One shared face value survives the telescoping Euler prefix, including at partial times. -/
theorem primitive_euler (mesh : VolumeMesh) (v : mesh.Cell → ℝ) (g : mesh.Face → ℝ)
    (s : ℝ) (i : mesh.Face) :
    primitive mesh (v+fluxIncrement mesh s g) i = primitive mesh v i+s*(g 0-g i) := by
  induction i using Fin.induction with
  | zero => simp [primitive]
  | succ j ih =>
    rw [primitive_succ,ih,primitive_succ,Pi.add_apply]
    unfold fluxIncrement
    field_simp [(mesh.volume_pos j).ne']
    ring

def primitiveNodes (mesh : VolumeMesh) (v : mesh.Cell → ℝ) (i : Fin mesh.interiorFaces) : Nodes :=
  ⟨primitive mesh v i.castSucc.castSucc,primitive mesh v i.castSucc.succ,primitive mesh v i.succ.succ⟩

theorem primitive_deviations (mesh : VolumeMesh) (f : Face) (v : mesh.Cell → ℝ)
    (i : Fin mesh.interiorFaces) (hL : f.leftWidth = mesh.volume i.castSucc)
    (hR : f.rightWidth = mesh.volume i.succ) :
    leftDeviation f (primitiveNodes mesh v i) = v i.castSucc-1 ∧
      rightDeviation f (primitiveNodes mesh v i) = v i.succ-1 := by
  have diff (j : mesh.Cell) :
      (primitive mesh v j.succ-primitive mesh v j.castSucc)/mesh.volume j = v j := by
    rw [primitive_succ,add_sub_cancel_left,mul_div_cancel_left₀ _ (mesh.volume_pos j).ne']
  unfold leftDeviation rightDeviation
  dsimp only [primitiveNodes]
  rw [hL,hR,diff i.castSucc,show i.castSucc.succ = i.succ.castSucc by rfl,diff i.succ]
  exact ⟨rfl,rfl⟩

theorem prefix_flux (mesh : VolumeMesh) (f : Face) (v : mesh.Cell → ℝ) (i : Fin mesh.interiorFaces)
    (hL : f.leftWidth = mesh.volume i.castSucc) (hR : f.rightWidth = mesh.volume i.succ) :
    flux f (primitiveNodes mesh v i) = f.source+
      laxFriedrichsAdditional f.lambda f.source (v i.castSucc) (v i.succ) := by
  obtain ⟨hl,hr⟩ := primitive_deviations mesh f v i hL hR
  simp only [flux,hl,hr,add_sub_cancel]

theorem roundedNode_eq_accepted_prefix (mesh : VolumeMesh) (f : Face) (v : mesh.Cell → ℝ)
    (i : Fin mesh.interiorFaces) (s : ℝ) (bits : ℕ) (g : mesh.Face → ℝ)
    (hL : f.leftWidth = mesh.volume i.castSucc) (hR : f.rightWidth = mesh.volume i.succ)
    (boundary : g 0 = 0) (face : g i.castSucc.succ = roundedFlux bits
      (f.source+laxFriedrichsAdditional f.lambda f.source (v i.castSucc) (v i.succ))) :
    primitive mesh (v+fluxIncrement mesh s g) i.castSucc.succ =
      roundedNode bits f s (primitiveNodes mesh v i) := by
  rw [primitive_euler,boundary,face,roundedNode,prefix_flux _ _ _ _ hL hR]
  dsimp only [primitiveNodes]
  ring

open DirectionalBenchmark.Replay

def replayFace (blocks : ℕ+) (shifted : Bool) (lambda : ReplayParameter) (hmin : 1/40 ≤ lambda.val)
    (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces) : Face where
  leftWidth := (scheduledVolumeMesh blocks shifted).volume i.castSucc
  rightWidth := (scheduledVolumeMesh blocks shifted).volume i.succ
  source := affineFaceFlux blocks shifted i.succ.castSucc
  lambda := lambda.val
  left_pos := (scheduledVolumeMesh blocks shifted).volume_pos _
  right_pos := (scheduledVolumeMesh blocks shifted).volume_pos _
  source_mem := affineFaceFlux_mem ..
  lambda_mem := ⟨hmin,lambda.property.2⟩

theorem replay_partial_cfl (blocks : ℕ+) (shifted : Bool) (i : (scheduledVolumeMesh blocks shifted).Cell)
    (s : Icc (0:ℝ) (replayWindow blocks)) : (s:ℝ)/(scheduledVolumeMesh blocks shifted).volume i ≤ 3/2 := by
  let N := cellCount blocks
  let l := registeredFace N shifted i.val
  let r := registeredFace N shifted (i.val+1)
  have delta : l+2 ≤ r := by
    dsimp [l,r]
    have := (registeredFace_bounds N shifted i.val).2
    have := (registeredFace_bounds N shifted (i.val+1)).1
    omega
  have realDelta : (l:ℝ)+2 ≤ r := by exact_mod_cast delta
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr (cellCount_pos blocks)
  have width : (scheduledVolumeMesh blocks shifted).volume i = ((r:ℝ)-l)/(3*(N:ℝ)) := by
    rw [← scheduledCellWidth_eq_volume]
    unfold scheduledFacePosition
    push_cast
    dsimp only [r,l,N,Fin.val_succ,Fin.val_castSucc]
    ring
  rw [div_le_iff₀ ((scheduledVolumeMesh blocks shifted).volume_pos i)]
  refine s.property.2.trans ?_
  rw [width]
  change 1/(N:ℝ) ≤ _
  field_simp
  linarith only [realDelta]

def StepRoundsWithin {blocks : ℕ+} {shifted : Bool} {tick : ℕ} {lambda : ReplayParameter}
    {incoming : ReplayStates blocks shifted} (step : AcceptedStep blocks lambda tick shifted incoming)
    (rounding : ℝ) : Prop :=
  ∀ i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces,
    |step.flux i.succ.castSucc - idealInteriorFlux lambda incoming i| ≤ rounding

/-- The tracked nonlinear replay charges exactly one rounding enclosure per prefix node. -/
theorem accepted_partial_prefix {blocks : ℕ+} {shifted : Bool} {tick : ℕ} {lambda : ReplayParameter}
    {incoming : ReplayStates blocks shifted} (step : AcceptedStep blocks lambda tick shifted incoming)
    {rounding : ℝ} (precise : StepRoundsWithin step rounding)
    (hmin : 1/40 ≤ lambda.val) (i : Fin (scheduledVolumeMesh blocks shifted).interiorFaces)
    (s : Icc (0:ℝ) (replayWindow blocks)) (w : Nodes) (hw : Tube (replayFace blocks shifted lambda hmin i) w) :
    let f := replayFace blocks shifted lambda hmin i
    let mesh := scheduledVolumeMesh blocks shifted
    |primitive mesh (step.partialStates s).nonlinear i.castSucc.succ-node f s w| ≤
      nodalError (primitiveNodes mesh incoming.nonlinear i) w+s*rounding := by
  let mesh := scheduledVolumeMesh blocks shifted
  let f := replayFace blocks shifted lambda hmin i
  let z := primitiveNodes mesh incoming.nonlinear i
  have htime : tickTime blocks tick ≤ 1 := (div_le_one (Nat.cast_pos.mpr (cellCount_pos blocks))).mpr
    (Nat.cast_le.mpr step.beforeHorizon.le)
  have hr : tubeRadius (tickTime blocks tick) ≤ 57/100 := by unfold tubeRadius; linarith only [htime]
  obtain ⟨dl,dr⟩ := primitive_deviations mesh f incoming.nonlinear i rfl rfl
  have hz : Tube f z := ⟨dl ▸ (step.tube _).trans hr,dr ▸ (step.tube _).trans hr⟩
  have hs : Elapsed f s := ⟨s.property.1,replay_partial_cfl ..,replay_partial_cfl ..⟩
  have hi : flux f z = idealInteriorFlux lambda incoming i := prefix_flux mesh f incoming.nonlinear i rfl rfl
  have eqn : primitive mesh (step.partialStates s).nonlinear i.castSucc.succ-node f s w =
      (node f s z-node f s w)+(s:ℝ)*(flux f z-step.flux i.succ.castSucc) := by
    change primitive mesh (incoming.nonlinear + fluxIncrement mesh s step.flux) _ - _ = _
    rw [primitive_euler,step.left_zero]
    unfold node
    change primitive mesh incoming.nonlinear i.castSucc.succ + (s:ℝ)*(0-step.flux i.succ.castSucc)-
      (w.center-s*flux f w) = (primitive mesh incoming.nonlinear i.castSucc.succ-s*flux f z-
      (w.center-s*flux f w))+s*(flux f z-step.flux i.succ.castSucc)
    ring
  change |primitive mesh (step.partialStates s).nonlinear i.castSucc.succ-node f s w| ≤ _
  rw [eqn]
  refine (abs_add_le _ _).trans (add_le_add (node_nonexpansive hs hz hw) ?_)
  rw [abs_mul,abs_of_nonneg s.property.1,abs_sub_comm,hi]
  exact mul_le_mul_of_nonneg_left (precise i) s.property.1

end
end Navier.Endpoint.JointGuard.NonlinearReplay.PrimitiveComparison
