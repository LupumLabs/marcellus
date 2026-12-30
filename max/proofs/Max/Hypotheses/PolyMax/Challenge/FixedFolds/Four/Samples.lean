import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Frobenius

/-! # Successive divided differences over the auxiliary field -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

structure Sample where
  t : Digit
  r : Digit
  k : Digit

def samples : List Sample :=
  [⟨⟨28,0,0,0⟩,⟨30,0,0,0⟩,⟨93,0,0,0⟩⟩,
   ⟨⟨40,37,63,67⟩,⟨70,89,32,66⟩,⟨71,30,45,70⟩⟩,
   ⟨⟨40,38,34,78⟩,⟨70,18,65,3⟩,⟨71,78,52,12⟩⟩,
   ⟨⟨40,59,34,19⟩,⟨70,79,65,94⟩,⟨71,19,52,85⟩⟩,
   ⟨⟨40,60,63,30⟩,⟨70,8,32,31⟩,⟨71,67,45,27⟩⟩,
   ⟨⟨49,0,0,0⟩,⟨85,0,0,0⟩,⟨26,0,0,0⟩⟩,
   ⟨⟨57,33,26,80⟩,⟨21,63,58,4⟩,⟨36,50,39,24⟩⟩,
   ⟨⟨57,47,71,83⟩,⟨21,28,39,9⟩,⟨36,33,58,54⟩⟩,
   ⟨⟨57,50,71,14⟩,⟨21,69,39,88⟩,⟨36,64,58,43⟩⟩,
   ⟨⟨57,64,26,17⟩,⟨21,34,58,93⟩,⟨36,47,39,73⟩⟩,
   ⟨⟨58,24,92,5⟩,⟨25,87,24,31⟩,⟨85,37,42,88⟩⟩,
   ⟨⟨58,43,5,84⟩,⟨25,71,73,94⟩,⟨85,38,55,4⟩⟩,
   ⟨⟨58,54,5,13⟩,⟨25,26,73,3⟩,⟨85,59,55,93⟩⟩,
   ⟨⟨58,73,92,92⟩,⟨25,10,24,66⟩,⟨85,60,42,9⟩⟩,
   ⟨⟨76,5,50,79⟩,⟨56,84,10,77⟩,⟨28,60,11,18⟩⟩,
   ⟨⟨76,13,47,8⟩,⟨56,5,87,52⟩,⟨28,59,86,89⟩⟩,
   ⟨⟨76,84,47,89⟩,⟨56,92,87,45⟩,⟨28,38,86,8⟩⟩,
   ⟨⟨76,92,50,18⟩,⟨56,13,10,20⟩,⟨28,37,11,79⟩⟩,
   ⟨⟨79,2,56,92⟩,⟨57,38,50,26⟩,⟨14,7,6,0⟩⟩,
   ⟨⟨79,44,41,13⟩,⟨57,60,47,10⟩,⟨14,57,91,0⟩⟩,
   ⟨⟨79,53,41,84⟩,⟨57,37,47,87⟩,⟨14,40,91,0⟩⟩,
   ⟨⟨79,95,56,5⟩,⟨57,59,50,71⟩,⟨14,90,6,0⟩⟩,
   ⟨⟨84,10,89,11⟩,⟨25,19,17,11⟩,⟨56,42,58,16⟩⟩,
   ⟨⟨84,26,8,49⟩,⟨25,30,80,49⟩,⟨56,51,39,36⟩⟩,
   ⟨⟨84,71,8,48⟩,⟨25,67,80,48⟩,⟨56,46,39,61⟩⟩,
   ⟨⟨84,87,89,86⟩,⟨25,78,17,86⟩,⟨56,55,58,81⟩⟩,
   ⟨⟨95,0,14,0⟩,⟨29,0,17,0⟩,⟨59,0,22,0⟩⟩,
   ⟨⟨95,0,83,0⟩,⟨29,0,80,0⟩,⟨59,0,75,0⟩⟩]

namespace Sample

def lift (x y : Sample) : Sample :=
  ⟨y.t,y.r,(y.k - x.k) * Digit.inverse (y.r - x.r)⟩

def vertical : List Sample → Bool
  | [] => true
  | x :: xs => xs.all (fun y => Digit.ok (y.r - x.r)) && vertical xs

def distinct : List Sample → Bool
  | [] => true
  | x :: xs => xs.all (fun y => Digit.different y.k x.k) && distinct xs

def linear : List Sample → Bool
  | [] => true
  | x :: xs => distinct (xs.map (lift x)) && linear xs

def quadratic : List Sample → Bool
  | [] => true
  | x :: xs => linear (xs.map (lift x)) && quadratic xs

end Sample

theorem vertical : Sample.vertical samples := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem quadratic : Sample.quadratic samples := by decide +kernel

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
