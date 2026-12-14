import Mhd.Kyp.Hall.Contact.Equations

/-!
# One common box for the split Hall secant equations

The matrix entries and center are rational trial values. The checks use
the entire box of possible input and endpoint values.
-/

namespace Mhd.HallContrast.Continuation

open Mhd.Certificates Term

def endpointBox : Box :=
  ![⟨2568477417,2568477418,10000000000⟩, ⟨-3393639378,-3393639377,10000000000⟩,
    .pt 1 4, ⟨-3362670646,-3362670645,10000000000⟩,
    ⟨5068612484,5068612485,10000000000⟩, ⟨3384886232,3384886233,10000000000⟩,
    .pt 0, ⟨13539544928,13539544929,10000000000⟩]

def pointBox : Box :=
  ![⟨25684774,25685067,100000000⟩, ⟨-33936394,-33936358,100000000⟩,
    ⟨25000000,25000428,100000000⟩, ⟨-33626707,-33626521,100000000⟩,
    ⟨50686124,50688093,100000000⟩, ⟨33846641,33848863,100000000⟩,
    ⟨0,3925,100000000⟩, ⟨135388782,135395450,100000000⟩]

def centerBox : Box :=
  ![.pt 282668 10000000, .pt 25733 10000000, .pt 417561 10000000, .pt 175392 10000000,
    .pt 1957544 10000000, .pt (-2211308) 10000000, .pt 3914248 10000000, .pt (-2) 3]

def axisBox (j : Fin 7) : Box :=
  fun i => if i = j.castSucc then .pt 1 else .pt 0

def coefficients : Fin 7 → Fin 7 → ℤ :=
  ![![-12841592,7485929,-1031481,391999,1213885,-1013208,119786],
    ![497632064,3948177,3297914,-3141075,-9458107,3239490,3728035],
    ![-27454598,-1370175,-900375,2495248,34668,-884425,-1],
    ![-18676053,-932065,7475055,-494643,-1865693,-157370,-1],
    ![40660623,2029246,-4639804,369981,1344031,-4557608,-1],
    ![35810075,1787170,1174393,3391083,9954779,1153588,-1],
    ![-257361283,-12844107,-8440177,-44540,324989,-8290655,-1]]

def rowBound (i : Fin 7) (a d : Box) : Band :=
  let p (j : Fin 7) := (Band.pt (coefficients i j) 10000000).mul
    (bound a pointBox d (equations j))
  ((((((p 0).add (p 1)).add (p 2)).add (p 3)).add (p 4)).add (p 5)).add (p 6)

def defectBound (i j : Fin 7) : Band :=
  (Band.pt (if i = j then 1 else 0)).add (rowBound i pointBox (axisBox j)).neg

end Mhd.HallContrast.Continuation
