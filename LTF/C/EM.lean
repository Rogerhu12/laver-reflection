import LTF.C.Rank
import LTF.C.Satisfaction

namespace LTF.C.World
variable {U : Type}

def IsMap (W : World U) (X Y G : U) (f : U → U) :=
  ∀ x, W.mem x X → ∀ y, W.mem y Y → (W.mem (W.pair x y) G ↔ f x = y)

def EM (W : World U) (X Y G : U) :=
  ∃ f, W.IsMap X Y G f ∧ Sat.Elem W.mem (fun x => W.mem x X) (fun y => W.mem y Y) f

end LTF.C.World
