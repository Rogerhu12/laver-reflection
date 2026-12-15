import LTF.HUGE.Measure

/-! Use exactly the pure proof tape with choice, changing just the
numeral scheme. The positive index is checked on each proof row. -/
namespace LTF.HUGE
open LaverReflection

local infix:50 " ≐ " => eqn
local infix:50 " ≺ₐ " => less
local infixr:40 " ⋏ " => both
local infixr:35 " ⋎ " => eitherF

def hugeInstance (H : Prior) (q : T) : F :=
  two fun n a => N 0 ≺ₐ n ⋏ H 4 [n,N 0,a] ⋏
    q ≐ exS (N 0) (andS a (huge (N 0) (N 1)))

def hugeTheorem : Rule := fun H r => someF fun q =>
  let proved := fun a => H 5 [a]
  r ≐ tag 5 [q] ⋏ (someF fun h => H 0 [q,h]) ⋏
    (logical H q ⋎ zfAxiom H q ⋎ hugeInstance H q ⋎
     (someF fun a => proved a ⋏ proved (impS a q)) ⋎
     (two fun x a => proved a ⋏ q ≐ allS x a))

def hugeRule : Rule := fun H r =>
  (wfRule H r ⋎ absentRule H r ⋎ replaceRule H r ⋎ closureRule H r ⋎
    numeralRule H r ⋎ hugeTheorem H r) ⋎ Transfer.choiceRow H r

def prfHuge (d q : T) : F := tape hugeRule d (tag 5 [q])

def RFNHuge := Transfer.reflection prfHuge

end LTF.HUGE
