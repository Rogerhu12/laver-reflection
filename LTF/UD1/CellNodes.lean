import LTF.UD1.GraphLink
import LTF.UD1.IterScale

/-! All binary nodes of the two digit queries, at the literal source
scopes assigned by B.ArithGraph.value. The second power is nested
inside two additional combine nodes, so the operand names differ. -/
namespace LTF.UD1.CellNodes
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (Kind atScope raw edge canonical)
open OpenB (read)

private def reduce {m : Nat} (k : Kind) (a b c : Fin m)
    (ha : a.val = 140) (hb : b.val = 141) (hc : c.val = 142)
    (d : Rule (read (raw k a b c)) (read (raw k (140 : Fin 160) 141 142))) :
    Rule (canonical k m) (canonical k 160) := by
  rw [GraphLink.literal k a b c (by omega) (by omega),
    GraphLink.literal k (140 : Fin 160) 141 142 (by decide) (by decide),ha,hb,hc] at d
  exact d

private def add164 : Rule (canonical .plus 164) (canonical .plus 160) :=
  reduce .plus (140 : Fin 164) 141 142 rfl rfl rfl
    (cut IterScale.add164.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

private def add165 : Rule (canonical .plus 165) (canonical .plus 160) :=
  reduce .plus (140 : Fin 165) 141 142 rfl rfl rfl
    IterScale.add165.specSelf.specSelf.specSelf

private def pow166 : Rule (canonical .power 166) (canonical .power 160) :=
  reduce .power (140 : Fin 166) 141 142 rfl rfl rfl
    IterScale.pow166.specSelf.specSelf.specSelf

private def add168 : Rule (canonical .plus 168) (canonical .plus 160) :=
  reduce .plus (140 : Fin 168) 141 142 rfl rfl rfl
    (cut IterScale.add168.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

private def mul170 : Rule (canonical .times 170) (canonical .times 160) :=
  reduce .times (140 : Fin 170) 141 142 rfl rfl rfl
    IterScale.mul170.specSelf.specSelf.specSelf

private def add166 : Rule (canonical .plus 166) (canonical .plus 160) :=
  reduce .plus (140 : Fin 166) 141 142 rfl rfl rfl
    (cut IterScale.add166.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

private def mul168 : Rule (canonical .times 168) (canonical .times 160) :=
  reduce .times (140 : Fin 168) 141 142 rfl rfl rfl
    IterScale.mul168.specSelf.specSelf.specSelf

private def pow170 : Rule (canonical .power 170) (canonical .power 160) :=
  reduce .power (140 : Fin 170) 141 142 rfl rfl rfl
    IterScale.pow170.specSelf.specSelf.specSelf

private def add172 : Rule (canonical .plus 172) (canonical .plus 160) :=
  reduce .plus (140 : Fin 172) 141 142 rfl rfl rfl
    (cut IterScale.add172.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

private def mul174 : Rule (canonical .times 174) (canonical .times 160) :=
  reduce .times (140 : Fin 174) 141 142 rfl rfl rfl
    IterScale.mul174.specSelf.specSelf.specSelf

private def add170 : Rule (canonical .plus 170) (canonical .plus 160) :=
  reduce .plus (140 : Fin 170) 141 142 rfl rfl rfl
    (cut IterScale.add170.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

private def mul172 : Rule (canonical .times 172) (canonical .times 160) :=
  reduce .times (140 : Fin 172) 141 142 rfl rfl rfl
    IterScale.mul172.specSelf.specSelf.specSelf

private def add174 : Rule (canonical .plus 174) (canonical .plus 160) :=
  reduce .plus (140 : Fin 174) 141 142 rfl rfl rfl
    (cut IterScale.add174.specSelf.specSelf.specSelf IterScale.add165.specSelf.specSelf.specSelf)

def smallBase : Rule (read (raw .plus (162 : Fin 164) 163 161)) (edge .plus 162 163 161) :=
  GraphLink.readNode (a := (162 : Fin 164)) (b := 163) (c := 161)
    add164 (by unfold GraphLink.indices; decide) (by decide)

def quotientLimit : Rule (read (raw .plus (163 : Fin 165) 164 162)) (edge .plus 163 164 162) :=
  GraphLink.readNode (a := (163 : Fin 165)) (b := 164) (c := 162)
    add165 (by unfold GraphLink.indices; decide) (by decide)

def remainderScale : Rule (read (raw .power (164 : Fin 166) 165 163)) (edge .power 164 165 163) :=
  GraphLink.readNode (a := (164 : Fin 166)) (b := 165) (c := 163)
    pow166 (by unfold GraphLink.indices; decide) (by decide)

def remainderBase : Rule (read (raw .plus (166 : Fin 168) 167 164)) (edge .plus 166 167 164) :=
  GraphLink.readNode (a := (166 : Fin 168)) (b := 167) (c := 164)
    add168 (by unfold GraphLink.indices; decide) (by decide)

def remainderIndex : Rule (read (raw .plus (166 : Fin 168) 167 165)) (edge .plus 166 167 165) :=
  GraphLink.readNode (a := (166 : Fin 168)) (b := 167) (c := 165)
    add168 (by unfold GraphLink.indices; decide) (by decide)

def remainderOffset : Rule (read (raw .times (168 : Fin 170) 169 167)) (edge .times 168 169 167) :=
  GraphLink.readNode (a := (168 : Fin 170)) (b := 169) (c := 167)
    mul170 (by unfold GraphLink.indices; decide) (by decide)

def outerSum : Rule (read (raw .plus (164 : Fin 166) 165 163)) (edge .plus 164 165 163) :=
  GraphLink.readNode (a := (164 : Fin 166)) (b := 165) (c := 163)
    add166 (by unfold GraphLink.indices; decide) (by decide)

def outerProduct : Rule (read (raw .times (166 : Fin 168) 167 165)) (edge .times 166 167 165) :=
  GraphLink.readNode (a := (166 : Fin 168)) (b := 167) (c := 165)
    mul168 (by unfold GraphLink.indices; decide) (by decide)

def equationScale : Rule (read (raw .power (168 : Fin 170) 169 166)) (edge .power 168 169 166) :=
  GraphLink.readNode (a := (168 : Fin 170)) (b := 169) (c := 166)
    pow170 (by unfold GraphLink.indices; decide) (by decide)

def equationBase : Rule (read (raw .plus (170 : Fin 172) 171 168)) (edge .plus 170 171 168) :=
  GraphLink.readNode (a := (170 : Fin 172)) (b := 171) (c := 168)
    add172 (by unfold GraphLink.indices; decide) (by decide)

def equationIndex : Rule (read (raw .plus (170 : Fin 172) 171 169)) (edge .plus 170 171 169) :=
  GraphLink.readNode (a := (170 : Fin 172)) (b := 171) (c := 169)
    add172 (by unfold GraphLink.indices; decide) (by decide)

def equationOffset : Rule (read (raw .times (172 : Fin 174) 173 171)) (edge .times 172 173 171) :=
  GraphLink.readNode (a := (172 : Fin 174)) (b := 173) (c := 171)
    mul174 (by unfold GraphLink.indices; decide) (by decide)

def innerSum : Rule (read (raw .plus (168 : Fin 170) 169 167)) (edge .plus 168 169 167) :=
  GraphLink.readNode (a := (168 : Fin 170)) (b := 169) (c := 167)
    add170 (by unfold GraphLink.indices; decide) (by decide)

def innerProduct : Rule (read (raw .times (170 : Fin 172) 171 169)) (edge .times 170 171 169) :=
  GraphLink.readNode (a := (170 : Fin 172)) (b := 171) (c := 169)
    mul172 (by unfold GraphLink.indices; decide) (by decide)

def innerBase : Rule (read (raw .plus (172 : Fin 174) 173 170)) (edge .plus 172 173 170) :=
  GraphLink.readNode (a := (172 : Fin 174)) (b := 173) (c := 170)
    add174 (by unfold GraphLink.indices; decide) (by decide)

#print axioms smallBase
#print axioms remainderScale
#print axioms equationScale
#print axioms innerBase

end LTF.UD1.CellNodes
