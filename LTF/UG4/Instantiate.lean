import LTF.UG4.Binder

/-! Compile the two diagonal predicates. The only body positions are
60, 61 and 62, associated to the three distinct slots 20, 21 and 23.
A newly quantified variable may shadow an older position. -/
namespace LTF.UG4.Transfer.Syntax
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Junk (clearSlots)

set_option maxRecDepth 8192

private def convertRep {p q : Formula} (a : Rep p)
    (l : Alpha.check 64 p q = true := by decide +kernel)
    (r : Alpha.check 64 q p = true := by decide +kernel)
    (f : available [token 22 p] = true := by decide +kernel) :
    Rep q := by
  have v : Seq [g,token 22 p] (iff p q) :=
    Seq.pair (Seq.mp.liftTree (Alpha.sound _ _ _ l)) (Seq.mp.liftTree (Alpha.sound _ _ _ r))
  have h : Seq [token 22 p] (token 22 p) := Seq.top
  have z := sealEvaluation f (link (specialize h.weak Seq.top) v)
  exact cut a (Stage.liftEx 22 (Seq.pair h.first z).intro.proof)


namespace Start60

def onlyOne := all 62 (imp (mem 62 61) (eq 62 60))
def one := conj (mem 60 61) onlyOne
def each := all 61 (imp (mem 61 62) one)
def someOne := neg (all 61 (imp (mem 61 62) (neg one)))
def two := conj someOne each
def hit := neg (all 62 (imp (mem 62 61) (neg two)))

def uniqueValue : Rep onlyOne :=
  repAll slot23 shift23 patch23 below61 (repImp mem6261 eq6260)

def single : Rep one :=
  repNeg (repImp mem6061 (repNeg uniqueValue))

def allSingle : Rep each :=
  repAll slot21 shift21 patch21 below62 (repImp mem6162 single)

def someSingle : Rep someOne :=
  repNeg (repAll slot21 shift21 patch21 below62 (repImp mem6162 (repNeg single)))

def doubled : Rep two :=
  repNeg (repImp someSingle (repNeg allSingle))

def positive : Rep hit :=
  repNeg (repAll slot23 shift23 patch23 below61 (repImp mem6261 (repNeg doubled)))

end Start60

namespace Start62

def onlyOne := all 60 (imp (mem 60 61) (eq 60 62))
def one := conj (mem 62 61) onlyOne
def each := all 61 (imp (mem 61 60) one)
def someOne := neg (all 61 (imp (mem 61 60) (neg one)))
def two := conj someOne each
def hit := neg (all 60 (imp (mem 60 61) (neg two)))

def uniqueValue : Rep onlyOne :=
  repAll slot20 shift20 patch20 below61 (repImp mem6061 eq6062)

def single : Rep one :=
  repNeg (repImp mem6261 (repNeg uniqueValue))

def allSingle : Rep each :=
  repAll slot21 shift21 patch21 below60 (repImp mem6160 single)

def someSingle : Rep someOne :=
  repNeg (repAll slot21 shift21 patch21 below60 (repImp mem6160 (repNeg single)))

def doubled : Rep two :=
  repNeg (repImp someSingle (repNeg allSingle))

def positive : Rep hit :=
  repNeg (repAll slot20 shift20 patch20 below61 (repImp mem6061 (repNeg doubled)))

end Start62

def noneEarlier := all 62 (imp (mem 62 60) (neg Start62.hit))

def noneCode : Rep noneEarlier :=
  repAll slot23 shift23 patch23 below60 (repImp mem6260 (repNeg Start62.positive))

def hitCode : Rep (Shape.positive 60 61) :=
  convertRep (q := Shape.positive 60 61) Start60.positive

def absenceCode : Rep (Shape.negative 60 61) :=
  convertRep (q := Shape.negative 60 61) noneCode

#check hitCode
#print axioms hitCode
#check absenceCode
#print axioms absenceCode

end LTF.UG4.Transfer.Syntax
