import LTF.EXPORT.TranslationAddOne
import LTF.EXPORT.SchemeBodyAlpha
import LTF.B.FromTape.GraphTemplate

/-! Canonical input, one and output names are 0, 1 and 2.
Bound-name conversion is checked on the fully quantified statement,
so no substitution captures one of the arithmetic graph's binders. -/
namespace LTF.EXPORT.Translation.Fixed.AddOneCanonical
open LTF.C.Hilbert LTF.C.Hilbert.Formula

def natural := fromB (LTF.B.X.natFm 0)
def one := fromB (LTF.B.nm 1 1)
def addition := fromB (LTF.B.ArithGraph.addition (0 : Fin 3) 1 2).body
def successor := fromB (LTF.B.FromTape.GraphTemplate.succZ 0 2 3)
def guard := conj natural one

private def statement :=
  all 1 (all 0 (all 2 (imp natural (imp one (iff addition successor)))))

private def renamed : Tree statement := by
  have proof := LTF.EXPORT.SchemeBody.Index.sound
    (p := all 124 (all 140 (all 145
      (imp (LTF.U1.Arithmetic.nat 140) (imp LTF.U1.Arithmetic.one
        (iff (LTF.UD1.AddOne.add 140 145) (succAt 140 145)))))))
    (q := statement) (by decide +kernel)
  exact proof.mp AddOne.allNames

def comparison : Tree (imp guard (iff addition successor)) := by
  have h : Seq [guard] guard := Seq.top
  have rule : Seq [guard] (imp natural (imp one (iff addition successor))) :=
    (Seq.mp.liftTree renamed).spec.spec.spec
  exact ((rule.mp h.first).mp h.second).intro.proof

def forward : Tree (imp guard (imp addition successor)) := by
  have h : Seq [addition,guard] guard := Seq.top.weak
  have both : Seq [addition,guard] (iff addition successor) :=
    (Seq.mp.liftTree comparison).mp h
  exact (both.first.mp Seq.top).intro.intro.proof

def backward : Tree (imp guard (imp successor addition)) := by
  have h : Seq [successor,guard] guard := Seq.top.weak
  have both : Seq [successor,guard] (iff addition successor) :=
    (Seq.mp.liftTree comparison).mp h
  exact (both.second.mp Seq.top).intro.intro.proof

#print axioms forward
#print axioms backward
end LTF.EXPORT.Translation.Fixed.AddOneCanonical
