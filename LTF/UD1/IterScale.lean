import LTF.U1.Readout

/-! The graph occurrences in the positional digit formula are under
different numbers of binders. Keep all three free arguments unchanged
while transporting only the temporary names. -/
set_option maxRecDepth 8192

namespace LTF.UD1.IterScale
open LTF.C.Hilbert LTF.C.Hilbert.Formula

private def closeThree {p q : Formula} (h : Alpha.check 160 p q = true) :
    Tree (all 140 (all 141 (all 142 (imp p q)))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 (Alpha.sound 160 p q h)))

def add164 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 164) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def add165 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def add166 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def add168 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def add170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def add172 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def add174 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  closeThree (by decide)

def mul168 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def mul170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def mul172 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def mul174 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def pow166 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

def pow170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)))))) :=
  closeThree (by decide)

#print axioms add174
#print axioms mul174
#print axioms pow170
end LTF.UD1.IterScale
