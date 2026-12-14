import LTF.UD1.PowerStep
import LTF.UD1.SmallTerms

/-! D08. Introductions for the four atoms in a cell test. The two
scale terms have different bound names. The same radix, index and
power witnesses are used to introduce both of them. -/
set_option maxRecDepth 8192

namespace LTF.UD1.CellWrite
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open Radix (add mul pow)


private def exactAt {Γ : List Formula} {p q : Formula} (d : Seq Γ p) (e : p = q) :
    Seq Γ q := by
  rw [← e]
  exact d

def digitBase (z : Fin 162) := Small.eval 162 163
  (eq 70 162) (OpenB.read (B.ArithGraph.numeral 1 (163 : Fin 164)))
  (OpenB.read (B.ArithGraph.addition (162 : Fin 164) 163 (B.ArithGraph.u (B.ArithGraph.u z))))
def digitBaseData := (conj one (add 70 124 134))
private def digitBaseGraph : Rule (add 70 124 134)
    (OpenB.read (B.ArithGraph.addition (70 : Fin 164) 124 134)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def digitBaseIntro : Rule digitBaseData (digitBase 134) := by
  have h : Seq [digitBaseData] digitBaseData := Seq.top
  have t : Seq [digitBaseData] (digitBase 134) := by
    apply Small.atNames (i:=162) (j:=163) 70 124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair h.first ((Seq.mp.liftTree digitBaseGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def digitTerm := Small.eval 160 161
  (eq 122 160) (digitBase 161)
  (mem 160 161)
def digitTermData := (conj digitBaseData (mem 122 134))

def digitTermIntro : Rule digitTermData (digitTerm) := by
  have h : Seq [digitTermData] digitTermData := Seq.top
  have t : Seq [digitTermData] (digitTerm) := by
    apply Small.atNames (i:=160) (j:=161) 122 134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 122))
      (Seq.pair ((Seq.mp.liftTree digitBaseIntro).mp h.first) h.second)) (by decide +kernel)
  exact t.intro.proof

def codeNext (z : Fin 163) := Small.eval 163 164
  (eq 137 163) (OpenB.read (B.ArithGraph.numeral 1 (164 : Fin 165)))
  (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 164 (B.ArithGraph.u (B.ArithGraph.u z))))
def codeNextData := (conj one (add 137 124 126))
private def codeNextGraph : Rule (add 137 124 126)
    (OpenB.read (B.ArithGraph.addition (137 : Fin 165) 124 126)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def codeNextIntro : Rule codeNextData (codeNext 126) := by
  have h : Seq [codeNextData] codeNextData := Seq.top
  have t : Seq [codeNextData] (codeNext 126) := by
    apply Small.atNames (i:=163) (j:=164) 137 124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 137))
      (Seq.pair h.first ((Seq.mp.liftTree codeNextGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def quotientTerm := Small.eval 161 162
  (eq 125 161) (codeNext 162)
  (mem 161 162)
def quotientTermData := (conj codeNextData (mem 125 126))

def quotientTermIntro : Rule quotientTermData (quotientTerm) := by
  have h : Seq [quotientTermData] quotientTermData := Seq.top
  have t : Seq [quotientTermData] (quotientTerm) := by
    apply Small.atNames (i:=161) (j:=162) 125 126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 125))
      (Seq.pair ((Seq.mp.liftTree codeNextIntro).mp h.first) h.second)) (by decide +kernel)
  exact t.intro.proof

def boundScaleBase (z : Fin 166) := Small.eval 166 167
  (eq 70 166) (OpenB.read (B.ArithGraph.numeral 1 (167 : Fin 168)))
  (OpenB.read (B.ArithGraph.addition (166 : Fin 168) 167 (B.ArithGraph.u (B.ArithGraph.u z))))
def boundScaleBaseData := (conj one (add 70 124 134))
private def boundScaleBaseGraph : Rule (add 70 124 134)
    (OpenB.read (B.ArithGraph.addition (70 : Fin 168) 124 134)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def boundScaleBaseIntro : Rule boundScaleBaseData (boundScaleBase 134) := by
  have h : Seq [boundScaleBaseData] boundScaleBaseData := Seq.top
  have t : Seq [boundScaleBaseData] (boundScaleBase 134) := by
    apply Small.atNames (i:=166) (j:=167) 70 124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair h.first ((Seq.mp.liftTree boundScaleBaseGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def boundScaleIndexOffset (z : Fin 168) := Small.eval 168 169
  (eq 70 168) (eq 120 169)
  (OpenB.read (B.ArithGraph.multiplication (168 : Fin 170) 169 (B.ArithGraph.u (B.ArithGraph.u z))))
def boundScaleIndexOffsetData := (mul 70 120 127)
private def boundScaleIndexOffsetGraph : Rule (mul 70 120 127)
    (OpenB.read (B.ArithGraph.multiplication (70 : Fin 170) 120 127)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def boundScaleIndexOffsetIntro : Rule boundScaleIndexOffsetData (boundScaleIndexOffset 127) := by
  have h : Seq [boundScaleIndexOffsetData] boundScaleIndexOffsetData := Seq.top
  have t : Seq [boundScaleIndexOffsetData] (boundScaleIndexOffset 127) := by
    apply Small.atNames (i:=168) (j:=169) 70 120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair (Seq.ax (.refl 120)) ((Seq.mp.liftTree boundScaleIndexOffsetGraph).mp h))) (by decide +kernel)
  exact t.intro.proof

def boundScaleIndex (z : Fin 166) := Small.eval 166 167
  (eq 121 166) (boundScaleIndexOffset 167)
  (OpenB.read (B.ArithGraph.addition (166 : Fin 168) 167 (B.ArithGraph.u (B.ArithGraph.u z))))
def boundScaleIndexData := (conj boundScaleIndexOffsetData (add 121 127 128))
private def boundScaleIndexGraph : Rule (add 121 127 128)
    (OpenB.read (B.ArithGraph.addition (121 : Fin 168) 127 128)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def boundScaleIndexIntro : Rule boundScaleIndexData (boundScaleIndex 128) := by
  have h : Seq [boundScaleIndexData] boundScaleIndexData := Seq.top
  have t : Seq [boundScaleIndexData] (boundScaleIndex 128) := by
    apply Small.atNames (i:=166) (j:=167) 121 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 121))
      (Seq.pair ((Seq.mp.liftTree boundScaleIndexOffsetIntro).mp h.first) ((Seq.mp.liftTree boundScaleIndexGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def boundScale (z : Fin 164) := Small.eval 164 165
  (boundScaleBase 164) (boundScaleIndex 165)
  (OpenB.read (B.ArithGraph.exponentiation (164 : Fin 166) 165 (B.ArithGraph.u (B.ArithGraph.u z))))
def boundScaleData := (conj boundScaleBaseData (conj boundScaleIndexData (pow 134 128 136)))
private def boundScaleGraph : Rule (pow 134 128 136)
    (OpenB.read (B.ArithGraph.exponentiation (134 : Fin 166) 128 136)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def boundScaleIntro : Rule boundScaleData (boundScale 136) := by
  have h : Seq [boundScaleData] boundScaleData := Seq.top
  have t : Seq [boundScaleData] (boundScale 136) := by
    apply Small.atNames (i:=164) (j:=165) 134 128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair ((Seq.mp.liftTree boundScaleBaseIntro).mp h.first)
      (Seq.pair ((Seq.mp.liftTree boundScaleIndexIntro).mp h.second.first) ((Seq.mp.liftTree boundScaleGraph).mp h.second.second))) (by decide +kernel)
  exact t.intro.proof

def remainderTerm := Small.eval 162 163
  (eq 129 162) (boundScale 163)
  (mem 162 163)
def remainderTermData := (conj boundScaleData (mem 129 136))

def remainderTermIntro : Rule remainderTermData (remainderTerm) := by
  have h : Seq [remainderTermData] remainderTermData := Seq.top
  have t : Seq [remainderTermData] (remainderTerm) := by
    apply Small.atNames (i:=162) (j:=163) 129 136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 129))
      (Seq.pair ((Seq.mp.liftTree boundScaleIntro).mp h.first) h.second)) (by decide +kernel)
  exact t.intro.proof

def bodyBase (z : Fin 172) := Small.eval 172 173
  (eq 70 172) (OpenB.read (B.ArithGraph.numeral 1 (173 : Fin 174)))
  (OpenB.read (B.ArithGraph.addition (172 : Fin 174) 173 (B.ArithGraph.u (B.ArithGraph.u z))))
def bodyBaseData := (conj one (add 70 124 134))
private def bodyBaseGraph : Rule (add 70 124 134)
    (OpenB.read (B.ArithGraph.addition (70 : Fin 174) 124 134)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def bodyBaseIntro : Rule bodyBaseData (bodyBase 134) := by
  have h : Seq [bodyBaseData] bodyBaseData := Seq.top
  have t : Seq [bodyBaseData] (bodyBase 134) := by
    apply Small.atNames (i:=172) (j:=173) 70 124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair h.first ((Seq.mp.liftTree bodyBaseGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def quotPart (z : Fin 170) := Small.eval 170 171
  (bodyBase 170) (eq 125 171)
  (OpenB.read (B.ArithGraph.multiplication (170 : Fin 172) 171 (B.ArithGraph.u (B.ArithGraph.u z))))
def quotPartData := (conj bodyBaseData (mul 134 125 132))
private def quotPartGraph : Rule (mul 134 125 132)
    (OpenB.read (B.ArithGraph.multiplication (134 : Fin 172) 125 132)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def quotPartIntro : Rule quotPartData (quotPart 132) := by
  have h : Seq [quotPartData] quotPartData := Seq.top
  have t : Seq [quotPartData] (quotPart 132) := by
    apply Small.atNames (i:=170) (j:=171) 134 125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair ((Seq.mp.liftTree bodyBaseIntro).mp h.first)
      (Seq.pair (Seq.ax (.refl 125)) ((Seq.mp.liftTree quotPartGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def sumPart (z : Fin 168) := Small.eval 168 169
  (eq 122 168) (quotPart 169)
  (OpenB.read (B.ArithGraph.addition (168 : Fin 170) 169 (B.ArithGraph.u (B.ArithGraph.u z))))
def sumPartData := (conj quotPartData (add 122 132 133))
private def sumPartGraph : Rule (add 122 132 133)
    (OpenB.read (B.ArithGraph.addition (122 : Fin 170) 132 133)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def sumPartIntro : Rule sumPartData (sumPart 133) := by
  have h : Seq [sumPartData] sumPartData := Seq.top
  have t : Seq [sumPartData] (sumPart 133) := by
    apply Small.atNames (i:=168) (j:=169) 122 132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 122))
      (Seq.pair ((Seq.mp.liftTree quotPartIntro).mp h.first) ((Seq.mp.liftTree sumPartGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def bodyScaleBase (z : Fin 170) := Small.eval 170 171
  (eq 70 170) (OpenB.read (B.ArithGraph.numeral 1 (171 : Fin 172)))
  (OpenB.read (B.ArithGraph.addition (170 : Fin 172) 171 (B.ArithGraph.u (B.ArithGraph.u z))))
def bodyScaleBaseData := (conj one (add 70 124 134))
private def bodyScaleBaseGraph : Rule (add 70 124 134)
    (OpenB.read (B.ArithGraph.addition (70 : Fin 172) 124 134)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def bodyScaleBaseIntro : Rule bodyScaleBaseData (bodyScaleBase 134) := by
  have h : Seq [bodyScaleBaseData] bodyScaleBaseData := Seq.top
  have t : Seq [bodyScaleBaseData] (bodyScaleBase 134) := by
    apply Small.atNames (i:=170) (j:=171) 70 124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair h.first ((Seq.mp.liftTree bodyScaleBaseGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def bodyScaleIndexOffset (z : Fin 172) := Small.eval 172 173
  (eq 70 172) (eq 120 173)
  (OpenB.read (B.ArithGraph.multiplication (172 : Fin 174) 173 (B.ArithGraph.u (B.ArithGraph.u z))))
def bodyScaleIndexOffsetData := (mul 70 120 127)
private def bodyScaleIndexOffsetGraph : Rule (mul 70 120 127)
    (OpenB.read (B.ArithGraph.multiplication (70 : Fin 174) 120 127)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def bodyScaleIndexOffsetIntro : Rule bodyScaleIndexOffsetData (bodyScaleIndexOffset 127) := by
  have h : Seq [bodyScaleIndexOffsetData] bodyScaleIndexOffsetData := Seq.top
  have t : Seq [bodyScaleIndexOffsetData] (bodyScaleIndexOffset 127) := by
    apply Small.atNames (i:=172) (j:=173) 70 120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 70))
      (Seq.pair (Seq.ax (.refl 120)) ((Seq.mp.liftTree bodyScaleIndexOffsetGraph).mp h))) (by decide +kernel)
  exact t.intro.proof

def bodyScaleIndex (z : Fin 170) := Small.eval 170 171
  (eq 121 170) (bodyScaleIndexOffset 171)
  (OpenB.read (B.ArithGraph.addition (170 : Fin 172) 171 (B.ArithGraph.u (B.ArithGraph.u z))))
def bodyScaleIndexData := (conj bodyScaleIndexOffsetData (add 121 127 128))
private def bodyScaleIndexGraph : Rule (add 121 127 128)
    (OpenB.read (B.ArithGraph.addition (121 : Fin 172) 127 128)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def bodyScaleIndexIntro : Rule bodyScaleIndexData (bodyScaleIndex 128) := by
  have h : Seq [bodyScaleIndexData] bodyScaleIndexData := Seq.top
  have t : Seq [bodyScaleIndexData] (bodyScaleIndex 128) := by
    apply Small.atNames (i:=170) (j:=171) 121 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 121))
      (Seq.pair ((Seq.mp.liftTree bodyScaleIndexOffsetIntro).mp h.first) ((Seq.mp.liftTree bodyScaleIndexGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def bodyScale (z : Fin 168) := Small.eval 168 169
  (bodyScaleBase 168) (bodyScaleIndex 169)
  (OpenB.read (B.ArithGraph.exponentiation (168 : Fin 170) 169 (B.ArithGraph.u (B.ArithGraph.u z))))
def bodyScaleData := (conj bodyScaleBaseData (conj bodyScaleIndexData (pow 134 128 136)))
private def bodyScaleGraph : Rule (pow 134 128 136)
    (OpenB.read (B.ArithGraph.exponentiation (134 : Fin 170) 128 136)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def bodyScaleIntro : Rule bodyScaleData (bodyScale 136) := by
  have h : Seq [bodyScaleData] bodyScaleData := Seq.top
  have t : Seq [bodyScaleData] (bodyScale 136) := by
    apply Small.atNames (i:=168) (j:=169) 134 128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair ((Seq.mp.liftTree bodyScaleBaseIntro).mp h.first)
      (Seq.pair ((Seq.mp.liftTree bodyScaleIndexIntro).mp h.second.first) ((Seq.mp.liftTree bodyScaleGraph).mp h.second.second))) (by decide +kernel)
  exact t.intro.proof

def mainPart (z : Fin 166) := Small.eval 166 167
  (bodyScale 166) (sumPart 167)
  (OpenB.read (B.ArithGraph.multiplication (166 : Fin 168) 167 (B.ArithGraph.u (B.ArithGraph.u z))))
def mainPartData := (conj bodyScaleData (conj sumPartData (mul 136 133 138)))
private def mainPartGraph : Rule (mul 136 133 138)
    (OpenB.read (B.ArithGraph.multiplication (136 : Fin 168) 133 138)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def mainPartIntro : Rule mainPartData (mainPart 138) := by
  have h : Seq [mainPartData] mainPartData := Seq.top
  have t : Seq [mainPartData] (mainPart 138) := by
    apply Small.atNames (i:=166) (j:=167) 136 133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair ((Seq.mp.liftTree bodyScaleIntro).mp h.first)
      (Seq.pair ((Seq.mp.liftTree sumPartIntro).mp h.second.first) ((Seq.mp.liftTree mainPartGraph).mp h.second.second))) (by decide +kernel)
  exact t.intro.proof

def resultTerm (z : Fin 164) := Small.eval 164 165
  (eq 129 164) (mainPart 165)
  (OpenB.read (B.ArithGraph.addition (164 : Fin 166) 165 (B.ArithGraph.u (B.ArithGraph.u z))))
def resultTermData := (conj mainPartData (add 129 138 137))
private def resultTermGraph : Rule (add 129 138 137)
    (OpenB.read (B.ArithGraph.addition (129 : Fin 166) 138 137)) :=
  Alpha.sound 240 _ _ (by decide +kernel)

def resultTermIntro : Rule resultTermData (resultTerm 137) := by
  have h : Seq [resultTermData] resultTermData := Seq.top
  have t : Seq [resultTermData] (resultTerm 137) := by
    apply Small.atNames (i:=164) (j:=165) 129 138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 129))
      (Seq.pair ((Seq.mp.liftTree mainPartIntro).mp h.first) ((Seq.mp.liftTree resultTermGraph).mp h.second))) (by decide +kernel)
  exact t.intro.proof

def equationTerm := Small.eval 162 163
  (eq 137 162) (resultTerm 163)
  (eq 162 163)
def equationTermData := resultTermData

def equationTermIntro : Rule equationTermData (equationTerm) := by
  have h : Seq [equationTermData] equationTermData := Seq.top
  have t : Seq [equationTermData] (equationTerm) := by
    apply Small.atNames (i:=162) (j:=163) 137 137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact exactAt (Seq.pair (Seq.ax (.refl 137))
      (Seq.pair ((Seq.mp.liftTree resultTermIntro).mp h) (Seq.ax (.refl 137)))) (by decide +kernel)
  exact t.intro.proof

#print axioms equationTermIntro
#print axioms remainderTermIntro
end LTF.UD1.CellWrite
