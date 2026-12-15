import LTF.GROWTH.Witness.Packet
import LTF.GROWTH.Witness.Model
import LTF.TOPBACK.Trial

/-! Apply a checked proof at the very input chosen by the failed
trial. Every existential quantifier supplies a label from the same
quotient, hence all its arithmetic witnesses are covered by one sample. -/
namespace LTF.GROWTH.Witness
open LTF.A.Model
open LTF.TOPQUOT (Kit Table ofTrial)
open LTF.DESCENT.Readout
open LTF.RULES.LongTrial.Number (origin block nextSlot)
open LTF.TOPJOIN (shift)
variable {M : Type} [Ops M] [IsPA M] {r : Obstruction M} {b i j k n m x y z u t : M} {V F : M → Prop}
  {D : Table M} {G : M → M → Prop}
open LTF.I.Translate.PAInd (Derived matrixRow)
open LTF.I.Translate.Internal (wrap)
open LTF.I.References (Checked)
variable {p c : M}

def singleForm (p : M) := guardAll (num 0) (wrap (num 1) p)
def doubleForm (p : M) := singleForm (wrap (num 2) p)

theorem Book.reject (B : Book D G (one c)) (L : Kit D.raw)
    (row : Derived I.Translate.program (matrixRow c (num 2) p))
    (yes : L.world.reads (singleForm p) (num 0)) : False := by
  have inp := B.inputDigit L
  have test := openAll L.world (num 0) (wrap (num 1) p) (num 0) yes
    (L.label source) inp.2.2
  obtain ⟨a,n,read⟩ := (openWrapper _ _ _ _).mp test
  obtain ⟨i,digit,rfl⟩ := L.covers B.arith n
  have pack := ((Packet.empty L B.arith (num 0)).extend inp).extend digit
  exact B.deny L digit (B.signal pack row read)

theorem Book.rejectBoth (B : Book D G (both c)) (L : Kit D.raw)
    (row : Derived I.Translate.program (matrixRow c (num 3) p))
    (yes : L.world.reads (doubleForm p) (num 0)) : False := by
  have inp := B.inputDigit L
  have test := openAll L.world (num 0) (wrap (num 1) (wrap (num 2) p)) (num 0) yes
    (L.label source) inp.2.2
  obtain ⟨a,n,more⟩ := (openWrapper _ _ _ _).mp test
  obtain ⟨i,record,rfl⟩ := L.covers B.arith n
  obtain ⟨b,m,read⟩ := (openWrapper _ _ _ _).mp more
  obtain ⟨j,output,rfl⟩ := L.covers B.arith m
  have pack := (((Packet.empty L B.arith (num 0)).extend inp).extend record).extend output
  exact B.denyBoth L record output (B.signal pack row read)

theorem applyChecked {q : M} (bad : Bad r) (ok : Checked n q)
    (reject : ∀ {T : Table M} {G : M → M → Prop},
      Book T G r → ∀ L : Kit T.raw, L.world.reads q (num 0) → False) : False := by
  obtain ⟨V,F,d,t,a,L,df,cm,tr⟩ := model bad n
  obtain ⟨_,_,_,_,_,_,front,s⟩ := TOPQUOT.commonFront d t a L cm
  exact reject (book d t a df cm tr) L (front.checked s.base s.witnesses ok)

theorem exclude (bad : Bad (one c)) (row : Derived I.Translate.program (matrixRow c (num 2) p))
    (ok : Checked n (singleForm p)) : False :=
  applyChecked bad ok (fun b L => b.reject L row)

theorem excludeBoth (bad : Bad (both c)) (row : Derived I.Translate.program (matrixRow c (num 3) p))
    (ok : Checked n (doubleForm p)) : False :=
  applyChecked bad ok (fun b L => b.rejectBoth L row)

#print axioms exclude
#print axioms excludeBoth
end LTF.GROWTH.Witness
