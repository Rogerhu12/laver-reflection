import LTF.DESCENT.ReadAssembleArithmetic
import LTF.DESCENT.SampleDef
import LTF.DESCENT.ReadHorn
import LTF.DESCENT.CalcResult

namespace LTF.DESCENT.Readout
open LTF.A.Model
open LTF.TOPQUOT (Table Kit)
open LTF.RULES.LongTrial.Number
open LTF.TOP2.Branch (Late)
variable {M : Type} [Ops M] [IsPA M] {D : Table M} {F : M → M → Prop}

namespace Assemble

def laws (F : M → M → Prop) (df : Definable₂ F)
    (late : Late (fun k u => Sample k D.E D.R F u)) (graphs : Plots D) :
    Laws (arithmetic late graphs) where
  U := fun k u => Sample k D.E D.R F u
  F := F
  uDef := sampleDef D.eqDef (show Definable₂ D.R from D.raw.memDef) df
  fDef := df
  late := late
  total _ _ s _ hi h := s.label hi h
  unique _ _ s i hi _ := s.unique i hi
  zero _ _ s := s.zero
  succ _ _ s i hi hs _ := s.succ i hi hs
  plus _ _ s _ _ _ _ h _ _ _ _ a b := s.plus a b h
  times _ _ s _ _ _ _ h _ _ _ _ a b := s.times a b h
  power _ _ s _ _ _ _ h _ _ _ _ a b := s.power a b h
  compare _ _ s i j hi hj _ _ n m a b :=
    ⟨s.eq i j hi hj n m a b,s.ordered hi hj a b⟩
  truth _ _ s c e hc he a t _ := s.truth c e hc he a t
  find _ _ s t x c e ht hx hc he hw _ := s.find t x c e ht hx hc he hw

end Assemble

/-- The graph rows and cofinally many finite tests suffice for all
internal matrices, even when no global PA valuation of the names exists. -/
theorem fromPlots (L : Kit D.raw) (F : M → M → Prop) (df : Definable₂ F)
    (late : Late (fun k u => Sample k D.E D.R F u)) (graphs : Plots D)
    (k c : M) : L.world.MatrixAt k c :=
  matrixAt (L.calculation (Assemble.arithmetic late graphs))
    (Assemble.laws F df late graphs) k c

#print axioms fromPlots
end LTF.DESCENT.Readout
