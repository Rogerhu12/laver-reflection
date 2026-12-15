import LTF.B.FromTape.IterateMulLow

/-! Compare the two exponentiation graphs by using the
multiplication comparison at the preceding graph entry. -/
namespace LTF.B.FromTape.Iterate.PowLow
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open Move (Safe child small)
open Low (guard strong)

private def stepSource := fromB (GraphTemplate.mulZ 18 31 19 40)
private def stepTarget := fromB (B.ArithGraph.multiplication (10 : Fin 40) 31 11).body

private theorem sourceSafe : Safe child MulLow.rawHigh :=
  ⟨by decide,by decide,by decide⟩
private theorem targetSafe : Safe child MulLow.targetHigh :=
  ⟨by decide,by decide,by decide⟩

private theorem ready : Ready stepSource :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

private def operation : Cycle.Operation stepSource stepTarget :=
  Move.internal (u := stepSource) (v := stepTarget)
    MulLow.high sourceSafe targetSafe rfl Child.multiplication ready (PackedIndex.aligned ready)

private theorem names : Cycle.Names (Base.numeral) stepTarget := ⟨by decide,by decide⟩

def rawHigh := fromB (GraphTemplate.powZ 31 0 32 40)
def targetHigh := fromB (B.ArithGraph.exponentiation (31 : Fin 40) 0 32).body

def high : Move.High rawHigh targetHigh :=
  Move.recurse (u := rawHigh) (v := targetHigh) Base.unit operation names rfl
    CycleIndex.exponentiationNames

def raw := fromB GraphTemplate.power
def target := fromB (B.ArithGraph.exponentiation (j := 3) 0 1 2).body

private theorem lowSource : Safe small rawHigh :=
  ⟨by decide,by decide,by decide⟩
private theorem lowTarget : Safe small targetHigh :=
  ⟨by decide,by decide,by decide⟩

/-- Move the three free names in the index environment before comparing scopes. -/
private theorem targetNames :
    Body.Witness.Index.indices id (Move.run small targetHigh) =
      Body.Witness.Index.indices id target := by
  let σ := B.Fm.setAt id 32 2
  let τ := B.Fm.setAt σ 31 (σ 0)
  let υ := B.Fm.setAt τ 0 (τ 1)
  have third := Body.Witness.Index.changeSafe
    ((targetHigh.change 0 1).change 31 0) 32 2 id lowTarget.third
  have second := Body.Witness.Index.changeSafe
    (targetHigh.change 0 1) 31 0 σ lowTarget.second
  have first := Body.Witness.Index.changeSafe targetHigh 0 1 τ lowTarget.first
  have renamed := OperationIndex.exponentiation (31 : Fin 40) 0 32
    (0 : Fin 3) 1 2 υ id rfl rfl rfl
  exact third.trans (second.trans (first.trans renamed))

def comparison : Move.Small raw target :=
  Move.external (u := raw) (v := target) high lowSource lowTarget rfl targetNames

def forward : Tree (imp guard (imp raw target)) := comparison.forward
def reverse : Tree (imp guard (imp target raw)) := Move.converse comparison
def natural : Tree (imp guard (imp raw (strong 2))) := comparison.natural

#check forward
#check reverse
#check natural
#print axioms forward
#print axioms reverse
#print axioms natural

end LTF.B.FromTape.Iterate.PowLow
