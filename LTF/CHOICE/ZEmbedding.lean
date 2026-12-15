import LTF.CHOICE.ZCritical

namespace LTF.CHOICE.Scheme
open LTF.A.Model LTF.B.FromTape LTF.DESCENT LaverReflection
variable {M X : Type} [Ops M] [IsPA M] {w : World M X} {e : M}
  {i j k l h m n : T} {x y z u v s t : X}

def Embeds (r : X → X → Prop) (m : X) :=
  Arithmetic.Natural r m ∧ ∃ omega a b, (∀ d, r d omega ↔ Arithmetic.Natural r d) ∧
    G.Limit r a ∧ G.Limit r b ∧ r omega a ∧ r a b ∧
    ∃ V W f, G.RankStage r a V ∧ G.RankStage r b W ∧
      G.Internal.Elementary r (TOP2.internalForms r) omega f V W ∧ Critical r f a m

theorem embeddingAt (a : Name w e k i x) :
    Real w e k (embedding i) (Embeds w.mem x) := by
  unfold embedding Embeds ex₃ ex₂
  apply Real.both (natural a)
  apply pick
  intro o O
  apply pick
  intro r R
  apply pick
  intro p P
  have N := (O.up r).up p
  have E := R.up p
  have A := ((a.up o).up r).up p
  apply Real.andThen (omegaAt N)
  intro omega
  apply Real.both (limitAt E)
  apply Real.both (limitAt P)
  apply Real.both (edgeAt N E)
  apply Real.both (edgeAt E P)
  apply pick
  intro v V
  apply pick
  intro t W
  apply pick
  intro f F
  have B' := ((E.up v).up t).up f
  have C := ((P.up v).up t).up f
  have U := (V.up t).up f
  have Y := W.up f
  exact (levelAt B' U).both ((levelAt C Y).both
    ((elementaryAt F U Y omega).both (criticalAt F B' (((A.up v).up t).up f))))

theorem decode (w : World M X) (e : M) (x : X) :
    w.holds Source.embeddingCode (w.put e (num 0) x) ↔ Embeds w.mem x := by
  apply embeddingAt (i := N 0) (k := N 1)
  exact ⟨⟨by exact zero_lt_one, w.here ..⟩⟩

#print axioms decode
end LTF.CHOICE.Scheme
