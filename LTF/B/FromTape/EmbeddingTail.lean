import LTF.B.FromTape.GuardLift

/-! The unary instance has two conjuncts. Compare its outer natural
guard once. The remaining fixed proof may assume that very guard
when translating the witnesses for the embedding. -/
namespace LTF.B.FromTape.Body
open LTF.A.Model
open Laver.Arith (Term)
open Source (andS impS)

private def rightMatrix : Fm → Fm
  | .neg (.imp _ (.neg b)) => b
  | p => p

def witnesses := rightMatrix embedding.body
def natural := (B.ArithGraph.natural (m := 1) 0).body

theorem split : embedding.body = .neg (.imp natural (.neg witnesses)) := rfl

/- Project the syntax *before* evaluating the arithmetic term.
This keeps the large fixed tree symbolic. -/
private def components : Term 0 → Term 0 × Term 0
  | .mul (.pow _ a) (.add (.mul _ b) _) => (a,b)
  | t => (t,t)

private def firstArg (q : Term 0) := (components (components q).2).1
private def secondArg (q : Term 0) := (components (components (components q).2).2).1

def witnessTerm : Term 0 :=
  let q := LaverReflection.embedding (LaverReflection.N 0) (LaverReflection.N 1) 0
  firstArg (secondArg (firstArg q))

def witnessCode := read witnessTerm

variable {M : Type} [Ops M] [IsPA M]

theorem source :
    (Source.embeddingCode : M) = andS Natural.guard (num witnessCode) := by
  unfold witnessCode
  rw [← read_correct]
  rfl

private theorem conjCode (p q : Fm) :
    (num (Fm.neg (.imp p (.neg q))).code : M) = andS (num p.code) (num q.code) := by
  simp only [Fm.code,B.node,encList,id_eq,HeadCheck.numCons] <;> rfl

theorem targetBody : (num embedding.body.code : M) = andS Natural.core (num witnesses.code) := by
  exact conjCode natural witnesses

theorem assemble (h : Implies (Natural.core : M)
    (impS (num witnesses.code) (num witnessCode))) :
    Implies (num embedding.body.code : M) Source.embeddingCode := by
  rw [targetBody,source]
  exact Implies.guarded Natural.equivalent.2 h

theorem liftWitnesses {d : Tape} {f : Fm} (code : f.code = witnessCode)
    (checked : check .zf d (.imp natural (.imp witnesses f)) = true) :
    Implies (num embedding.body.code : M) Source.embeddingCode := by
  apply assemble
  rw [← code]
  unfold impS
  rw [← Scan.impNum]
  refine ⟨Syntax.code natural,Syntax.code _,?_⟩
  intro p hp
  obtain ⟨t,g,_⟩ := Scan.appendNum hp (lift_check embedding checked)
  rw [Scan.impNum] at g
  exact ⟨t,g⟩

end LTF.B.FromTape.Body
