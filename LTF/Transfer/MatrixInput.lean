import LTF.Transfer.Inputs

/-! Choose the substitution and translation before asking for a proof
of totality. The witnesses are evaluated on the source matrix. -/
namespace LTF.Transfer.Inputs
open LTF.A.Model hiding slot
open LTF.GROWTH
open LaverReflection (slot)
open Laver.Arith (Form PA)
open Language (row layout env accepts)

/-- The five slots are s, q, p, a, r in order of introduction. -/
def matrixCase : Form 5 :=
  .and (row binds)
    (.imp (atPair provable (slot 0) (slot 1) 5)
      (.and (GROWTH.total (slot 2) (slot 3) 5) (eventual (slot 2) (slot 3) 5)))

def fromMatrix : Form 2 := .ex (.ex (.ex (matrixCase.sub layout)))

def matrices : Form 0 := .imp LaverReflection.LT
  (.all (.all (.all (.imp (accepts 2) (atPair fromMatrix (slot 2) (slot 1) 3)))))

theorem matrixBound : PA matrices := by
  apply completeness
  intro A _ _ period l a p ok
  obtain ⟨ha,hp⟩ := (Language.accepts_iff 2 p a l).mp ok
  obtain ⟨r,q,_,_,sub,_,g,_⟩ := Language.two ha hp
  let s := sentenceCode r
  apply (atPair_iff fromMatrix (ext p (ext a (ext l Fin.elim0))) (slot 2) (slot 1)).mpr
  change sat (ext a (ext p Fin.elim0)) fromMatrix
  unfold fromMatrix
  simp only [sat_ex,sat_sub,Language.layout_eq]
  refine ⟨s,q,r,(sat_and ..).mpr ⟨(sat_and ..).mpr ⟨sub,?graph⟩,?bound⟩⟩
  case graph =>
    exact (atPair_iff Language.graphPair (env s q p a r) (slot 0) (slot 1)).mpr g
  case bound =>
    intro h
    have d := toHuge g ((atPair_iff provable (env s q p a r) (slot 0) (slot 1)).mp h)
    exact (consequence_iff witnesses HUGE.prfHuge).mp (sound boundedWitness Fin.elim0)
      period s q g d p a r sub

#check (matrixBound : PA matrices)
#print axioms matrixBound
end LTF.Transfer.Inputs
