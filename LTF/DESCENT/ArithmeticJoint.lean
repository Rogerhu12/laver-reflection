import LTF.DESCENT.ArithmeticResult
import LTF.TOPQUOT.JointPair
import LTF.TOPQUOT.JointSchedule

/-! Arithmetic and geometry share the original counterexample, the
same two predicates and the very same extensional, well-founded part. -/
namespace LTF.DESCENT.Digit
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.RULES.LongTrial (Counter)
variable {M : Type} [Ops M] [IsPA M] {b a D q : M}

theorem realizes (D : M) : TOPQUOT.Realizes D (num 0) Observations := by
  intro s t h H l X J z d k v T sync P raw rank g p hi tbl logic pos size
    positive budget base more room width len
  have length : lt (num 3) l :=
    lt_of_lt_of_le (num_lt.mpr (by decide : 3 < 20))
      (le_trans (le_add_left (mul (num 3) D) (num 20))
        (le_trans (le_add_right _ _) len))
  obtain ⟨A,take⟩ := charge sync.toChain g p tbl hi pos length positive room width
  obtain ⟨u,w,o,last,sc,marks,init,post,_⟩ :=
    TOPJOIN.scoredNear (D := D) (k := k) (n := k) sync tbl logic pos base more room width len A
  obtain ⟨f,out⟩ := take (w := w) (o := o) (last := last) sc init post
  exact ⟨u,f,TOPQUOT.scoredGround tbl logic pos size budget base sc,marks,out⟩

theorem paired (fail : sat (High.args b a D) I.datum.fails) (counter : Counter b a D q) :
    ∃ (V : M → Prop) (d : Definable V) (t : Trial.Truth V) (a : Trial.Atomic V)
      (L : TOPQUOT.Kit (TOPQUOT.ofTrial d t a).raw),
      TOPJOIN.Common D V ∧ ∀ k c, L.world.MatrixAt k c := by
  obtain ⟨V,F,d,t,a,L,df,marks,tr,_⟩ :=
    TOPQUOT.pairModel (Q := Observations) observationsDef (realizes D) fail counter
  exact ⟨V,d,t,a,L,marks,matrix d t a L df tr⟩

#print axioms realizes
#print axioms paired
end LTF.DESCENT.Digit
