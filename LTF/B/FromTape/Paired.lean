import LTF.B.FromTape.MatrixEnv

/-! Compare a checked translation by one induction on its actual digit
addresses. A value row may be requested at different output and scratch
names in the implementation. It is chosen anew at each use. Neither a
totality premise nor uniqueness of the implementation translation is used. -/
namespace LTF.B.FromTape.Witness.Paired
open LTF.A.Model
open Source (impS andS exS allS)
open Syntax (Formed)
open MatrixEnv (Aligned Bi StructureAt)
open Translate (Derives high nextAt opAt atomAt univAt existAt)
variable {M : Type} [Ops M] {E : M → Prop}
variable {d z j y a b f g p q : M}

/-- In the source the result name is z, and in the implementation
it is high y. Names from high j onwards can be used in either child. -/
def TermLink (E : M → Prop) (d z j y f p : M) :=
  Formed p ∧ E (H.pack 1 [d,z,j,y,f,p])

def FormulaLink (E : M → Prop) (d f p : M) :=
  Formed p ∧ ∀ C s u, Env E d f p C s u → Bi C s u

def Room (d z j y : M) := (¬ lt z d) ∧ (¬ lt y d) ∧ lt y j

def Value (E : M → Prop) (d a z f : M) :=
  ∀ j y, Room d z j y → ∃ p, Derives (H.pack 3 [a,d,j,high y,p]) ∧ TermLink E d z j y f p

def Operation (E : M → Prop) (src : M → M → M → M → M) (dst : B.ArithGraph.Ternary) :=
  ∀ d z j y f g p q, Room d z j y →
    TermLink E d (S z) (S (S j)) j f p → TermLink E d (S (S z)) (S (S j)) (S j) g q →
    TermLink E d z j y (Translate.Graph.binaryValue src z f g) (opAt dst j (high y) p q)

def Relation (E : M → Prop) (r : M → M → M) :=
  ∀ d f g p q, TermLink E d d (S (S d)) d f p →
    TermLink E d (S d) (S (S d)) (S d) g q →
    FormulaLink E d (Translate.atom d f g r) (atomAt d p q r)

def Bounded (E : M → Prop) (src dst : M → M → M → M) :=
  ∀ d f g p q, TermLink E d (S d) (S (S d)) (S d) f p → FormulaLink E (S d) g q →
    FormulaLink E d (src d f g) (dst d p q)

/-- Local set-language obligations only. No assumption refers to
an accepted source proof, an output of the Horn program, or a proof
of an arithmetic instance. -/
structure Rules (E : M → Prop) : Prop where
  defn : Definable E
  logic : StructureAt E
  var : ∀ d z j y i l, Room d z j y → S (add i l) = d →
    TermLink E d z j y (Source.equal z l) (Source.equal (high l) (high y))
  zero : ∀ d z j y, Room d z j y →
    TermLink E d z j y (Translate.emptyAt z) (Translate.localZero (high y))
  succ : ∀ d z j y f p, Room d z j y → TermLink E d (S z) (S j) j f p →
    TermLink E d z j y (Translate.Graph.nextValue z f) (nextAt j (high y) p)
  addRule : Operation E Translate.Graph.addZ B.ArithGraph.addition
  mulRule : Operation E Translate.Graph.mulZ B.ArithGraph.multiplication
  powRule : Operation E Translate.Graph.powZ B.ArithGraph.exponentiation
  eqRule : Relation E Source.equal
  memRule : Relation E Source.member
  allRule : Bounded E Translate.Graph.univ univAt
  exRule : Bounded E Translate.Graph.exist existAt

private def Good (E : M → Prop) (r : M) :=
  (∀ d a z f, r = H.pack 0 [d,a,z,f] → Value E d a z f) ∧
  (∀ d a f, r = H.pack 1 [d,a,f] → Aligned E d a f)

private theorem good_def (de : Definable E) : Definable (Good E) := by
  have dw := Syntax.formed_def (M := M)
  have dr := Translate.derives_def (M := M)
  have di := LTF.B.FromTape.derives_def (M := M)
  unfold Definable Good
  apply dp_and
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 4) (dPair (dt_const (num 0)) (dPair (dt_var 3) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0)))))))
    · unfold Value
      apply dp_all
      apply dp_all
      apply dp_imp
      · exact dp_and (dp_not (dp_lt (dt_var 3) (dt_var 5)))
          (dp_and (dp_not (dp_lt (dt_var 0) (dt_var 5))) (dp_lt (dt_var 0) (dt_var 1)))
      · apply dp_ex
        apply dp_and
        · exact app₁ dr (dPair (dt_const (num 3)) (dPair (dt_var 5) (dPair (dt_var 6) (dPair (dt_var 2) (dPair (dt_add (dt_var 1) (dt_const (num 3))) (dPair (dt_var 0) (dt_const (num 0))))))))
        · unfold TermLink
          exact dp_and (app₁ dw (dt_var 0))
            (app₁ de (dPair (dt_const (num 1)) (dPair (dt_var 6) (dPair (dt_var 4) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 3) (dPair (dt_var 0) (dt_const (num 0))))))))))
  · apply dp_all
    apply dp_all
    apply dp_all
    apply dp_imp
    · exact dp_eq (dt_var 3) (dPair (dt_const (num 1)) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
    · unfold Aligned
      apply dp_ex
      apply dp_and
      · exact app₁ dw (dt_var 0)
      · apply dp_and
        · exact app₁ dr (dPair (dt_const (num 4)) (dPair (dt_var 2) (dPair (dt_var 3) (dPair (dt_var 0) (dt_const (num 0))))))
        · apply dp_all
          apply dp_all
          apply dp_all
          apply dp_imp
          · exact app₁ de (dPair (dt_const (num 0)) (dPair (dt_var 6) (dPair (dt_var 4) (dPair (dt_var 3) (dPair (dt_var 2) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0)))))))))
          · exact dp_and
              (app₂ di (dt_var 2) (dPair (dt_const (num 3)) (dPair (dt_var 1) (dPair (dt_var 0) (dt_const (num 0))))))
              (app₂ di (dt_var 2) (dPair (dt_const (num 3)) (dPair (dt_var 0) (dPair (dt_var 1) (dt_const (num 0))))))

variable [IsPA M]

theorem firstRoom (d : M) : Room d d (S (S d)) d :=
  ⟨lt_irrefl _,lt_irrefl _,lt_trans (lt_succ_self _) (lt_succ_self _)⟩

theorem secondRoom (d : M) : Room d (S d) (S (S d)) (S d) :=
  ⟨fun h => lt_irrefl _ (lt_trans h (lt_succ_self _)),
    fun h => lt_irrefl _ (lt_trans h (lt_succ_self _)),lt_succ_self _⟩

theorem Room.step (r : Room d z j y) : Room d (S z) (S j) j :=
  ⟨fun h => r.1 (lt_trans (lt_succ_self _) h),
    fun h => r.2.1 (lt_trans r.2.2 h),lt_succ_self _⟩

theorem Room.left (r : Room d z j y) : Room d (S z) (S (S j)) j :=
  ⟨r.step.1,r.step.2.1,lt_trans (lt_succ_self _) (lt_succ_self _)⟩

private theorem advance (rules : Rules E) (R : H.Prior M) (r : M) (st : Translate.Step R r)
    (ih : ∀ k xs, R k xs → Good E (H.pack k xs)) : Good E r := by
  have tv {a z f : M} {d : M} (h : R 0 [d,a,z,f]) : Value E d a z f :=
    (ih _ _ h).1 _ _ _ _ rfl
  have fm {d a f : M} (h : R 1 [d,a,f]) : Aligned E d a f :=
    (ih _ _ h).2 _ _ _ rfl
  constructor
  · rintro d a z f rfl j y room
    rcases st.term with ⟨i,l,rfl,e,rfl⟩|⟨rfl,rfl⟩|⟨u,g,rfl,hg,rfl⟩|⟨u,v,g,k,hg,hk,h⟩
    · exact ⟨_,Translate.var_row i l j (high y) e,rules.var _ _ _ _ i l room e⟩
    · exact ⟨_,Translate.zero_row d j (high y),rules.zero _ _ _ _ room⟩
    · obtain ⟨p,t,w⟩ := tv hg _ _ room.step
      exact ⟨_,Translate.succ_row t,rules.succ _ _ _ _ _ _ room w⟩
    · obtain ⟨p,t,w⟩ := tv hg _ _ room.left
      obtain ⟨q,s,x⟩ := tv hk _ _ room.step.step
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,Translate.add_row t s,rules.addRule _ _ _ _ _ _ _ _ room w x⟩
      · exact ⟨_,Translate.mul_row t s,rules.mulRule _ _ _ _ _ _ _ _ room w x⟩
      · exact ⟨_,Translate.pow_row t s,rules.powRule _ _ _ _ _ _ _ _ room w x⟩
  · rintro d a f rfl
    rcases st.matrix with ⟨rfl,rfl⟩|⟨u,v,g,k,h⟩
    · exact MatrixEnv.falseRow rules.logic d
    rcases h with ⟨hg,hk,h⟩|⟨hg,hk,h⟩|⟨hg,hk,h⟩
    · obtain ⟨p,t,w⟩ := tv hg _ _ (firstRoom d)
      obtain ⟨q,s,x⟩ := tv hk _ _ (secondRoom d)
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have e := rules.eqRule _ _ _ _ _ w x
        exact ⟨_,e.1,Translate.equal_row t s,e.2⟩
      · have e := rules.memRule _ _ _ _ _ w x
        exact ⟨_,e.1,Translate.member_row t s,e.2⟩
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Aligned.imp rules.logic (fm hg) (fm hk)
      · exact Aligned.conj rules.logic (fm hg) (fm hk)
    · obtain ⟨p,t,w⟩ := tv hg _ _ (secondRoom d)
      obtain ⟨q,wq,s,x⟩ := fm hk
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have e := rules.allRule _ _ _ _ _ w ⟨wq,x⟩
        exact ⟨_,e.1,Translate.univ_row t s,e.2⟩
      · have e := rules.exRule _ _ _ _ _ w ⟨wq,x⟩
        exact ⟨_,e.1,Translate.exist_row t s,e.2⟩

theorem matrices {B c l : M} (rules : Rules E) (ok : Translate.Checked B c l) :
    Matrices E B c l := by
  intro d a f e _
  obtain ⟨v,w,t,h⟩ := (ok.induct (good_def rules.defn) (advance rules) e).2 _ _ _ rfl
  exact ⟨v,w,t,fun C s u env => (h C s u env).1⟩

#check matrices
#print axioms matrices
end LTF.B.FromTape.Witness.Paired
