import LTF.GROWTH.Witness.ArScope
import LTF.B.FromTape.WalkCompile

/-! Adapt the simultaneous induction of WalkCompile to the extended
arithmetic tape. Terms always give a value. A formula gives the paired
interpretation exactly when its bounded substitution certificate is
present. Unbounded rows of the tape are handled separately. -/
namespace LTF.B.FromTape.Witness.Walk.Restricted
open LTF.B.FromTape.Translate.ArithmeticSlots
open LTF.A.Model
open Source (impS andS)
open Translate (Derives high)
open Translate.Graph (addZ mulZ powZ)
open LTF.B.FromTape.Syntax (Formed)
open Paired (Room FormulaLink firstRoom secondRoom)
open MatrixEnv (Bi bot)
variable {M : Type} [Ops M] {d z j y f g p q a b mask op : M}

private def Good (mask r : M) :=
  (∀ d a z f, r = H.pack 0 [d,a,z,f] → ReadValue d a z f) ∧
  (∀ d a f, r = H.pack 1 [d,a,f] → Admitted mask d a → ReadFormula d a f)

variable [IsPA M]

private theorem good_def (mask : M) : Definable (Good mask) := by
  have dw := Syntax.formed_def (M := M)
  have di := LTF.B.FromTape.derives_def (M := M)
  have dr := Translate.derives_def (M := M)
  have dv := naturalValues_def (M := M)
  have de := defn dv
  unfold Definable Good Admitted Inst.Has Inst.key ReadValue ReadFormula Room FormulaLink Env Bi Under impS high H.pack
  simp only [List.foldr]
  repeat' first
    | apply dt_var
    | apply dt_const
    | apply dt_pair
    | apply dt_add
    | apply dp_bit
    | apply dp_scope
    | apply app₂ di
    | apply app₁ dv
    | apply app₁ de
    | apply app₁ dr
    | apply app₁ dw
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_imp
    | apply dp_and
    | apply dp_all
    | apply dp_ex

private theorem operator {src : M → M → M → M → M} {dst : B.ArithGraph.Ternary}
    (tree : Templates.Built src) (check : Binary.Compared src dst) :
    Binary.NatBinary src dst :=
  Binary.binary ⟨tree.formed,fun l e h g => tree.move l e h g,
    fun e h g => tree.quiet e h g,check⟩

private theorem read (h : ReadValue d a z f) (room : Room d z j y) :
    ∃ p, Derives (H.pack 3 [a,d,j,high y,p]) ∧ NaturalValue d z y f p := by
  obtain ⟨p,t,s⟩ := h j y room
  exact ⟨p,t,(naturalValues.mp s).2⟩

private theorem termStep {R : H.Prior M}
    (st : Translate.ValRow R d a z f)
    (ih : ∀ k xs, R k xs → Good mask (H.pack k xs)) : ReadValue d a z f := by
  intro j y room
  have tv {u z g : M} (h : R 0 [d,u,z,g]) : ReadValue d u z g :=
    (ih _ _ h).1 _ _ _ _ rfl
  rcases st with ⟨i,l,rfl,e,rfl⟩|⟨rfl,rfl⟩|⟨u,g,rfl,hg,rfl⟩|⟨u,v,g,k,hg,hk,h⟩
  · have hl : lt l d := by
      rw [← e]
      exact lt_of_le_of_lt (le_add_left _ _) (lt_succ_self _)
    exact ⟨_,Translate.var_row i l j (high y) e,naturalValues.mpr ⟨room,NaturalValue.var room hl⟩⟩
  · exact ⟨_,Translate.zero_row d j (high y),naturalValues.mpr ⟨room,NaturalValue.zero room⟩⟩
  · obtain ⟨p,t,w⟩ := read (tv hg) room.step
    exact ⟨_,Translate.succ_row (z := high y) t,naturalValues.mpr ⟨room,NaturalValue.succ room w⟩⟩
  · obtain ⟨p,t,w⟩ := read (tv hg) room.left
    obtain ⟨q,s,x⟩ := read (tv hk) room.step.step
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Translate.add_row (z := high y) t s,naturalValues.mpr ⟨room,
        operator Templates.add Binary.addCompare _ _ _ _ _ _ _ _ room w x⟩⟩
    · exact ⟨_,Translate.mul_row (z := high y) t s,naturalValues.mpr ⟨room,
        operator Templates.mul Binary.mulCompare _ _ _ _ _ _ _ _ room w x⟩⟩
    · exact ⟨_,Translate.pow_row (z := high y) t s,naturalValues.mpr ⟨room,
        operator Templates.pow Binary.powCompare _ _ _ _ _ _ _ _ room w x⟩⟩

private theorem joinImp (h : ReadFormula d a f) (k : ReadFormula d b g) :
    ReadFormula d (A.Model.node 8 a b) (impS f g) := by
  obtain ⟨p,t,s,_,m⟩ := h
  obtain ⟨q,r,w,_,n⟩ := k
  refine ⟨impS p q,Translate.implication_row t r,s.imp w,(s.imp w).2.1,?_⟩
  intro C u v e
  obtain ⟨i,j,l,z,rfl,rfl,left,right⟩ :=
    (env.mp e).join (op := impS) (.inl rfl)
  exact (m _ _ _ (env.mpr left)).imp (n _ _ _ (env.mpr right))

private theorem joinAnd (h : ReadFormula d a f) (k : ReadFormula d b g) :
    ReadFormula d (A.Model.node 9 a b) (andS f g) := by
  obtain ⟨p,t,s,_,m⟩ := h
  obtain ⟨q,r,w,_,n⟩ := k
  refine ⟨andS p q,Translate.conjunction_row t r,s.conj w,(s.conj w).2.1,?_⟩
  intro C u v e
  obtain ⟨i,j,l,z,rfl,rfl,left,right⟩ :=
    (env.mp e).join (op := andS) (.inr rfl)
  exact (m _ _ _ (env.mpr left)).conj (n _ _ _ (env.mpr right))

omit [IsPA M] in
private theorem bounded (h : Value d (S d) (S d) f p) : Bounded.Value d f p :=
  ⟨h.1,h.2.1,fun C s u e t r w fc _ _ => h.atTerm.2 C s u e t r w fc⟩

private theorem matrixStep {R : H.Prior M}
    (st : Translate.MatRow R d a f) (ok : Inst.Valid op mask) (cert : Admitted mask d a)
    (ih : ∀ k xs, R k xs → Good mask (H.pack k xs)) : ReadFormula d a f := by
  have tv {u z g : M} (h : R 0 [d,u,z,g]) : ReadValue d u z g :=
    (ih _ _ h).1 _ _ _ _ rfl
  have fm {i u g : M} (h : R 1 [i,u,g]) : Admitted mask i u → ReadFormula i u g :=
    (ih _ _ h).2 _ _ _ rfl
  rcases st with ⟨rfl,rfl⟩|⟨u,v,g,k,h⟩
  · refine ⟨bot (num 0),Translate.false_row d,Scope.bottom d,(Scope.bottom d).2.1,?_⟩
    intro C s u e
    have r := env.mp e
    obtain ⟨rfl,rfl⟩ := r.bottom
    exact ⟨MatrixEnv.fromBottom r.context _ _,MatrixEnv.fromBottom r.context _ _⟩
  rcases h with ⟨hg,hk,h⟩|⟨hg,hk,h⟩|⟨hg,hk,h⟩
  · obtain ⟨p,t,w⟩ := read (tv hg) (firstRoom d)
    obtain ⟨q,s,x⟩ := read (tv hk) (secondRoom d)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Translate.equal_row t s,
        Scope.atom (R := Source.equal) (.inl rfl) w.1.atTerm.1 x.1.atTerm.1,
        atomWith (T := NaturalValues) (R := Source.equal) (.inl rfl) w.1.atTerm x.1.atTerm⟩
    · exact ⟨_,Translate.member_row t s,
        Scope.atom (R := Source.member) (.inr rfl) w.1.atTerm.1 x.1.atTerm.1,
        atomWith (T := NaturalValues) (R := Source.member) (.inr rfl) w.1.atTerm x.1.atTerm⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨l,r⟩ := (cert.tag ok).2.1 (.inl rfl)
      exact joinImp (fm hg l) (fm hk r)
    · obtain ⟨l,r⟩ := (cert.tag ok).2.1 (.inr rfl)
      exact joinAnd (fm hg l) (fm hk r)
  · obtain ⟨p,t,w⟩ := read (tv hg) (secondRoom d)
    have cv : Admitted mask (S d) v := by
      rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact (cert.tag ok).2.2 (.inl rfl)
      · exact (cert.tag ok).2.2 (.inr rfl)
    obtain ⟨q,s,x,link⟩ := fm hk cv
    obtain ⟨sg,sq⟩ := x.2.2 (S d) (lt_irrefl _)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,Translate.univ_row t s,x.univ w.1.atTerm.1,
        Bounded.allRule (bounded w.1) x.1 sg sq link⟩
    · exact ⟨_,Translate.exist_row t s,x.exist w.1.atTerm.1,
        Bounded.exRule (bounded w.1) x.1 sg sq link⟩

private theorem advance (ok : Inst.Valid op mask) (R : H.Prior M) (r : M)
    (st : Translate.ArithmeticSlots.Rule R r)
    (ih : ∀ k xs, R k xs → Good mask (H.pack k xs)) : Good mask r := by
  constructor
  · rintro d a z f rfl
    exact termStep st.term ih
  · rintro d a f rfl cert
    exact matrixStep (st.matrix ok cert) ok cert ih

theorem compile {B c l : M} (tape : Translate.ArithmeticSlots.Tape B c l)
    (seen : H.Seen B c l 1 [d,a,f]) (cert : Inst.Cert op (num 2) p d a) :
    ReadFormula d a f := by
  obtain ⟨m,ok,h⟩ := cert
  exact (tape.induct (good_def m) (advance ok) seen).2 _ _ _ rfl ⟨p,h⟩

#print axioms compile
end LTF.B.FromTape.Witness.Walk.Restricted
