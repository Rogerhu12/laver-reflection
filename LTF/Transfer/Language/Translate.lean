import LTF.Transfer.Language.Emit

namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {h x y : M}

theorem bottom (h : M) : Formula (A.Model.node 10 (num 0) (num 0)) h :=
  ⟨Source.negS (Source.allS h (Source.equal h h)),Sequence.emit gateMono
    (.inr (.inl ⟨_,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))⟩

theorem atomic (a : Term x h) (b : Term y h) {k : Nat} (d : k = 6 ∨ k = 7) :
    Formula (A.Model.node k x y) h := by
  obtain ⟨g,v⟩ := a h (lt_irrefl _)
  obtain ⟨u,w⟩ := b (S h) (fun z => lt_irrefl h (lt_trans (lt_succ_self _) z))
  rcases d with rfl|rfl
  · exact ⟨atom h g u Source.equal,Sequence.emitTwo gateMono v w
      (.inr (.inl ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩))⟩
  exact ⟨atom h g u Source.member,Sequence.emitTwo gateMono v w
    (.inr (.inl ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩))⟩

theorem connective (a : Formula x h) (b : Formula y h) {k : Nat} (d : k = 8 ∨ k = 9) :
    Formula (A.Model.node k x y) h := by
  obtain ⟨g,v⟩ := a
  obtain ⟨u,w⟩ := b
  rcases d with rfl|rfl
  · exact ⟨Source.impS g u,Sequence.emitTwo gateMono v w (.inr (.inl
      ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))⟩
  exact ⟨Source.andS g u,Sequence.emitTwo gateMono v w (.inr (.inl
    ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inr (.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))⟩

theorem bounded (a : Term x h) (b : Formula y (S h)) {k : Nat} (d : k = 11 ∨ k = 12) :
    Formula (A.Model.node k x y) h := by
  obtain ⟨g,v⟩ := a (S h) (fun z => lt_irrefl h (lt_trans (lt_succ_self _) z))
  obtain ⟨u,w⟩ := b
  rcases d with rfl|rfl
  · exact ⟨Graph.univ h g u,Sequence.emitTwo gateMono v w (.inr (.inl
      ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))⟩
  exact ⟨Graph.exist h g u,Sequence.emitTwo gateMono v w (.inr (.inl
    ⟨_,_,_,rfl,.inr ⟨x,y,g,u,.inr (.inr ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))⟩

theorem unbounded (a : Formula x (S h)) {k : Nat} (d : k = 13 ∨ k = 14) :
    Formula (A.Model.node k (num 0) x) h := by
  obtain ⟨g,v⟩ := a
  rcases d with rfl|rfl
  · exact ⟨Source.allS h (Source.impS (Graph.natZ h (S h)) g),
      Sequence.emitOne gateMono v (.inr (.inr ⟨_,_,_,rfl,x,g,rfl,.inl ⟨rfl,rfl⟩⟩))⟩
  exact ⟨Graph.binder h g,Sequence.emitOne gateMono v
    (.inr (.inr ⟨_,_,_,rfl,x,g,rfl,.inr ⟨rfl,rfl⟩⟩))⟩

theorem rules : Grammar.Rules (Term (M := M)) Formula where
  zero := zeroTerm
  var _ _ := variableTerm
  succ _ _ := nextTerm
  add _ _ _ a b := binaryTerm a b (.inl rfl)
  mul _ _ _ a b := binaryTerm a b (.inr (.inl rfl))
  pow _ _ _ a b := binaryTerm a b (.inr (.inr rfl))
  bot := bottom
  eq _ _ _ a b := atomic a b (.inl rfl)
  ltF _ _ _ a b := atomic a b (.inr rfl)
  imp _ _ _ a b := connective a b (.inl rfl)
  conj _ _ _ a b := connective a b (.inr rfl)
  all _ _ _ a b := bounded a b (.inl rfl)
  ex _ _ _ a b := bounded a b (.inr rfl)

theorem formed {r d : M} (h : Formed (pair d r) (num 0)) : Formula r d := by
  obtain ⟨k,p,e,t⟩ := Grammar.formed_induction h termDef formulaDef rules
  obtain ⟨rfl,rfl⟩ := pair_inj e
  rwa [zero_add] at t

#print axioms formed
end LTF.B.FromTape.Translate.Language
