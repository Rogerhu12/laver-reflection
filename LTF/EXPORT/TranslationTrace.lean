import LTF.A.TapeJoin
import LTF.B.FromTape.TranslateDecode

/-! Write the original independent translation rows in an arbitrary PA
model. Every merge retains strictly earlier premises. The last row is
returned through the original five-slot translation predicate. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.FromTape.Source (equal member impS andS negS allS)
open LTF.B.FromTape.Translate (ValRow MatRow BlockRow Step emptyAt atom)
open LTF.B.FromTape.Translate.Graph (nextValue binaryValue addZ mulZ powZ univ exist binder)

variable {M : Type} [Ops M]
abbrev Prior := LTF.H.Prior M

def Rule (P : M → Prop) (r : M) :=
  Step (fun k xs => P (LTF.H.pack k xs)) r

def Written (r : M) := Sequence.Prov (Rule (M := M)) r

private theorem valueMap {R Q : Prior (M := M)}
    (move : ∀ k xs, R k xs → Q k xs) {d t z f : M}
    (h : ValRow R d t z f) : ValRow Q d t z f := by
  rcases h with h | h | ⟨u,g,et,hg,ef⟩ | ⟨u,v,g,l,hg,hl,op⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨u,g,et,move _ _ hg,ef⟩))
  · exact .inr (.inr (.inr ⟨u,v,g,l,move _ _ hg,move _ _ hl,op⟩))

private theorem matrixMap {R Q : Prior (M := M)}
    (move : ∀ k xs, R k xs → Q k xs) {d p f : M}
    (h : MatRow R d p f) : MatRow Q d p f := by
  rcases h with h | ⟨u,v,g,l,h⟩
  · exact .inl h
  · refine .inr ⟨u,v,g,l,?_⟩
    rcases h with ⟨hg,hl,op⟩ | ⟨hg,hl,op⟩ | ⟨hg,hl,op⟩
    · exact .inl ⟨move _ _ hg,move _ _ hl,op⟩
    · exact .inr (.inl ⟨move _ _ hg,move _ _ hl,op⟩)
    · exact .inr (.inr ⟨move _ _ hg,move _ _ hl,op⟩)

private theorem blockMap {R Q : Prior (M := M)}
    (move : ∀ k xs, R k xs → Q k xs) {d b f : M}
    (h : BlockRow R d b f) : BlockRow Q d b f := by
  obtain ⟨k,p,eb,h⟩ := h
  refine ⟨k,p,eb,?_⟩
  rcases h with ⟨ek,hp⟩ | ⟨j,g,ek,hg,ef⟩
  · exact .inl ⟨ek,move _ _ hp⟩
  · exact .inr ⟨j,g,ek,move _ _ hg,ef⟩

theorem monotone : Sequence.Monotone (Rule (M := M)) := by
  intro P Q move r h
  have lift : ∀ k xs, P (LTF.H.pack k xs) → Q (LTF.H.pack k xs) :=
    fun _ _ => move _
  rcases h with ⟨d,t,z,f,er,bound,h⟩ | ⟨d,p,f,er,h⟩ | ⟨d,b,f,er,h⟩
  · exact .inl ⟨d,t,z,f,er,bound,valueMap lift h⟩
  · exact .inr (.inl ⟨d,p,f,er,matrixMap lift h⟩)
  · exact .inr (.inr ⟨d,b,f,er,blockMap lift h⟩)

variable [IsPA M] {d t z f g q a b k u v : M}

theorem value_var (i j d z : M) (depth : S (add i j) = d) (bound : ¬ lt z d) :
    Written (LTF.H.pack 0 [d,node 0 i (num 0),z,equal z j]) :=
  Sequence.emit monotone (.inl ⟨d,_,z,_,rfl,bound,
    .inl ⟨i,j,rfl,depth,rfl⟩⟩)

theorem value_zero (d z : M) (bound : ¬ lt z d) :
    Written (LTF.H.pack 0 [d,node 1 (num 0) (num 0),z,emptyAt z]) :=
  Sequence.emit monotone (.inl ⟨d,_,z,_,rfl,bound,.inr (.inl ⟨rfl,rfl⟩)⟩)

theorem value_succ (bound : ¬ lt z d)
    (h : Written (LTF.H.pack 0 [d,t,S z,g])) :
    Written (LTF.H.pack 0 [d,node 2 t (num 0),z,nextValue z g]) :=
  Sequence.emitOne monotone h (.inl ⟨d,_,z,_,rfl,bound,
    .inr (.inr (.inl ⟨t,g,rfl,rfl,rfl⟩))⟩)

theorem value_add (bound : ¬ lt z d)
    (h : Written (LTF.H.pack 0 [d,a,S z,f]))
    (j : Written (LTF.H.pack 0 [d,b,S (S z),g])) :
    Written (LTF.H.pack 0 [d,node 3 a b,z,binaryValue addZ z f g]) :=
  Sequence.emitTwo monotone h j (.inl ⟨d,_,z,_,rfl,bound,
    .inr (.inr (.inr ⟨a,b,f,g,.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩))⟩)

theorem value_mul (bound : ¬ lt z d)
    (h : Written (LTF.H.pack 0 [d,a,S z,f]))
    (j : Written (LTF.H.pack 0 [d,b,S (S z),g])) :
    Written (LTF.H.pack 0 [d,node 4 a b,z,binaryValue mulZ z f g]) :=
  Sequence.emitTwo monotone h j (.inl ⟨d,_,z,_,rfl,bound,
    .inr (.inr (.inr ⟨a,b,f,g,.inl rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩)

theorem value_pow (bound : ¬ lt z d)
    (h : Written (LTF.H.pack 0 [d,a,S z,f]))
    (j : Written (LTF.H.pack 0 [d,b,S (S z),g])) :
    Written (LTF.H.pack 0 [d,node 5 a b,z,binaryValue powZ z f g]) :=
  Sequence.emitTwo monotone h j (.inl ⟨d,_,z,_,rfl,bound,
    .inr (.inr (.inr ⟨a,b,f,g,.inl rfl,.inr rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))⟩)

theorem matrix_eq
    (h : Written (LTF.H.pack 0 [d,a,d,f]))
    (j : Written (LTF.H.pack 0 [d,b,S d,g])) :
    Written (LTF.H.pack 1 [d,node 6 a b,atom d f g equal]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩⟩⟩))

theorem matrix_lt
    (h : Written (LTF.H.pack 0 [d,a,d,f]))
    (j : Written (LTF.H.pack 0 [d,b,S d,g])) :
    Written (LTF.H.pack 1 [d,node 7 a b,atom d f g member]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩⟩⟩))

theorem matrix_imp
    (h : Written (LTF.H.pack 1 [d,a,f]))
    (j : Written (LTF.H.pack 1 [d,b,g])) :
    Written (LTF.H.pack 1 [d,node 8 a b,impS f g]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inr (.inl ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))

theorem matrix_conj
    (h : Written (LTF.H.pack 1 [d,a,f]))
    (j : Written (LTF.H.pack 1 [d,b,g])) :
    Written (LTF.H.pack 1 [d,node 9 a b,andS f g]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inr (.inl ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))

theorem matrix_bot (d : M) :
    Written (LTF.H.pack 1 [d,node 10 (num 0) (num 0),negS (allS d (equal d d))]) :=
  Sequence.emit monotone (.inr (.inl ⟨d,_,_,rfl,.inl ⟨rfl,rfl⟩⟩))

theorem matrix_all
    (h : Written (LTF.H.pack 0 [d,a,S d,f]))
    (j : Written (LTF.H.pack 1 [S d,b,g])) :
    Written (LTF.H.pack 1 [d,node 11 a b,univ d f g]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inr (.inr ⟨.inl rfl,.inr rfl,.inl ⟨rfl,rfl⟩⟩)⟩⟩))

theorem matrix_ex
    (h : Written (LTF.H.pack 0 [d,a,S d,f]))
    (j : Written (LTF.H.pack 1 [S d,b,g])) :
    Written (LTF.H.pack 1 [d,node 12 a b,exist d f g]) :=
  Sequence.emitTwo monotone h j (.inr (.inl ⟨d,_,_,rfl,
    .inr ⟨a,b,f,g,.inr (.inr ⟨.inl rfl,.inr rfl,.inr ⟨rfl,rfl⟩⟩)⟩⟩))

theorem block_zero (h : Written (LTF.H.pack 1 [d,a,f])) :
    Written (LTF.H.pack 2 [d,pair (num 0) a,f]) :=
  Sequence.emitOne monotone h (.inr (.inr ⟨d,_,_,rfl,
    ⟨num 0,a,rfl,.inl ⟨rfl,rfl⟩⟩⟩))

theorem block_succ (h : Written (LTF.H.pack 2 [S d,pair k a,g])) :
    Written (LTF.H.pack 2 [d,pair (S k) a,binder d g]) :=
  Sequence.emitOne monotone h (.inr (.inr ⟨d,_,_,rfl,
    ⟨S k,a,rfl,.inr ⟨k,g,rfl,rfl,rfl⟩⟩⟩))

theorem Written.full (h : Written (LTF.H.pack 2 [num 0,u,v])) :
    LTF.B.FromTape.Translate.Full u v := by
  obtain ⟨B,l,c,⟨base,bound,rows⟩,i,hi,last,digit⟩ := h
  exact ⟨pair B (pair l c),B,l,c,rfl,base,bound,⟨i,hi,last,digit⟩,rows⟩

theorem full_written (h : LTF.B.FromTape.Translate.Full u v) :
    Written (LTF.H.pack 2 [num 0,u,v]) := by
  obtain ⟨_,B,l,c,_,base,bound,last,rows⟩ := h
  exact ⟨B,l,c,⟨base,bound,rows⟩,last⟩

theorem written_iff (ρ : Fin 5 → M) :
    Written (LTF.H.pack 2 [num 0,ρ 1,ρ 0]) ↔
      sat ρ I.Direct.independent.translate :=
  ⟨fun h => (LTF.B.FromTape.Translate.translate_iff ρ).mpr h.full,
    fun h => full_written ((LTF.B.FromTape.Translate.translate_iff ρ).mp h)⟩

#check value_succ
#check matrix_all
#check block_succ
#check written_iff
#print axioms value_succ
#print axioms matrix_all
#print axioms block_succ
#print axioms written_iff
end LTF.EXPORT.Translation
