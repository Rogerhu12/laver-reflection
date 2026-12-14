import LTF.EXPORT.TranslationTermWriter
import LTF.EXPORT.TranslationRelatedMatrix

namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.A (Tm Bd Block)
open LTF.B.Recode LTF.B.FromTape LTF.B.FromTape.Translate
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

def MatrixRoom {n : Nat} (r d : Nat) : Bd n → Prop
  | .bot => d < r
  | .eq t u | .lt t u => TermRoom r d t ∧ TermRoom r (d+1) u
  | .imp p q | .conj p q => MatrixRoom r d p ∧ MatrixRoom r d q
  | .all t p | .ex t p =>
    d < r ∧ TermRoom r (d+1) t ∧ MatrixRoom r (d+1) p

theorem MatrixRoom.here {n r d : Nat} {p : Bd n} (h : MatrixRoom r d p) : d < r := by
  induction p generalizing d with
  | bot => exact h
  | eq _ _ | lt _ _ => exact TermRoom.here h.1
  | imp _ _ ih _ | conj _ _ ih _ => exact ih h.1
  | all _ _ _ | ex _ _ _ => exact h.1

instance matrixRoomDecidable {n : Nat} (r d : Nat) (p : Bd n) :
    Decidable (MatrixRoom r d p) :=
  match p with
  | .bot => by
      change Decidable (d < r)
      infer_instance
  | .eq t u | .lt t u => by
      change Decidable (TermRoom r d t ∧ TermRoom r (d+1) u)
      infer_instance
  | .imp p q | .conj p q => by
      change Decidable (MatrixRoom r d p ∧ MatrixRoom r d q)
      letI := matrixRoomDecidable r d p
      letI := matrixRoomDecidable r d q
      infer_instance
  | .all t p | .ex t p => by
      change Decidable (d < r ∧ TermRoom r (d+1) t ∧ MatrixRoom r (d+1) p)
      letI := matrixRoomDecidable r (d+1) p
      infer_instance
termination_by structural p

def MatrixComparison {n : Nat} (C : M) (r d : Nat) (p : Bd n) (y : M) :=
  ∃ f, Written (LTF.H.pack 1 [num d,y,f]) ∧
    Related C r (Shared.matrixCode (num r) d p) f

private theorem numNode (k x y : Nat) :
    (num (A.Code.cons k (A.Code.cons x y)) : M) = node k (num x) (num y) := by
  rw [num_pair,num_pair]
  rfl

theorem matrixComparison {C k : M} {r n d : Nat}
    (input : NumeralInput k r C) (p : Bd n)
    (arity : n = 1+d) (height : 2 ≤ d) (room : MatrixRoom r d p) :
    ∃ y, Inst.Cert (pack (ext k Fin.elim0)) (num 2)
      (num p.code) (num d) y ∧ MatrixComparison C r d p y := by
  induction p generalizing d with
  | bot =>
    rw [Bd.code,numNode]
    have ne : (num d : M) ≠ num r := fun e => (Nat.ne_of_lt room) (num_inj.mp e)
    have wf := (Formed.all (num d : M) (Formed.equal (num d) (num d))).not
    have sf := (Self.all (num d : M) (Self.equal (num d) (num d))).not
    have af := (Absent.all (num d) (Absent.equal ne ne)).not
    exact ⟨_,Inst.emit (Inst.leaf _) (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)),
      _,matrix_bot _,Related.refl input.named.1 wf sf af⟩
  | eq t u =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,left⟩ := termComparison input t
    obtain ⟨w,hw,right⟩ := termComparison input u
    obtain ⟨f,hf,p⟩ := left d (by omega) height room.1
    obtain ⟨g,hg,q⟩ := right (d+1) (by omega) (by omega) room.2
    have rowG : Written (LTF.H.pack 0 [num d,w,S (num d),g]) := by
      simpa only [numeral] using hg
    have kernel : Related C r (Source.equal (num d) (S (num d)))
        (Source.equal (num d) (S (num d))) := by
      simpa only [numeral] using equalKernel input.named d (d+1)
        (TermRoom.here room.1) (TermRoom.here room.2)
    have comp := Related.atom Source.equal input.named d
      (TermRoom.here room.1) (TermRoom.here room.2) kernel p q
    refine ⟨_,Inst.emitTwo (k := 6) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,_,matrix_eq hf rowG,?_⟩
    · exact fun _ h => .inr (.inr ⟨rfl,.inr (.inl h)⟩)
    · simpa only [Shared.matrixCode,numeral] using comp
  | lt t u =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,left⟩ := termComparison input t
    obtain ⟨w,hw,right⟩ := termComparison input u
    obtain ⟨f,hf,p⟩ := left d (by omega) height room.1
    obtain ⟨g,hg,q⟩ := right (d+1) (by omega) (by omega) room.2
    have rowG : Written (LTF.H.pack 0 [num d,w,S (num d),g]) := by
      simpa only [numeral] using hg
    have kernel : Related C r (Source.member (num d) (S (num d)))
        (Source.member (num d) (S (num d))) := by
      simpa only [numeral] using memberKernel input.named d (d+1)
        (TermRoom.here room.1) (TermRoom.here room.2)
    have comp := Related.atom Source.member input.named d
      (TermRoom.here room.1) (TermRoom.here room.2) kernel p q
    refine ⟨_,Inst.emitTwo (k := 7) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,_,matrix_lt hf rowG,?_⟩
    · exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inl h))⟩)
    · simpa only [Shared.matrixCode,numeral] using comp
  | imp p q ih jh =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,f,hf,rf⟩ := ih (d := d) rfl height room.1
    obtain ⟨w,hw,g,hg,rg⟩ := jh (d := d) rfl height room.2
    refine ⟨_,Inst.emitTwo (k := 8) (j := 0) (r := 2) hv
      (by rw [add_zero]; exact hw) ?_,_,matrix_imp hf hg,rf.imp rg⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl h)))⟩)
  | conj p q ih jh =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,f,hf,rf⟩ := ih (d := d) rfl height room.1
    obtain ⟨w,hw,g,hg,rg⟩ := jh (d := d) rfl height room.2
    refine ⟨_,Inst.emitTwo (k := 9) (j := 0) (r := 2) hv
      (by rw [add_zero]; exact hw) ?_,_,matrix_conj hf hg,rf.conj rg⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩)
  | all t p ih =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,left⟩ := termComparison input t
    obtain ⟨w,hw,g,hg,rg⟩ := ih (d := d+1) rfl (by omega) room.2.2
    obtain ⟨f,hf,rf⟩ := left (d+1) (by omega) (by omega) room.2.1
    have rowF : Written (LTF.H.pack 0 [num d,v,S (num d),f]) := by
      simpa only [numeral] using hf
    have rowG : Written (LTF.H.pack 1 [S (num d),w,g]) := by
      simpa only [numeral] using hg
    have comp := Related.univ input.named d room.1 (TermRoom.here room.2.1) rf rg
    refine ⟨_,Inst.emitTwo (k := 11) (j := 1) (r := 2) hv
      (by rw [← num_add]; exact hw) ?_,_,matrix_all rowF rowG,?_⟩
    · exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl h)))))⟩)
    · simpa only [Shared.matrixCode,numeral] using comp
  | ex t p ih =>
    cases arity
    rw [Bd.code,numNode]
    obtain ⟨v,hv,left⟩ := termComparison input t
    obtain ⟨w,hw,g,hg,rg⟩ := ih (d := d+1) rfl (by omega) room.2.2
    obtain ⟨f,hf,rf⟩ := left (d+1) (by omega) (by omega) room.2.1
    have rowF : Written (LTF.H.pack 0 [num d,v,S (num d),f]) := by
      simpa only [numeral] using hf
    have rowG : Written (LTF.H.pack 1 [S (num d),w,g]) := by
      simpa only [numeral] using hg
    have comp := Related.exist input.named d room.1 (TermRoom.here room.2.1) rf rg
    refine ⟨_,Inst.emitTwo (k := 12) (j := 1) (r := 2) hv
      (by rw [← num_add]; exact hw) ?_,_,matrix_ex rowF rowG,?_⟩
    · exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr h)))))⟩)
    · simpa only [Shared.matrixCode,numeral] using comp

theorem blocksComparison {C : M} {r n : Nat} (nc : Named (num r) C)
    (d j : Nat) {p : Bd n} {a : M}
    (room : d+j < r) (h : MatrixComparison C r (d+j) p a) :
    ∃ v, Written (LTF.H.pack 2 [num d,pair (num j) a,v]) ∧
      Related C r (Shared.prefixCode (num r) d j p) v := by
  induction j generalizing d with
  | zero =>
    obtain ⟨f,hf,comp⟩ := h
    exact ⟨f,block_zero hf,comp⟩
  | succ j ih =>
    have eqn : (d+1)+j = d+(j+1) := by omega
    have mc : MatrixComparison C r ((d+1)+j) p a := by rw [eqn]; exact h
    obtain ⟨v,hv,comp⟩ := ih (d+1) (by omega) mc
    have row : Written (LTF.H.pack 2 [S (num d),pair (num j) a,v]) := by
      simpa only [numeral] using hv
    refine ⟨Graph.binder (num d) v,?_,Related.binder nc d (by omega) comp⟩
    simpa only [numeral] using block_succ (d := num d) (k := num j) row

/-- The original instance code u is retained by substitution uniqueness.
The written side has no free occurrence of the shared set parameter r. -/
theorem instanceComparison {C k u : M} {r : Nat}
    (input : NumeralInput k r C) (p : Block 1)
    (height : 2 ≤ p.arity) (room : MatrixRoom r p.arity p.body)
    (hi : sat (ext u (ext k Fin.elim0))
      (A.Outer.instanceGraph (.num p.code) (A.Outer.single (.var 1)) (.var 0))) :
    ∃ v, Written (LTF.H.pack 2 [num 0,u,v]) ∧
      Related C r (Shared.prefixCode (num r) 0 p.arity p.body) v := by
  obtain ⟨_,_,_,d,x,y,hp,hu,hc⟩ := (sat_instanceGraph ..).mp hi
  change (num p.code : M) = pair d x at hp
  change u = pair d y at hu
  have pe : (num p.code : M) = pair (num p.arity) (num p.body.code) := num_pair ..
  obtain ⟨ed,ex⟩ := pair_inj (pe.symm.trans hp)
  subst d x
  obtain ⟨z,hz,wz⟩ := matrixComparison input p.body rfl height room
  have same : y = z := Inst.cert_unique hc hz
  rw [same] at hu
  obtain ⟨v,hv,comp⟩ := blocksComparison input.named 0 p.arity
    (by simpa only [Nat.zero_add] using MatrixRoom.here room)
    (by simpa only [Nat.zero_add] using wz)
  rw [hu]
  exact ⟨v,hv,comp⟩

#print axioms instanceComparison
end LTF.EXPORT.Translation
