import LTF.EXPORT.TranslationParameter

/-! Write a translation of each fixed arithmetic term while retaining
the exact arithmetic substitution certificate and an independent
two-way comparison under the shared numeral. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.A (Tm)
open LTF.B.Recode LTF.B.FromTape.Translate
open LTF.EXPORT.Logical
variable {M : Type} [Ops M] [IsPA M]

def TermRoom {n : Nat} (r z : Nat) : Tm n → Prop
  | .var _ | .zero => z < r
  | .succ t => z < r ∧ TermRoom r (z+1) t
  | .add t u | .mul t u | .pow t u =>
    z < r ∧ TermRoom r (z+1) t ∧ TermRoom r (z+2) u

theorem TermRoom.here {n r z : Nat} {t : Tm n} (h : TermRoom r z t) : z < r := by
  cases t with
  | var _ | zero => exact h
  | succ _ | add _ _ | mul _ _ | pow _ _ => exact h.1

instance termRoomDecidable {n : Nat} (r z : Nat) (t : Tm n) :
    Decidable (TermRoom r z t) :=
  match t with
  | .var _ | .zero => by
      change Decidable (z < r)
      infer_instance
  | .succ t => by
      change Decidable (z < r ∧ TermRoom r (z+1) t)
      letI := termRoomDecidable r (z+1) t
      infer_instance
  | .add t u | .mul t u | .pow t u => by
      change Decidable (z < r ∧ TermRoom r (z+1) t ∧ TermRoom r (z+2) u)
      letI := termRoomDecidable r (z+1) t
      letI := termRoomDecidable r (z+2) u
      infer_instance
termination_by structural t

def TermComparison {n : Nat} (C : M) (r d : Nat) (t : Tm n) (y : M) :=
  ∀ z, d ≤ z → 2 ≤ z → TermRoom r z t →
    ∃ f, Written (LTF.H.pack 0 [num d,y,num z,f]) ∧
      Related C r (Shared.termCode (num r) d t (num z)) f

private theorem numericBound {d z : Nat} (h : d ≤ z) :
    ¬ lt (num z : M) (num d) := fun q => (Nat.not_lt_of_ge h) (num_lt.mp q)

private theorem numNode (k x y : Nat) :
    (num (A.Code.cons k (A.Code.cons x y)) : M) = node k (num x) (num y) := by
  rw [num_pair,num_pair]
  rfl

private theorem sourceEquality (x y : M) :
    LTF.B.FromTape.Source.equal x y = eqCode x y := rfl

private theorem variableComparison {C k : M} {r d : Nat}
    (input : NumeralInput k r C) (i : Fin (1+d)) :
    ∃ y, Inst.Cert (pack (ext k Fin.elim0)) (num 1)
      (num (Tm.var i).code) (num d) y ∧ TermComparison C r d (Tm.var i) y := by
  rw [Tm.code,numNode]
  by_cases hi : i.val < d
  · have depth : S (add (num i.val : M) (num (d-1-i.val))) = num d := by
      rw [← num_add,← numeral]
      congr 1
      omega
    refine ⟨_,Inst.emit (Inst.leaf _) (.inr (.inl
      ⟨rfl,.inl ⟨num i.val,rfl,.inl ⟨num_lt.mpr hi,rfl⟩⟩⟩)),?_⟩
    intro z hz _ room
    have inside : z < r := room
    have zz : (num z : M) ≠ num r := fun e => (Nat.ne_of_lt room) (num_inj.mp e)
    have jj : (num (d-1-i.val) : M) ≠ num r := by
      intro e
      have bad := num_inj.mp e
      omega
    refine ⟨_,value_var _ _ _ _ depth (numericBound hz),?_⟩
    simp only [Shared.termCode,if_pos hi]
    exact Related.refl input.named.1 (Formed.equal _ _) (Self.equal _ _)
      (Absent.equal zz jj)
  · have depth : (num i.val : M) = add (num d) (num 0) := by
      rw [add_zero]
      congr 1
      omega
    obtain ⟨y,s,hs,hy⟩ := Inst.numeral_total (pack (ext k Fin.elim0)) (num d) k
    refine ⟨y,Inst.emit hs (.inr (.inl ⟨rfl,.inl ⟨num i.val,rfl,
      .inr ⟨num 0,k,depth,gets_pack (ext k Fin.elim0) 0,hy⟩⟩⟩)),?_⟩
    intro z hz ht room
    have out := input.value ⟨s,hs,hy⟩ z ht room (numericBound hz)
    simpa only [Shared.termCode,if_neg hi,sourceEquality] using out

/-- The external recursion is only over the fixed source term. Each
nonstandard substituted numeral is handled by NumeralInput.value. -/
theorem termComparison {C k : M} {r d : Nat}
    (input : NumeralInput k r C) (t : Tm (1+d)) :
    ∃ y, Inst.Cert (pack (ext k Fin.elim0)) (num 1)
      (num t.code) (num d) y ∧ TermComparison C r d t y := by
  induction t with
  | var i => exact variableComparison input i
  | zero =>
    rw [Tm.code,numNode]
    refine ⟨_,Inst.emit (Inst.leaf _)
      (.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)),?_⟩
    intro z hz _ room
    have inside : z < r := room
    have ne : (num r : M) ≠ num z := by
      intro e
      have bad := num_inj.mp e
      omega
    have named := emptyNamed (num z : M)
    exact ⟨_,value_zero _ _ (numericBound hz),
      Related.refl input.named.1 named.1 named.2.1 (named.2.2 _ ne)⟩
  | succ t ih =>
    rw [Tm.code,numNode]
    obtain ⟨v,⟨s,hs,hv⟩,prev⟩ := ih
    refine ⟨_,Inst.emit hs (.inr (.inl
      ⟨rfl,.inr (.inr (.inl ⟨_,v,rfl,rfl,hv⟩))⟩)),?_⟩
    intro z hz ht room
    obtain ⟨f,hf,link⟩ := prev (z+1) (by omega) (by omega) room.2
    have row : Written (LTF.H.pack 0 [num d,v,S (num z),f]) := by
      simpa only [numeral] using hf
    have comp := Related.successor input.named z room.1 (TermRoom.here room.2) link
    refine ⟨_,value_succ (numericBound hz) row,?_⟩
    simpa only [Shared.termCode,numeral] using comp
  | add t u ih jh =>
    rw [Tm.code,numNode]
    obtain ⟨v,hv,left⟩ := ih
    obtain ⟨w,hw,right⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 3) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,?_⟩
    · exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl h)))⟩)
    · intro z hz ht room
      obtain ⟨f,hf,p⟩ := left (z+1) (by omega) (by omega) room.2.1
      obtain ⟨g,hg,q⟩ := right (z+2) (by omega) (by omega) room.2.2
      have rowF : Written (LTF.H.pack 0 [num d,v,S (num z),f]) := by
        simpa only [numeral] using hf
      have rowG : Written (LTF.H.pack 0 [num d,w,S (S (num z)),g]) := by
        simpa only [numeral] using hg
      have kernel := addKernel input.named (z+1) (z+2) z (z+3)
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) room.1
      have codeKernel : Related C r
          (Graph.addZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z)))))
          (Graph.addZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z))))) := by
        simpa only [numeral] using kernel
      have comp := Related.binary Graph.addZ input.named z
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) codeKernel p q
      refine ⟨_,value_add (numericBound hz) rowF rowG,?_⟩
      simpa only [Shared.termCode,numeral] using comp
  | mul t u ih jh =>
    rw [Tm.code,numNode]
    obtain ⟨v,hv,left⟩ := ih
    obtain ⟨w,hw,right⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 4) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,?_⟩
    · exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩)
    · intro z hz ht room
      obtain ⟨f,hf,p⟩ := left (z+1) (by omega) (by omega) room.2.1
      obtain ⟨g,hg,q⟩ := right (z+2) (by omega) (by omega) room.2.2
      have rowF : Written (LTF.H.pack 0 [num d,v,S (num z),f]) := by
        simpa only [numeral] using hf
      have rowG : Written (LTF.H.pack 0 [num d,w,S (S (num z)),g]) := by
        simpa only [numeral] using hg
      have kernel := mulKernel input.named (z+1) (z+2) z (z+3)
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) room.1
      have codeKernel : Related C r
          (Graph.mulZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z)))))
          (Graph.mulZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z))))) := by
        simpa only [numeral] using kernel
      have comp := Related.binary Graph.mulZ input.named z
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) codeKernel p q
      refine ⟨_,value_mul (numericBound hz) rowF rowG,?_⟩
      simpa only [Shared.termCode,numeral] using comp
  | pow t u ih jh =>
    rw [Tm.code,numNode]
    obtain ⟨v,hv,left⟩ := ih
    obtain ⟨w,hw,right⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 5) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,?_⟩
    · exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr h))))⟩)
    · intro z hz ht room
      obtain ⟨f,hf,p⟩ := left (z+1) (by omega) (by omega) room.2.1
      obtain ⟨g,hg,q⟩ := right (z+2) (by omega) (by omega) room.2.2
      have rowF : Written (LTF.H.pack 0 [num d,v,S (num z),f]) := by
        simpa only [numeral] using hf
      have rowG : Written (LTF.H.pack 0 [num d,w,S (S (num z)),g]) := by
        simpa only [numeral] using hg
      have kernel := powKernel input.named (z+1) (z+2) z (z+3)
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) room.1
      have codeKernel : Related C r
          (Graph.powZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z)))))
          (Graph.powZ (S (num z)) (S (S (num z))) (num z) (S (S (S (num z))))) := by
        simpa only [numeral] using kernel
      have comp := Related.binary Graph.powZ input.named z
        (TermRoom.here room.2.1) (TermRoom.here room.2.2) codeKernel p q
      refine ⟨_,value_pow (numericBound hz) rowF rowG,?_⟩
      simpa only [Shared.termCode,numeral] using comp

#print axioms termComparison
end LTF.EXPORT.Translation
