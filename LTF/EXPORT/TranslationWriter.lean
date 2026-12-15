import LTF.EXPORT.TranslationDefined
import LTF.A.SubTotal
import LTF.A.SubUnique

/-! Numerals are read by induction inside PA. Recursion on fixed input
syntax then writes a translation of the exact substitution result. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.A (Tm Bd Block)
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M]

def ValueWritten (d t : M) :=
  ∀ z, (¬ lt z d) → ∃ f, Written (LTF.H.pack 0 [d,t,z,f])

def MatrixWritten (d p : M) :=
  ∃ f, Written (LTF.H.pack 1 [d,p,f])

variable [IsPA M] {a d t x y : M}

private theorem farther {z d : M} (h : ¬ lt z d) : ¬ lt (S z) d :=
  fun q => h (lt_trans (lt_succ_self _) q)

theorem ValueWritten.variable (i j d : M) (h : S (add i j) = d) :
    ValueWritten d (node 0 i (num 0)) :=
  fun z hz => ⟨_,value_var i j d z h hz⟩

theorem ValueWritten.zero (d : M) : ValueWritten d (node 1 (num 0) (num 0)) :=
  fun z hz => ⟨_,value_zero d z hz⟩

theorem ValueWritten.succ (h : ValueWritten d t) :
    ValueWritten d (node 2 t (num 0)) := by
  intro z hz
  obtain ⟨f,hf⟩ := h (S z) (farther hz)
  exact ⟨_,value_succ hz hf⟩

theorem ValueWritten.add (h : ValueWritten d x) (j : ValueWritten d y) :
    ValueWritten d (node 3 x y) := by
  intro z hz
  obtain ⟨f,hf⟩ := h (S z) (farther hz)
  obtain ⟨g,hg⟩ := j (S (S z)) (farther (farther hz))
  exact ⟨_,value_add hz hf hg⟩

theorem ValueWritten.mul (h : ValueWritten d x) (j : ValueWritten d y) :
    ValueWritten d (node 4 x y) := by
  intro z hz
  obtain ⟨f,hf⟩ := h (S z) (farther hz)
  obtain ⟨g,hg⟩ := j (S (S z)) (farther (farther hz))
  exact ⟨_,value_mul hz hf hg⟩

theorem ValueWritten.pow (h : ValueWritten d x) (j : ValueWritten d y) :
    ValueWritten d (node 5 x y) := by
  intro z hz
  obtain ⟨f,hf⟩ := h (S z) (farther hz)
  obtain ⟨g,hg⟩ := j (S (S z)) (farther (farther hz))
  exact ⟨_,value_pow hz hf hg⟩

private def NumeralWrites (a d k : M) :=
  ∀ t, Inst.Cert a (num 0) k d t → ValueWritten d t

private theorem numeralWritesDef (a d : M) : Definable (NumeralWrites a d) := by
  have valid := Inst.valid_def a
  unfold Definable NumeralWrites Inst.Cert ValueWritten Inst.Has Inst.key LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₁ valid
    | apply app₁ writtenDef
    | apply dp_bit
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

/-- Every numeral certificate, including one with nonstandard input and
nonstandard output code, admits the original independent value trace. -/
theorem numeralWritten {a d k t : M} (h : Inst.Cert a (num 0) k d t) :
    ValueWritten d t := by
  have read : NumeralWrites a d k := by
    apply strong_induction_on k (numeralWritesDef a d)
    intro k ih t cert
    obtain ⟨s,hs,hst⟩ := cert
    have edge : Inst.NS s k d t := by
      have e := hs _ _ _ _ hst
      simpa [Inst.Step,num_inj] using e
    rcases edge with ⟨rfl,rfl⟩ | ⟨i,u,rfl,rfl,hu⟩
    · exact ValueWritten.zero d
    · exact (ih i (lt_succ_self _) u ⟨s,hs,hu⟩).succ
  exact read t h

private theorem numeralNode (k x y : Nat) :
    (num (A.Code.cons k (A.Code.cons x y)) : M) = node k (num x) (num y) := by
  rw [num_pair,num_pair]
  rfl

private theorem varWritten {r d : Nat} (e : Fin r → M) (i : Fin (r+d)) :
    ∃ y, Inst.Cert (pack e) (num 1) (num (Tm.var i).code) (num d) y ∧
      ValueWritten (num d) y := by
  rw [Tm.code,numeralNode]
  by_cases hi : i.val < d
  · have depth : S (add (num i.val : M) (num (d-1-i.val))) = num d := by
      rw [← num_add,← numeral]
      congr 1
      omega
    exact ⟨_,Inst.emit (Inst.leaf _) (.inr (.inl
      ⟨rfl,.inl ⟨num i.val,rfl,.inl ⟨num_lt.mpr hi,rfl⟩⟩⟩)),
      ValueWritten.variable _ _ _ depth⟩
  · let j : Fin r := ⟨i.val-d,by omega⟩
    have depth : (num i.val : M) = add (num d) (num j.val) := by
      rw [← num_add]
      congr 1
      dsimp [j]
      omega
    obtain ⟨y,s,hs,hy⟩ := Inst.numeral_total (pack e) (num d) (e j)
    exact ⟨y,Inst.emit hs (.inr (.inl ⟨rfl,.inl ⟨num i.val,rfl,
      .inr ⟨num j.val,e j,depth,gets_pack e j,hy⟩⟩⟩)),
      numeralWritten ⟨s,hs,hy⟩⟩

/-- Only the fixed source tree is an external inductive object. Its
substituted numerals and every written trace remain internal numbers. -/
theorem termWritten {r d : Nat} (e : Fin r → M) (t : Tm (r+d)) :
    ∃ y, Inst.Cert (pack e) (num 1) (num t.code) (num d) y ∧
      ValueWritten (num d) y := by
  induction t with
  | var i => exact varWritten e i
  | zero =>
    rw [Tm.code,numeralNode]
    exact ⟨_,Inst.emit (Inst.leaf _)
      (.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩)),ValueWritten.zero _⟩
  | succ t ih =>
    rw [Tm.code,numeralNode]
    obtain ⟨v,⟨s,hs,hv⟩,wv⟩ := ih
    exact ⟨_,Inst.emit hs (.inr (.inl
      ⟨rfl,.inr (.inr (.inl ⟨_,v,rfl,rfl,hv⟩))⟩)),wv.succ⟩
  | add t u ih jh =>
    rw [Tm.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := ih
    obtain ⟨w,hw,ww⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 3) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,wv.add ww⟩
    exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl h)))⟩)
  | mul t u ih jh =>
    rw [Tm.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := ih
    obtain ⟨w,hw,ww⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 4) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,wv.mul ww⟩
    exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩)
  | pow t u ih jh =>
    rw [Tm.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := ih
    obtain ⟨w,hw,ww⟩ := jh
    refine ⟨_,Inst.emitTwo (k := 5) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,wv.pow ww⟩
    exact fun _ h => .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr h))))⟩)

theorem MatrixWritten.equal (h : ValueWritten d x) (j : ValueWritten d y) :
    MatrixWritten d (node 6 x y) := by
  obtain ⟨f,hf⟩ := h d (lt_irrefl _)
  obtain ⟨g,hg⟩ := j (S d) (farther (lt_irrefl _))
  exact ⟨_,matrix_eq hf hg⟩

theorem MatrixWritten.less (h : ValueWritten d x) (j : ValueWritten d y) :
    MatrixWritten d (node 7 x y) := by
  obtain ⟨f,hf⟩ := h d (lt_irrefl _)
  obtain ⟨g,hg⟩ := j (S d) (farther (lt_irrefl _))
  exact ⟨_,matrix_lt hf hg⟩

theorem MatrixWritten.imp (h : MatrixWritten d x) (j : MatrixWritten d y) :
    MatrixWritten d (node 8 x y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := j
  exact ⟨_,matrix_imp hf hg⟩

theorem MatrixWritten.conj (h : MatrixWritten d x) (j : MatrixWritten d y) :
    MatrixWritten d (node 9 x y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := j
  exact ⟨_,matrix_conj hf hg⟩

theorem MatrixWritten.all (h : ValueWritten d x) (j : MatrixWritten (S d) y) :
    MatrixWritten d (node 11 x y) := by
  obtain ⟨f,hf⟩ := h (S d) (farther (lt_irrefl _))
  obtain ⟨g,hg⟩ := j
  exact ⟨_,matrix_all hf hg⟩

theorem MatrixWritten.ex (h : ValueWritten d x) (j : MatrixWritten (S d) y) :
    MatrixWritten d (node 12 x y) := by
  obtain ⟨f,hf⟩ := h (S d) (farther (lt_irrefl _))
  obtain ⟨g,hg⟩ := j
  exact ⟨_,matrix_ex hf hg⟩

theorem matrixWritten {r d n : Nat} (e : Fin r → M) (p : Bd n) (hd : n = r+d) :
    ∃ y, Inst.Cert (pack e) (num 2) (num p.code) (num d) y ∧
      MatrixWritten (num d) y := by
  induction p generalizing d with
  | bot =>
    rw [Bd.code,numeralNode]
    exact ⟨_,Inst.emit (Inst.leaf _) (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩)),
      _,matrix_bot _⟩
  | eq t u =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := termWritten e t
    obtain ⟨w,hw,ww⟩ := termWritten e u
    refine ⟨_,Inst.emitTwo (k := 6) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,MatrixWritten.equal wv ww⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inl h)⟩)
  | lt t u =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := termWritten e t
    obtain ⟨w,hw,ww⟩ := termWritten e u
    refine ⟨_,Inst.emitTwo (k := 7) (j := 0) (r := 1) hv
      (by rw [add_zero]; exact hw) ?_,MatrixWritten.less wv ww⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inl h))⟩)
  | imp p q ih jh =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := ih (d := d) rfl
    obtain ⟨w,hw,ww⟩ := jh (d := d) rfl
    refine ⟨_,Inst.emitTwo (k := 8) (j := 0) (r := 2) hv
      (by rw [add_zero]; exact hw) ?_,wv.imp ww⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl h)))⟩)
  | conj p q ih jh =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := ih (d := d) rfl
    obtain ⟨w,hw,ww⟩ := jh (d := d) rfl
    refine ⟨_,Inst.emitTwo (k := 9) (j := 0) (r := 2) hv
      (by rw [add_zero]; exact hw) ?_,wv.conj ww⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl h))))⟩)
  | all t p ih =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := termWritten e t
    obtain ⟨w,hw,ww⟩ := ih (d := d+1) rfl
    refine ⟨_,Inst.emitTwo (k := 11) (j := 1) (r := 2) hv
      (by rw [← num_add]; exact hw) ?_,MatrixWritten.all wv (by rw [← numeral]; exact ww)⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl h)))))⟩)
  | ex t p ih =>
    cases hd
    rw [Bd.code,numeralNode]
    obtain ⟨v,hv,wv⟩ := termWritten e t
    obtain ⟨w,hw,ww⟩ := ih (d := d+1) rfl
    refine ⟨_,Inst.emitTwo (k := 12) (j := 1) (r := 2) hv
      (by rw [← num_add]; exact hw) ?_,MatrixWritten.ex wv (by rw [← numeral]; exact ww)⟩
    exact fun _ h => .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr h)))))⟩)

/-- The fixed prefix is finite syntax; its matrix can contain numerals
whose number of successors is nonstandard. -/
theorem prefixWritten (d k : Nat) {a : M} (h : MatrixWritten (num (d+k)) a) :
    ∃ v, Written (LTF.H.pack 2 [num d,pair (num k) a,v]) := by
  induction k generalizing d with
  | zero =>
    obtain ⟨f,hf⟩ := h
    exact ⟨f,block_zero hf⟩
  | succ k ih =>
    have hc : MatrixWritten (num ((d+1)+k)) a := by
      have e : (d+1)+k = d+(k+1) := by omega
      rw [e]
      exact h
    obtain ⟨v,hv⟩ := ih (d+1) hc
    refine ⟨Graph.binder (num d) v,?_⟩
    rw [numeral] at hv
    simpa only [numeral] using (block_succ (d := num d) (k := num k) hv)

/-- The very same original arithmetic instance receives a translation.
No change of the instance code is made after reading its substitution
certificate. -/
theorem instanceWritten (p : Block 1) (k u : M)
    (hi : sat (ext u (ext k Fin.elim0))
      (A.Outer.instanceGraph (.num p.code) (A.Outer.single (.var 1)) (.var 0))) :
    ∃ v, Written (LTF.H.pack 2 [num 0,u,v]) := by
  obtain ⟨_,_,_,d,x,y,hp,hu,hc⟩ := (sat_instanceGraph ..).mp hi
  change (num p.code : M) = pair d x at hp
  change u = pair d y at hu
  have pe : (num p.code : M) = pair (num p.arity) (num p.body.code) := num_pair .. 
  obtain ⟨ed,ex⟩ := pair_inj (pe.symm.trans hp)
  subst d x
  obtain ⟨z,hz,wz⟩ := matrixWritten (d := p.arity) (ext k Fin.elim0) p.body rfl
  have same : y = z := Inst.cert_unique hc hz
  rw [same] at hu
  obtain ⟨v,hv⟩ := prefixWritten 0 p.arity (by simpa only [Nat.zero_add] using wz)
  rw [hu]
  exact ⟨v,hv⟩

#print axioms numeralWritten
#print axioms instanceWritten
end LTF.EXPORT.Translation
