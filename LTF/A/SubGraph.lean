import LTF.A.Block
import LTF.A.Drop
import LTF.A.Form

/-!
# Simultaneous numeral instantiation on actual arithmetic codes

A bit in a finite support represents a judgment (sort, source, depth, target).
Sort 0 builds the numeral of the source number. Sorts 1 and 2 instantiate
terms and bounded formulas. Every marked judgment needs a local justification
whose premises are marked in the very same support. Arbitrary extra bits
cannot produce false output on a well-scoped tree, as shown by the structural
induction below. All adequacy theorems here concern the standard model.
-/
namespace LTF.A
namespace SG
open Formation (node nodeG)
variable {n m : Nat}

def key (k x d y : Nat) := Code.cons k (Code.cons x (Code.cons d y))
def M (s k x d y : Nat) := HasBit s (key k x d y)

/-- A binary node with left and right judgment sorts l,r and depth
increment j on the right (one at a bounded quantifier, zero otherwise). -/
def two (s k l r j x d y : Nat) : Prop :=
  ∃ u v w z, x = node k u v ∧ y = node k w z ∧
    M s l u d w ∧ M s r v (d+j) z

def NS (s x d y : Nat) : Prop :=
  (x = 0 ∧ y = node 1 0 0) ∨
  ∃ i z, x = i+1 ∧ y = node 2 z 0 ∧ M s 0 i d z

def TS (a s x d y : Nat) : Prop :=
  (∃ i, x = node 0 i 0 ∧ ((i < d ∧ y = x) ∨
    (∃ j z, i = d+j ∧ (j < Code.length a ∧ Code.get a j = z) ∧ M s 0 z d y))) ∨
  (x = node 1 0 0 ∧ y = x) ∨
  (∃ u v, x = node 2 u 0 ∧ y = node 2 v 0 ∧ M s 1 u d v) ∨
  two s 3 1 1 0 x d y ∨ two s 4 1 1 0 x d y ∨ two s 5 1 1 0 x d y

def BS (s x d y : Nat) : Prop :=
  (x = node 10 0 0 ∧ y = x) ∨
  two s 6 1 1 0 x d y ∨ two s 7 1 1 0 x d y ∨
  two s 8 2 2 0 x d y ∨ two s 9 2 2 0 x d y ∨
  two s 11 1 2 1 x d y ∨ two s 12 1 2 1 x d y

def Step (a s k x d y : Nat) : Prop :=
  (k = 0 ∧ NS s x d y) ∨ (k = 1 ∧ TS a s x d y) ∨ (k = 2 ∧ BS s x d y)

def Valid (a s : Nat) : Prop := ∀ k x d y, M s k x d y → Step a s k x d y

def Cert (a k x d y : Nat) : Prop := ∃ s, Valid a s ∧ M s k x d y

/-! ### Assembling finite certificates -/
variable {s t k x d y a : Nat}

def Incl (s t : Nat) := ∀ {k x d y}, M s k x d y → M t k x d y

theorem two.mono {l r j : Nat} (e : Incl s t) (h : two s k l r j x d y) :
    two t k l r j x d y := by
  obtain ⟨u,v,w,z,hx,hy,h1,h2⟩ := h
  exact ⟨u,v,w,z,hx,hy,e h1,e h2⟩

theorem Step.mono (e : Incl s t) (h : Step a s k x d y) : Step a t k x d y := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · refine .inl ⟨rfl, ?_⟩
    rcases h with h | ⟨i,z,hx,hy,mz⟩
    · exact .inl h
    · exact .inr ⟨i,z,hx,hy,e mz⟩
  · refine .inr (.inl ⟨rfl, ?_⟩)
    rcases h with ⟨i,hx,hi⟩ | h | ⟨u,v,hx,hy,mv⟩ | h | h | h
    · refine .inl ⟨i,hx,?_⟩
      rcases hi with h | ⟨j,z,hj,hz,mz⟩
      · exact .inl h
      · exact .inr ⟨j,z,hj,hz,e mz⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨u,v,hx,hy,e mv⟩))
    · exact .inr (.inr (.inr (.inl (h.mono e))))
    · exact .inr (.inr (.inr (.inr (.inl (h.mono e)))))
    · exact .inr (.inr (.inr (.inr (.inr (h.mono e)))))
  · refine .inr (.inr ⟨rfl, ?_⟩)
    rcases h with h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.mono e))
    · exact .inr (.inr (.inl (h.mono e)))
    · exact .inr (.inr (.inr (.inl (h.mono e))))
    · exact .inr (.inr (.inr (.inr (.inl (h.mono e)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (h.mono e))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (h.mono e))))))

theorem mark_union : M (s ||| t) k x d y ↔ M s k x d y ∨ M t k x d y := by
  simp only [M, hasBit_iff_testBit, Nat.testBit_or, Bool.or_eq_true]

theorem left : Incl s (s ||| t) := fun h => mark_union.mpr (.inl h)
theorem right : Incl t (s ||| t) := fun h => mark_union.mpr (.inr h)

theorem Valid.union (hs : Valid a s) (ht : Valid a t) : Valid a (s ||| t) := by
  intro k x d y h
  exact (mark_union.mp h).elim (fun z => (hs _ _ _ _ z).mono left)
    (fun z => (ht _ _ _ _ z).mono right)

theorem leaf : Valid a 0 := by
  intro k x d y h
  simp [M, hasBit_iff_testBit] at h

theorem emit (hs : Valid a s) (st : Step a s k x d y) : Cert a k x d y := by
  refine ⟨s ||| 2 ^ key k x d y, ?_, mark_union.mpr (.inr ?_)⟩
  · intro l u e v h
    rcases mark_union.mp h with h | h
    · exact (hs _ _ _ _ h).mono left
    · simp only [M, hasBit_iff_testBit, Nat.testBit_two_pow, decide_eq_true_eq,
        key, Code.cons_inj] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact st.mono left
  · simp only [M, hasBit_iff_testBit, Nat.testBit_two_pow, decide_eq_true_eq]

theorem emitTwo {l r j u v w z : Nat} (hx : Cert a l u d w) (hy : Cert a r v (d+j) z)
    (rule : ∀ s, two s k l r j (node k u v) d (node k w z) →
      Step a s x (node k u v) d (node k w z)) :
    Cert a x (node k u v) d (node k w z) := by
  obtain ⟨s,hs,ms⟩ := hx
  obtain ⟨t,ht,mt⟩ := hy
  exact emit (hs.union ht) (rule _ ⟨u,v,w,z,rfl,rfl,left ms,right mt⟩)

/-! ### Lifting through bound slots -/

def Good (a d : Nat) (σ : Sub n m) : Prop :=
  ∀ i, (∃ u : Fin m, u.val = i.val ∧ i.val < d ∧ σ i = .var u) ∨
    (∃ j, i.val = d+j ∧ j < Code.length a ∧ σ i = Tm.num (Code.get a j))

theorem wk_num (x : Nat) : (Tm.num x : Tm m).wk = .num x := by
  rw [← Tm.sub_up, Tm.sub_num]

theorem Good.lift {σ : Sub n m} (h : Good a d σ) : Good a (d+1) σ.lift := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .inl ⟨0,rfl,Nat.succ_pos _,rfl⟩
  · change (∃ u : Fin (m+1), u.val = j.val+1 ∧ j.val+1 < d+1 ∧ (σ j).wk = .var u) ∨
      (∃ z, j.val+1 = d+1+z ∧ z < Code.length a ∧ (σ j).wk = Tm.num (Code.get a z))
    rcases h j with ⟨u,hu,hi,e⟩ | ⟨z,hz,hi,e⟩
    · exact .inl ⟨u.succ,congrArg Nat.succ hu,Nat.succ_lt_succ hi,by rw [e]; rfl⟩
    · exact .inr ⟨z,by omega,hi,by rw [e,wk_num]⟩

theorem lifted (a d : Nat) : Good a d ((Sub.numerals (m := 0) (readEnv a)).liftN d) := by
  induction d with
  | zero => exact fun i => .inr ⟨i.val,(Nat.zero_add _).symm,i.isLt,rfl⟩
  | succ d ih => exact ih.lift

/-! ### Completeness of finite supports -/

theorem cert_num (a d m x : Nat) : Cert a 0 x d (Tm.num x : Tm m).code := by
  induction x with
  | zero => exact emit leaf (.inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩)
  | succ x ih =>
    obtain ⟨s,hs,h⟩ := ih
    exact emit hs (.inl ⟨rfl,.inr ⟨x,_,rfl,rfl,h⟩⟩)

variable {σ : Sub n m}

theorem Good.term (g : Good a d σ) (t : Tm n) : Cert a 1 t.code d (t.sub σ).code := by
  induction t with
  | var i =>
    rw [Tm.sub]
    rcases g i with ⟨u,hu,hi,h⟩ | ⟨j,hj,hi,h⟩
    · rw [h]
      exact emit leaf (.inr (.inl ⟨rfl,.inl ⟨i.val,rfl,.inl ⟨hi,by rw [Tm.code,Tm.code,hu]⟩⟩⟩))
    · rw [h]
      obtain ⟨s,hs,mz⟩ := cert_num a d m (Code.get a j)
      exact emit hs (.inr (.inl ⟨rfl,.inl ⟨i.val,rfl,.inr ⟨j,_,hj,⟨hi,rfl⟩,mz⟩⟩⟩))
  | zero => exact emit leaf (.inr (.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))
  | succ t ih =>
    obtain ⟨s,hs,mt⟩ := ih
    exact emit hs (.inr (.inl ⟨rfl,.inr (.inr (.inl ⟨_,_,rfl,rfl,mt⟩))⟩))
  | add _ _ h j =>
    exact emitTwo (k:=3) (j:=0) h j fun _ z =>
      .inr (.inl ⟨rfl,.inr (.inr (.inr (.inl z)))⟩)
  | mul _ _ h j =>
    exact emitTwo (k:=4) (j:=0) h j fun _ z =>
      .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inl z))))⟩)
  | pow _ _ h j =>
    exact emitTwo (k:=5) (j:=0) h j fun _ z =>
      .inr (.inl ⟨rfl,.inr (.inr (.inr (.inr (.inr z))))⟩)

theorem Good.bd (g : Good a d σ) (p : Bd n) : Cert a 2 p.code d (p.sub σ).code := by
  induction p generalizing m d with
  | bot => exact emit leaf (.inr (.inr ⟨rfl,.inl ⟨rfl,rfl⟩⟩))
  | eq t u =>
    exact emitTwo (k:=6) (j:=0) (g.term t) (g.term u) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inl z)⟩)
  | lt t u =>
    exact emitTwo (k:=7) (j:=0) (g.term t) (g.term u) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inr (.inl z))⟩)
  | imp _ _ h j =>
    exact emitTwo (k:=8) (j:=0) (h g) (j g) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inr (.inr (.inl z)))⟩)
  | conj _ _ h j =>
    exact emitTwo (k:=9) (j:=0) (h g) (j g) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inl z))))⟩)
  | all t _ h =>
    exact emitTwo (k:=11) (j:=1) (g.term t) (h g.lift) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl z)))))⟩)
  | ex t _ h =>
    exact emitTwo (k:=12) (j:=1) (g.term t) (h g.lift) fun _ z =>
      .inr (.inr ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr z)))))⟩)

/-! ### Soundness of any supported marking -/

theorem Valid.num (h : Valid a s) (m : Nat) (mz : M s 0 x d y) :
    y = (Tm.num x : Tm m).code := by
  induction x generalizing y with
  | zero =>
    have e := h _ _ _ _ mz
    simp [Step, NS] at e
    exact e
  | succ x ih =>
    have e := h _ _ _ _ mz
    simp [Step, NS] at e
    obtain ⟨z,rfl,hz⟩ := e
    rw [ih hz]
    rfl

theorem Valid.term (h : Valid a s) (g : Good a d σ) (t : Tm n)
    (mz : M s 1 t.code d y) : y = (t.sub σ).code := by
  induction t generalizing y
  all_goals
    have e := h _ _ _ _ mz
    simp [Step, TS, Tm.code, two, node] at e
  case var i =>
    rw [Tm.sub]
    rcases g i with ⟨u,hu,hi,he⟩ | ⟨j,hj,hi,he⟩
    · rcases e with ⟨_,e⟩ | ⟨j,hj,_⟩
      · rw [he, Tm.code, hu]; exact e
      · omega
    · rcases e with ⟨lt,_⟩ | ⟨l,hl,z,⟨_,rfl⟩,hz⟩
      · omega
      · have e : j = l := by omega
        rw [he,e]
        exact h.num m hz
  case zero => exact e
  case succ t ih =>
    obtain ⟨u,rfl,hu⟩ := e
    rw [ih hu]
    rfl
  all_goals
    rename_i ih jh
    obtain ⟨u,v,⟨rfl,rfl⟩,w,z,rfl,hw,hz⟩ := e
    rw [ih hw,jh hz]
    rfl

theorem Valid.bd (h : Valid a s) (g : Good a d σ) (p : Bd n)
    (mz : M s 2 p.code d y) : y = (p.sub σ).code := by
  induction p generalizing m d y
  all_goals
    have e := h _ _ _ _ mz
    simp [Step, BS, Bd.code, two, node] at e
  case bot => exact e
  all_goals obtain ⟨u,v,⟨rfl,rfl⟩,w,z,rfl,hw,hz⟩ := e
  case eq t u => rw [h.term g t hw,h.term g u hz]; rfl
  case lt t u => rw [h.term g t hw,h.term g u hz]; rfl
  case imp _ _ ih jh => rw [ih g hw,jh g hz]; rfl
  case conj _ _ ih jh => rw [ih g hw,jh g hz]; rfl
  case all t _ ih => rw [h.term g t hw,ih g.lift hz]; rfl
  case ex t _ ih => rw [h.term g t hw,ih g.lift hz]; rfl

theorem cert_iff (p : Bd (Code.length a + d)) :
    Cert a 2 p.code d y ↔ y = (p.sub ((Sub.numerals (m:=0) (readEnv a)).liftN d)).code := by
  constructor
  · rintro ⟨s,hs,hp⟩
    exact hs.bd (lifted a d) p hp
  · rintro rfl
    exact (lifted a d).bd p


/-! ### Reification in the first-order language -/

def markG (s k x d y : Tm n) : Fm n :=
  (Bd.bit s (.pair k (.pair x (.pair d y)))).toFm

def twoG (s : Tm n) (k l r j : Nat) (x d y : Tm n) : Fm n :=
  .ex (.ex (.ex (.ex (
    let u : Tm (n+4) := .var 3
    let v : Tm (n+4) := .var 2
    let w : Tm (n+4) := .var 1
    let z : Tm (n+4) := .var 0
    let S := s.wk.wk.wk.wk
    let D := d.wk.wk.wk.wk
    Fm.conj (.eq x.wk.wk.wk.wk (nodeG k u v))
      (.conj (.eq y.wk.wk.wk.wk (nodeG k w z))
        (.conj (markG S (.num l) u D w) (markG S (.num r) v (.add D (.num j)) z)))))))

def numG (s x d y : Tm n) : Fm n :=
  .or (.conj (.eq x .zero) (.eq y (nodeG 1 .zero .zero)))
      (.ex (.ex (.conj (.eq x.wk.wk (.succ (.var 1)))
        (.conj (.eq y.wk.wk (nodeG 2 (.var 0) .zero))
          (markG s.wk.wk .zero (.var 1) d.wk.wk (.var 0))))))

def varG (a s x d y : Tm n) : Fm n :=
  .ex (.conj (.eq x.wk (nodeG 0 (.var 0) .zero))
    (.or (.conj (.lt (.var 0) d.wk) (.eq y.wk x.wk))
      (.ex (.ex (.conj (.eq (.var 2) (.add d.wk.wk.wk (.var 1)))
        (.conj (getG a.wk.wk.wk (.var 1) (.var 0)).toFm
          (markG s.wk.wk.wk .zero (.var 0) d.wk.wk.wk y.wk.wk.wk)))))))

def succG (s x d y : Tm n) : Fm n :=
  .ex (.ex (.conj (.eq x.wk.wk (nodeG 2 (.var 1) .zero))
    (.conj (.eq y.wk.wk (nodeG 2 (.var 0) .zero))
      (markG s.wk.wk (.num 1) (.var 1) d.wk.wk (.var 0)))))

def termG (a s x d y : Tm n) : Fm n :=
  .or (varG a s x d y) (.or (.conj (.eq x (nodeG 1 .zero .zero)) (.eq y x))
    (.or (succG s x d y)
      (.or (twoG s 3 1 1 0 x d y)
        (.or (twoG s 4 1 1 0 x d y) (twoG s 5 1 1 0 x d y)))))

def bdG (s x d y : Tm n) : Fm n :=
  .or (.conj (.eq x (nodeG 10 .zero .zero)) (.eq y x))
    (.or (twoG s 6 1 1 0 x d y) (.or (twoG s 7 1 1 0 x d y)
      (.or (twoG s 8 2 2 0 x d y) (.or (twoG s 9 2 2 0 x d y)
        (.or (twoG s 11 1 2 1 x d y) (twoG s 12 1 2 1 x d y))))))

def stepG (a s k x d y : Tm n) : Fm n :=
  .or (.conj (.eq k .zero) (numG s x d y))
    (.or (.conj (.eq k (.num 1)) (termG a s x d y))
      (.conj (.eq k (.num 2)) (bdG s x d y)))

def validG (a s : Tm n) : Fm n :=
  .all (.all (.all (.all (
    let S := s.wk.wk.wk.wk
    Fm.imp (markG S (.var 3) (.var 2) (.var 1) (.var 0))
      (stepG a.wk.wk.wk.wk S (.var 3) (.var 2) (.var 1) (.var 0))))))

def certG (a x d y : Tm n) : Fm n :=
  .ex (.conj (validG a.wk (.var 0))
    (markG (.var 0) (.num 2) x.wk d.wk y.wk))

end SG

variable {n : Nat}

/-- Graph of the simultaneous substitution yielding the closed arithmetic
formula code, before translation into set theory. -/
def substG (b a q : Tm n) : Fm n :=
  .ex (.conj (dropG a.wk (.var 0) .zero).toFm
    (.conj (formG b.wk (.var 0)).toFm
      (.ex (.ex (.ex (
        let d : Tm (n+4) := .var 2
        let x : Tm (n+4) := .var 1
        let y : Tm (n+4) := .var 0
        Fm.conj (.eq b.wk.wk.wk.wk (.pair d x))
          (.conj (.eq q.wk.wk.wk.wk (.pair d y)) (SG.certG a.wk.wk.wk.wk x d y))))))))

namespace SG
open Formation (node nodeG)

theorem eval_or (ρ : Env n) (p q : Fm n) :
    (p.or q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  simp only [Fm.or, Fm.neg, Fm.eval]
  exact Classical.or_iff_not_imp_left.symm

theorem eval_markG (ρ : Env n) (s k x d y : Tm n) :
    (markG s k x d y).eval ρ ↔ M (s.eval ρ) (k.eval ρ) (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [markG, Bd.eval_toFm, Bd.eval_bit, Tm.eval_pair, M, key]

theorem eval_twoG (ρ : Env n) (s : Tm n) (k l r j : Nat) (x d y : Tm n) :
    (twoG s k l r j x d y).eval ρ ↔ two (s.eval ρ) k l r j (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [twoG, two, Fm.eval, Tm.eval, Tm.eval_wk, Tm.eval_num, Formation.eval_nodeG, eval_markG]
  rfl

theorem eval_numG (ρ : Env n) (s x d y : Tm n) :
    (numG s x d y).eval ρ ↔ NS (s.eval ρ) (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [numG, NS, eval_or, Fm.eval, Tm.eval, Tm.eval_wk, Formation.eval_nodeG, eval_markG]
  rfl

theorem eval_termG (ρ : Env n) (a s x d y : Tm n) :
    (termG a s x d y).eval ρ ↔ TS (a.eval ρ) (s.eval ρ) (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [termG, varG, succG, TS, eval_or, Fm.eval, Tm.eval, Tm.eval_wk, Tm.eval_num,
    Formation.eval_nodeG, eval_markG, eval_twoG, Bd.eval_toFm, getG_spec]
  rfl

theorem eval_bdG (ρ : Env n) (s x d y : Tm n) :
    (bdG s x d y).eval ρ ↔ BS (s.eval ρ) (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [bdG, BS, eval_or, Fm.eval, Tm.eval, Formation.eval_nodeG, eval_twoG]

theorem eval_stepG (ρ : Env n) (a s k x d y : Tm n) :
    (stepG a s k x d y).eval ρ ↔
      Step (a.eval ρ) (s.eval ρ) (k.eval ρ) (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [stepG, Step, eval_or, Fm.eval, Tm.eval, Tm.eval_num, eval_numG, eval_termG, eval_bdG]

theorem eval_validG (ρ : Env n) (a s : Tm n) :
    (validG a s).eval ρ ↔ Valid (a.eval ρ) (s.eval ρ) := by
  simp only [validG, Valid, Fm.eval, Tm.eval, Tm.eval_wk, eval_markG, eval_stepG]
  rfl

theorem eval_certG (ρ : Env n) (a x d y : Tm n) :
    (certG a x d y).eval ρ ↔ Cert (a.eval ρ) 2 (x.eval ρ) (d.eval ρ) (y.eval ρ) := by
  simp only [certG, Cert, Fm.eval, Tm.eval, Tm.eval_num, Tm.eval_wk, eval_markG, eval_validG]
  rfl

end SG

theorem substG_spec (ρ : Env n) (b a q : Tm n) :
    (substG b a q).eval ρ ↔ formSigma1 (b.eval ρ) (Code.length (a.eval ρ)) = true ∧
      substCode (b.eval ρ) (a.eval ρ) = q.eval ρ := by
  simp only [substG, Fm.eval, Bd.eval_toFm, dropG_spec, formG_spec, SG.eval_certG,
    Tm.eval_pair, Tm.eval, Tm.eval_wk, Code.drop_eq_zero]
  change (∃ l, (l ≤ Code.length (a.eval ρ) ∧ Code.length (a.eval ρ) ≤ l) ∧
      (∃ t, ∃ p : Bd (l+t), b.eval ρ = Code.cons t p.code) ∧
      ∃ d x y, b.eval ρ = Code.cons d x ∧ q.eval ρ = Code.cons d y ∧ SG.Cert (a.eval ρ) 2 x d y) ↔ _
  constructor
  · rintro ⟨l,⟨hl,hl'⟩,⟨t,p,hp⟩,d,x,y,hb,hq,hc⟩
    have he := Nat.le_antisymm hl hl'
    subst l
    obtain ⟨rfl,rfl⟩ := Code.cons_inj.mp (hp.symm.trans hb)
    have hy := (SG.cert_iff p).mp hc
    let P : Block (Code.length (a.eval ρ)) := ⟨t,p⟩
    change b.eval ρ = P.code at hp
    rw [hp, formSigma1_code, substCode_eq, hq, hy]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,hq⟩
    obtain ⟨⟨d,p⟩,hp⟩ := (formSigma1_iff _ _).mp h
    rw [← hp, substCode_eq] at hq
    refine ⟨_, ⟨Nat.le_refl _,Nat.le_refl _⟩,⟨d,p,hp.symm⟩,d,p.code,
      (p.sub ((Sub.numerals (m:=0) (readEnv (a.eval ρ))).liftN d)).code,hp.symm,hq.symm,?_⟩
    exact (SG.cert_iff p).mpr rfl

theorem substG_unique (ρ : Env n) (b a q q' : Tm n)
    (h : (substG b a q).eval ρ) (h' : (substG b a q').eval ρ) : q.eval ρ = q'.eval ρ :=
  ((substG_spec _ _ _ _).mp h).2.symm.trans ((substG_spec _ _ _ _).mp h').2

end LTF.A
