import LTF.B.FromTape.GuardAt
import LTF.B.FromTape.Restore

/-! Identify the literal outputs of opening the two guards, including
the case where a fixed template shadows the name being opened. -/
namespace LTF.B.FromTape.Change
open LTF.A.Model
open Source (equal member negS impS allS andS exS orS iffS)
open Natural (core localized)
open LTF.B.HeadCheck LTF.B.FromTape.Scan
variable {M : Type} [Ops M] {a b c d i j t x y p q : M}

def Result (x t a b : M) := ∀ u, Fresh.Shift x t a u → u = b

private theorem unique (g : Source.Change x t a b) (h : Source.Change x t a c) : c = b := by
  rcases g with ⟨e,rfl⟩|⟨e,rfl⟩ <;> rcases h with ⟨f,rfl⟩|⟨f,rfl⟩
  · rfl
  · exact (f e).elim
  · exact (e f).elim
  · rfl

variable [IsPA M]

private theorem binary {k : Nat} (e : H.pack k [a,b] = H.pack k [c,d]) :
    a = c ∧ b = d :=
  ⟨(pair_inj (pair_inj e).2).1,(pair_inj (pair_inj (pair_inj e).2).2).1⟩

theorem Result.eqF (g : Source.Change x t a c) (h : Source.Change x t b d) :
    Result x t (equal a b) (equal c d) := by
  intro w hw
  rcases hw.view.2.2.2 with ⟨m,n,u,v,hm,hn,⟨e,f⟩|⟨e,f⟩⟩ |
    ⟨m,u,e,f,r⟩ | ⟨m,n,u,v,e,f,r,s⟩ | ⟨m,n,u,e,f,r⟩
  · obtain ⟨rfl,rfl⟩ := binary (k := 0) e
    rw [f,unique g hm,unique h hn]
  · exact False.elim ((by decide : (0 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (0 : Nat) ≠ 2) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (0 : Nat) ≠ 3) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (0 : Nat) ≠ 4) (num_inj.mp (pair_inj e).1))

theorem Result.mem (g : Source.Change x t a c) (h : Source.Change x t b d) :
    Result x t (member a b) (member c d) := by
  intro w hw
  rcases hw.view.2.2.2 with ⟨m,n,u,v,hm,hn,⟨e,f⟩|⟨e,f⟩⟩ |
    ⟨m,u,e,f,r⟩ | ⟨m,n,u,v,e,f,r,s⟩ | ⟨m,n,u,e,f,r⟩
  · exact False.elim ((by decide : (1 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1))
  · obtain ⟨rfl,rfl⟩ := binary (k := 1) e
    rw [f,unique g hm,unique h hn]
  · exact False.elim ((by decide : (1 : Nat) ≠ 2) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (1 : Nat) ≠ 3) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (1 : Nat) ≠ 4) (num_inj.mp (pair_inj e).1))

theorem pullNeg {w : M} (hw : Fresh.Shift x t (negS a) w) :
    ∃ u, w = negS u ∧ Fresh.Shift x t a u := by
  rcases hw.view.2.2.2 with ⟨m,n,u,v,hm,hn,⟨e,f⟩|⟨e,f⟩⟩ |
    ⟨m,u,e,f,r⟩ | ⟨m,n,u,v,e,f,r,s⟩ | ⟨m,n,u,e,f,r⟩
  · exact False.elim ((by decide : (2 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (2 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1))
  · have ha : a = m := (pair_inj (pair_inj e).2).1
    subst m
    exact ⟨_,f,r⟩
  · exact False.elim ((by decide : (2 : Nat) ≠ 3) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (2 : Nat) ≠ 4) (num_inj.mp (pair_inj e).1))

theorem pullImp {w : M} (hw : Fresh.Shift x t (impS a c) w) :
    ∃ u v, w = impS u v ∧ Fresh.Shift x t a u ∧ Fresh.Shift x t c v := by
  rcases hw.view.2.2.2 with ⟨m,n,u,v,hm,hn,⟨e,f⟩|⟨e,f⟩⟩ |
    ⟨m,u,e,f,r⟩ | ⟨m,n,u,v,e,f,r,s⟩ | ⟨m,n,u,e,f,r⟩
  · exact False.elim ((by decide : (3 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (3 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (3 : Nat) ≠ 2) (num_inj.mp (pair_inj e).1))
  · obtain ⟨rfl,rfl⟩ := binary (k := 3) e
    exact ⟨_,_,f,r,s⟩
  · exact False.elim ((by decide : (3 : Nat) ≠ 4) (num_inj.mp (pair_inj e).1))

theorem pullAll {w : M} (hw : Fresh.Shift x t (allS i a) w) :
    ∃ u, w = allS i u ∧ ((i = x ∧ u = a) ∨ (i ≠ x ∧ Fresh.Shift x t a u)) := by
  rcases hw.view.2.2.2 with ⟨m,n,u,v,hm,hn,⟨e,f⟩|⟨e,f⟩⟩ |
    ⟨m,u,e,f,r⟩ | ⟨m,n,u,v,e,f,r,s⟩ | ⟨m,n,u,e,f,r⟩
  · exact False.elim ((by decide : (4 : Nat) ≠ 0) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (4 : Nat) ≠ 1) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (4 : Nat) ≠ 2) (num_inj.mp (pair_inj e).1))
  · exact False.elim ((by decide : (4 : Nat) ≠ 3) (num_inj.mp (pair_inj e).1))
  · have ⟨em,en⟩ := binary (k := 4) e
    subst m n
    exact ⟨_,f,r⟩

theorem pullEx {w : M} (ne : i ≠ x) (hw : Fresh.Shift x t (exS i a) w) :
    ∃ u, w = exS i u ∧ Fresh.Shift x t a u := by
  obtain ⟨v,hv,hAll⟩ := Change.pullNeg (a := allS i (negS a)) hw
  obtain ⟨z,hz,hBody⟩ := Change.pullAll (i := i) (a := negS a) hAll
  rcases hBody with ⟨e,_⟩|⟨_,hNeg⟩
  · exact (ne e).elim
  obtain ⟨u,hu,hShift⟩ := Change.pullNeg (a := a) hNeg
  refine ⟨u,?_,hShift⟩
  rw [hv,hz,hu]
  rfl

theorem pullConj {w : M} (hw : Fresh.Shift x t (andS a c) w) :
    ∃ u v, w = andS u v ∧ Fresh.Shift x t a u ∧ Fresh.Shift x t c v := by
  obtain ⟨p,hp,hImp⟩ := Change.pullNeg (a := impS a (negS c)) hw
  obtain ⟨u,q,hq,hLeft,hNeg⟩ := Change.pullImp (a := a) (c := negS c) hImp
  obtain ⟨v,hv,hRight⟩ := Change.pullNeg (a := c) hNeg
  refine ⟨u,v,?_,hLeft,hRight⟩
  rw [hp,hq,hv]
  rfl

theorem Result.neg (h : Result x t a b) :
    Result x t (negS a) (negS b) := by
  intro w hw
  obtain ⟨u,rfl,r⟩ := pullNeg hw
  rw [h u r]

theorem Result.imp (g : Result x t a b) (h : Result x t c d) :
    Result x t (impS a c) (impS b d) := by
  intro w hw
  obtain ⟨u,v,rfl,r,s⟩ := pullImp hw
  rw [g u r,h v s]

theorem Result.all (g : i ≠ x) (h : Result x t a b) :
    Result x t (allS i a) (allS i b) := by
  intro w hw
  obtain ⟨u,rfl,r⟩ := pullAll hw
  rcases r with ⟨e,_⟩|⟨_,r⟩
  · exact (g e).elim
  rw [h u r]

theorem Result.same (h : i ≠ x → Result x t a a) :
    Result x t (allS i a) (allS i a) := by
  intro w hw
  obtain ⟨u,rfl,r⟩ := pullAll hw
  rcases r with ⟨_,rfl⟩|⟨g,r⟩
  · rfl
  rw [h g u r]

theorem Result.conj (g : Result x t a b) (h : Result x t c d) :
    Result x t (andS a c) (andS b d) := (g.imp h.neg).neg

theorem Result.ex (g : i ≠ x) (h : Result x t a b) :
    Result x t (exS i a) (exS i b) := (Result.all g h.neg).neg

theorem Result.disj (g : Result x t a b) (h : Result x t c d) :
    Result x t (orS a c) (orS b d) := g.neg.imp h

theorem Result.equiv (g : Result x t a b) (h : Result x t c d) :
    Result x t (iffS a c) (iffS b d) := (g.imp h).conj (h.imp g)

private theorem unchanged (e : a ≠ x) : Source.Change x t a a := .inr ⟨e,rfl⟩

theorem Result.testAt (moved : Source.Change x t i j)
    (p : a ≠ x) (q : b ≠ x) (r : c ≠ x) (s : d ≠ x) :
    Result x t (test i a b c d) (test j a b c d) := by
  have ha := unchanged (t := t) p
  have hb := unchanged (t := t) q
  have hc := unchanged (t := t) r
  have hd := unchanged (t := t) s
  have start := Result.ex q ((Result.mem hb ha).conj
    (Result.all r (Result.mem hc hb).neg))
  have suc := (Result.mem hd hc).equiv ((Result.mem hd hb).disj (Result.eqF hd hb))
  have step := Result.all q ((Result.mem hb ha).imp
    (Result.ex r ((Result.mem hc ha).conj (Result.all s suc))))
  exact Result.all p ((start.conj step).imp (Result.mem moved ha))

theorem Result.natural (moved : Source.Change x t i j) (h : lt x a) :
    Result x t (Translate.Graph.natZ i a) (Translate.Graph.natZ j a) := by
  have b := lt_trans h (lt_succ_self _)
  have c := lt_trans b (lt_succ_self _)
  have d := lt_trans c (lt_succ_self _)
  exact Result.testAt moved (Ne.symm (diff h)) (Ne.symm (diff b)) (Ne.symm (diff c))
    (Ne.symm (diff d))

theorem Result.source (h : lt x a) :
    Result x t (Translate.Graph.natZ x a) (Translate.Graph.natZ t a) :=
  Result.natural (.inl ⟨rfl,rfl⟩) h

/-- A fixed template is unchanged when every free standard index
differs from the shifted name. The name itself can be nonstandard. -/
theorem Result.frozen (u : Fm) (h : ∀ n, u.free n = true → num n ≠ x) :
    Result x t (num u.code) (num u.code) := by
  induction u with
  | eq i j =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Result.eqF (unchanged (h i (by simp [Fm.free]))) (unchanged (h j (by simp [Fm.free])))
  | mem i j =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact Result.mem (unchanged (h i (by simp [Fm.free]))) (unchanged (h j (by simp [Fm.free])))
  | neg u ih =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact (ih h).neg
  | imp u v g k =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    exact (g (fun n f => h n (by simp [Fm.free,f]))).imp
      (k (fun n f => h n (by simp [Fm.free,f])))
  | all i u ih =>
    simp only [Fm.code,B.node,encList,id_eq,numCons]
    apply Result.same (x := x) (t := t) (i := num i) (a := num u.code)
    intro hi
    apply ih
    intro n hn
    by_cases e : n = i
    · subst n
      exact hi
    · exact h n (by simp [Fm.free,e,hn])

theorem Result.localize (moved : Source.Change x t i j) (h : num 0 ≠ x) :
    Result x t (localized i) (localized j) := by
  have keep : Result x t core core := by
    apply Result.frozen (B.ArithGraph.natural (m := 1) 0).body
    intro n hn
    by_cases e : n = 0
    · subst n
      exact h
    have e' := (B.ArithGraph.natural (m := 1) 0).bounded n (by omega)
    rw [e'] at hn
    contradiction
  exact Result.ex h ((Result.eqF (unchanged h) moved).conj keep)

theorem Result.localAt (h : num 0 ≠ x) :
    Result x t (localized x) (localized t) :=
  Result.localize (.inl ⟨rfl,rfl⟩) h

#check Result.source
#check Result.localAt
#print axioms Result.frozen
end LTF.B.FromTape.Change
