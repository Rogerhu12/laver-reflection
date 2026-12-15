import LTF.GROWTH.Execution

/-! Uniqueness of the output by internal induction on the common
part of two records. Each record may use its own radix. -/
namespace LTF.GROWTH.Execution
open LTF.A.Model
open LTF.E.Coded.PAQuery (Digit)
variable {M : Type} [Ops M] [IsPA M]
  {R n b D u C v F e x t s c d z w i o r j h y : M}

def Agree (R u C v F i : M) :=
  (∃ a, pc R u C i a ∧ pc R v F i a) ∧
    ∀ a, lt a R → ∃ l, reg R u C i a l ∧ reg R v F i a l

private theorem start (a : initial R u C x) (b : initial R v F x) :
    Agree R u C v F (num 0) := by
  refine ⟨⟨_,a.1,b.1⟩,?_⟩
  intro m hm
  rcases zero_le m with pos|eq
  · exact ⟨_,a.2.2 m hm pos,b.2.2 m hm pos⟩
  · rw [← eq]
    exact ⟨_,a.2.1,b.2.1⟩

theorem Agree.pcEq (a : Agree R u C v F i)
    (l : pc R u C i z) (r : pc R v F i w) : z = w := by
  obtain ⟨k,h,g⟩ := a.1
  exact (Digit.unique l h).trans (Digit.unique g r)

theorem Agree.regEq (a : Agree R u C v F i) (k : lt r R)
    (l : reg R u C i r z) (rr : reg R v F i r w) : z = w := by
  obtain ⟨k,h,g⟩ := a.2 r k
  exact (Digit.unique l h).trans (Digit.unique g rr)

/-- For the same opcode and old value, the next address and new value
must agree. In the positive branch, predecessor uniqueness is essential. -/
private theorem sameAction (a : action R u C i o r j h y)
    (b : action R v F i o r j h y) :
    (∃ l, pc R u C (S i) l ∧ pc R v F (S i) l) ∧
      ∃ m, reg R u C (S i) r m ∧ reg R v F (S i) r m := by
  rcases a with ⟨rfl,pa,da⟩|⟨rfl,a⟩
  · have neq : (num 1 : M) ≠ num 2 := by simp [num_inj]
    obtain ⟨_,pb,db⟩ := b.resolve_right (fun bad => neq bad.1)
    exact ⟨⟨_,pa,pb⟩,_,da,db⟩
  · have neq : (num 2 : M) ≠ num 1 := by simp [num_inj]
    have more := (b.resolve_left (fun bad => neq bad.1)).2
    rcases a with ⟨rfl,pa,da⟩ | ⟨a,ha,ea,pa,da⟩
    · obtain ⟨_,pb,db⟩ := more.resolve_right (by
        rintro ⟨k,hk,_⟩
        exact not_lt_zero k hk)
      exact ⟨⟨_,pa,pb⟩,_,da,db⟩
    · obtain ⟨k,_,eb,pb,db⟩ := more.resolve_left (fun bad => not_lt_zero a (bad.1 ▸ ha))
      have eq := succ_inj (ea.symm.trans eb)
      subst k
      exact ⟨⟨_,pa,pb⟩,_,da,db⟩

theorem advance (agree : Agree R u C v F i)
    (a : step R n b D u C i) (g : step R n b D v F i) :
    Agree R u C v F (S i) := by
  obtain ⟨p,_,pa,o,_,r,hr,j,_,h,_,wa,keep,y,_,ya,change⟩ := a
  obtain ⟨p',_,pg,o',_,r',_,j',_,h',_,wg,stay,y',_,yg,move⟩ := g
  have same := agree.pcEq pa pg
  subst p'
  obtain ⟨a₀,a₁,a₂,a₃⟩ := wa
  obtain ⟨g₀,g₁,g₂,g₃⟩ := wg
  have sameO := Digit.unique a₀ g₀
  have sameR := Digit.unique a₁ g₁
  have sameJ := Digit.unique a₂ g₂
  have sameH := Digit.unique a₃ g₃
  subst o' r' j' h'
  have sameY := agree.regEq hr ya yg
  subst y'
  obtain ⟨nextPC,new⟩ := sameAction change move
  refine ⟨nextPC,?_⟩
  intro a ha
  by_cases e : a = r
  · subst a
    exact new
  obtain ⟨l,_,rl,sl⟩ := keep a ha e
  obtain ⟨m,_,rm,sm⟩ := stay a ha e
  have em := agree.regEq ha rl rm
  subst m
  exact ⟨l,sl,sm⟩

private theorem notBoth (agree : Agree R u C v F i)
    (a : finish R n b D u C i z) (g : step R n b D v F i) : False := by
  obtain ⟨p,_,pa,halt,_⟩ := a
  obtain ⟨p',_,pg,o,_,_,_,_,_,_,_,words,_,_,_,_,act⟩ := g
  have same := agree.pcEq pa pg
  subst p'
  have op := Digit.unique halt words.1
  subst o
  rcases act with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [num_inj] at e

private theorem common
    (a : history c R n b D x z t u C) (g : history d R n b D x w s v F)
    (i : M) : le i t → le i s → Agree R u C v F i := by
  let P (i : M) := le i t → le i s → Agree R u C v F i
  have defP : Definable P := by
    unfold P le Agree pc reg Digit S
    definable
  apply induction_on (P := P) i defP
  · exact fun _ _ => start a.2.2.2.1 g.2.2.2.1
  intro j old ht hs
  have jt := lt_of_lt_of_le (lt_succ_self j) ht
  have js := lt_of_lt_of_le (lt_succ_self j) hs
  exact advance (old (le_of_lt jt) (le_of_lt js)) (a.2.2.2.2.1 j jt) (g.2.2.2.2.1 j js)

theorem sameHalt
    (a : history c R n b D x z t u C) (g : history d R n b D x w s v F) : t = s := by
  rcases lt_trichotomy t s with left | eq | right
  · exact (notBoth (common a g t (le_refl _) (le_of_lt left)) a.2.2.2.2.2
      (g.2.2.2.2.1 t left)).elim
  · exact eq
  · exact (notBoth (common g a s (le_refl _) (le_of_lt right)) g.2.2.2.2.2
      (a.2.2.2.2.1 s right)).elim

theorem deterministic (a : Run e x c z) (g : Run e x d w) : z = w := by
  obtain ⟨R,_,n,_,b,_,D,_,head,t,_,u,_,C,_,aa⟩ := a
  obtain ⟨R',_,n',_,b',_,D',_,other,s,_,v,_,F,_,gg⟩ := g
  obtain ⟨r0,tail⟩ := pair_inj (head.1.symm.trans other.1)
  obtain ⟨r1,tail'⟩ := pair_inj tail
  obtain ⟨r2,r3⟩ := pair_inj tail'
  subst R' n' b' D'
  have eq := sameHalt aa gg
  subst s
  obtain ⟨_,_,_,_,da⟩ := aa.2.2.2.2.2
  obtain ⟨_,_,_,_,dg⟩ := gg.2.2.2.2.2
  exact (common aa gg t (le_refl _) (le_refl _)).regEq head.2.1 da dg

theorem literal_unique (a : sat (ext z (ext c (ext x (ext e Fin.elim0)))) Machine.verifier.toForm)
    (g : sat (ext w (ext d (ext x (ext e Fin.elim0)))) Machine.verifier.toForm) : z = w :=
  deterministic ((checked ..).mp a) ((checked ..).mp g)

#print axioms sameHalt
#print axioms literal_unique
end LTF.GROWTH.Execution
