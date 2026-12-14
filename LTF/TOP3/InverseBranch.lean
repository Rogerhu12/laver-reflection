import LTF.TOP3.InverseNumeral

/-! T3-R. Follow a common output backwards through the first occurrence
of the threshold in the inequality of the period test. At the power
node the source term cannot be a variable replaced by a numeral. -/
namespace LTF.TOP3.High.Inverse
open LTF.A.Model LTF.A.Model.Inst
variable {M : Type} [Ops M] [IsPA M] {a s t k x z u v w d : M}

def Joint (s t d : M) (n : Nat) (x z : M) :=
  ∃ y, Has s (num n) x d y ∧ Has t (num n) z d y

private theorem onNode {i k l r j : Nat} :
    Two s k l r j (node i u v) d z ↔ i = k ∧ ∃ x y, z = node k x y ∧
    Has s (num l) u d x ∧ Has s (num r) v (add d (num j)) y := by
  constructor
  · rintro ⟨u',v',x,y,e,b⟩
    obtain ⟨rfl,rfl,rfl⟩ := node_inj e
    exact ⟨rfl,x,y,b⟩
  · rintro ⟨rfl,x,y,b⟩
    exact ⟨u,v,x,y,rfl,b⟩

private theorem bdRule (f : Inst.Valid a s) (h : Has s (num 2) x d z) :
    BS s x d z := by
  have g := f _ _ _ _ h
  simp [Step,num_inj] at g
  exact g

private theorem notPower (f : Inst.Valid a s)
    (h : Has s (num 0) x d (node 5 u v)) : False := by
  have g := f _ _ _ _ h
  simp [Step,num_inj,NS,node_eq] at g

private theorem powerBack (f : Inst.Valid a s)
    (h : Has s (num 1) x d (node 5 u v)) :
    ∃ z, lt z x ∧ Has s (num 1) z d v := by
  rcases termRule f h with ⟨l,rfl,⟨_,e⟩|⟨_,j,_,_,r⟩⟩ |
    ⟨rfl,e⟩ | ⟨_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨l,j,a',b',rfl,e,_,q⟩
  · cases (node_inj e).1
  · exact (notPower f r).elim
  · cases (node_inj e).1
  · cases (node_inj e).1
  · cases (node_inj e).1
  · cases (node_inj e).1
  obtain ⟨_,_,rfl⟩ := node_inj e
  rw [add_zero] at q
  exact ⟨_,node_right ..,q⟩

variable {b : M}

theorem throughPower (f : Inst.Valid b s) (g : Inst.Valid a t)
    (h : Joint s t d 1 (node 5 u v) z) :
    ∃ x, lt x z ∧ Joint s t d 1 v x := by
  obtain ⟨y,p,q⟩ := h
  have r := termRule f p
  simp [TS,onNode,node_eq] at r
  obtain ⟨l,j,rfl,_,k⟩ := r
  obtain ⟨x,hx,t'⟩ := powerBack g q
  exact ⟨x,hx,j,k,t'⟩

theorem throughLess (f : Inst.Valid b s) (g : Inst.Valid a t)
    (h : Joint s t d 2 (node 7 u v) z) :
    ∃ x, lt x z ∧ Joint s t d 1 v x := by
  obtain ⟨y,p,q⟩ := h
  have r := bdRule f p
  simp [BS,onNode,node_eq] at r
  obtain ⟨l,j,rfl,_,k⟩ := r
  rcases bdRule g q with ⟨rfl,e⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨a',x,b',c',rfl,e,_,m⟩ | ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩
  all_goals try (cases (node_inj e).1 <;> done)
  obtain ⟨_,_,rfl⟩ := node_inj e
  rw [add_zero] at m
  exact ⟨x,node_right ..,_,k,m⟩

theorem throughImp (f : Inst.Valid b s) (g : Inst.Valid a t)
    (h : Joint s t d 2 (node 8 u v) z) :
    ∃ x, lt x z ∧ Joint s t d 2 u x := by
  obtain ⟨y,p,q⟩ := h
  have r := bdRule f p
  simp [BS,onNode,node_eq] at r
  obtain ⟨l,j,rfl,k,_⟩ := r
  rcases bdRule g q with ⟨rfl,e⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨x,a',b',c',rfl,e,m,_⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩
  all_goals try (cases (node_inj e).1 <;> done)
  obtain ⟨_,rfl,_⟩ := node_inj e
  exact ⟨x,node_left ..,_,k,m⟩

theorem throughConj (f : Inst.Valid b s) (g : Inst.Valid a t)
    (h : Joint s t d 2 (node 9 u v) z) :
    (∃ x, lt x z ∧ Joint s t d 2 u x) ∧
    (∃ x, lt x z ∧ Joint s t d 2 v x) := by
  obtain ⟨y,p,q⟩ := h
  have r := bdRule f p
  simp [BS,onNode,node_eq] at r
  obtain ⟨l,j,rfl,k,k'⟩ := r
  rcases bdRule g q with ⟨rfl,e⟩ | ⟨_,_,_,_,_,e,_⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩ | ⟨x,a',b',c',rfl,e,m,m'⟩ |
    ⟨_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,e,_⟩
  all_goals try (cases (node_inj e).1 <;> done)
  obtain ⟨_,rfl,rfl⟩ := node_inj e
  rw [add_zero] at m'
  exact ⟨⟨x,node_left ..,_,k,m⟩,⟨a',node_right ..,_,k',m'⟩⟩

theorem atSlot (f : Inst.Valid (pair k (num 0)) s) (g : Inst.Valid a t)
    (h : Joint s t d 1 (node 0 d (num 0)) z) : le k (add z a) := by
  obtain ⟨y,p,q⟩ := h
  rcases termRule f p with ⟨l,id,⟨lt',_⟩|⟨j,m,e,read,b⟩⟩ |
    ⟨id,_⟩ | ⟨_,_,id,_⟩ | ⟨_,_,_,_,id,_⟩ |
    ⟨_,_,_,_,id,_⟩ | ⟨_,_,_,_,id,_⟩
  all_goals try (cases (node_inj id).1 <;> done)
  · have he : d = l := (node_inj id).2.1
    rw [he] at lt'
    exact (lt_irrefl l lt').elim
  have he : d = l := (node_inj id).2.1
  have j0 : j = num 0 :=
    add_left_cancel (e.symm.trans (he.symm.trans (add_zero _).symm))
  subst j
  have mk : m = k := gets_unique read (gets_first ..)
  subst m
  exact numberBound f g b q

#print axioms throughPower
#print axioms throughConj
#print axioms atSlot
end LTF.TOP3.High.Inverse
