import LTF.H6.Completion
import LTF.H6.Join

/-! Consistency by induction on the code of the asserted leaf. Two
opposite decisions of a universal force opposite answers at exactly the
same update. The smaller body admits a Boolean completion by induction.
Combining masks is safe even when the source challenge bounds differ. -/
namespace LTF.H6.Free
open LTF.A.Model
open Choice (Choices)
open Diagonal (atom)
variable {M : Type} [Ops M] {D : M → Prop} {W : Choices M}
variable {b k p s u v c e a d n t : M} {P : Prop}

def Includes (p s a d : M) :=
  (∀ c e, mark p c e → mark a c e) ∧ (∀ c e, mark s c e → mark d c e)

theorem Compatible.pull (h : Compatible a d n e t) (f : Includes p s a d) :
    Compatible p s n e t :=
  ⟨h.1,fun c l => ⟨fun z => (h.2 c l).1 (f.1 c e z),
    fun z => (h.2 c l).2 (f.2 c e z)⟩⟩

theorem Forces.mono (h : Forces p s c e P) (f : Includes p s a d) : Forces a d c e P :=
  fun _ y => h _ (y.pull f)

theorem Mask.leaf (f : Mask D W b p s) (c e : M) (h : mark p c e ∨ mark s c e) :
    Leaf c := (f c e h).1

variable [IsPA M]

theorem weakenBound (f : Mask D W b p s) (l : le k b) : Mask D W k p s := by
  intro c e h
  obtain ⟨leaf,atoms,bind⟩ := f c e h
  refine ⟨leaf,atoms,?_⟩
  intro i y eq
  exact ⟨fun yes x hx => (bind i y eq).1 yes x
    (hx.imp_left (fun g => lt_of_lt_of_le g l)),(bind i y eq).2⟩

private theorem joinAssertions (ha : mark a c e ↔ mark p c e ∨ mark u c e)
    (hd : mark d c e ↔ mark s c e ∨ mark v c e)
    (l : mark p c e ∨ mark s c e → Asserts p s c e P)
    (r : mark u c e ∨ mark v c e → Asserts u v c e P) :
    Asserts a d c e P := by
  constructor
  · intro yes
    exact (ha.mp yes).elim (fun m => (l (.inl m)).1 m) (fun m => (r (.inl m)).1 m)
  · intro no
    exact (hd.mp no).elim (fun m => (l (.inr m)).2 m) (fun m => (r (.inr m)).2 m)

theorem merge (f : Mask D W b p s) (g : Mask D W b u v) :
    ∃ a d, Mask D W b a d ∧ Includes p s a d ∧ Includes u v a d := by
  obtain ⟨a,ha⟩ := Join.combine p u
  obtain ⟨d,hd⟩ := Join.combine s v
  have l : Includes p s a d :=
    ⟨fun _ _ h => (ha ..).mpr (.inl h),fun _ _ h => (hd ..).mpr (.inl h)⟩
  have r : Includes u v a d :=
    ⟨fun _ _ h => (ha ..).mpr (.inr h),fun _ _ h => (hd ..).mpr (.inr h)⟩
  refine ⟨a,d,?_,l,r⟩
  intro c e own
  refine ⟨?_,?_,?_⟩
  · rcases own with yes | no
    · exact ((ha c e).mp yes).elim (fun z => f.leaf c e (.inl z)) (fun z => g.leaf c e (.inl z))
    · exact ((hd c e).mp no).elim (fun z => f.leaf c e (.inr z)) (fun z => g.leaf c e (.inr z))
  · intro i j x y hx hy
    constructor
    · intro eq
      exact joinAssertions (ha c e) (hd c e)
        (fun h => ((f c e h).2.1 i j x y hx hy).1 eq)
        (fun h => ((g c e h).2.1 i j x y hx hy).1 eq)
    · intro eq
      exact joinAssertions (ha c e) (hd c e)
        (fun h => ((f c e h).2.1 i j x y hx hy).2 eq)
        (fun h => ((g c e h).2.1 i j x y hx hy).2 eq)
  · intro i y eq
    constructor
    · intro yes x hx dx
      rcases (ha c e).mp yes with m|m
      · obtain ⟨z,n,t⟩ := ((f c e (.inl m)).2.2 i y eq).1 m x hx dx
        exact ⟨z,n,t.mono l⟩
      · obtain ⟨z,n,t⟩ := ((g c e (.inl m)).2.2 i y eq).1 m x hx dx
        exact ⟨z,n,t.mono r⟩
    · intro no
      rcases (hd c e).mp no with m|m
      · obtain ⟨x,dx,hx,z,n,t⟩ := ((f c e (.inr m)).2.2 i y eq).2 m
        exact ⟨x,dx,hx,z,n,t.mono l⟩
      · obtain ⟨x,dx,hx,z,n,t⟩ := ((g c e (.inr m)).2.2 i y eq).2 m
        exact ⟨x,dx,hx,z,n,t.mono r⟩

theorem separate (f : Mask D W b p s) (c : M) :
    ∀ e, mark p c e → ¬ mark s c e := by
  let R := fun z => ∀ e, mark p z e → ¬ mark s z e
  have dp : Definable R := by
    unfold R mark bit pair S
    definable
  apply strong_induction_on c dp
  intro z ih e pos neg
  obtain ⟨⟨i,y,kind⟩,atms,bind⟩ := f z e (.inl pos)
  rcases kind with rfl | rfl | rfl
  · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨w,hw⟩ := Diagonal.existsLookup e y
    have law := (atms i y x w hx hw).1 rfl
    exact law.2 neg (law.1 pos)
  · obtain ⟨x,hx⟩ := Diagonal.existsLookup e i
    obtain ⟨w,hw⟩ := Diagonal.existsLookup e y
    have law := (atms i y x w hx hw).2 rfl
    exact law.2 neg (law.1 pos)
  · obtain ⟨x,dx,hx,w,n,bad⟩ := (bind i y rfl).2 neg
    obtain ⟨w',n',good⟩ := (bind i y rfl).1 pos x (.inr hx) dx
    obtain rfl := Choice.nextUnique n n'
    obtain ⟨t,ok⟩ := completeCut p s (S y) w (fun a => f.leaf a w)
      (fun a l => ih a (lt_of_le_of_lt (lt_succ.mp l) (Choice.rightSmall 4 i y)) w)
    exact (bad t ok).mp ((good t ok).mpr trivial)

theorem complete (f : Mask D W b p s) (n e : M) : ∃ t, Compatible p s n e t :=
  completeCut p s n e (fun a => f.leaf a e) (fun a _ => separate f a e)

theorem extend (f : Mask D W b p s) (h : Compatible p s n e t) (m : M) :
    ∃ u, Compatible p s m e u ∧ ∀ c, lt c n → (bit t c ↔ bit u c) :=
  extendCut h m (fun a => f.leaf a e) (fun a _ => separate f a e)

theorem coherent (f : Mask D W b p s) (g : Mask D W k u v) (c e : M) :
    mark p c e → ¬ mark v c e := by
  obtain ⟨a,d,h,l,r⟩ := merge (weakenBound f (zero_le _)) (weakenBound g (zero_le _))
  exact fun m t => separate h c e (l.1 c e m) (r.2 c e t)

theorem forcePos (f : Mask D W b p s) (l : Leaf c) (h : Forces p s c e True) :
    mark p c e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,k⟩ := complete f c e
  have law : Legal p s c e t False := leafLegal l no (fun _ => id)
  obtain ⟨u,hc,_,bitAt⟩ := advance k law
  exact bitAt.mp ((h u hc).mpr trivial)

theorem forceNeg (f : Mask D W b p s) (l : Leaf c) (h : Forces p s c e False) :
    mark s c e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t,k⟩ := complete f c e
  have law : Legal p s c e t True := leafLegal l (fun _ => trivial) (fun m => (no m).elim)
  obtain ⟨u,hc,_,bitAt⟩ := advance k law
  exact (h u hc).mp (bitAt.mpr trivial)

theorem exclude (h : Positive D W c e) (k : Negative D W c e) : False := by
  obtain ⟨p,s,f,fp⟩ := h (num 0)
  obtain ⟨u,v,g,gp⟩ := k (num 0)
  obtain ⟨x,y,m,l,r⟩ := merge f g
  obtain ⟨t,ok⟩ := complete m (S c) e
  exact ((gp.mono r) t ok).mp (((fp.mono l) t ok).mpr trivial)

theorem mpAt (h : Positive D W a e) (k : Positive D W (atom 3 a c) e) :
    Positive D W c e := by
  intro b
  obtain ⟨p,s,f,fp⟩ := h b
  obtain ⟨u,v,g,gp⟩ := k b
  obtain ⟨x,y,m,l,r⟩ := merge f g
  refine ⟨x,y,m,fun t ok => iff_of_true ?_ trivial⟩
  obtain ⟨z,comp,keep⟩ := extend m ok (S (atom 3 a c))
  have bound := lt_succ_self (atom 3 a c)
  have imp := (comp.imp bound).mp (((gp.mono r) z comp).mpr trivial)
  have low := lt_trans (Choice.leftSmall 3 a c) bound
  exact (keep c (lt_succ_self _)).mpr (imp (((fp.mono l) z (comp.atCode low)).mpr trivial))

theorem mp (h : Valid D W a) (k : Valid D W (atom 3 a c)) : Valid D W c :=
  fun e he => mpAt (h e he) (k e he)

#print axioms merge
#print axioms separate
#print axioms complete
#print axioms extend
#print axioms coherent
#print axioms forcePos
#print axioms forceNeg
#print axioms mp
end LTF.H6.Free