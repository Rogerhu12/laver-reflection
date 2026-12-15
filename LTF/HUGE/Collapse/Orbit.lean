import LTF.HUGE.Collapse.Family

/-! The critical sequence starts at the proper initial segment d.
Its value at the successor of i is the old sequence value at i. This
is a single graph even when the final index is externally nonstandard. -/
namespace LTF.HUGE.Standard.Collapse
open LTF.G LTF.CHOICE
variable {X : Type} {r : X → X → Prop}
  {I U k t a b c d e f i j u v x y z : X}

variable {n w K D o l M g : X}

def Shifted (r : X → X → Prop) (K o d i y : X) :=
  (i = o ∧ y = d) ∨ ∃ j, Next r j i ∧ Reads r K j y

theorem shiftDef : D2 r (Shifted r K o d) := by
  intro Γ sc i y u v
  unfold Shifted
  apply TypedPure.either (.both (.eq u (par o)) (.eq v (par d)))
  apply TypedPure.ex
  exact .both (pNext .top (.wk u)) (.reads (par K) .top (.wk v))

theorem Shifted.first (v : Shifted r K o d o y) (h : EmptyAt r o) : y = d := by
  rcases v with w|⟨j,hj,_⟩
  · exact w.2
  exact False.elim (h j (stepMem hj))

theorem Shifted.next (v : Shifted r K o d i y) (h : EmptyAt r o) (Z : Kit r)
    (s : Next r j i) : Reads r K j y := by
  rcases v with ⟨e,_⟩|⟨a,u,w⟩
  · exact False.elim (h j (e ▸ stepMem s))
  exact cancelNext Z u s ▸ w

namespace Chain
variable (A : Chain r n w K k t D o)
include A

theorem orbit (p : Next r b n) (h : Reads r K b l) (dl : r d l) :
    ∃ f, MapsTo r f b l ∧ ∀ i y, Reads r f i y → Shifted r K o d i y := by
  apply A.Z.select b l shiftDef
  intro i m
  have idom := A.extend (A.ordN.1 b (stepMem p) i m)
  rcases A.peel idom with e|⟨j,z,s⟩
  · exact ⟨d,dl,.inl ⟨e,rfl⟩⟩
  have jb := (A.ordN.down (stepMem p)).1 i m j z
  obtain ⟨y,v,_⟩ := A.card j (A.ordD.1 i idom j z)
  exact ⟨y,A.strict v h jb,.inr ⟨j,s,v⟩⟩

theorem moves (points : Points r K n x) (tr : Traces r K n x)
    (E : Curve r x t l g) (move : ∀ i, r i l → ∀ y, Reads r g i y → Reads r e i y)
    (jn : r j n) (s : Next r i j) (u : Reads r K i a) (v : Reads r K j b) :
    Reads r e a b := by
  have h := A.ordN.1 j jn i (stepMem s)
  obtain ⟨j',a',b',s',u',v',p⟩ := tr i h
  have ej := A.Z.nextEq s' s
  subst j'
  have ea := A.same u' u
  have eb := A.same v' v
  subst a' b'
  obtain ⟨f,C⟩ := curve (A.info u).1 (A.info v).1 p
  obtain ⟨al,ab⟩ := E.hit A.Z (points j jn b v) (A.below jn v) C
  exact move a al b ab

theorem critical (s : Next r a b) (p : Next r b n) (h : Reads r K b l)
    (points : Points r K n x) (tr : Traces r K n x) (dk : r d k) (cut : Cut r k x d)
    (E : Curve r x t l g) (move : ∀ i, r i l → ∀ y, Reads r g i y → Reads r e i y)
    (maps : MapsTo r e M u) : Critical r e l a := by
  have ob : r o b := by
    rcases (p o).mp A.zeroIndex with m|m
    · exact m
    exact False.elim (A.zero a (m.symm ▸ stepMem s))
  have ko := (A.info A.first).1
  obtain ⟨dl,gd,fix⟩ := E.fixed A.Z ko A.kt (points o A.zeroIndex k A.first) cut dk
  have ed := move d dl k gd
  obtain ⟨f,m,w⟩ := A.orbit p h dl
  obtain ⟨q,qf,_⟩ := read m ob
  have eq := (w o q qf).first A.zero
  subst q
  refine ⟨b,f,s,m,⟨o,d,A.zero,qf,ko.down dk,?_,?_⟩,?_⟩
  · intro bad
    have eq := unique maps ed bad
    exact A.Z.ir d (eq ▸ dk)
  · exact fun i l => move i (E.dom.1 d dl i l) i (fix i l)
  intro i ia
  have ib := (s i).mpr (.inl ia)
  have inn := A.ordN.1 b (stepMem p) i ib
  obtain ⟨j,z⟩ := A.Z.next i
  have jb := (s j).mpr (or_comm.mp (stepLe A.Z z ((A.ordN.down (stepMem p)).down (stepMem s)) ia))
  obtain ⟨y,fy,_⟩ := read m ib
  obtain ⟨v,fv,_⟩ := read m jb
  have kv := (w j v fv).next A.zero A.Z z
  refine ⟨j,y,v,z,fy,fv,?_⟩
  rcases w i y fy with ⟨hi,hy⟩|⟨i',z',ky⟩
  · subst i y
    have ev := A.same kv A.first
    exact ev.symm ▸ ed
  exact A.moves points tr E move inn z' ky kv

end Chain
#print axioms Chain.critical
end LTF.HUGE.Standard.Collapse
