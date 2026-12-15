import LTF.TOPBACK.Path
import LTF.TOPBACK.Graph
import LTF.TOP3.CriticalTest

/-! A moving lower bound is needed only for the externally specified
number of steps. The map need not preserve one invariant band through
all the natural objects of the set structure. -/
namespace LTF.TOPBACK
open LTF.A.Model
open LTF.B.ArithGraph (Entry Pair InOmega)
open LTF.TOP3
variable {M X : Type} [Ops M]

open LTF.TOP3.Critical (Through Step First Adjoin)

structure Orbit (A : Presentation M X) (m : M) (l e a : X) (band : M → X → Prop) : Prop where
  defined : Definable₂ (fun i x => band i (A.read x))
  first : First A.mem l e a
  start : band (num 0) a
  next : ∀ i, lt i m → ∀ x, band i x → ∃ y, A.mem y l ∧ Entry A.mem e x y ∧ band (S i) y

namespace Presentation
variable (A : Presentation M X) {l e a z K : X} {m t i j b : M} {band : M → X → Prop}

def Prefix (l e a z : X) (band : M → X → Prop) (i b : M) :=
  let I := A.read b
  G.Closed A.mem I ∧ ¬ A.mem I I ∧
  ∃ f x, Through A.mem I l f ∧ Entry A.mem f z a ∧ Entry A.mem f I x ∧
    band i x ∧ ∀ y, A.mem y I → Step A.mem f e y

theorem prefixDef (l e a z : X) (dp : Definable₂ (fun i x => band i (A.read x))) :
    Definable₂ (A.Prefix l e a z band) := by
  obtain ⟨a',rfl⟩ := A.onto a
  obtain ⟨z',rfl⟩ := A.onto z
  unfold Definable₂ Prefix
  simp only [A.allNames,A.someName]
  repeat' first
    | apply app₁ A.closedDef
    | apply app₂ (A.throughDef l)
    | apply app₂ (A.stepDef e)
    | apply A.ternary A.entryDef
    | apply app₂ A.edgeDef
    | apply app₂ dp
    | apply dp_all
    | apply dp_ex
    | apply dp_imp
    | apply dp_not
    | apply dp_and
    | apply dt_var
    | apply dt_const

variable {A : Presentation M X}

theorem Prefix.extend (put : Adjoin A.mem) (empty : ∀ x, ¬ A.mem x z)
    (O : Orbit A m l e a band) (low : lt i m)
    (h : A.Prefix l e a z band i b) (s : B.IsSucc A.mem (A.read b) (A.read j)) :
    A.Prefix l e a z band (S i) j := by
  have prev := (s _).mpr (Or.inr rfl)
  have closed : G.Closed A.mem (A.read j) := by
    intro x hx y hy
    rcases (s x).mp hx with p | rfl
    · exact (s _).mpr (Or.inl (h.1 x p y hy))
    exact (s _).mpr (Or.inl hy)
  have fresh : ¬ A.mem (A.read j) (A.read j) := by
    intro bad
    rcases (s _).mp bad with q | q
    · exact h.2.1 (h.1 _ q _ prev)
    rw [q] at prev
    exact h.2.1 prev
  obtain ⟨f,x,fn,start,last,bx,steps⟩ := h.2.2
  obtain ⟨y,hy,edge,by'⟩ := O.next i low x bx
  obtain ⟨g,ng,add,old⟩ := Critical.append put empty fn s fresh hy
  refine ⟨closed,fresh,g,y,ng,old _ _ start,add,by',?_⟩
  intro d hd
  rcases (s d).mp hd with q | rfl
  · obtain ⟨u,v,w,sv,p,q,r⟩ := steps d q
    exact ⟨u,v,w,sv,old _ _ p,old _ _ q,r⟩
  exact ⟨_,x,y,s,old _ _ last,add,edge⟩

variable [IsPA M]
theorem Path.critical (p : A.Path t m) (put : Adjoin A.mem) (O : Orbit A m l e a band)
    (endAt : Gets t m b) : Critical.Sem A.mem (A.read b) l e := by
  obtain ⟨u,hz,empty⟩ := p.start
  have dp := A.prefixDef l e a (A.read u) O.defined
  have base (x : M) (hx : Gets t (num 0) x) : A.Prefix l e a (A.read u) band (num 0) x := by
    rw [gets_unique hx hz]
    obtain ⟨g,h,r⟩ := Critical.singleton put empty O.first.1
    exact ⟨fun y hy => (empty y hy).elim,empty _,g,a,h,r,r,O.start,fun y hy => (empty y hy).elim⟩
  have partialGraph := p.induct dp base
    (fun _ lo _ _ _ _ s h => h.extend put empty O lo s) (le_refl _) endAt
  obtain ⟨g,x,f,start,_,_,steps⟩ := partialGraph.2.2
  obtain ⟨D,succ⟩ := put (A.read b) (A.read b)
  exact ⟨D,g,A.read u,a,succ,f.maps succ,empty,start,O.first,steps⟩

end Presentation
#print axioms Presentation.Prefix.extend
#print axioms Presentation.Path.critical
end LTF.TOPBACK
