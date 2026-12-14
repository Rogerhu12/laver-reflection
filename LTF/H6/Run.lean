import LTF.H6.Omega
import LTF.H6.FiniteGraph
import LTF.H6.Maps

/-!
# Internally long critical lists

The sequence includes the last value, strictly below the left limit.
The proofs use an actual set of ordered pairs in the adjacent model.
The ambient embedding is not used for its construction.
-/
namespace LTF.H6.Run
open Laver.Arith LTF.A.Model
open LTF.H6.Names (ord mem domain)
open LTF.H6.FiniteGraph (FunctionOn Maps)
open LTF.B.ArithGraph (Pair Entry)

variable {M : Type} [Ops M] {h i m : M}

def point (i : M) := ord (S (S i)) (num 0)
def left (m : M) := point (S m)

def Tracks (f m : M) :=
  (∀ i, lt i (S m) → G.Reads mem f (History.beta i) (point i)) ∧
  ∀ w, mem w f → ∃ i, lt i (S m) ∧ G.OP mem (History.beta i) (point i) w

theorem pointDef : Definable₂ (fun i y : M => y = point i) := by
  unfold point ord pair S
  definable

variable [IsPA M] {l f : Obj h}

theorem inside (el : l.val = left m) (hi : lt i (S m)) : mem (point i) l.val := by
  rw [el,left,point,point,Names.comparable]
  exact .inl (succ_lt_succ (succ_lt_succ hi))

def value (el : l.val = left m) (hi : lt i (S m)) : Obj h :=
  ⟨point i,Names.initial l.property (inside el hi)⟩

theorem sequence (el : l.val = left m) : ∃ f : Obj h, Tracks f.val m := by
  have ok (i : M) (hi : lt i (S m)) : ∃ y, domain y h ∧ y = point i :=
    ⟨_,(value el hi).property,rfl⟩
  obtain ⟨g,dg,put,get⟩ := FiniteGraph.graph pointDef ok
  refine ⟨⟨g,dg⟩,fun i hi => ?_,fun w hw => ?_⟩
  · obtain ⟨w,hw,y,rfl,op⟩ := put i hi
    exact ⟨w,hw,op⟩
  · obtain ⟨i,hi,y,rfl,op⟩ := get w hw
    exact ⟨i,hi,op⟩

theorem below (x : Obj h) (n : M) :
    rel x (Omega.numeral h n) ↔ ∃ i, lt i n ∧ x = Omega.numeral h i := by
  apply (History.below x.val n).trans
  exact exists_congr fun i => and_congr Iff.rfl
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem lookup (tr : Tracks f.val m) (el : l.val = left m) (hi : lt i (S m)) :
    Entry rel f (Omega.numeral h i) (value el hi) :=
  FiniteGraph.read.mpr (tr.1 i hi)

theorem decode (tr : Tracks f.val m) {x y : Obj h} (p : Entry rel f x y) :
    ∃ i, lt i (S m) ∧ x.val = History.beta i ∧ y.val = point i := by
  obtain ⟨w,hw,pair⟩ := FiniteGraph.read.mp p
  obtain ⟨i,hi,q⟩ := tr.2 w hw
  exact ⟨i,hi,G.op_unique pair q⟩

theorem retrieve (tr : Tracks f.val m) {y : Obj h}
    (p : Entry rel f (Omega.numeral h i) y) : y.val = point i := by
  obtain ⟨j,_,e,d⟩ := decode tr p
  have E : ord (num 0) i = ord (num 0) j := e
  exact (Names.ord_inj E).2.symm ▸ d

theorem function (tr : Tracks f.val m) (el : l.val = left m) :
    FunctionOn rel f (Omega.numeral h (S m)) := by
  constructor
  · intro w hw
    obtain ⟨i,hi,p⟩ := tr.2 w.val hw
    exact ⟨Omega.numeral h i,value el hi,(below ..).mpr ⟨i,hi,rfl⟩,FiniteGraph.pairOf p⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (below ..).mp hx
    exact ⟨value el hi,lookup tr el hi,fun _ p => Subtype.ext (retrieve tr p).symm⟩

theorem maps (tr : Tracks f.val m) (el : l.val = left m) :
    Maps rel f (Omega.numeral h (S m)) l := by
  refine ⟨function tr el,fun x y p => ?_⟩
  obtain ⟨i,hi,_,eq⟩ := decode tr p
  change mem y.val l.val
  rw [eq]
  exact inside el hi

/-- The first step is present even when the interval of moves is empty. -/
theorem initial (tr : Tracks f.val m) {x : Obj h} (e : x.val = point (num 0)) :
    Entry rel f (Omega.numeral h (num 0)) x := by
  apply FiniteGraph.read.mpr
  rw [e]
  exact tr.1 _ (zero_lt_succ _)

theorem adjacent (tr : Tracks f.val m) (el : l.val = left m) (hi : lt i m) :
    ∃ x y : Obj h, x.val = point i ∧ y.val = point (S i) ∧
      Entry rel f (Omega.numeral h i) x ∧ Entry rel f (Omega.numeral h (S i)) y :=
  ⟨value el (lt_succ.mpr (.inl hi)),value el (succ_lt_succ hi),rfl,rfl,
    lookup tr el (lt_succ.mpr (.inl hi)),lookup tr el (succ_lt_succ hi)⟩

theorem iterate (θ : Nat → Obj h) (tr : Tracks (θ 7).val m)
    (el : (θ 1).val = left m) (hi : lt i m) (atI : θ 10 = Omega.numeral h i)
    (edge : G.Reads mem (θ 5).val (point i) (point (S i))) :
    B.Fm.Holds rel θ (B.EmbeddingFormula.iterateAt 7 5 10 (m := 11)).body := by
  apply (FiniteGraph.holds_iterateAt ..).mpr
  obtain ⟨x,y,ex,ey,hx,hy⟩ := adjacent tr el hi
  change ∃ j x y, B.IsSucc rel (θ 10) j ∧ Entry rel (θ 7) (θ 10) x ∧
    Entry rel (θ 7) j y ∧ Entry rel (θ 5) x y
  rw [atI]
  refine ⟨_,x,y,Omega.step _ _,hx,hy,FiniteGraph.read.mpr ?_⟩
  rw [ex,ey]
  exact edge

#print axioms sequence
#print axioms maps
#print axioms iterate
end LTF.H6.Run
