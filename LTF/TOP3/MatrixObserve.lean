import LTF.TOP3.MatrixTable
import LTF.TOP3.AgeAtoms
import LTF.TOP3.RelativeLoad

/-! A comparison table presented by internal addresses can be
queried at the two labels of a variable assignment. Only the
assigned pair is passed to the comparison table. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


open Relative (Relation Scale Look spanSize spanLe)
open Relative.Assembly (Reads Member)
open Env (At)
open Env.Binary (entry)
open Heredity (Rows)
variable {raw : M → M → M → Prop} {E : Rows P raw} {A : Look P raw}
  {J : Scale L E A (S K)} {p : Env.Finite P b} {X : M}
  {V₀ U₀ : M → Prop} {C : M → M}


def inspect (d b : M) (k : Nat) (U : M → Prop) :=
  entry d b k (fun i j x y => U (addr i j (pair x y)))

def query (p : Env.Finite P b) (d x y : M) (Q : Relation P r) :
    Prefix (Env.slots p d) r where
  holds z C := ∃ u v, At d b z x u ∧ At d b z y v ∧ Q.holds (u,v) C
  move := by
    rintro C z j f g w m ⟨u,v,c,t,q⟩
    change Env.Good P d b (C (num 0)) z at g
    have k := (f.map m).bound (zero_le _)
    exact ⟨_,_,Env.moved p g w k c,Env.moved p g w k t,
      Q.move (x := (u,v)) f ⟨g.ok c,g.ok t⟩ w m q⟩
  raise := by
    rintro C D z f h g w m ⟨u,v,c,t,q⟩
    change Env.Good P d b (C (num 0)) z at g
    exact ⟨u,v,c,t,Q.raise (x := (u,v)) f h ⟨g.ok c,g.ok t⟩ w m q⟩

variable {Q : Relation P r} {F : Relation P i}

theorem queryAt (g : Env.Good P d b (C (num 0)) z) (a : At d b z x u) (t : At d b z y v) :
    (query p d x y Q).holds z C ↔ Q.holds (u,v) C := by
  constructor
  · rintro ⟨w,r,f,h,m⟩
    rwa [g.unique f a,g.unique h t] at m
  exact fun m => ⟨u,v,a,t,m⟩

theorem queryNo (f : Front s h (S r) C)
    (g : Env.Good P d b (C (num 0)) z) (a : At d b z x u) (t : At d b z y v) :
    (query p d x y Q).deny.holds z C ↔ Q.deny.holds (u,v) C := by
  constructor
  · intro no j w k m
    have l := (f.map k).bound (zero_le _)
    exact no j w k ⟨_,_,Env.moved p g w l a,Env.moved p g w l t,m⟩
  intro no j w k m
  have l := (f.map k).bound (zero_le _)
  apply no j w k
  exact (queryAt (p := p) (C := image T j C) (Q := Q) (Env.valid p g w l)
    (Env.moved p g w l a) (Env.moved p g w l t)).mp m

theorem inspectRep (p : Env.Finite P b) (d x y : M) (k : Nat) (q : Reads L Q U₀) :
    Rep L (query p d x y Q) (inspect d b k U₀ (LTF.H.pack k [x,y])) := by
  intro i j z f
  have ok : Env.Good P d b (T.action j (L.col i (num 0))) z := f.2.2.2
  rw [inspect,Env.Binary.hit]
  constructor
  · rintro ⟨u,v,a,t,w⟩
    exact ⟨u,v,a,t,(q ⟨f.1,f.2.1,f.2.2.1,ok.ok a⟩
      ⟨f.1,f.2.1,f.2.2.1,ok.ok t⟩).mp w⟩
  rintro ⟨u,v,a,t,w⟩
  exact ⟨u,v,a,t,(q ⟨f.1,f.2.1,f.2.2.1,ok.ok a⟩
    ⟨f.1,f.2.1,f.2.2.1,ok.ok t⟩).mpr w⟩

theorem inspectReduce (p : Env.Finite P b) (d c : M) (k : Nat)
    (q : Reads L Q U₀) (f : Reads L F V₀) (l : le r R) (m : le i r) (v : le R H)
    (dec : ∀ {C x y}, Relative.Seen L r C →
      P.ok (C (num 0)) x → P.ok (C (num 0)) y → Q.holds (x,y) C → F.holds (x,y) C)
    (path : Reach L (Env.slots p d) R a z) (t : inspect d b k U₀ c a) :
    inspect d b k V₀ c z := by
  have form : ∃ x y, c = LTF.H.pack k [x,y] := by
    obtain ⟨_,_,_,x,y,_,_,_,g,_⟩ := t
    exact ⟨x,y,g⟩
  obtain ⟨x,y,rfl⟩ := form
  have sm := Reach.reduce path v l
  have yes := (inspectRep p d x y k q).closed (le_trans l v) a z sm t
  obtain ⟨u,j,e,rfl,hz⟩ := sm.ends.2
  obtain ⟨i,w,a₀,b₀,hit⟩ := (inspectRep p d x y k q hz).mp yes
  have ok : Env.Good P d b (T.action j (L.col u (num 0))) e := hz.2.2.2
  exact (inspectRep p d x y k f (hz.cut (le_trans l v) m)).mpr
    ⟨i,w,a₀,b₀,dec ⟨u,j,hz.1,hz.2.1,rfl,hz.2.2.1⟩ (ok.ok a₀) (ok.ok b₀) hit⟩

#print axioms inspectReduce
end LTF.TOP3.Command.Age.Matrix
