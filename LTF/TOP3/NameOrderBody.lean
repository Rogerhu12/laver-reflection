import LTF.TOP3.NamePairAnswer
import LTF.TOP3.NameOrderReflect

/-! The two existential variables of the Kuratowski pair and one
reused universal variable are fresh for all three inputs. -/
namespace LTF.TOP3.Command.Names
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (mem ord)
variable {M : Type} [Ops M] [IsPA M] {s t h H l d v i k x y j n r : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {w v' : World L p d} {z u a b q : M}

structure Spare (i j k a b r : M) : Prop where
  ia : i ≠ a
  ja : j ≠ a
  ka : k ≠ a
  ib : i ≠ b
  jb : j ≠ b
  kb : k ≠ b
  ab : a ≠ b
  ir : i ≠ r
  jr : j ≠ r
  kr : k ≠ r
  ar : a ≠ r
  br : b ≠ r

def opBody (i j k a b r : M) :=
  conj (doubleAt j j a r) (conj (doubleAt j k b r) (doubleAt a b i r))

def orderedCode (i j k a b r : M) := existsC a (existsC b (opBody i j k a b r))

variable (g : written L p v d) (hd : lt d H)
  (f : Logic d (Test.top (frame L p d)) (signs L p v hd) (edits T p d).under)
include g f

theorem opBodyAnswer {A B : M} (fresh : Spare i j k a b r)
    (hc : lt (opBody i j k a b r) d) (c : Load w i x) (e : Load w j y) (t : Load w k z)
    (ha : Load w a A) (hb : Load w b B) :
    Out (signs L p v hd) (opBody i j k a b r) w
      (Pairing y y A ∧ Pairing y z B ∧ Pairing A B x) := by
  unfold opBody at hc ⊢
  obtain ⟨one,rest⟩ := conjLow hc
  obtain ⟨two,last⟩ := conjLow rest
  exact f.outBoth hc (doubleAnswer g hd f one fresh.jr fresh.jr fresh.ar e e ha)
    fun _ => f.outBoth rest (doubleAnswer g hd f two fresh.jr fresh.kr fresh.br e t hb)
      fun _ => doubleAnswer g hd f last fresh.ar fresh.br fresh.ir ha hb c

theorem orderedYes (fresh : Spare i j k a b r) (hc : lt (orderedCode i j k a b r) d)
    (c : Load w i x) (e : Load w j y) (t : Load w k z)
    (op : G.OP mem y z x) (step : (frame L p d).Step (orderedCode i j k a b r) w v') :
    (signs L p v hd (orderedCode i j k a b r)).pos v' := by
  unfold orderedCode at hc step ⊢
  have h₂ := (exLow hc).2
  obtain ⟨A,B,aa,bb,cc⟩ := op
  have ok {w : World L p d} (q : Load w i x) : Bounded (w.col (num 0)) x :=
    opBounded q.ok.2 (x := y) (y := z) ⟨A,B,aa,bb,cc⟩
  apply f.witnessAt hc step
  intro u₁ l₁
  have oa := ok (c.stable l₁) A ((cc A).mpr (.inl rfl))
  obtain ⟨u₂,j₁,ha⟩ := install (y := A) u₁ (exLow hc).1 ⟨u₁.front.bound (zero_le _),oa⟩
  have c₁ := (c.stable l₁).alt j₁ fresh.ia
  have e₁ := (e.stable l₁).alt j₁ fresh.ja
  have t₁ := (t.stable l₁).alt j₁ fresh.ka
  refine ⟨_,j₁,?_⟩
  intro u₃ l₂
  apply f.witnessAt h₂ l₂
  intro u₄ l₃
  have ob := ok (c₁.stable l₃) B ((cc B).mpr (.inr rfl))
  obtain ⟨u₅,j₂,hb⟩ := install (y := B) u₄ (exLow h₂).1 ⟨u₄.front.bound (zero_le _),ob⟩
  have ans := opBodyAnswer g hd f fresh (exLow h₂).2 ((c₁.stable l₃).alt j₂ fresh.ib)
    ((e₁.stable l₃).alt j₂ fresh.jb) ((t₁.stable l₃).alt j₂ fresh.kb)
    ((ha.stable l₃).alt j₂ fresh.ab) hb
  refine ⟨_,j₂,?_⟩
  intro z step
  exact ans.1 ⟨aa,bb,cc⟩ step

#print axioms orderedYes
end LTF.TOP3.Command.Names
