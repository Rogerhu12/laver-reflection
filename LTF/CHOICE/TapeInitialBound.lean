import LTF.CHOICE.Scope
import LTF.CHOICE.TapeInitialLanguage
import LTF.CHOICE.CollapseConditionRank

namespace LTF.CHOICE.Through
open G TOP2 Collapse
open LTF.H6.Atomic (Tagged Node Rule)
open LTF.H6.FiniteGraph (Maps)
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {i : X → Y}
  (I : Initial r s i) (A : Base r) (B : Base s) {n F p x y V U t : X} {k : Nat}


include B
theorem shortGraph {a n f : Y} (reg : Regular s a) (mn : s n a)
    (m : MapsTo s f n (B.stage a)) : s f (B.stage a) := by
  let R := fun u b => ∃ y p C, s p f ∧ OP s u y p ∧ B.stage b = C ∧ s p C
  have dp : Formula s R := by
    intro Γ instScope u b hu hb
    unfold R
    apply TypedPure.ex
    apply TypedPure.ex
    apply TypedPure.ex
    exact .both (.mem (.wk .top) (.param f))
      (.both (TypedPure.op (.wk (.wk (.wk hu))) (.wk (.wk .top)) (.wk .top))
        (.both (B.stageDef (.wk (.wk (.wk hb))) .top) (.mem (.wk .top) .top)))
  have hit (u) (mu : s u n) : ∃ b, s b a ∧ R u b := by
    obtain ⟨y,⟨p,mp,o⟩,_⟩ := m.2.1 u mu
    have lo := ordinalLow B reg.limit.1 (reg.limit.1.1 n mn u mu)
    have point := pairLow B reg.limit lo (m.2.2 u y ⟨p,mp,o⟩) o
    obtain ⟨b,mb,l⟩ := (B.finalStage reg.limit _).mp point
    exact ⟨b,mb,y,p,_,mp,o,rfl,l⟩
  obtain ⟨c,mc,q⟩ := (reg.bound _ mn).uniform B.toSets reg.limit.1 dp hit
  apply subStage B mc
  intro p mp
  obtain ⟨u,y,mu,o⟩ := m.1 p mp
  obtain ⟨b,mb,y',p',_,m',o',rfl,l⟩ := q u mu
  rw [single m ⟨p',m',o'⟩ ⟨p,mp,o⟩] at o'
  rw [B.toSets.pairEq o o']
  exact B.stageMono (reg.limit.1.down mc) mb _ l

include I
theorem recover {a : Y} (reg : Regular s a) (mn : s (i n) a)
    (src : i V = B.stage a) {f : Y} (m : MapsTo s f (i n) (i V)) :
    ∃ u, i u = f := by
  apply I.down V f
  rw [src] at m ⊢
  exact shortGraph B reg mn m

#print axioms recover
end LTF.CHOICE.Through
