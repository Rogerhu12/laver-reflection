import LTF.TOP3.AgeJoint

/-! One rejection operation consults a new guard and the next
coordinate of the actual trial. Compression retains exactly the
number of steps requested on each side. -/
namespace LTF.TOP3.Command.Age
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M X W : Type} [Ops M] [IsPA M] {s t h H l n r m j K : M}
  {T : Table s t} {P : Slots T h X} {L : Series T h H l} {F : Frame M W}

namespace Panel
variable (f : Order F) (D : Panel L P F r)

theorem roomWidth (D : Panel L P F r) (x : W) : le (S (D.width x)) (S r) :=
  lt_succ.mp (succ_lt_succ (lt_succ.mpr (D.within x)))

def excluded (x : State F) : Prefix P (S r) where
  holds a C := ∀ y, F.Move x.base y → Room F x.bound y →
    (D.read y).deny.holds a C
  move := by
    intro C a j g o z l no y k d
    exact (D.read y).deny.move (g.cut (D.roomWidth y)) o z
      ((g.map l).bound (D.roomWidth y)) (no y k d)
  raise := by
    intro C E a g u o b q no y k d
    exact ((D.read y).deny.weaken (D.roomWidth y)).raise g u o b q (no y k d)

def negative : Panel L P (extend f) (S r) where
  width _ := S r
  within _ := le_refl _
  read := D.excluded
  lower := by
    intro x y w k p z u v
    exact p z (f.comp k.1 u) (v.smaller k.2)

theorem opposed (q : lt r H) :
    Opposed ((D.above f).test (order f) (le_of_lt q))
      ((D.negative f).test (order f) (succ_le_of_lt q)) where
  clash := by
    intro w yes no
    apply (D.read w.2.base).clash
      (w.1.front.cut (le_trans (D.roomWidth _) (succ_le_of_lt q))) w.1.valid yes
    exact no w.2.base (f.walk (F.refl _)) w.2.ready
  shorten := by
    intro n m w z x y step aux no
    apply Classical.byContradiction
    intro empty
    apply no
    intro a u b j hj l p
    have room : Room F (advance (S m) x.bound) a := by rw [← aux.1]; exact b
    obtain ⟨c,d,moved,next,rfl⟩ := replay (n := m) (w := x)
      (f.comp (f.walk aux.2) u) (room.smaller (enough ..))
    have size := lt_of_le_of_lt (D.within c.base) q
    obtain ⟨v,first,last⟩ := Point.splitEnd step
    obtain ⟨i,k,t,path,agree,a'⟩ := Point.compress step first last size hj l
    apply empty
    refine ⟨i,k,c,d,t,path,moved,next,?_⟩
    have g := ((z.front.cut (succ_le_of_lt size)).map l).cut (le_of_lt (lt_succ_self _))
    change (D.read c.base).holds i.arg i.col
    rw [a']
    exact (D.read c.base).congr g (i.front.cut (le_of_lt size))
      (P.valid z.valid hj (g.bound (zero_le _))) (fun r hr => (agree r hr).symm) p

#print axioms opposed
end Panel
end LTF.TOP3.Command.Age
