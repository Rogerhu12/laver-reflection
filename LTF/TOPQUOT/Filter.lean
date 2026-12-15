import LTF.TOPQUOT.Induced

/-! A segment itself may be ill-founded. Intersect its members with
the good part before taking it as a set in the final universe. -/
namespace LTF.TOPQUOT
open LTF.A.Model LTF.H6 LTF.DESCENT LTF.DESCENT.Code
open LTF.H6.Diagonal (Lookup)
open LTF.H6.Choice (negCode)
open LTF.LA2.Checker (WF)
variable {M X Y : Type} [Ops M] [IsPA M]
namespace Well.Data
variable {w : World M X} (L : Data w)

def Keeps (a x : X) := ∀ z, w.mem z x ↔ w.mem z a ∧ G.W w.mem z

theorem goodSlice (s : Slicing w) : G.Slice w.mem (G.W w.mem) := by
  apply s
  let t := good (m := 1) 0
  refine ⟨num t.code.body.code,num 0,num 0,wfNumeral _,?_⟩
  intro x
  rw [World.atSlot,w.standard,w.changeAt]
  exact t.eval X w.mem _

theorem hasFilter (s : Slicing w) (a : X) :
    ∃ v : Part w.mem, Keeps (w := w) a v.val := by
  obtain ⟨t,k⟩ := goodSlice s a
  exact ⟨⟨t,G.W.up fun z hz => ((k z).mp hz).2⟩,k⟩

noncomputable def keep (s : Slicing w) (a : X) : Part w.mem :=
  Classical.choose (hasFilter s a)

theorem keeps (s : Slicing w) (a : X) :
    Keeps (w := w) a (keep s a).val :=
  Classical.choose_spec (hasFilter s a)

theorem through (s : Slicing w) (a : X) (x : Part w.mem) :
    L.world.mem x (keep s a) ↔ w.mem x.val a :=
  (keeps s a x.val).trans ⟨And.left,fun h => ⟨h,x.property⟩⟩

theorem surviving (s : Slicing w) (a : X) (closed : G.Closed w.mem a) :
    G.Closed L.world.mem (keep s a) := by
  intro x hx y hy
  exact (L.through s _ _).mpr (closed _ ((L.through s _ _).mp hx) _ hy)

theorem rowImage (s : Slicing w) (a : X) (z : w.mem L.zero a) :
    L.view.RowImage a (keep s a) := by
  intro x
  change L.world.mem x (keep s a) ↔ ∃ y, w.mem y a ∧ L.proj y = x
  rw [L.through]
  constructor
  · exact fun h => ⟨x.val,h,L.old x⟩
  rintro ⟨y,hy,rfl⟩
  unfold proj
  split
  · exact hy
  exact z

theorem segment (s : Slicing w) (power : PowerRows w.mem) {a : X} (m : Segment w a) :
    Segment L.world (keep s a) := by
  have hz : w.mem L.zero a :=
    m.full power _ m.base _ (fun t ht => (L.empty t ht).elim)
  exact L.view.move m (L.rowImage s a hz) (L.surviving s a m.closed)

theorem lower (s : Slicing w) {a b : X} (full : FullSub w.mem b) (m : w.mem a b) :
    L.world.mem (keep s a) (keep s b) := by
  rw [L.through]
  exact full a m _ (fun z hz => ((keeps s a z).mp hz).1)

#print axioms segment
#print axioms lower
end Well.Data
end LTF.TOPQUOT
