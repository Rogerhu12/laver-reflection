import LTF.TOP3.MatrixRun

/-! Simultaneous compression of a moved trial column and a moved
age proves rejection for the tests read from the actual table.
Their outer age may be arbitrarily far above the consulted test. -/
namespace LTF.TOP3.Command.Age.Matrix
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Stack (Link Live Push Walk)
variable {M : Type} [Ops M] [IsPA M] {s t h H l n r m i k j x y z a b u v c d w K R : M}
  {T : Table s t} {P : Slots T h M} {L : Series T h H l} {e : Edit P}
  {U V : M → M → Prop}


theorem Gate.live (t : Gate K i x y) : Live K i y := by
  obtain ⟨_,_,_,l,_⟩ := t
  exact l

theorem Keeps.noAt (f : Keeps L P K R i U) (b : le (S (add R i)) H)
    (w : Point L P) :
    InRow (Matrix.deny L P K R i U) w x ↔
      ∀ y, Gate K i x y → (hull L P
        (le_trans (le_of_lt (lt_succ_self _)) b) (U y)).deny.holds w.arg w.col := by
  have low := le_trans (le_of_lt (lt_succ_self _)) b
  constructor
  · rintro ⟨a,g,c,no⟩ y t
    exact ((((f.closed t.live).rep low).deny b).test b w g c).mp (no y t)
  intro no
  obtain ⟨a,g,c⟩ := w.src
  refine ⟨a,g,c,?_⟩
  intro y t
  exact ((((f.closed t.live).rep low).deny b).test b w g c).mpr (no y t)

theorem Keeps.denied (f : Keeps L P K R i U) (b : le (S (add R i)) H)
    (l : le (S i) j) :
    Opposed (f.test (le_trans (le_of_lt (lt_succ_self _)) b)
      (le_trans (le_of_lt (lt_succ_self _)) l))
      ((f.deny b).test (by rw [add_succ]; exact b) l) where
  clash := by
    intro w yes no
    obtain ⟨x,t,h⟩ := no
    have a := t.live w.2.property
    obtain ⟨y,q⟩ := Stack.link (le_of_lt (lt_succ_self i)) a
    have k := q.live a
    have low := le_trans (le_of_lt (lt_succ_self _)) b
    exact (hull L P low (U y)).clash (w.1.front.cut b) w.1.valid
      ((f.hullAt low k w.1).mp ((shownAt (w := w) (q.join t)).mp yes))
      ((f.noAt b _).mp h _ (gateSelf a q))
  shorten := by
    intro n m w z x y step move no
    obtain ⟨u,d⟩ := Stack.link l y.property
    apply Classical.byContradiction
    intro empty
    apply no
    refine ⟨u,d,(f.noAt b z).mpr ?_⟩
    intro a t k row lim hit
    obtain ⟨p,q,l₁,l₂,h,g,e⟩ :=
      gateRecover l x.property y.property (n := m) move d t
    obtain ⟨v,first,last⟩ := Point.splitEnd step
    have size := lt_of_lt_of_le (lt_succ_self _) b
    obtain ⟨r,s,rw',path,agree,arg⟩ := Point.compress step first last size row lim
    apply empty
    refine ⟨r,s,⟨p,l₁⟩,⟨q,l₂⟩,rw',path,h,g,a,e,?_⟩
    have low := le_of_lt size
    apply (f.hullAt low t.live r).mpr
    have front := ((z.front.cut b).map lim).cut (le_of_lt (lt_succ_self _))
    rw [arg]
    exact (hull L P low (U a)).congr front (r.front.cut low)
      (P.valid z.valid row (front.bound (zero_le _))) (fun _ e => (agree _ e).symm) hit

#print axioms Keeps.denied
end LTF.TOP3.Command.Age.Matrix
