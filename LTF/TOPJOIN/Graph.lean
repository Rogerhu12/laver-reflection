import LTF.TOPJOIN.Receive
import LTF.TOPJOIN.EventCode

/-! The stored graph is exact on the named cut. Contrary graph
answers are excluded by the same signed table, and all three
observations of a Kuratowski pair use common names. -/
namespace LTF.TOPJOIN
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l X n m i j k q f r d v a b u x y z D e : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {raw : Tri M} {rank : M → M} {g : Graded P raw rank s}
  {p : Env.Finite P b} {c : Chain T h H l X}
variable {w o y₀ last : Site c.series (finite g p) d}
  {hi : lt d H} {R : Apparatus c.series g p D f}
  {z' a₀ a₁ a₂ i₀ i₁ i₂ x' y' V E : M}

theorem twoObserved (sc : Scored c g p v hi k n u w.point o.point last.point)
    (left : SlotAt o i x) (right : SlotAt o j y) (name : SlotAt o a z)
    (t : Graph.Double g p (o.point.col (num 0)) x y z) :
    TwoAt k (bit u) i j a := by
  intro r l m s
  have low := lt_of_lt_of_le (lt_trans (lt_trans addressLeft l) (freshAbove _)) sc.room
  obtain ⟨z₀,q⟩ := readSlot o low
  rw [memRead sc l q name,eqRead sc m q left,eqRead sc s q right]
  exact t.read o.point.front.base (le_refl _) (o.point.front.bound (zero_le _)) z₀

theorem wiredObs (sc : Scored c g p v hi k n u w.point o.point last.point)
    (m : Mates f i o) (p₀ : Wired f i i₀ i₁ i₂ o) :
    MemberAt k (bit u) i lower ∧ MemberAt k (bit u) i₀ graph ∧
    PairObs k (bit u) i (shift i) i₀ i₁ i₂ := by
  obtain ⟨x,y,a₀,a₁,a₂,V,E,h,act,left,right,dom,rec₀,im,hx,hz,b₁,b₂,a⟩ := p₀
  have installed := m.read h
  obtain ⟨_,_,_,_,eq⟩ := im
  have ty : SlotAt o (shift i) y := by
    rw [← eq]
    exact installed
  exact ⟨fun l => (memRead sc l h dom).mpr hx,
    fun l => (memRead sc l act rec₀).mpr hz,
    twoObserved sc h h left b₁,twoObserved sc h ty right b₂,twoObserved sc left right act a⟩

theorem graphFinish (sc : Scored c g p v hi k n u w.point o.point last.point)
    (m : Matched f k o) (e : ∀ i, lt i k → GraphEvent v hi f i o) :
    StoreAt k (bit u) ∧ ReadAt k (bit u) := by
  constructor
  · rintro x a rfl t l h
    rcases (e _ t).1 x rfl with n|w
    · exact ((sc.signs.last _ l).2.mpr n h).elim
    exact (wiredObs sc (m _ (lt_trans (forwardMoved x) t)) w).2
  rintro x a rfl t l h s
  rcases (e _ t).2 x rfl with n|w
  · exact ((sc.signs.last _ l).2.mpr n h).elim
  have g := wiredObs sc (m _ s) w
  exact ⟨g.1,g.2.2⟩

#print axioms graphFinish
end LTF.TOPJOIN
