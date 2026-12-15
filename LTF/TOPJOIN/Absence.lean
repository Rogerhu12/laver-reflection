import LTF.TOPJOIN.Transfer

/-! The graph obligations are conditional on membership. A negative
answer is saved as the actual negative trial sign and survives the
same changes of parameters as the positive graph certificate. -/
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

def Absent (v : M) (hi : lt d H) (x y : M) (w : Site c.series (finite g p) d) :=
  no (verdict c g p v hi) (address 1 x y) w.point

theorem Absent.later (a : Absent v hi x y w) (e : Pinned.Step n w o) :
    Absent v hi x y o := by
  obtain ⟨q,f,i,t⟩ := a
  exact ⟨q,f,i,(verdict c g p v hi q).neg.stable (atStep f e.forget) t⟩

theorem Absent.move (a : Absent v hi x y w) (e : Pinned.Move w o) :
    Absent v hi x y o := by
  obtain ⟨q,f,i,t⟩ := a
  exact ⟨q,f,i,(verdict c g p v hi q).neg.cov (atMove f e.forget) t⟩

theorem Absent.keep (a : Absent v hi x y w) (small : lt (address 1 x y) k)
    (room : le (fresh k) d) (later : lt (address 1 x y) j)
    (e : Pinned.alter (Env.edit (finite g p) d) j w o) : Absent v hi x y o := by
  obtain ⟨q,f,r,t⟩ := a
  rw [r] at small later
  refine ⟨q,f,r,?_⟩
  have low : Fits f j := by
    intro i z h
    rcases smallName h with l|rfl
    · exact lt_trans l (lt_trans (snd_lt_pair ..) later)
    have b : lt (num 1) (address 1 x y) := by
      exact lt_trans (fst_lt_pair ..) (fst_lt_pair ..)
    rw [r] at b
    exact lt_trans b later
  rw [← atOff (fitHere small room)
    (fun i _ x l eq => by have b := low i x l; rw [eq] at b; exact lt_irrefl _ b) e.2]
  exact t

theorem observeDecision (tbl : Certified c g p v d) (hi : lt d H)
    (bound : lt (address 1 i j) a) (lo : lt a k) (room : le (fresh k) d)
    (all : kept (verdict c g p v hi) a w.point)
    (path : Pinned.Step (num 1) w o) :
    Absent v hi i j o ∨ ∃ x y, SlotAt o i x ∧ SlotAt o j y ∧
      presentIn p raw (o.point.col (num 0)) x y := by
  have h := lt_trans bound lo
  rcases all.2 _ bound with t|t
  · right
    have ready : lt (pair (LTF.DESCENT.Code.member (num 0) (num 1))
        (pair i (pair j (num 0)))) k := h
    have low := lowCode ready room
    have fit := fitHere ready room
    have x := slotZero i j
    have y := slotOne i j
    let Y := verdict c g p v hi
    have yes : (Y (LTF.DESCENT.Code.member (num 0) (num 1))).pos
        (atEnv (pair i (pair j (num 0))) w.point) := t _ _ rfl
    have current := (Y (LTF.DESCENT.Code.member (num 0) (num 1))).pos.stable
      (atStep (pair i (pair j (num 0))) path.forget) yes
    refine ⟨_,_,labelAt o.point (fit _ _ x),labelAt o.point (fit _ _ y),?_⟩
    exact (fullMem (w := atEnv (pair i (pair j (num 0))) o.point) tbl hi low
      (readsLabel o.point (Names.lhs (j := 1) _ low) fit x)
      (readsLabel o.point (Names.rhs (j := 1) _ low) fit y)).1.mp current
  exact .inl (recover tbl hi room _ h path.forget t)

#print axioms observeDecision
end LTF.TOPJOIN
