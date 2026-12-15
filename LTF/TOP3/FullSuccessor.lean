import LTF.TOP3.FullNatural

/-! With the predecessor denoted by any representative, the
literal successor has the required row of saturated members. -/
namespace LTF.TOP3.Command.Heredity.Expiry
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Relative (Relation Look miss differs same through)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v q d H X e a a₀ x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M} {C : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

open LTF.TOP3.Command.Heredity.Unique
variable {c : Chain T h H l X} {hi : lt d H}
  {w u o w' : Assign c g p d}
  {A : Prefix (Env.slots (finite g p) d) r}


open Names (omega beta succTest)
variable {z₀ : M}

theorem oldSucc (G : Graded P raw rank s) (base : le h s)
    (xok : P.ok z₀ x) (o : Names.Ok s z₀ (beta n))
    (t : Names.Ok s z₀ (beta (S n))) (eq : Full p raw z₀ y (beta n)) :
    presentIn p raw z₀ x (beta (S n)) ↔
      presentIn p raw z₀ x y ∨ Full p raw z₀ x y := by
  have refl := fullSelf G p xok
  constructor
  · rintro ⟨z,m,a⟩
    obtain ⟨ok,r⟩ := (G.base.entry t z).mp m
    rcases (H6.History.successor n z).mp r with h|h
    · have k : presentIn p raw z₀ x (beta n) :=
        ⟨z,(G.base.entry o z).mpr ⟨ok,h⟩,a⟩
      exact .inl (presentCongr G base refl (Full.rev G eq) k)
    rw [h] at a
    exact .inr (Full.chain G a (Full.rev G eq))
  rintro (m|k)
  · obtain ⟨z,q,h⟩ := presentCongr G base refl eq m
    obtain ⟨ok,l⟩ := (G.base.entry o z).mp q
    exact ⟨z,(G.base.entry t z).mpr ⟨ok,(H6.History.successor n z).mpr (.inl l)⟩,h⟩
  exact ⟨beta n,(G.base.entry t _).mpr ⟨o,(H6.History.successor n _).mpr (.inr rfl)⟩,
    Full.chain G k eq⟩

variable (tbl : Certified c g p v d) (logic : Legal c g p v hi) (pos : lt (num 0) h)
include tbl logic pos

theorem fullSuccessor (hc : lt (succTest i j k) d)
    (old : atNumber w i n) (next : atOld w j (beta (S n)))
    (step : Point.Step (num 5) w o) :
    (verdict c g p v hi (succTest i j k)).pos o := by
  let D := (fixedNumber c g p d i n pos).both
    (atFixed c g p d j (beta (S n)) (fun _ m r => Names.betaPush pos m r _))
  apply logic.iffOrBy (D := D) hc _ step ⟨old,next⟩
  intro u data
  have m := (iffLow hc).1
  have l := (disjLow (iffLow hc).2).1
  have r := (disjLow (iffLow hc).2).2
  obtain ⟨x,hx⟩ := Env.Good.get u.valid (Names.lhs (j := 1) _ m)
  obtain ⟨u₀,y,hy,eq⟩ := (show atNumber u i n from data.1)
  have v₀ : atOld u j (beta (S n)) := data.2
  rw [(fullMem (w := u) tbl hi m hx v₀.1).1,(fullMem (w := u) tbl hi l hx hy).1,
    fullEq (w := u) tbl hi r hx hy]
  exact oldSucc g u.front.base (oldOk g (Env.Good.ok u.valid hx)) u₀ v₀.2 eq

theorem quantSuccessor (hc : lt (quant k (succTest i j k)) d)
    (ik : i ≠ k) (jk : j ≠ k)
    (old : atNumber w i n) (next : atOld w j (beta (S n)))
    (step : Point.Step (num 6) w o) :
    (verdict c g p v hi (quant k (succTest i j k))).pos o := by
  let D := (fixedNumber c g p d i n pos).both
    (atFixed c g p d j (beta (S n)) (fun _ m r => Names.betaPush pos m r _))
  apply logic.allYes (D := D) (k := 5) hc step ⟨old,next⟩
  intro w u z path own hit
  exact fullSuccessor tbl logic pos (subLow hc)
    ((show atNumber w i n from own.1).edit hit ik)
    ((show atOld w j (beta (S n)) from own.2).edit hit jk) path

#print axioms oldSucc
#print axioms quantSuccessor
end LTF.TOP3.Command.Heredity.Expiry