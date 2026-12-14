import LTF.TOP3.RelativeSlots

/-! Row laws on a domain of names. A member that first becomes
visible at a later height need not have been a legal name earlier. -/
namespace LTF.TOP3.Command.Heredity
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h d b i j k u v q x y z : M}
  {T : Table s t} {P : Slots T h M} {raw : M → M → M → Prop}

structure Rows (P : Slots T h M) (raw : M → M → M → Prop) : Prop where
  graph : Definable₄ (fun u x y (_ : M) => raw u x y)
  member : ∀ {u x y}, P.ok u y → raw u x y → P.ok u x
  move : ∀ {u x y j}, P.ok u y → Row T h j → lt (T.action j u) s → raw u x y →
    raw (T.action j u) (P.push j x) (P.push j y)
  up : ∀ {u v x y}, P.ok u y → le u v → lt v s → raw u x y → raw v x y

theorem Rows.dp (r : Rows P raw) {n : Nat} {a f g : (Fin n → M) → M}
    (b : DT a) (c : DT f) (d : DT g) :
    DP (fun e => raw (a e) (f e) (g e)) :=
  app₄ (R := fun u x y (_ : M) => raw u x y) r.graph b c d d

theorem relativeMember (p : Env.Finite P b)
    (a : (Relative.slots p).ok u y) (m : lt u s) (e : Relative.mem p y x) :
    P.ok u x := by
  obtain ⟨_,U,_,_,l,f,g⟩ := a
  have z := f.small ((g.atZero p).mp e)
  rw [T.atZero (le_of_lt (lt_trans l m))] at z
  exact P.extend z.2.2 (le_of_lt l) m

theorem relativeMove (p : Env.Finite P b) (a : (Relative.slots p).ok u y)
    (r : Row T h j) (m : lt (T.action j u) s) (e : Relative.mem p y x) :
    Relative.mem p ((Relative.slots p).push j y) (P.push j x) := by
  obtain ⟨v,U,A,lo,l,f,g⟩ := a
  have sm := lt_of_le_of_lt (T.act_mono (le_of_lt l)) m
  have us := le_of_lt (lt_of_lt_of_le l v)
  obtain ⟨k,c⟩ := compose T j (num 0)
  have eq (i : M) (hi : le i U) : T.action k i = T.action j i := by
    rw [c.action,T.atZero (le_trans hi us)]
  have sk : lt (T.action k U) s := by rw [eq _ (le_refl _)]; exact sm
  exact (f.observed p g r sm).mpr
    (f.congr (c.row r (Row.zero T (le_trans lo us))) r eq
      (f.move r c sk ((g.atZero p).mp e)))

#print axioms relativeMove
end LTF.TOP3.Command.Heredity
