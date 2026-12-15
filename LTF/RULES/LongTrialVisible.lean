import LTF.RULES.LongTrialSupport

/-! Read membership using the old row coordinate for the witness
and the next coordinate for the comparison. Every later match to a
currently available parameter can be witnessed on the old row. -/
namespace LTF.RULES.LongTrial.Guard
open LTF.A.Model LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.H6.Names (ord bag mem mem_ord mem_bag comparable)
open LTF.TOP3.Command.Names (Ok Depth Fits)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v x y z n m r l : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank m} {p : Env.Finite P b}

def Visible (p : Env.Finite P b) (raw : Tri M) (u v x y : M) :=
  ∃ z, raw u z y ∧ Full p raw v x z

theorem Visible.lift (G : Graded P raw rank m) (a : P.ok u y)
    (low : le u v) (high : lt v s) (w : Visible p raw u v x y) :
    presentIn p raw v x y := by
  obtain ⟨z,r,f⟩ := w
  exact ⟨z,G.context.rows.up a low high r,f⟩

theorem visible (G : Graded P raw rank m) (base : le h s)
    (a : P.ok u x) (b₁ : P.ok u y) (low : lt u v) (high : lt v s) :
    Visible p raw u v x y ↔ presentIn p raw v x y := by
  refine ⟨Visible.lift G b₁ (le_of_lt low) high,?_⟩
  rintro ⟨z,r,f⟩
  refine ⟨z,?_,f⟩
  refine G.context.descend ?_ b₁ (le_of_lt low) high r
  rcases Relative.Look.earlyOrLimit G.base G.finiteSupport b₁
      (le_of_lt low) high r with present|⟨i,k,rfl,_,old⟩
  · exact present
  have later : Ok s v (ord i k) := ⟨high,old.2.mono (le_of_lt low) (le_of_lt low)⟩
  obtain ⟨oz,member⟩ := (G.base.entry later z).mp r
  obtain ⟨j,l,rfl,_⟩ := mem_ord.mp member
  exact (G.base.first.mpr (support G base low a oz f)).1

theorem Visible.higher (G : Graded P raw rank m) (a : P.ok u y)
    (low : le u v) (mid : le v n) (high : lt n s) (w : Visible p raw u v x y) :
    presentIn p raw n x y := by
  obtain ⟨z,r,f⟩ := w
  exact ⟨z,G.context.rows.up a (le_trans low mid) high r,Full.raise G f mid high⟩

#print axioms visible
end LTF.RULES.LongTrial.Guard
