import LTF.TOP3.FullSelected
import LTF.TOP3.FullNumber

/-! A number name in a finite trial can have a large, nonstandard
value.  Read its actual ordinal value on that trial.  Increasing
the bound and applying a row both preserve that value. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model LTF.TOP3.Command
open LTF.TOP3.Command.Heredity LTF.TOP3.Command.Heredity.Expiry
open LTF.E.Coded.PAQuery (Table)
open LTF.TOP3.Command.Names (Ok beta omega)
variable {M : Type} [Ops M] [IsPA M] {s t h H b i j k u v x y z n m r l d e f X : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {L : Series T h H l}

def Alias (p : Env.Finite P b) (raw : Tri M) (d u e i y : M) :=
  Ok s u y ∧ ∃ x, Env.At d b e i x ∧ Full p raw u x y

def Value (p : Env.Finite P b) (raw : Tri M) (d u e i n : M) :=
  Alias p raw d u e i (beta n)

def Anchor (P : Slots T h M) (y : M) :=
  ∀ {u j}, le h u → Ok s u y → Row T h j → lt (T.action j u) s → P.push j y = y

theorem betaAnchor (G : Graded P raw rank s) (pos : lt (num 0) h) (n : M) :
    Anchor P (beta n) := by
  intro u j low a r top
  have sm := lt_of_le_of_lt low a.1
  rw [G.base.step a r top, Names.betaPush pos sm r]

theorem omegaAnchor (G : Graded P raw rank s) (pos : lt (num 1) h) :
    Anchor P (omega M) := by
  intro u j low a r top
  rw [G.base.step a r top, Names.omegaPush pos (lt_of_le_of_lt low a.1) r]

theorem Alias.change (a : Alias p raw d u e i y) (off : Env.Off d b j e f)
    (ne : i ≠ j) : Alias p raw d u f i y := by
  obtain ⟨o,x,t,l⟩ := a
  exact ⟨o,x,(off i ne x).mp t,l⟩

theorem Alias.raise (G : Graded P raw rank s) (a : Alias p raw d u e i y)
    (l : le u v) (sm : lt v s) : Alias p raw d v e i y := by
  obtain ⟨o,x,t,r⟩ := a
  exact ⟨⟨sm,o.2.mono l l⟩,x,t,Full.raise G r l sm⟩

theorem Alias.act (G : Graded P raw rank s) (fix : Anchor P y)
    (base : le h u) (a : Alias p raw d u e i y) (ok : Env.Good (slots G p) d b u e)
    (r : Row T h j) (sm : lt (T.action j u) s) :
    Alias p raw d (T.action j u) (Env.act (finite G p) d j e) i y := by
  obtain ⟨o,x,t,l⟩ := a
  have q := T.act_ge (le_of_lt o.1) j
  have move := Full.act G l r sm
  rw [fix base o r sm] at move
  exact ⟨⟨sm,o.2.mono q q⟩,_,Env.moved (finite G p) ok r sm t,move⟩

theorem Value.only (G : Graded P raw rank s) (base : le h s)
    (ok : Env.Good (slots G p) d b u e)
    (a : Value p raw d u e i n) (t : Value p raw d u e i m) : n = m := by
  obtain ⟨o,x,xr,ax⟩ := a
  obtain ⟨w,y,yr,ty⟩ := t
  rw [← ok.unique xr yr] at ty
  exact numeralUnique G base o w ax ty

theorem Alias.atSlot (G : Graded P raw rank s) (a : Ok s u y) (r : Env.At d b e i y) :
    Alias p raw d u e i y :=
  ⟨a,y,r,fullSelf G p (G.base.first.mpr a).1⟩

#print axioms Value.only
#print axioms Alias.act
end LTF.RULES.LongTrial.Number
