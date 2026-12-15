import LTF.CHOICE.LiftRoster

/-! Both coordinate names use formulas compiled once, independently
of the model in which they are applied. -/
namespace LTF.CHOICE.Syntax
open G
variable {X : Type} {r : X → X → Prop} {F Q R T : Predicate} {P : Poset r}
  {d ν k l pool b g x n : X} {H : P.Cond → Prop}

def keyEntry : Predicate := fun r a =>
  ∃ i j, r i (a 1) ∧ r j (a 2) ∧ OP r i j (a 0)

def columnEntry : Predicate := fun r a =>
  ∃ i j p y, r i (a 1) ∧ r j (a 2) ∧ OP r i j p ∧ OP r p y (a 0) ∧ Value r j y

theorem keyCode : Coded keyEntry := by
  unfold keyEntry
  code_logic

theorem columnCode : Coded columnEntry := by
  unfold columnEntry
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  apply Coded.ex
  exact Coded.both Coded.mem (Coded.both Coded.mem (Coded.both Coded.op
    (Coded.both Coded.op Coded.value)))

structure RiseCode where
  keys : Predicate
  columns : Predicate
  key : Interprets keyEntry keys
  column : Interprets columnEntry columns

theorem riseCode : Nonempty RiseCode := by
  obtain ⟨K,u⟩ := keyCode.compile
  obtain ⟨L,v⟩ := columnCode.compile
  exact ⟨⟨K,L,u,v⟩⟩

namespace RiseCode
variable (A : RiseCode)

def Names (r : X → X → Prop) (b g d ν k l pool : X) :=
  RankStage r ν pool ∧ ∃ n, Check r b ν n ∧
    Roster A.keys r b g d n pool k ∧ Roster A.columns r b g d n pool l

theorem coded {i j m n k l t : Nat} :
    Coded (fun r a => A.Names r (a i) (a j) (a m) (a n) (a k) (a l) (a t)) := by
  unfold Names
  apply Coded.both Coded.rankStage
  apply Coded.ex
  exact Coded.both Coded.check (Coded.both A.key.code.roster A.column.code.roster)

theorem existsNames (S : Base r) (P : Poset r) (d : X) (ord : Ordinal r ν) :
    ∃ k l pool, A.Names r P.base P.graph d ν k l pool := by
  obtain ⟨k,m⟩ := rosterExists S A.key.code P.base P.graph d (P.checkName S ν) (S.stage ν)
  obtain ⟨l,h⟩ := rosterExists S A.column.code P.base P.graph d (P.checkName S ν) (S.stage ν)
  exact ⟨k,l,_,S.stageAt ord,_,(checkIff P S ν _).mpr rfl,m,h⟩

theorem unique (S : Base r) (P : Poset r) (ord : Ordinal r ν)
    {k' l' pool' : X} (h : A.Names r P.base P.graph d ν k l pool)
    (g : A.Names r P.base P.graph d ν k' l' pool') : k = k' ∧ l = l' ∧ pool = pool' := by
  obtain ⟨m,n,t,u,v⟩ := h
  obtain ⟨m',n',t',u',v'⟩ := g
  have a := (S.stageEq ord m').trans (S.stageEq ord m).symm
  have b := ((checkIff P S ν n').mp t').symm.trans ((checkIff P S ν n).mp t)
  subst pool' n'
  exact ⟨u.unique S u',v.unique S v',rfl⟩

end RiseCode
#print axioms RiseCode.coded
#print axioms RiseCode.unique
end LTF.CHOICE.Syntax
