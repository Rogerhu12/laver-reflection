import LTF.C.RankBridge
import LTF.C.SuccTrans

/-! The hierarchy is only needed up to the height named in the
hypothesis. The successor at the top puts that index inside the
transitive domain to which the first-counterexample proof applies. -/
namespace LTF.C.Hilbert.Endpoint
open Formula
open EntryCanon (query)
open RankRule (D H)

def trans (a : Nat) := all 40 (imp (mem 40 a) (all 41 (imp (mem 41 40) (mem 41 a))))
def rule (h : Nat) := all 1 (all 3 (imp (query h 1 3) (all 15 (iff (mem 15 3)
    (ex 2 (ex 13 (conj (mem 2 1) (conj (query h 2 13) (RankRule.sub 15 13)))))))))
def atTop (a b d h : Nat) :=
  imp (trans a) (imp (succAt a d) (imp (query h a b) (imp (rule h) (trans b))))

def derive : Tree (atTop 30 31 D H) := by
  let Γ := [rule H,query H 30 31,succAt 30 D,trans 30]
  have t : Seq Γ (trans 30) := Seq.top.weak.weak.weak
  have a : Seq Γ (transitive 30) := Alpha.convert t (by decide)
  have d := ((Seq.mp.liftTree SuccTrans.transfer).mp a).mp Seq.top.weak.weak
  have s : Seq Γ RankBridge.raw := Seq.top
  have e := ((((Seq.mp.liftTree RankBridge.level).mp s).mp d.first).mp d.second).mp Seq.top.weak
  have u : Seq Γ (trans 31) := Alpha.convert e (by decide)
  exact u.intro.intro.intro.intro.proof

def both : Tree (all 30 (all 31 (all D (all H (atTop 30 31 D H))))) :=
  .generalize _ (.generalize _ (.generalize _ (.generalize _ derive)))

def low : Tree (atTop 1 3 6 7) := by
  have s : Seq [] (all 30 (all 31 (all D (all H (atTop 30 31 D H))))) := ⟨both⟩
  exact ((((s.inst 1 (by decide)).inst 3 (by decide)).inst 6 (by decide)).inst 7 (by decide)).proof

def high : Tree (atTop 2 4 6 7) := by
  have s : Seq [] (all 30 (all 31 (all D (all H (atTop 30 31 D H))))) := ⟨both⟩
  exact ((((s.inst 2 (by decide)).inst 4 (by decide)).inst 6 (by decide)).inst 7 (by decide)).proof

end LTF.C.Hilbert.Endpoint
