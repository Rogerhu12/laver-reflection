import LTF.TOP3.NameTrace

/-! Internal recursion on the graph of the real translated
assignment. No induction is performed on an external enumeration. -/
namespace LTF.TOP3.Command.Names.Recursion
open LTF.A.Model LTF.LA2.Checker
open LTF.H6.Names (mem ord)
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M]
variable {s t h H l d v i k x y j n r u z a b c q o : M}
  {T : Table s t} {L : Series T h H l} {p : lt (num 0) h}
  {F : M → M}

private theorem columnDef (F : M → M) (df : Definable₂ (fun i x => x = beta (F i)))
    (k c : M) : Definable (fun i => le i k →
      G.Reads mem c (beta i) (beta (F i))) := by
  have row := H6.FiniteGraph.rowDef df
  have eq : (fun i => le i k → G.Reads mem c (beta i) (beta (F i))) =
      (fun i => le i k → ∃ z, mem z c ∧
        H6.FiniteGraph.Row (fun i x => x = beta (F i)) i z) := by
    funext i
    apply propext
    constructor
    · intro h l
      obtain ⟨z,m,r⟩ := h l
      exact ⟨z,m,_,rfl,r⟩
    intro h l
    obtain ⟨z,m,x,e,t⟩ := h l
    subst x
    exact ⟨z,m,t⟩
  rw [eq]
  have dm := H6.FiniteGraph.memDef (M := M)
  unfold Definable le
  exact dp_imp (dp_or (dp_lt (dt_var 0) (dt_const k)) (dp_eq (dt_var 0) (dt_const k)))
    (dp_ex (dp_and (app₂ dm (dt_var 0) (dt_const c))
      (app₂ row (dt_var 1) (dt_var 0))))

def Advances (F : M → M) (k c : M) := ∀ i, lt i k →
  G.Reads mem c (beta i) (beta (F i)) →
    ∀ y, G.Reads mem c (beta (S i)) y → y = beta (F (S i))

theorem SingleAt.last (g : SingleAt k c)
    (df : Definable₂ (fun i x => x = beta (F i)))
    (init : G.Reads mem c (beta (num 0)) (beta (F (num 0))))
    (inc : Advances F k c) (last : G.Reads mem c (beta k) z) : z = beta (F k) := by
  have complete : le k k → G.Reads mem c (beta k) (beta (F k)) := by
    apply induction_on k (columnDef F df k c)
    · exact fun _ => init
    intro i ih h
    have l := lt_of_lt_of_le (lt_succ_self i) h
    obtain ⟨y,entry,_⟩ := g _ h
    have e := inc _ l (ih (le_of_lt l)) y entry
    rw [← e]
    exact entry
  obtain ⟨v,_,uniq⟩ := g k (le_refl _)
  exact (uniq z last).trans (uniq _ (complete (le_refl _))).symm

theorem stepFails (bad : ¬ Advances F k c) :
    ∃ i y, lt i k ∧ G.Reads mem c (beta i) (beta (F i)) ∧
      G.Reads mem c (beta (S i)) y ∧ y ≠ beta (F (S i)) :=
  Classical.byContradiction fun no => bad fun i e f y g =>
    Classical.byContradiction fun t => no ⟨i,y,e,f,g,t⟩

#print axioms SingleAt.last
end LTF.TOP3.Command.Names.Recursion
