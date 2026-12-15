import LTF.RULES.RankTailResponseMinimum
import LTF.RULES.RankTailCodedCandidate
import LTF.RULES.BitOrder

/-! A numerically maximal complete finite response code is realized
by one actual extendible history. Responses persist along extension,
so this code remains complete at every later history in the same
family. No family coefficient changes during this selection. -/
namespace LTF.RULES.RankTail.RelativeResponses
open LTF.A.Model LTF.H6
open Diagonal (atom)
open Tower (names)
open LTF.LA2.Checker (WF)
variable {M : Type} [Ops M] [IsPA M]
variable {F : M → M → Prop}
variable {h cut table later fresh point i body env : M}

theorem Good.after (source : Good F h cut table point)
    (above : le cut later)
    (history : ExtendibleTables.Prefix cut table fresh) :
    Good F h later fresh point := by
  obtain ⟨i,body,env,equal,wf,typed,response⟩ := source
  exact ⟨i,body,env,equal,wf,typed,response.after above history⟩

theorem Good.unpack
    (source : Good F h cut table (pair (atom 4 i body) env)) :
    WF body ∧ Assignment.Admissible (names h) env ∧
      Responds F h cut table i body env := by
  obtain ⟨j,other,otherEnv,equal,wf,typed,response⟩ := source
  have points := pair_inj equal
  have binders := (pair_inj (pair_inj points.1).2).1
  have bodies := (pair_inj (pair_inj (pair_inj points.1).2).2).1
  simpa only [binders,bodies,points.2] using
    (And.intro wf (And.intro typed response))

namespace Pattern
variable {nodes anchor old code : M}

def Records (F : M → M → Prop) (h nodes cut table code : M) :=
  ∀ point, bit code point ↔ lt point nodes ∧ Good F h cut table point

def Candidate (F : M → M → Prop) (h nodes anchor old code : M) :=
  lt code (pow (num 2) nodes) ∧
    ∃ cut table, le anchor cut ∧ ExtendibleTables.Prefix anchor old table ∧
      ExtendibleTables.Extendible F cut table ∧ Records F h nodes cut table code

theorem candidateDefined (defined : Definable₂ F) (h nodes anchor old : M) :
    Definable (Candidate F h nodes anchor old) := by
  unfold Definable Candidate Records
  apply dp_and (dp_lt (dt_var 0) (dt_const (pow (num 2) nodes)))
  apply dp_ex
  apply dp_ex
  apply dp_and (dp_or (dp_lt (dt_const anchor) (dt_var 1))
    (dp_eq (dt_const anchor) (dt_var 1)))
  apply dp_and (app₂ (ExtendibleTables.prefixDefined anchor)
    (dt_const old) (dt_var 0))
  apply dp_and (app₂ (ExtendibleTables.defined defined) (dt_var 1) (dt_var 0))
  apply dp_all
  exact dp_iff (dp_bit (dt_var 3) (dt_var 0))
    (dp_and (dp_lt (dt_var 0) (dt_const nodes))
      (app₃ (goodUniform defined h) (dt_var 2) (dt_var 1) (dt_var 0)))

theorem encode (defined : Definable₂ F) (h nodes cut table : M) :
    ∃ code, lt code (pow (num 2) nodes) ∧ Records F h nodes cut table code := by
  have dp : Definable (fun point : M =>
      lt point nodes ∧ Good F h cut table point) := by
    unfold Definable
    exact dp_and (dp_lt (dt_var 0) (dt_const nodes))
      (app₃ (goodUniform defined h) (dt_const cut) (dt_const table) (dt_var 0))
  exact Coded.boundedCode dp nodes (fun _ good => good.1)

/-- Arithmetic leastness of a strict upper bound produces an actual
largest candidate code. The interval and codes may be nonstandard. -/
private theorem boundedMaximum {P : M → Prop}
    (defined : Definable P) (bound : M)
    (bounded : ∀ code, P code → lt code bound)
    (inhabited : ∃ code, P code) :
    ∃ code, P code ∧ ∀ other, P other → le other code := by
  let Upper := fun top : M => ∀ code, P code → lt code top
  have dp : Definable Upper := by
    unfold Definable Upper
    apply dp_all
    exact dp_imp (app₁ defined (dt_var 0)) (dp_lt (dt_var 0) (dt_var 1))
  obtain ⟨top,upper,least⟩ := Names.least dp bound bounded
  rcases zero_or_succ top with zero | ⟨last,equal⟩
  · obtain ⟨code,present⟩ := inhabited
    exact (not_lt_zero code (zero ▸ upper code present)).elim
  · subst top
    have present : P last := by
      apply Classical.byContradiction
      intro missing
      have lower : Upper last := by
        intro code hit
        rcases lt_succ.mp (upper code hit) with low | same
        · exact low
        · exact (missing (same ▸ hit)).elim
      exact least last (lt_succ_self last) lower
    exact ⟨last,present,fun code hit => lt_succ.mp (upper code hit)⟩

structure Saturated (F : M → M → Prop) (h nodes anchor old : M) where
  cut : M
  table : M
  code : M
  above : le anchor cut
  history : ExtendibleTables.Prefix anchor old table
  stable : ExtendibleTables.Extendible F cut table
  bounded : lt code (pow (num 2) nodes)
  records : Records F h nodes cut table code
  largest : ∀ other, Candidate F h nodes anchor old other → le other code

theorem choose (defined : Definable₂ F)
    (stable : ExtendibleTables.Extendible F anchor old) :
    Nonempty (Saturated F h nodes anchor old) := by
  obtain ⟨first,bounded,records⟩ := encode defined h nodes anchor old
  have initial : Candidate F h nodes anchor old first :=
    ⟨bounded,anchor,old,le_refl anchor,
      ExtendibleTables.Prefix.refl anchor old,stable,records⟩
  obtain ⟨code,⟨small,cut,table,above,history,stable,records⟩,largest⟩ :=
    boundedMaximum (candidateDefined defined h nodes anchor old)
      (pow (num 2) nodes) (fun _ member => member.1) ⟨first,initial⟩
  exact ⟨{
    cut := cut, table := table, code := code, above := above,
    history := history, stable := stable, bounded := small,
    records := records, largest := largest
  }⟩

/-- The same complete code is valid at every later actual history.
A fresh positive bit would contradict numeric maximality. -/
theorem Saturated.forever (state : Saturated F h nodes anchor old)
    (defined : Definable₂ F)
    (above : le state.cut later)
    (history : ExtendibleTables.Prefix state.cut state.table fresh)
    (stable : ExtendibleTables.Extendible F later fresh) :
    Records F h nodes later fresh state.code := by
  obtain ⟨code,bounded,records⟩ := encode defined h nodes later fresh
  have member : Candidate F h nodes anchor old code :=
    ⟨bounded,later,fresh,le_trans state.above above,
      state.history.trans (history.restrict state.above),stable,records⟩
  have keep : ∀ point, bit state.code point → bit code point := by
    intro point hit
    have initial := (state.records point).mp hit
    exact (records point).mpr ⟨initial.1,initial.2.after above history⟩
  have same : state.code = code :=
    le_antisymm (BitOrder.subset keep) (state.largest code member)
  exact same.symm ▸ records


theorem Saturated.omitted (state : Saturated F h nodes anchor old)
    (defined : Definable₂ F)
    (above : le state.cut later)
    (history : ExtendibleTables.Prefix state.cut state.table fresh)
    (stable : ExtendibleTables.Extendible F later fresh)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ¬ Responds F h later fresh i body env := by
  intro response
  exact missing (((state.forever defined above history stable) _).mpr
    ⟨small,i,body,env,rfl,wf,typed,response⟩)

/-- Omission yields a fixed actual value and least update with
arbitrarily late counter prefixes in the same family. -/
theorem Saturated.counterAt (state : Saturated F h nodes anchor old)
    (defined : Definable₂ F) (closed : ExtendibleTables.Closed F)
    (above : le state.cut later)
    (history : ExtendibleTables.Prefix state.cut state.table fresh)
    (stable : ExtendibleTables.Extendible F later fresh)
    (small : lt (pair (atom 4 i body) env) nodes)
    (wf : WF body) (typed : Assignment.Admissible (names h) env)
    (missing : ¬ mark state.code (atom 4 i body) env) :
    ∃ value updated, names h value ∧ Choice.Next env i value updated ∧
      ∀ requested, ∃ cut table, le requested cut ∧ le later cut ∧
        lt (pair body updated) cut ∧ F cut table ∧
        ExtendibleTables.Prefix later fresh table ∧ ¬ mark table body updated ∧
        ExtendibleTables.Extendible F cut table :=
  notResponds defined closed
    (state.omitted defined above history stable small wf typed missing)

#print axioms Saturated.counterAt
#print axioms candidateDefined
#print axioms encode
#print axioms choose
#print axioms Saturated.forever
end Pattern
end LTF.RULES.RankTail.RelativeResponses
