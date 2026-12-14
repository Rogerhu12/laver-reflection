import LTF.TOP3.FullZF

/-!
# The first two levels of Full equality

Absence concerns every allowed image, not only the current extension.
It persists at a raised coordinate when the length fits. In particular,
a nonempty label with no possible two-edge path matches the original
one in the full greatest relation, including all its future children.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Short
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U V a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

theorem shorter (ox : (slots g p).ok U x) (e : (look g p).absent U x (S n))
    (m : raw U y x) : (look g p).absent U y n := by
  intro q row low path
  apply e q row low
  exact Look.pathStep.mpr ⟨_,(restrictedRows g p).move ox row low m,path⟩

theorem liftAbsent (ox : (slots g p).ok U x)
    (fit : Names.Fits U n) (e : (look g p).absent U x n)
    (row : Row T h j) (size : le (T.action j U) V) (lim : lt V s) :
    (look g p).absent V (P.push j x) n := by
  have sm := lt_of_le_of_lt size lim
  have ge := T.act_ge (le_of_lt (g.context.initial (oldOk g ox)).1) j
  exact (look g p).absentUp ((slots g p).valid ox row sm) size lim
    (fit.mono ge) ((look g p).absentMove ox row e)

theorem matchesZero (pos : lt (num 0) h) (base : le h U) (ox : (slots g p).ok U x)
    (fit : Names.Fits U (S (num 0))) (e : (look g p).absent U x (S (num 0))) :
    Full p raw U x (beta (num 0)) := by
  have sm := (g.context.initial (oldOk g ox)).1
  have zero : Ok s U (beta (num 0)) := ⟨sm,Names.betaDepth (lt_of_lt_of_le pos base)⟩
  apply introduceFull g
  refine ⟨sm,oldOk g ox,(g.base.first.mpr zero).1,?_⟩
  intro q V row size lim
  have low := lt_of_le_of_lt size lim
  have ge := le_trans (T.act_ge (le_of_lt sm) q) size
  have z : Ok s V (beta (num 0)) := ⟨lim,zero.2.mono ge ge⟩
  rw [g.base.step zero row low,Names.betaPush pos (lt_of_le_of_lt base sm) row]
  constructor
  · intro y m
    have ok := (slots g p).extend ((slots g p).valid ox row low) size lim
    have no := (look g p).noHit ok lim (le_trans base ge) (liftAbsent ox fit e row size lim)
    exact (no (Look.pathStep.mpr ⟨_,m,Look.pathZero ..⟩)).elim
  intro y m
  exact (H6.History.empty y ((g.base.entry z y).mp m).2).elim

theorem matchesOne (pos : lt (S (S (num 0))) h) (base : le h U)
    (ox : (slots g p).ok U x) (mem : raw U y x)
    (e : (look g p).absent U x (S (S (num 0)))) :
    Full p raw U x (beta (S (num 0))) := by
  have sm := (g.context.initial (oldOk g ox)).1
  have p₁ := lt_trans (lt_succ_self _) pos
  have p₀ := lt_trans (lt_succ_self _) p₁
  have one : Ok s U (beta (S (num 0))) := ⟨sm,Names.betaDepth (lt_of_lt_of_le p₁ base)⟩
  apply introduceFull g
  refine ⟨sm,oldOk g ox,(g.base.first.mpr one).1,?_⟩
  intro q V row size lim
  have low := lt_of_le_of_lt size lim
  have ge := le_trans (T.act_ge (le_of_lt sm) q) size
  have bV := le_trans base ge
  have o : Ok s V (beta (S (num 0))) := ⟨lim,one.2.mono ge ge⟩
  have test (w : M) : raw V w (beta (S (num 0))) ↔ w = beta (num 0) := by
    rw [Look.betaEdge g.base o]
    refine ⟨?_,fun r => ⟨_,lt_succ_self _,r⟩⟩
    rintro ⟨i,l,rfl⟩
    rw [(lt_succ.mp l).resolve_left (not_lt_zero _)]
  have old := (slots g p).valid ox row low
  have now := (slots g p).extend old size lim
  have none := liftAbsent ox (Names.oldFits (lt_of_lt_of_le pos base)) e row size lim
  have matchZero (w : M) (m : raw V w (P.push q x)) : Full p raw V w (beta (num 0)) :=
    matchesZero p₀ bV ((restrictedRows g p).member now m)
      (Names.oldFits (lt_of_lt_of_le p₁ bV)) (shorter now none m)
  rw [g.base.step one row low,Names.betaPush p₀ (lt_of_le_of_lt base sm) row]
  refine ⟨fun w m => ⟨_,(test _).mpr rfl,matchZero w m⟩,?_⟩
  intro w m
  rw [(test w).mp m]
  have edge := (restrictedRows g p).up old size lim ((restrictedRows g p).move ox row low mem)
  exact ⟨_,edge,matchZero _ edge⟩

#print axioms matchesZero
#print axioms matchesOne
end LTF.TOP3.Command.Heredity.Expiry.Short
