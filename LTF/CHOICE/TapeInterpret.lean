import LTF.CHOICE.TapeRelease
import LTF.TOPQUOT.RawWorld

/-! The same definable valuation at actual assignment keys yields a
quotient world. The repair fold handles arbitrary malformed inputs. -/
namespace LTF.CHOICE.Henkin
open LTF.A.Model LTF.B.Recode LTF.EXPORT.Logical
open LTF.LA2.Checker (WF)
open LTF.RULES.RawTree
variable {M : Type} [Ops M] [IsPA M] {p q r x y i j a b c : M}

open LTF.H6
open LTF.H6.Aliases (Adds)
open LTF.RULES.Key (Graph Index freeKey boundKey)
open LTF.LA2.Checker (Subst)
variable {s u v z e f d : M}
open LTF.H6.Diagonal (Lookup)

def T (s p e : M) := ∃ d, Graph (num 0) e p d ∧ V s d

theorem truthDef (s : M) : Definable₂ (T s) := by
  unfold Definable₂ T
  apply dp_ex
  exact dp_and (app₄ RULES.Key.defGraph (dt_const (num 0)) (dt_var 2) (dt_var 1) (dt_var 0))
    (app₁ (theoryDef s) (dt_var 0))

theorem T.atKey (s : M) (g : Graph (num 0) e p q) : T s p e ↔ V s q :=
  ⟨fun ⟨_,h,v⟩ => RULES.Key.unique h g ▸ v,fun v => ⟨q,g,v⟩⟩

private theorem visible (i : M) : ¬ bit (num 0) i :=
  fun h => not_lt_zero _ (Names.bit_lt h)

theorem T.eq (s : M) (l : Lookup e i x) (r : Lookup e j y) :
    T s (eqCode i j) e ↔ E s (freeKey x) (freeKey y) := by
  obtain ⟨q,g⟩ := RULES.Key.total e (eqCode i j) (num 0)
  rw [atKey s g]
  obtain ⟨_,_,rfl,m,n⟩ := g.eq
  rw [m.value (visible _) l,n.value (visible _) r]
  rfl

theorem T.mem (s : M) (l : Lookup e i x) (r : Lookup e j y) :
    T s (memCode i j) e ↔ R s (freeKey x) (freeKey y) := by
  obtain ⟨q,g⟩ := RULES.Key.total e (memCode i j) (num 0)
  rw [atKey s g]
  obtain ⟨_,_,rfl,m,n⟩ := g.mem
  rw [m.value (visible _) l,n.value (visible _) r]
  rfl

theorem T.neg (hs : Consistent s) (w : WF p) (e : M) :
    T s (notCode p) e ↔ ¬ T s p e := by
  obtain ⟨q,g⟩ := RULES.Key.total e (notCode p) (num 0)
  rw [atKey s g]
  obtain ⟨_,rfl,h⟩ := g.neg
  exact (V.neg hs (keyWF w h)).trans (not_congr (atKey s h).symm)

theorem T.imp (hs : Consistent s) (w : WF p) (v : WF q) (e : M) :
    T s (arrow p q) e ↔ (T s p e → T s q e) := by
  obtain ⟨a,g⟩ := RULES.Key.total e (arrow p q) (num 0)
  rw [atKey s g]
  obtain ⟨_,_,rfl,h,k⟩ := g.imp
  rw [atKey s h,atKey s k]
  exact V.imp hs (keyWF w h) (keyWF v k)

theorem T.all (hs : Consistent s) (w : WF p) (x e : M) :
    T s (universal x p) e ↔ ∀ z f, Assignment.Change e x z f → T s p f := by
  obtain ⟨q,g⟩ := RULES.Key.total e (universal x p) (num 0)
  rw [atKey s g]
  obtain ⟨v,a,rfl,adds,old⟩ := g.all
  constructor
  · intro pos z f step
    obtain ⟨d,sub⟩ := RULES.RawRun.total B.Raw.subst (pair (boundKey x) (pair (freeKey z) a))
    obtain ⟨b,new⟩ := RULES.Key.total f p (num 0)
    have r := (opens w step _ v a b d (visible _) adds old new sub).2
    exact ⟨b,new,V.instantiate pos (keyWF w old) (keyWF w new) r⟩
  intro good
  apply Classical.byContradiction
  intro neg
  obtain ⟨z,d,_,sub,miss⟩ := V.counterexample hs (keyWF w old) neg
  obtain ⟨f,step⟩ := Assignment.replaceName x z e
  obtain ⟨b,new,hit⟩ := good z f step
  have eq := (opens w step _ v a b d (visible _) adds old new sub).1
  exact miss (eq.symm ▸ hit)

def Cell (s m : M) := ∃ p e a, m = pair p e ∧ DESCENT.Repair.code p = a ∧ T s a e

theorem cellDef (s : M) : Definable (Cell s) := by
  unfold Definable Cell
  apply dp_ex
  apply dp_ex
  apply dp_ex
  exact dp_and (dp_eq (dt_var 3) (dt_pair (dt_var 2) (dt_var 1)))
    (dp_and (app₂ (R := fun p q : M => DESCENT.Repair.code p = q) DESCENT.Repair.defined (dt_var 2) (dt_var 0))
      (app₂ (truthDef s) (dt_var 0) (dt_var 1)))

theorem cellAt (s p e : M) : Cell s (pair p e) ↔ T s (DESCENT.Repair.code p) e := by
  constructor
  · rintro ⟨a,b,c,h,rfl,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj h
    exact t
  exact fun t => ⟨_,_,_,rfl,rfl,t⟩

def table (hs : Consistent s) : TOPQUOT.Table M where
  V := Cell s
  E i j := E s (freeKey i) (freeKey j)
  R i j := R s (freeKey i) (freeKey j)
  defined := cellDef s
  eqDef := app₂ (eqDef s) (dt_pair (dt_const (num 1)) (dt_var 0))
    (dt_pair (dt_const (num 1)) (dt_var 1))
  equiv := ⟨fun _ => E.refl hs _,fun h => E.symm h hs,fun h k => E.trans h k hs⟩
  congr := fun l r => R.respects hs l r
  eqAt _ _ _ _ _ l r := by
    rw [cellAt,DESCENT.Repair.eqOp]
    exact T.eq s l r
  memAt _ _ _ _ _ l r := by
    rw [cellAt,DESCENT.Repair.memOp]
    exact T.mem s l r
  neg p e := by
    rw [cellAt,DESCENT.Repair.negOp,cellAt]
    exact T.neg hs (DESCENT.Repair.formed p) e
  imp p q e := by
    rw [cellAt,DESCENT.Repair.impOp,cellAt,cellAt]
    exact T.imp hs (DESCENT.Repair.formed p) (DESCENT.Repair.formed q) e
  all x p e := by
    simp only [cellAt,DESCENT.Repair.allOp]
    exact T.all hs (DESCENT.Repair.formed p) x e

theorem atWF (hs : Consistent s) (w : WF p) (e : M) :
    (table hs).raw.holds p e ↔ T s p e := by
  rw [(table hs).transfer w]
  change Cell s (pair p e) ↔ _
  rw [cellAt,DESCENT.Repair.sameCode w]

#print axioms table
#print axioms atWF
end LTF.CHOICE.Henkin
