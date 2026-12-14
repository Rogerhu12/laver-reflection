import LTF.B.FromTape.Bottom

/-! Moving a single existential to a different level. The low names
in the implementation's localized arithmetic graphs prohibit a direct
substitution in general. Open the target at an auxiliary name, then
specialize the source back to its original name. -/
namespace LTF.B.FromTape
open LTF.A.Model HeadCheck
open Source (impS negS andS allS exS)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {a b c d x y : M}

def Rename (x y a b : M) :=
  Runs Raw.safe (pair x (pair y a)) (num 1) ∧
  Runs Raw.subst (pair x (pair y a)) b

def FreshFor (x a : M) := Runs Raw.free (pair x a) (num 0)

/-- Checked renamings go in opposite directions. The two open
matrices are compared at the same name. The payload implication
may use the source natural-number guard. -/
def Opened (x y a b c d : M) :=
  ∃ t i j u v,
    Rename y t (negS (andS c d)) (negS (andS u v)) ∧
    FreshFor t (allS y (negS (andS c d))) ∧
    Rename t x (negS (andS i j)) (negS (andS a b)) ∧
    FreshFor x (allS t (negS (andS i j))) ∧
    Implies i u ∧ Implies i (impS j v)

variable [IsPA M]

theorem Implies.bindAfter (r : Implies a b) (fr : FreshFor x a) :
    Implies a (allS x b) := by
  obtain ⟨wa,wb,ab⟩ := r
  have w := Syntax.imp wa wb
  have g := Prov.gen x ab w
  have ax := Logical.distRule (WellFormed.fromForm wa) (WellFormed.fromForm wb) fr
  have out := Syntax.all x wb
  have l := Prov.ax ax (Syntax.imp (Syntax.all x w) (Syntax.imp wa out))
  exact ⟨wa,out,Prov.mp l g (Syntax.imp wa out)⟩

theorem Rename.specialize (r : Rename x y a b) (wa : Formed a) (wb : Formed b) :
    Implies (allS x a) b := by
  have ax := Logical.specRule (WellFormed.fromForm wa) r.1 r.2
  have w := Syntax.all x wa
  exact ⟨w,wb,Prov.ax ax (Syntax.imp w wb)⟩

theorem Implies.guarded (ac : Implies a c) (bd : Implies a (impS b d)) :
    Implies (andS a b) (andS c d) := by
  obtain ⟨wa,wc,ac⟩ := ac
  obtain ⟨_,w,bd⟩ := bd
  obtain ⟨wb,wd⟩ := children w
  have left := Syntax.imp wc (Syntax.neg wd)
  have right := Syntax.imp wa (Syntax.neg wb)
  have cd : Local [a,impS c (negS d)] (impS c (negS d)) := .weak _ (.hyp left)
  have u : Local [a,impS c (negS d)] a := .hyp wa
  have nc := Local.mp cd (.mp (.leaf (Syntax.imp wa wc) ac) u)
  have step := Local.turn wb wd (.mp (.leaf (Syntax.imp wa w) bd) u)
  have pf := (Local.discharge left (Local.discharge wa (Local.mp step nc))).closed
  exact (show Implies (impS c (negS d)) (impS a (negS b)) from ⟨left,right,pf⟩).neg

theorem Opened.close (r : Opened x y a b c d) (ws : Formed (andS a b))
    (wt : Formed (andS c d)) :
    Implies (exS x (andS a b)) (exS y (andS c d)) := by
  obtain ⟨t,i,j,u,v,rt,ft,rs,fs,guard,body⟩ := r
  have middle := (guard.guarded body).neg
  have beginAt := rt.specialize (Syntax.neg wt) middle.1
  have via := (beginAt.trans middle).bindAfter ft
  have back := (rs.specialize middle.2.1 (Syntax.neg ws)).bindAfter fs
  exact (via.trans back).neg

end LTF.B.FromTape
