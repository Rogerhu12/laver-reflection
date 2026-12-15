import LTF.B.FromTape.PropositionalRows

/-! Conditional Hilbert transport. The single formula C accumulates
natural-number assumptions for an internal number of open witnesses. -/
namespace LTF.B.FromTape.Witness
open LTF.A.Model
open Source (impS negS allS andS exS)
open LTF.B.FromTape.Syntax (Formed)
variable {M : Type} [Ops M] {C a b c d x y t i j k w : M}

def Under (C a b : M) := Implies C (impS a b)

variable [IsPA M]

private theorem useLink {Γ : List M} (h : Implies a b) (p : Local Γ a) : Local Γ b :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) p

private theorem halves {Γ : List M} (p : Local Γ (andS a b)) :
    Local Γ a ∧ Local Γ b := by
  have ⟨wa,wn⟩ := children (Bottom.inner p.form)
  have wb := Bottom.inner wn
  constructor
  · have z : Local (negS a :: Γ) (impS a (negS b)) :=
      Local.discharge wa (Local.explode wa wn (.weak _ (.hyp (Syntax.neg wa))) (.hyp wa))
    exact Local.indirect wa z (.weak _ p)
  · have z : Local (negS b :: Γ) (impS a (negS b)) :=
      Local.discharge wa (.weak _ (.hyp wn))
    exact Local.indirect wb z (.weak _ p)

theorem Under.guard (ik : Implies i k) (h : Under (andS C i) j w) :
    Under C (andS i j) (andS k w) := by
  have wc := (children (Bottom.inner h.1)).1
  have ⟨wj,ww⟩ := children h.2.1
  have u := Syntax.conj ik.1 wj
  have v := Syntax.conj ik.2.1 ww
  have ⟨pi,pj⟩ := halves (show Local [andS i j,C] (andS i j) from .hyp u)
  have pc : Local [andS i j,C] C := .weak _ (.hyp wc)
  have pw := Local.mp (useLink h (pc.combine pi)) pj
  exact ⟨wc,Syntax.imp u v,(Local.discharge wc (Local.discharge u
    ((useLink ik pi).combine pw))).closed⟩

theorem Under.turn (h : Under C a b) : Under C (negS b) (negS a) := by
  have ⟨wa,wb⟩ := children h.2.1
  exact ⟨h.1,Syntax.imp (Syntax.neg wb) (Syntax.neg wa),
    (Local.discharge h.1 (Local.turn wa wb (useLink h (.hyp h.1)))).closed⟩

theorem Under.trim (h : Under C a b) (qa : Implies c a) (bq : Implies b d) :
    Under C c d := Implies.trans h (Implies.imp qa bq)

theorem Under.bind (h : Under C a b) (fc : FreshFor x C) (fa : FreshFor x a) :
    Under C a (allS x b) := by
  have ⟨wa,wb⟩ := children h.2.1
  have ax := Logical.distRule (WellFormed.fromForm wa) (WellFormed.fromForm wb) fa
  have goal := Syntax.imp wa (Syntax.all x wb)
  have g := Implies.bindAfter h fc
  exact g.trans ⟨g.2.1,goal,Prov.ax ax (Syntax.imp g.2.1 goal)⟩

/-- The temporary is quantified while C is still in scope. The final
generalization in the opposite direction acts on a closed implication. -/
theorem close (ws : Formed (andS a b)) (wt : Formed (andS c d))
    (rt : Rename y t (negS (andS c d)) (negS (andS k w)))
    (ft : FreshFor t (allS y (negS (andS c d)))) (fc : FreshFor t C)
    (rs : Rename t x (negS (andS i j)) (negS (andS a b)))
    (fs : FreshFor x (allS t (negS (andS i j))))
    (ik : Implies i k) (body : Under (andS C i) j w) :
    Under C (exS x (andS a b)) (exS y (andS c d)) := by
  have mid := (Under.guard ik body).turn
  have ⟨u,v⟩ := children mid.2.1
  have start := rt.specialize (Syntax.neg wt) u
  have via := (mid.trim start (Implies.refl v)).bind fc ft
  have back := (rs.specialize v (Syntax.neg ws)).bindAfter fs
  exact (via.trim (Implies.refl start.1) back).turn

end LTF.B.FromTape.Witness
