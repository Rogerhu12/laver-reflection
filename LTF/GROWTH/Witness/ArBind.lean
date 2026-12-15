import LTF.GROWTH.Witness.ArCompile

/-! Opening the two unbounded binders. At each step the new temporary
name lies above both complete formulas and the accumulated context.
A universal input reverses the natural guard, so both implications
between the two guards are needed. -/
namespace LTF.B.FromTape.Witness.Walk.Restricted
open LTF.A.Model
open Source (equal negS impS andS allS exS)
open Translate (Derives high guardAt)
open Translate.Graph (natZ)
open LTF.B.FromTape.Syntax (Formed)
open Paired (FormulaLink)
open MatrixEnv (Bi)
open Bounded (bind highPos formedNat)
variable {M : Type} [Ops M] [IsPA M] {d f p C G H N a b : M}

private theorem useProof {Γ : List M} (h : Implies a b) (p : Local Γ a) : Local Γ b :=
  .mp (.leaf (Syntax.imp h.1 h.2.1) h.2.2) p

private theorem guardedImp (back : Implies H G) (low : Implies G N)
    (h : Under (andS C N) a b) : Under C (impS G a) (impS H b) := by
  have wc := (children (Bottom.inner h.1)).1
  have ⟨wa,wb⟩ := children h.2.1
  have f := Syntax.imp low.1 wa
  have z : Local [H,impS G a,C] C := .weak _ (.weak _ (.hyp wc))
  have u : Local [H,impS G a,C] G := useProof back (.hyp back.1)
  have v := Local.mp (useProof h (z.combine (useProof low u))) (.mp (.weak _ (.hyp f)) u)
  exact ⟨wc,Syntax.imp f (Syntax.imp back.1 wb),
    (Local.discharge wc (Local.discharge f (Local.discharge back.1 v))).closed⟩

private theorem guardedAnd (go : Implies G H) (low : Implies G N)
    (h : Under (andS C N) a b) : Under C (andS G a) (andS H b) := by
  have wc := (children (Bottom.inner h.1)).1
  have z : Implies (andS C G) (andS C N) :=
    (Implies.imp (Implies.refl wc) low.neg).neg
  exact Under.guard go (z.trans h)

def Carry (d f p : M) := Formed f ∧ FormulaLink (E NaturalValues) d f p

def rawSome (d f : M) := exS d (andS (natZ d (S d)) f)
def newSome (d p : M) := exS (high d) (andS (guardAt d) p)
def rawEvery (d f : M) := allS d (impS (natZ d (S d)) f)
def newEvery (d p : M) := allS (high d) (impS (guardAt d) p)

theorem Carry.more (h : Carry (S d) f p) :
    Carry d (rawSome d f) (newSome d p) := by
  have old := Syntax.ex d (Syntax.conj (formedNat d (S d)) h.1)
  have new := Syntax.ex (high d) (Syntax.conj (Translate.guardAt_formed d) h.2.1)
  refine ⟨old,new,?_⟩
  intro C r w env₀
  have run := env.mp env₀
  obtain ⟨m,n,rfl,rfl,prev⟩ := Run.binder run
  have ⟨wm,wn⟩ := prev.forms h.1 h.2.1
  refine bind (x := d) (y := high d) false (S (S (S (S d))))
    (Syntax.conj (formedNat d (S d)) wm) (Syntax.conj (Translate.guardAt_formed d) wn) ?_
  intro t s u low small bound hs hu
  obtain ⟨i,a,rfl,hi,ha⟩ := Change.pullConj hs
  obtain ⟨j,b,rfl,hj,hb⟩ := Change.pullConj hu
  obtain ⟨rfl,rfl,cmp⟩ := Change.opened (lt_succ_self d) (highPos d) hi hj
  have step := prev.extend low small (lt_succ_self d) bound ha hb
  have k := h.2.2 _ _ _ (env.mpr step)
  exact ⟨Under.guard cmp.1 k.1,guardedAnd cmp.2 cmp.2 k.2⟩

theorem Carry.finish (h : Carry (S (num 0)) f p) :
    Formed (newEvery (num 0) p) ∧ Link (rawEvery (num 0) f) (newEvery (num 0) p) := by
  let d : M := num 0
  have wf := Syntax.imp (formedNat d (S d)) h.1
  have wp := Syntax.imp (Translate.guardAt_formed d) h.2.1
  have wc := Syntax.eqF (num 0 : M) (num 0)
  have start : Prov (initial : M) := Prov.gen (num 0) (Prov.ax (Logical.reflRule _) wc) wc
  have lift : Bi initial (rawEvery d f) (newEvery d p) := by
    refine bind (x := d) (y := high d) true (S (S (S (S d)))) wf wp ?_
    intro t s u low small bound hs hu
    obtain ⟨i,a,rfl,hi,ha⟩ := Change.pullImp hs
    obtain ⟨j,b,rfl,hj,hb⟩ := Change.pullImp hu
    obtain ⟨rfl,rfl,cmp⟩ := Change.opened (lt_succ_self d) (highPos d) hi hj
    have step := (Run.start f p).extend low small (lt_succ_self d) bound ha hb
    have k := h.2.2 _ _ _ (env.mpr step)
    exact ⟨guardedImp cmp.2 (Implies.refl cmp.1.1) k.1,guardedImp cmp.1 cmp.2 k.2⟩
  exact ⟨Syntax.all _ wp,Prov.mp lift.1.2.2 start lift.1.2.1⟩

#print axioms Carry.more
#print axioms Carry.finish
end LTF.B.FromTape.Witness.Walk.Restricted
