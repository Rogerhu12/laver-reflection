import LTF.F.Valuation

/-! Read consecutive numeral names from one coded history. The
induction invariant quantifies over *all* histories through i. It
imposes no test at positions beyond the one currently being read. -/
namespace LTF.F.Internal.Paths
open Laver.Arith
open Laver.Arith.Term (var num)
variable {n m : Nat} {Γ : Context n}

/-- Arguments of g are the list, the index and the result. -/
def args (h k x : Term n) : Sub 3 n :=
  Fin.cases (motive := fun _ => Term n) h
    (Fin.cases (motive := fun _ => Term n) k (fun _ => x))

def get (g : Form 3) (h k x : Term n) : Form n :=
  g.sub (args h k x)

def edge (g : Form 3) (h k : Term n) : Form n :=
  .all (.imp (get g h.lift k.lift (var 0))
    (get g h.lift (Laver.Arith.next k.lift) (Laver.Arith.next (var 0))))

def path (g : Form 3) (h k : Term n) : Form n :=
  .and (get g h (num 0) (num 0))
    (.all (.imp (.lt (var 0) k.lift) (edge g h.lift (var 0))))

def track (g : Form 3) (k x : Term n) : Form n :=
  .all (.imp (path g (var 0) k.lift) (get g (var 0) k.lift x.lift))

def cells (g : Form 3) : Form 9 := track g (var 1) (var 0)

theorem get_sub (g : Form 3) (h k x : Term n) (s : Sub n m) :
    (get g h k x).sub s = get g (h.sub s) (k.sub s) (x.sub s) := by
  unfold get
  rw [Trace.twice]
  apply congrArg (fun f => g.sub f)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem edge_sub (g : Form 3) (h k : Term n) (s : Sub n m) :
    (edge g h k).sub s = edge g (h.sub s) (k.sub s) := by
  simp only [edge, Form.sub, get_sub, Laver.Arith.next, Term.sub, Trace.under] <;> rfl

theorem path_sub (g : Form 3) (h k : Term n) (s : Sub n m) :
    (path g h k).sub s = path g (h.sub s) (k.sub s) := by
  simp only [path, Form.and, Form.sub, get_sub, edge_sub, Term.sub, Trace.under] <;> rfl

theorem track_sub (g : Form 3) (k x : Term n) (s : Sub n m) :
    (track g k x).sub s = track g (k.sub s) (x.sub s) := by
  simp only [track, Form.sub, path_sub, get_sub, Trace.under] <;> rfl

def SelfRule : Prop := ∀ {m} {Δ : Context m} (t : Term m),
  Proof Δ (.lt t (Laver.Arith.next t))

/-- Discard the last edge while keeping exactly the same table. -/
theorem shorten (g : Form 3) (step : Valuation.SuccRule) {Δ : Context 10}
    (p : Proof Δ (path g (var 0) (Laver.Arith.next (var 2)))) :
    Proof Δ (path g (var 0) (var 2)) := by
  refine .pair p.fst (.gen (.intro ?_))
  exact (p.snd.fresh.more _).mp (step (.here _ _))

/-- Use the last edge only after establishing the predecessor value. -/
theorem last (g : Form 3) (self : SelfRule) {Δ : Context 10}
    (p : Proof Δ (path g (var 0) (Laver.Arith.next (var 2))))
    (x : Proof Δ (get g (var 0) (var 2) (var 1))) :
    Proof Δ (get g (var 0) (Laver.Arith.next (var 2)) (Laver.Arith.next (var 1))) := by
  have k := p.snd.spec (var 2)
  change Proof Δ ((Form.imp (.lt (var 0) (Laver.Arith.next (var 3)))
    (edge g (var 1) (var 0))).inst (var 2)) at k
  rw [Form.inst, Form.sub, edge_sub] at k
  have e : Proof Δ (edge g (var 0) (var 2)) := k.mp (self (var 2))
  have m := e.spec (var 1)
  change Proof Δ ((Form.imp (get g (var 1) (var 3) (var 0))
    (get g (var 1) (Laver.Arith.next (var 3)) (Laver.Arith.next (var 0)))).inst (var 1)) at m
  rw [Form.inst, Form.sub, get_sub, get_sub] at m
  exact m.mp x

theorem zero {Δ : Context 6} (param : Form 8) (g : Form 3) :
    Proof Δ (.all (Valuation.chain param (cells g)).base) := by
  change Proof Δ (.all (((cells g).inst (var 0)).inst (num 0)))
  unfold cells Form.inst
  rw [track_sub, track_sub]
  change Proof Δ (.all (track g (num 0) (num 0)))
  exact .gen (.gen (.intro (.fst (.here _ _))))

theorem move {Δ : Context 6} (param : Form 8) (g : Form 3)
    (step : Valuation.SuccRule) (self : SelfRule) :
    Proof Δ (.all (Valuation.chain param (cells g)).succ) := by
  let cut := (Valuation.active param).sub (succSub 7)
  change Proof Δ (.all (.all (.imp cut
    (.all (.imp (cells g) ((cells g).sub (Trace.advance 7)))))))
  unfold cells
  rw [track_sub]
  let old := track g (var 1) (var 0) (n := 9)
  let Γ₀ := raiseCtx (cut :: raiseCtx (raiseCtx Δ))
  let q := path g (var 0) (Laver.Arith.next (var 2)) (n := 10)
  have prev := (Proof.here old Γ₀).fresh.more q
  apply Proof.gen
  apply Proof.gen
  apply Proof.intro
  apply Proof.gen
  apply Proof.intro
  change Proof (old :: Γ₀)
    (track g (Laver.Arith.next (var 1)) (Laver.Arith.next (var 0)))
  apply Proof.gen
  apply Proof.intro
  have p := Proof.here q (raiseCtx (old :: Γ₀))
  exact last g self p (prev.mp (shorten g step p))

/-- Joint PA derivation for arbitrary list code, trial and parameters. -/
theorem all {Δ : Context 6} (param : Form 8) (g : Form 3)
    (step : Valuation.SuccRule) (self : SelfRule) :
    Proof Δ (.all (.all (Valuation.chain param (cells g)).correct)) :=
  .gen ((Valuation.chain param (cells g)).inductionPA
    (zero param g (Δ := Δ)).fresh
    (Valuation.down param (cells g) step (Δ := Δ)).fresh
    (move param g step self (Δ := Δ)).fresh)

#check all
#print axioms zero
#print axioms move
#print axioms all
end LTF.F.Internal.Paths
