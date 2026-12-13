/- Adapted for the G14 column construction from LTF/UG3/FourBind.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.FourVary

/-! Bind one of the four slots. The argument is compiled for both
    structures with the same code. The quantifier on the two external
    tests is relativized to the corresponding structure. -/
namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

def bounded (v i : Nat) (p : Formula) := all i (imp (mem i v) p)
private def test (i : Nat) (p : Formula) := p.change i 56
private def renamed (v r i : Nat) (p : Formula) :=
  all 11 (all (if i = 31 then 56 else 31) (all (if i = 32 then 56 else 32)
    (all (if i = 33 then 56 else 33) (all (if i = 34 then 56 else 34)
      (imp (changed v i) (iff (query r 51 11) (test i p)))))))
private def quantifyAt (v r i : Nat) := each v r 10 (slot i) 51
private def external (v i : Nat) (p : Formula) := bounded v 56 (test i p)
private def core (v r i : Nat) (p : Formula) :=
  conj (conj (forward v i) (backward v i)) (renamed v r i p)
private def starts (v r i : Nat) (p : Formula) :=
  [mem 56 v,quantifyAt v r i,core v r i p]
private def ends (v r i : Nat) (p : Formula) :=
  [varAt v i,external v i p,core v r i p]

private def qLaw (v r i : Nat) := all 10 (imp (maps 10 6 v)
  (iff (query r 52 10) (quantifyAt v r i)))
private def witnessAt (i : Nat) := conj (mem 52 7) (conj (qLaw 3 8 i) (qLaw 4 9 i))
private def context (v r i : Nat) (p : Formula) := conj Four.axes
  (conj (qLaw v r i) (evalAt v r 51 p))

def checks (v r i : Nat) (p : Formula) := [
  Alpha.check 5 (evalAt v r 51 p) (renamed v r i p),
  Alpha.check 1 (external v i p) (bounded v i p),
  Alpha.check 1 (bounded v i p) (external v i p),
  (starts v r i p).all (fun a => !a.occurs 11),
  (ends v r i p).all (fun a => !a.occurs 56),
  !(test i p).occurs 11, !(query r 51 11).occurs 56,
  !(quantifyAt v r i).occurs 56, !(external v i p).occurs 11,
  !(core v r i p).occurs 56, !(core v r i p).occurs 11,
  clear (context v r i p)].all id

private theorem headCheck {a : Bool} {rest : List Bool} (ok : (a::rest).all id = true) :
    a = true ∧ rest.all id = true := by
  rw [List.all_cons,Bool.and_eq_true] at ok
  exact ok

private def universal (v r i : Nat) (p : Formula) (d : World v) (hi : Name i)
    (ok : checks v r i p = true) : Rule (context v r i p) (evalAt v r 52 (bounded v i p)) := by
  unfold checks at ok
  obtain ⟨rename,ok⟩ := headCheck ok
  obtain ⟨up,ok⟩ := headCheck ok
  obtain ⟨down,ok⟩ := headCheck ok
  obtain ⟨src,ok⟩ := headCheck ok
  obtain ⟨dst,ok⟩ := headCheck ok
  obtain ⟨testFree,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at testFree
  obtain ⟨qFree,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at qFree
  obtain ⟨eachFree,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at eachFree
  obtain ⟨exFree,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at exFree
  obtain ⟨free56,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at free56
  obtain ⟨free11,ok⟩ := headCheck ok
  rw [Bool.not_eq_true'] at free11
  obtain ⟨cleared,_⟩ := headCheck ok
  have a : Seq [core v r i p] (core v r i p) := Seq.top
  have read := a.second.spec.spec.spec.spec.spec
  have left : Seq (starts v r i p) (test i p) := by
    have x : Seq (starts v r i p) (quantifyAt v r i) := Seq.top.weak
    apply Seq.obtainEx (a.first.first.spec.weak.weak.mp Seq.top) _ (fresh src) testFree
    have b : Seq (conj (varAt v i) (changed v i)::starts v r i p)
        (conj (varAt v i) (changed v i)) := Seq.top
    exact (read.weak.weak.weak.mp b.second).first.mp (x.spec.weak.mp b.first)
  have right : Seq (ends v r i p) (query r 51 11) := by
    have x : Seq (ends v r i p) (external v i p) := Seq.top.weak
    apply Seq.obtainEx (a.first.second.spec.weak.weak.mp Seq.top) _ (fresh dst) qFree
    have b : Seq (conj (mem 56 v) (changed v i)::ends v r i p)
        (conj (mem 56 v) (changed v i)) := Seq.top
    exact (read.weak.weak.weak.mp b.second).second.mp (x.spec.weak.mp b.first)
  have f : Seq [core v r i p] (imp (quantifyAt v r i) (external v i p)) :=
    (Seq.gen 56 left.intro (Fresh.cons (by simp [Fresh,free56]) eachFree)).intro
  have g : Seq [core v r i p] (imp (external v i p) (quantifyAt v r i)) :=
    (Seq.gen 11 right.intro (Fresh.cons (by simp [Fresh,free11]) exFree)).intro
  have rel := Seq.pair (Seq.intro (changeBinders (f.weak.mp Seq.top) up))
    (Seq.intro (g.weak.mp (changeBinders Seq.top down)))
  let Γ := [env v 10,context v r i p]
  have h : Seq Γ (context v r i p) := Seq.top.weak
  have e : Seq Γ (env v 10) := Seq.top
  have u := (Seq.mp.liftTree (vary v i d hi)).mp (Seq.pair h.first e)
  have k := (Seq.mp.liftTree rel.intro.proof).mp (Seq.pair u (changeBinders h.second.second rename))
  exact (close (chain (h.second.first.spec.mp e.first) k).intro cleared).intro.proof

private def create : Tree (all 50 (imp system (imp (mem 50 6) (imp (mem 51 7)
    (ex 52 (conj (mem 52 7) (conj
      (all 10 (imp (maps 10 6 3) (iff (query 8 52 10) (each 3 8 10 50 51))))
      (all 10 (imp (maps 10 6 4) (iff (query 9 52 10) (each 4 9 10 50 51))))))))))) := by
  let Γ := [mem 51 7,mem 50 6,system]
  let Δ := tag 4 52 50 51 :: Γ
  have h : Seq Δ system := Seq.top.weak.weak.weak
  have k : Seq Δ (need 4 6 7) := Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top)
  have u := h.first.first.second.second.spec.spec.spec.mp k
  have x := (h.second.first.spec.weak.mp (Seq.top (p := maps 10 6 3))).second.second.spec.spec.spec.mp k.weak
  have y := (h.second.second.spec.weak.mp (Seq.top (p := maps 10 6 4))).second.second.spec.spec.spec.mp k.weak
  have a := Seq.gen 10 x.intro (fresh (by decide))
  have b := Seq.gen 10 y.intro (fresh (by decide))
  have w := Seq.witness 52 (Seq.pair u (Seq.pair a b))
  have d := Seq.obtainEx (Seq.mp.liftTree (tagExists 4)) w (fresh (by decide)) (by decide)
  exact .generalize 50 d.intro.intro.intro.proof

private def construct (i : Nat) (hi : Name i) :
    Rule system (imp (mem (slot i) 6) (imp (mem 51 7) (ex 52 (witnessAt i)))) := by
  have t := Seq.mp.liftTree (Δ := []) create
  cases (slotCase i hi)
  · exact (t.inst 20 (by decide)).proof
  · exact (t.inst 21 (by decide)).proof
  · exact (t.inst 23 (by decide)).proof
  · exact (t.inst 24 (by decide)).proof

structure Bind (i : Nat) (p q : Formula) : Prop where
  body : Alpha.check 2 (coded p q) (ex 51 (codeAt 51 p q)) = true
  freshBody : (codeAt 51 p q).occurs 52 = false
  freshOutput : (coded (bounded 3 i p) (bounded 4 i q)).occurs 51 = false
  low : checks 3 8 i p = true
  high : checks 4 9 i q = true

def bind (i : Nat) (hi : Name i) {p q : Formula} (a : Proves p q) (ok : Bind i p q) :
    Proves (bounded 3 i p) (bounded 4 i q) := by
  have h : Seq [frame] frame := Seq.top
  have x := changeBinders ((Seq.mp.liftTree a).mp h) ok.body
  have u := ((Seq.mp.liftTree (construct i hi)).mp h.second).mp
    ((Seq.mp.liftTree (getSlot hi)).mp h.first)
  have d : Seq [frame] (coded (bounded 3 i p) (bounded 4 i q)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) ok.freshOutput
    have c : Seq [codeAt 51 p q,frame] (codeAt 51 p q) := Seq.top
    apply Seq.obtainEx (u.weak.mp c.first) _ (Fresh.cons (fresh (by decide)) ok.freshBody)
      (by simp [coded,ex,occurs])
    have t : Seq [witnessAt i,codeAt 51 p q,frame] (witnessAt i) := Seq.top
    have l := (Seq.mp.liftTree (universal 3 8 i p (Or.inl rfl) hi ok.low)).mp
      (Seq.pair h.first.weak.weak (Seq.pair t.second.first c.second.first.weak))
    have r := (Seq.mp.liftTree (universal 4 9 i q (Or.inr rfl) hi ok.high)).mp
      (Seq.pair h.first.weak.weak (Seq.pair t.second.second c.second.second.weak))
    exact Seq.witness 52 (Seq.pair t.first (Seq.pair l r))
  exact d.intro.proof

end LTF.UG2.Column.Three
