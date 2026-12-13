/- Adapted for the G14 column construction from LTF/UG3/Connectives.lean
   at 50af195d75f99bcf6ebd53366835ce4ce8dd7ead. -/
import LTF.UG2.Column.Transfer

namespace LTF.UG2.Column.Three
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

private def existsNot : Tree (ex 52 notCode) := by
  have t : Seq [] (all 31 (ex 32 SyntaxTags.negCode)) :=
    ⟨.generalize 31 SyntaxTags.negExists⟩
  have v : Seq [] (ex 52 notCode) := alpha (t.inst 51 (by decide)) (by decide)
  exact v.proof

private def negativeAt (v r : Nat) (p : Formula) := conj (negative v r)
  (conj (conj (mem 51 7) notCode) (evalAt v r 51 p))

private def notAt (v r : Nat) (p : Formula) (ok : clear (negativeAt v r p) = true) :
    Rule (negativeAt v r p) (evalAt v r 52 (neg p)) := by
  let a := negativeAt v r p
  let Γ := [env v 10,a]
  have h : Seq Γ a := Seq.top.weak
  have e : Seq Γ (env v 10) := Seq.top
  have x := (h.first.spec.mp e.first).spec.spec.mp h.second.first
  have y := h.second.second.spec.spec.spec.spec.spec.mp e
  have z : Seq Γ (iff (neg (query r 51 10)) (neg p)) :=
    Seq.pair (Seq.intro (Seq.deny (y.second.weak.weak.mp Seq.top) Seq.top.weak))
      (Seq.intro (Seq.deny (y.first.weak.weak.mp Seq.top) Seq.top.weak))
  exact (close (chain x z).intro ok).intro.proof

structure NotSafe (p q : Formula) : Prop where
  body : Alpha.check 2 (coded p q) (ex 51 (codeAt 51 p q)) = true
  freshBody : (codeAt 51 p q).occurs 52 = false
  freshOutput : (coded (neg p) (neg q)).occurs 51 = false
  low : clear (negativeAt 3 8 p) = true
  high : clear (negativeAt 4 9 q) = true

def deny {p q : Formula} (a : Proves p q) (ok : NotSafe p q) : Proves (neg p) (neg q) := by
  have h : Seq [frame] frame := Seq.top
  have x := changeBinders ((Seq.mp.liftTree a).mp h) ok.body
  have d : Seq [frame] (coded (neg p) (neg q)) := by
    apply Seq.obtainEx x _ (fresh (by decide)) ok.freshOutput
    have c : Seq [codeAt 51 p q,frame] (codeAt 51 p q) := Seq.top
    apply Seq.obtainEx (Seq.mp.liftTree existsNot) _ (Fresh.cons (fresh (by decide)) ok.freshBody)
      (by simp [coded,ex,occurs])
    have n : Seq [notCode,codeAt 51 p q,frame] negation := h.second.first.second.weak.weak
    have t := Seq.pair c.first.weak (Seq.top (p := notCode))
    have l := (Seq.mp.liftTree (notAt 3 8 p ok.low)).mp
      (Seq.pair n.second.first (Seq.pair t c.second.first.weak))
    have r := (Seq.mp.liftTree (notAt 4 9 q ok.high)).mp
      (Seq.pair n.second.second (Seq.pair t c.second.second.weak))
    exact Seq.witness 52 (Seq.pair (n.first.spec.spec.mp t) (Seq.pair l r))
  exact d.intro.proof

structure AndSafe (p q p' q' : Formula) : Prop where
  right : NotSafe p' q'
  join : Join p q (neg p') (neg q')
  outer : NotSafe (imp p (neg p')) (imp q (neg q'))

def andBoth {p q p' q' : Formula} (a : Proves p q) (b : Proves p' q')
    (ok : AndSafe p q p' q') : Proves (conj p p') (conj q q') :=
  deny (combine a (deny b ok.right) ok.join) ok.outer

structure IffSafe (p q p' q' : Formula) : Prop where
  left : Join p q p' q'
  right : Join p' q' p q
  join : AndSafe (imp p p') (imp q q') (imp p' p) (imp q' q)

def equiv {p q p' q' : Formula} (a : Proves p q) (b : Proves p' q')
    (ok : IffSafe p q p' q') : Proves (iff p p') (iff q q') :=
  andBoth (combine a b ok.left) (combine b a ok.right) ok.join

structure ExSafe (i : Nat) (p q : Formula) : Prop where
  body : NotSafe p q
  binder : Three.Bind i (neg p) (neg q)
  outer : NotSafe (bounded 3 i (neg p)) (bounded 4 i (neg q))

def choose (i : Nat) (hi : Name i) {p q : Formula} (a : Proves p q) (ok : ExSafe i p q) :
    Proves (neg (bounded 3 i (neg p))) (neg (bounded 4 i (neg q))) :=
  deny (Three.bind i hi (deny a ok.body) ok.binder) ok.outer

end LTF.UG2.Column.Three
