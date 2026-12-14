import LTF.U1.Readout

/-! Transport the scopes of graph occurrences in the digit formula.
Each proof is split at the five clauses of a recursion history. -/
set_option maxRecDepth 8192

namespace LTF.UD1.IterScale
open LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1

def same {p : Formula} : Rule p p := (Seq.self (Γ:=[]) p).proof

def paired {a b c d : Formula} (x : Rule a c) (y : Rule b d) :
    Rule (conj a b) (conj c d) := by
  have h : Seq [conj a b] (conj a b) := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree x).mp h.first) ((Seq.mp.liftTree y).mp h.second)).intro.proof

def history {a b p q : Formula} {i j : Nat}
    (s : q.allowed j i = true) (t : (ex j q).occurs i = false)
    (d : Rule p (q.change j i)) :
    Rule (conj a (conj b (ex i p))) (conj a (conj b (ex j q))) := by
  have h : Seq [p] (q.change j i) := ⟨d⟩
  have k : Seq [p] (ex j q) := by
    have n : Seq [all j (neg q),p] (all j (neg q)) := Seq.top
    exact Seq.deny h.weak (n.inst i s)
  exact paired same (paired same (forgetOne i t k.intro.proof))

def pieces {a b c d e f g h k l : Formula}
    (pairs : Rule a f) (single : Rule b g) (seed : Rule c h) (step : Rule d k)
    (last : Rule e l) :
    Rule (conj a (conj b (conj c (conj d e)))) (conj f (conj g (conj h (conj k l)))) :=
  paired pairs (paired single (paired seed (paired step last)))

def under {i j : Nat} {a b p q : Formula}
    (f : (all i (imp a p)).occurs j = false)
    (s : ((imp b q).change j i).allowed i j = true)
    (e : ((imp b q).change j i).change i j = imp b q)
    (u : Rule (b.change j i) a) (v : Rule p (q.change j i)) :
    Rule (all i (imp a p)) (all j (imp b q)) := by
  let r := all i (imp a p)
  have h : Seq [r] r := Seq.top
  have x : Seq [b.change j i,r] a := (Seq.mp.liftTree u).mp Seq.top
  have y := (Seq.mp.liftTree v).mp (h.spec.weak.mp x)
  have d : Seq [r] ((imp b q).change j i) := y.intro
  have w := Seq.gen i d (by simp [Fresh,r,occurs])
  have t : Seq [r] (((imp b q).change j i).change i j) := w.inst j s
  rw [e] at t
  exact (Seq.gen j t (by simp [Fresh,r,f])).intro.proof

def rewind {a b p q : Formula} {i j : Nat}
    (s : (p.change i j).allowed j i = true) (e : (p.change i j).change j i = p)
    (f : (all j (neg (p.change i j))).occurs i = false)
    (d : Rule (p.change i j) q) :
    Rule (conj a (conj b (ex i p))) (conj a (conj b (ex j q))) := by
  let t := all j (neg (p.change i j))
  have n : Seq [t,ex i p] t := Seq.top
  have u : Seq [t,ex i p] (neg ((p.change i j).change j i)) := n.inst i s
  rw [e] at u
  have z : Fresh i [ex i p] := by simp [Fresh,ex,occurs]
  have v := Seq.gen i u (z.cons f)
  have r : Seq [ex i p] (ex j (p.change i j)) := Seq.deny v Seq.top.weak
  exact paired same (paired same (cut r.intro.proof (Stage.liftEx j d)))

def backward {i j : Nat} {a b p q : Formula}
    (f : (all i (imp a p)).occurs j = false)
    (s : (imp a p).allowed i j = true)
    (u : Rule b (a.change i j)) (v : Rule (p.change i j) q) :
    Rule (all i (imp a p)) (all j (imp b q)) := by
  let r := all i (imp a p)
  have h : Seq [r] r := Seq.top
  have x : Seq [b,r] (a.change i j) := (Seq.mp.liftTree u).mp Seq.top
  have y := (Seq.mp.liftTree v).mp ((h.inst j s).weak.mp x)
  exact (Seq.gen j y.intro (by simp [Fresh,r,f])).intro.proof

def recast {p q v w : Formula} (a : Rule p q) (h : p = v) (t : q = w) : Rule v w := by
  rw [← h, ← t]
  exact a

private def add164Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 164) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add164 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 164) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add164Core))

private def add166Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add166 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add166Core))

private def add168Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add168 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add168Core))

private def add170Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add170Core))

private def add172Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add172 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add172Core))

private def add174Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add174 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add174Core))

private def mul168CoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 173) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def mul168Core : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast mul168CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mul168 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 168) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 mul168Core))

private def mul170CoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 175) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def mul170Core : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast mul170CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mul170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 mul170Core))

private def mul172CoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 177) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def mul172Core : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast mul172CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mul172 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 172) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 mul172Core))

private def mul174CoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 179) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def mul174Core : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast mul174CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mul174 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 174) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 mul174Core))

private def pow166CoreInnerInner : Rule
    (OpenB.read (B.ArithGraph.addition (168 : Fin 176) 163 169))
    (OpenB.read (B.ArithGraph.addition (168 : Fin 170) 163 169)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def pow166CoreInner : Rule
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 171) 140 164))
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast pow166CoreInnerInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def pow166Core : Rule
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast pow166CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def pow166 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 166) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 pow166Core))

private def pow170CoreInnerInner : Rule
    (OpenB.read (B.ArithGraph.addition (168 : Fin 180) 163 169))
    (OpenB.read (B.ArithGraph.addition (168 : Fin 170) 163 169)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def pow170CoreInner : Rule
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 175) 140 164))
    (OpenB.read (B.ArithGraph.multiplication (163 : Fin 165) 140 164)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast pow170CoreInnerInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def pow170Core : Rule
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact same
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply backward
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast pow170CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def pow170 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 170) 141 142))
    (OpenB.read (B.ArithGraph.exponentiation (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 pow170Core))

private def add165Core : Rule
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142)) := by
  apply rewind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def add165 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.addition (140 : Fin 165) 141 142))
    (OpenB.read (B.ArithGraph.addition (140 : Fin 160) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 add165Core))

private def mul160CoreInner : Rule
    (OpenB.read (B.ArithGraph.addition (163 : Fin 165) 140 164))
    (OpenB.read (B.ArithGraph.addition (163 : Fin 170) 140 164)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

private def mul160Core : Rule
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 165) 141 142)) := by
  apply history
  · decide +kernel
  · decide +kernel
  apply pieces
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)
  · apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact same
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    apply under
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact Alpha.sound 140 _ _ (by decide +kernel)
    exact recast mul160CoreInner (by decide +kernel) (by decide +kernel)
  · exact Alpha.sound 140 _ _ (by decide +kernel)

def mul160 : Tree (all 140 (all 141 (all 142 (imp
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 160) 141 142))
    (OpenB.read (B.ArithGraph.multiplication (140 : Fin 165) 141 142)))))) :=
  Tree.generalize 140 (Tree.generalize 141 (Tree.generalize 142 mul160Core))


#print axioms add174
#print axioms mul174
#print axioms pow170
end LTF.UD1.IterScale
