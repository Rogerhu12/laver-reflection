import LTF.UG3.RankRange

/-! Pairs of quantified variables whose joint test bounds both
coordinates. Functionality needs no external range assumption. -/
namespace LTF.UG3.Inward.Ranks
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula LTF.U1
open Relativize (rel Same)
open EntryCanon (query)
open AtomicClause (maps)
set_option maxRecDepth 8192

variable {Γ : List Formula} {r i j : Nat} {p q : Formula}

def allBoth (z : Seq Γ (imp p (twoPoints r i j)))
    (h : Same (mem j r::mem i r::Γ) r p)
    (d : Same (p::mem j r::mem i r::Γ) r q)
    (fi : Fresh i Γ) (fj : Fresh j (mem i r::Γ)) :
    Same Γ r (all i (all j (imp p q))) := by
  have b : Seq (mem i r::Γ) (imp p (mem j r)) := Seq.intro (z.weak.weak.mp Seq.top).second
  have k := Relativize.underAll h d b fj
  let t := Relativize.inside r i (all j (imp p q))
  have c : Seq (t::Γ) t := Seq.top
  have e : Seq (t::Γ) (imp p q) :=
    Seq.intro ((c.spec.weak.mp (z.weak.weak.mp Seq.top).first).spec.mp Seq.top)
  have f : Fresh j Γ := fun a ha => fj a (List.mem_cons_of_mem _ ha)
  have g := fj (mem i r) (by simp)
  have a := Seq.gen j e (f.cons (by simp [t,Relativize.inside,occurs] at g ⊢ <;> simp_all))
  have y := Seq.gen i a (fi.cons (by simp [t,Relativize.inside,occurs]))
  exact Relativize.universal k y.intro fi

def exBoth (z : Seq Γ (imp p (twoPoints r i j)))
    (d : Same (mem j r::mem i r::Γ) r p)
    (fi : Fresh i Γ) (fj : Fresh j (mem i r::Γ)) :
    Same Γ r (ex i (ex j p)) := by
  have b : Seq (mem i r::Γ) (imp p (mem j r)) := Seq.intro (z.weak.weak.mp Seq.top).second
  have k := Relativize.existential d (Relativize.findsWhen p b fj) fj
  have f : Fresh j Γ := fun a ha => fj a (List.mem_cons_of_mem _ ha)
  have a : Seq Γ (imp (ex j p) (mem i r)) := by
    apply Seq.intro
    apply Seq.obtainEx Seq.top _ (f.cons (by simp [ex,occurs])) (fj (mem i r) (by simp))
    exact (z.weak.weak.mp Seq.top).first
  exact Relativize.existential k (Relativize.findsWhen _ a fi) fi

def sameAt (x : Seq Γ (coordinateTest r p i j)) (a : Seq Γ (mem i r))
    (b : Seq Γ (mem j r)) : Same Γ r p :=
  Seq.pair (Seq.intro (x.first.weak.mp Seq.top).second) (x.second.mp (Seq.pair a b))

def room (d : Seq Γ (Endpoint.trans 200)) : Space Γ 200 :=
  space d (Alpha.convert d (by decide)) (by decide) (by decide) (by decide) (by decide)

def lookups := all 64 (all 65 (coordinateTest 200 (query 52 64 65) 64 65))
def laws := conj (Relative.model 200) lookups

def readLaws (u : RankInputs) : Rule (Relative.model 200) (imp (mem 52 200) laws) := by
  let Γ := [mem 52 200,Relative.model 200]
  have h : Seq Γ (Relative.model 200) := Seq.top.weak
  have d := (Seq.mp.liftTree u.entries200).mp h.first
  have k : Seq Γ (all 64 (all 65 (imp (mem 52 200)
      (coordinateTest 200 (query 52 64 65) 64 65)))) := d.inst 52 (by decide)
  have s := Seq.gen 64 (Seq.gen 65 (k.spec.spec.mp Seq.top) (fresh (by decide))) (fresh (by decide))
  exact (Seq.pair h s).intro.intro.proof

private def range := all 36 (all 37 (imp (query 52 36 37) (mem 37 200)))
private def insideRange : Rule lookups range := by
  have h : Seq [lookups] lookups := Seq.top
  have d : Seq [lookups] (coordinateTest 200 (query 52 36 37) 36 37) :=
    (h.inst 36 (by decide)).inst 37 (by decide)
  have t := Seq.gen 37 (Seq.intro (d.first.weak.mp Seq.top).first.second) (fresh (by decide))
  exact (Seq.gen 36 t (fresh (by decide))).intro.proof

private def tautology : Tree (rel 200 range) := by
  let Γ := [mem 37 200,mem 36 200]
  have d : Seq Γ (imp (rel 200 (query 52 36 37)) (mem 37 200)) := Seq.intro Seq.top.weak
  have s := Seq.gen 37 d.intro (fresh (by decide))
  exact (Seq.gen 36 s.intro (fresh (by decide))).proof

def functionOn (u : RankInputs) : Rule laws (imp (mem 51 200)
    (imp (mem 52 200) (sameIn 200 graph))) := by
  let Γ := [mem 52 200,mem 51 200,laws]
  have h : Seq Γ laws := Seq.top.weak.weak
  have d := (Seq.mp.liftTree u.maps200).mp h.first.first
  have a : Seq Γ (imp (mem 52 200) (imp (mem 51 200) (sameIn 200 (maps 52 51 200)))) :=
    ((d.inst 52 (by decide)).inst 51 (by decide)).inst 200 (by decide)
  have k := (a.mp Seq.top).mp Seq.top.weak
  have x := (Seq.mp.liftTree insideRange).mp h.second
  have y : Seq Γ (rel 200 range) := Seq.mp.liftTree tautology
  have p : Seq Γ (imp graph (rel 200 graph)) :=
    Seq.intro (k.first.weak.mp (Seq.pair Seq.top x.weak)).first
  have q : Seq Γ (imp (rel 200 graph) graph) :=
    Seq.intro (k.second.weak.mp (Seq.pair Seq.top y.weak)).first
  exact (Seq.pair p q).intro.intro.intro.proof

end LTF.UG3.Inward.Ranks
