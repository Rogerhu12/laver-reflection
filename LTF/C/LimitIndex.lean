import LTF.C.LimitOrdinals
import LTF.C.LimitMotion

/-! A nonempty limit index in the old ordinal contains every internal
natural. Compare it to the specific omega provided in the seed. This
avoids assuming that the embedding fixes omega. -/
namespace LTF.C.Hilbert.C2.Geometry.LimitIndex
open LTF Formula
open OpenB (read)
open Statement (inductiveAtZero)
open LimitMotion (good between)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro a ha
  simpa using List.all_eq_true.mp h a ha

def natural (a : Nat) := inductiveAtZero.change 0 a
def correct := all 0 (iff (mem 0 60) inductiveAtZero)
def bound := conj (mem 60 82) correct
def facts := conj (orderAt 82) (conj bound (conj (mem 95 82) (good 95)))
private def inside := all 0 (imp inductiveAtZero (mem 0 82))
private def cmp (a b : Nat) := imp (neg (imp (neg (mem a b)) (eq a b))) (mem b a)

private def members : Rule facts inside := by
  let Γ := [inductiveAtZero,facts]
  have h : Seq Γ facts := Seq.top.weak
  have p := h.second.first
  have t : Seq Γ (imp (mem 60 82) (all 2 (imp (mem 2 60) (mem 2 82)))) :=
    h.first.first.inst 60 (by decide)
  have s : Seq Γ (imp (mem 0 60) (mem 0 82)) := (t.mp p.first).inst 0 (by decide)
  exact (Seq.gen 0 (s.mp (p.second.spec.second.mp Seq.top)).intro (fresh (by decide))).intro.proof

private def initial : Rule facts (Induction.base (mem 0 95)) := by
  let Γ := [vacuous 4,facts]
  have h : Seq Γ facts := Seq.top.weak
  have z : Seq Γ (vacuous 4) := Seq.top
  have m : Seq Γ (imp (natural 4) (mem 4 82)) :=
    ((Seq.mp.liftTree members).mp h).inst 4 (by decide)
  have a := m.mp ((Seq.mp.liftTree Induction.natBase).spec.mp z)
  have b : Seq Γ (imp (conj (mem 4 82) (mem 95 82)) (cmp 4 95)) :=
    (h.first.second.second.inst 4 (by decide)).inst 95 (by decide)
  have u := b.mp (Seq.pair a h.second.second.first)
  have e : Seq Γ (imp (neg (mem 4 95)) (eq 4 95)) :=
    Seq.raa (u.weak.mp Seq.top) ((z.inst 95 (by decide)).weak)
  have d : Seq Γ (mem 4 95) :=
    Seq.raa (eqMove (e.weak.mp Seq.top) z.weak (by decide)) h.second.second.second.first.weak
  exact (Seq.gen 4 d.intro (fresh (by decide))).intro.proof

private def split := conj (mem 4 21) (mem 21 95)
private def before := conj (transitive 4) (conj (transitive 5) (conj (succAt 4 5) (cmp 5 95)))
private def successor : Rule before (imp (between 4 95) (mem 5 95)) := by
  let Γ := [split,before]
  have h : Seq Γ before := Seq.top.weak
  have w : Seq Γ split := Seq.top
  have n : Seq Γ (neg (mem 4 4)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 4 (by decide)
  have t : Seq Γ (imp (mem 21 4) (all 2 (imp (mem 2 21) (mem 2 4)))) :=
    h.first.inst 21 (by decide)
  have v : Seq (mem 21 4::Γ) (imp (mem 4 21) (mem 4 4)) :=
    (t.weak.mp Seq.top).inst 4 (by decide)
  have b := Seq.deny (v.mp w.first.weak) n.weak
  have s : Seq Γ (iff (mem 21 5) (imp (neg (mem 21 4)) (eq 21 4))) :=
    h.second.second.first.inst 21 (by decide)
  have k : Seq Γ (neg (mem 21 5)) :=
    Seq.deny (eqMove ((s.first.weak.mp Seq.top).mp b.weak) w.first.weak (by decide)) n.weak
  have d : Seq Γ (imp (mem 95 5) (all 2 (imp (mem 2 95) (mem 2 5)))) :=
    h.second.first.inst 95 (by decide)
  have e : Seq (mem 95 5::Γ) (imp (mem 21 95) (mem 21 5)) :=
    (d.weak.mp Seq.top).inst 21 (by decide)
  have r := Seq.deny (e.mp w.second.weak) k.weak
  have l : Seq Γ (imp (neg (mem 5 95)) (eq 5 95)) :=
    Seq.raa (h.second.second.second.weak.mp Seq.top) r.weak
  have p : Seq Γ (mem 5 95) := Seq.raa w.second.weak (eqMove (l.weak.mp Seq.top) k.weak (by decide))
  exact (Height.unpack [21] p (by decide)).intro.intro.proof

private def steps : Rule facts (Induction.onNaturals (mem 0 95)) := by
  let Γ := [succAt 4 5,mem 4 95,natural 4,facts]
  have h : Seq Γ facts := Seq.top.weak.weak.weak
  have a : Seq Γ (natural 4) := Seq.top.weak.weak
  have s : Seq Γ (succAt 4 5) := Seq.top
  have b := ((Seq.mp.liftTree Induction.natStep).spec.mp a).spec.mp s
  have m := (Seq.mp.liftTree members).mp h
  have x : Seq Γ (mem 4 82) := (m.inst 4 (by decide)).mp a
  have y : Seq Γ (mem 5 82) := (m.inst 5 (by decide)).mp b
  have t : Seq Γ (transitive 4) := (h.first.second.first.inst 4 (by decide)).mp x
  have u : Seq Γ (transitive 5) := (h.first.second.first.inst 5 (by decide)).mp y
  have v : Seq Γ (imp (conj (mem 5 82) (mem 95 82)) (cmp 5 95)) :=
    (h.first.second.second.inst 5 (by decide)).inst 95 (by decide)
  have r := v.mp (Seq.pair y h.second.second.first)
  have j : Seq Γ (imp (mem 4 95) (between 4 95)) :=
    h.second.second.second.second.inst 4 (by decide)
  have p := ((Seq.mp.liftTree successor).mp
    (Seq.pair t (Seq.pair u (Seq.pair s r)))).mp (j.mp Seq.top.weak)
  have e := Seq.gen 5 p.intro (fresh (by decide))
  exact (Seq.gen 4 e.intro.intro (fresh (by decide))).intro.proof

def allFinite : Rule facts (Induction.result (mem 0 95)) := by
  have a : Seq [facts] (Induction.base (mem 0 95)) := ⟨initial⟩
  have b : Seq [facts] (Induction.onNaturals (mem 0 95)) := ⟨steps⟩
  let d := Induction.guardedProof (mem 0 95) ⟨by decide,by decide,by decide,by decide⟩
  exact (((Seq.mp.liftTree d).mp a).mp b).intro.proof

def beforeOmega := imp (neg (mem 60 95)) (eq 60 95)
def omegaLe : Rule facts beforeOmega := by
  have h : Seq [facts] facts := Seq.top
  have m := (Seq.mp.liftTree allFinite).mp h
  have n : Seq [facts] (neg (mem 95 95)) :=
    (Seq.mp.liftTree (Tree.generalize 20 CriticalMove.noSelf)).inst 95 (by decide)
  have t : Seq [facts] (iff (mem 95 60) (natural 95)) := h.second.first.second.inst 95 (by decide)
  have f : Seq [facts] (imp (natural 95) (mem 95 95)) := m.inst 95 (by decide)
  have r : Seq [facts] (neg (mem 95 60)) := Seq.deny (f.weak.mp (t.first.weak.mp Seq.top)) n.weak
  have u : Seq [facts] (imp (conj (mem 60 82) (mem 95 82)) (cmp 60 95)) :=
    (h.first.second.second.inst 60 (by decide)).inst 95 (by decide)
  have e := u.mp (Seq.pair h.second.first.first h.second.second.first)
  have p : Seq [facts] beforeOmega := Seq.raa (e.weak.mp Seq.top) r.weak
  exact p.intro.proof

private def data := conj (orderAt 82) (conj (mem 95 82) (conj (good 95)
  (conj (mem 95 27) (transitive 27))))
private def goal := ex 60 (conj (mem 60 27) correct)
private def lower : Rule data (imp (ex 60 bound) goal) := by
  let Γ := [bound,data]
  have h : Seq Γ data := Seq.top.weak
  have w : Seq Γ bound := Seq.top
  have s := h.second.second
  have l := (Seq.mp.liftTree omegaLe).mp (Seq.pair h.first (Seq.pair w (Seq.pair h.second.first s.first)))
  have t : Seq Γ (imp (mem 60 95) (mem 60 27)) :=
    ((s.second.second.inst 95 (by decide)).mp s.second.first).inst 60 (by decide)
  have u : Seq (neg (mem 60 27)::Γ) (neg (mem 60 95)) :=
    Seq.deny (t.weak.weak.mp Seq.top) Seq.top.weak
  have e : Seq Γ (mem 60 27) := Seq.raa s.second.first.weak (eqMove (l.weak.mp u) (Seq.top : Seq (neg (mem 60 27)::Γ) (neg (mem 60 27))) (by decide))
  have v := Seq.witness 60 (Seq.pair e w.second)
  exact (Height.unpack [60] v (by decide)).intro.intro.proof

def above (a : Fin 100) := read (B.EmbeddingFormula.aboveOmega a)
def aboveOmega : Rule seed (imp (good 95) (above 27)) := by
  let Γ := [good 95,seed]
  have h : Seq Γ seed := Seq.top.weak
  have l := (Seq.mp.liftTree seedOrdinals).mp h
  have a := h.second.first
  have o : Seq Γ (orderAt 82) := Alpha.convert a.first.first (by decide +kernel)
  have t : Seq Γ (transitive 27) := Alpha.convert l.second.second.second.second.first.first (by decide)
  have z := h.second.second.second.second.second.second.second.first
  have d : Seq Γ data := Seq.pair o (Seq.pair l.first (Seq.pair Seq.top (Seq.pair z t)))
  have x : Seq Γ (ex 60 bound) :=
    (Seq.mp.liftTree (FastAlpha.convert 256 (above 82) (ex 60 bound) (by decide +kernel))).mp
      a.second.second.first
  have y := ((Seq.mp.liftTree lower).mp d).mp x
  exact ((Seq.mp.liftTree (FastAlpha.convert 256 goal (above 27) (by decide +kernel))).mp y).intro.intro.proof

private def swapped (a : Nat) := conj (neg (vacuous a))
  (all 20 (imp (mem 20 a) (ex 21 (conj (mem 21 a) (mem 20 21)))))

private def swap : Rule (good 27) (swapped 27) := by
  let Γ := [mem 20 27,good 27]
  have h : Seq Γ (good 27) := Seq.top.weak
  have d : Seq Γ (ex 21 (conj (mem 21 27) (mem 20 21))) := by
    apply Seq.obtainEx (h.second.spec.mp Seq.top) _ (fresh (by decide)) (by decide)
    exact Seq.witness 21 (Seq.pair Seq.top.second Seq.top.first)
  have t : Seq [good 27] (good 27) := Seq.top
  exact (Seq.pair t.first (Seq.gen 20 d.intro (fresh (by decide)))).intro.proof

def build (a : Rule seed LimitMotion.tests) : Rule seed limits := by
  have h : Seq [seed] seed := Seq.top
  have b : Seq [seed] LimitMotion.result := ⟨LimitMotion.build a⟩
  have c := ((Seq.mp.liftTree aboveOmega).mp h).mp b.first
  have r := ((Seq.mp.liftTree seedOrdinals).mp h).second.second.second.second
  have x := (Seq.mp.liftTree swap).mp b.second.first
  have v : Seq [seed] (imp (good 90) (swapped 90)) :=
    (Seq.mp.liftTree (Tree.generalize 27 swap)).inst 90 (by decide)
  have p : Seq [seed] (read (B.EmbeddingFormula.limit (27 : Fin 100))) :=
    Alpha.convert (Seq.pair r.first x) (by decide +kernel)
  have q : Seq [seed] (read (B.EmbeddingFormula.limit (90 : Fin 100))) :=
    Alpha.convert (Seq.pair r.second (v.mp b.second.second)) (by decide +kernel)
  exact (Seq.pair p (Seq.pair c q)).intro.proof

#print axioms allFinite
#print axioms aboveOmega
#check build
#print axioms build
end LTF.C.Hilbert.C2.Geometry.LimitIndex
