import LTF.C.LimitCodes

/-! Check all of the matrices in one instance of B's internal language. -/
namespace LTF.C.Hilbert.C2.LimitCodes
open Formula EntryCanon
open Geometry (Rule)
open AtomicClause (bundle maps)
set_option maxRecDepth 8192

def ag (a b c : Nat) := conj (mem a 6) (conj (mem b 6) (atomic a b c))
def ng (a b : Nat) := conj (mem a 7) (no a b)
def ig (a b c : Nat) := conj (mem a 7) (conj (mem b 7) (arrow a b c))
def ug (a b c : Nat) := conj (mem a 6) (conj (mem b 7) (every a b c))

private def grammar := all 50 (all 51 (all 52 (imp (ag 50 51 52) (mem 52 7))))
private def form : Rule AtomicClause.generated grammar := by
  let Γ := [ag 50 51 52,AtomicClause.generated]
  have h : Seq Γ AtomicClause.generated := Seq.top.weak
  have d : Seq Γ (ag 50 51 52) := Seq.top
  have a := ((h.inst 50 (by decide)).inst 51 (by decide)).inst 52 (by decide)
  have m := a.mp (Seq.pair d.first (Seq.pair d.second.first (Seq.intro d.second.second.weak)))
  have t := Seq.gen 52 m.intro (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide +kernel)
  have v := Seq.gen 51 t (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide +kernel)
  exact (Seq.gen 50 v (by intro p hp; obtain rfl := List.mem_singleton.mp hp; decide +kernel)).intro.proof

def structureLaws := conj AtomicClause.evidence (conj Quantified.laws Connective.laws)
def guards := conj (ag 21 20 60) (conj (ag 21 23 61) (conj (ag 23 20 62)
  (conj (ng 62 63) (conj (ig 61 63 64) (conj (ng 64 65) (conj (ug 23 64 66)
    (conj (ng 66 67) (conj (ig 60 67 68) (ng 68 69)))))))))
def valid := conj (mem 60 7) (conj (mem 65 7) (mem 69 7))

def derive : Rule structureLaws (imp Three.facts (imp codes (conj guards valid))) := by
  let Γ := [codes,Three.facts,structureLaws]
  have c : Seq Γ codes := Seq.top
  have s : Seq Γ Three.facts := Seq.top.weak
  have f : Seq Γ structureLaws := Seq.top.weak.weak
  have l := (Seq.mp.liftTree form).mp f.first.first
  have n := f.second.first.first.first
  have u := f.second.first.first.second
  have a := f.second.second.first
  have x := s.second.first
  have y := s.second.second.first
  have z := s.second.second.second.first
  have d := c.second.second.second
  have t := d.second.second.second
  have p := Seq.pair y (Seq.pair x c.first)
  have q := Seq.pair y (Seq.pair z c.second.first)
  have r := Seq.pair z (Seq.pair x c.second.second.first)
  have g := (((l.inst 21 (by decide)).inst 20 (by decide)).inst 60 (by decide)).mp p
  have h := (((l.inst 21 (by decide)).inst 23 (by decide)).inst 61 (by decide)).mp q
  have i := (((l.inst 23 (by decide)).inst 20 (by decide)).inst 62 (by decide)).mp r
  have v := Seq.pair i d.first
  have j := ((n.inst 62 (by decide)).inst 63 (by decide)).mp v
  have w := Seq.pair h (Seq.pair j d.second.first)
  have k := (((a.inst 61 (by decide)).inst 63 (by decide)).inst 64 (by decide)).mp w
  have b := Seq.pair k d.second.second.first
  have m := ((n.inst 64 (by decide)).inst 65 (by decide)).mp b
  have e := Seq.pair z (Seq.pair k t.first)
  have o := (((u.inst 23 (by decide)).inst 64 (by decide)).inst 66 (by decide)).mp e
  have j' := Seq.pair o t.second.first
  have k' := ((n.inst 66 (by decide)).inst 67 (by decide)).mp j'
  have v' := Seq.pair g (Seq.pair k' t.second.second.first)
  have a' := (((a.inst 60 (by decide)).inst 67 (by decide)).inst 68 (by decide)).mp v'
  have b' := Seq.pair a' t.second.second.second
  have m' := ((n.inst 68 (by decide)).inst 69 (by decide)).mp b'
  have out : Seq Γ guards := Seq.pair p (Seq.pair q (Seq.pair r (Seq.pair v (Seq.pair w
    (Seq.pair b (Seq.pair e (Seq.pair j' (Seq.pair v' b'))))))))
  exact (Seq.pair out (Seq.pair g (Seq.pair m m'))).intro.intro.intro.proof

def project : Rule bundle structureLaws := by
  have h : Seq [bundle] bundle := Seq.top
  exact (Seq.pair ((Seq.mp.liftTree AtomicClause.project).mp h)
    (Seq.pair ((Seq.mp.liftTree Quantified.derive).mp h)
    ((Seq.mp.liftTree Connective.derive).mp h))).intro.proof

#print axioms derive
#print axioms project
end LTF.C.Hilbert.C2.LimitCodes
