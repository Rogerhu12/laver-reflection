import LTF.B.Theory
import LTF.B.Codec

/-!
# Proof codes

Each kind below has its own tag space. Arguments are ordered as in the
constructor declaration and stored as a list of codes. An index, variable
or scheme parameter is a raw natural number. A decoder rejects unknown
tags, incorrect lengths and malformed children. In a tape the newest
line is the head, so that line references are distances from the reader.
-/
namespace LTF.B

namespace ZAx

/-- Tags 0–6 are the fixed axioms, 7–8 carry a pure generator formula. -/
def code : ZAx → Nat
  | ext => node 0 []
  | empty => node 1 []
  | pair => node 2 []
  | union => node 3 []
  | power => node 4 []
  | infinity => node 5 []
  | foundation => node 6 []
  | sep p => node 7 [p.code]
  | repl p => node 8 [p.code]

def decode (n : Nat) : Option ZAx :=
  match unNode n with
  | some (0, []) => some ext
  | some (1, []) => some empty
  | some (2, []) => some pair
  | some (3, []) => some union
  | some (4, []) => some power
  | some (5, []) => some infinity
  | some (6, []) => some foundation
  | some (7, [p]) => (Fm.decode p).map sep
  | some (8, [p]) => (Fm.decode p).map repl
  | _ => none

@[simp] theorem decode_code (z : ZAx) : decode z.code = some z := by
  cases z <;> simp [code, decode]

theorem code_of_decode {n : Nat} {z : ZAx} (h : decode n = some z) : z.code = n := by
  rw [decode] at h
  split at h
  all_goals
    first
    | contradiction
    | cases Option.some.inj h
      exact node_of_unNode (by assumption)
    | obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [code, Fm.code_of_decode hp]
      exact node_of_unNode (by assumption)

end ZAx

namespace Origin

/-- Tags 0–6 encode logical axioms, 7 a ZF axiom, 8 one scheme index. -/
def code : Origin → Nat
  | k a b => node 0 [a.code, b.code]
  | s a b c => node 1 [a.code, b.code, c.code]
  | contra a b => node 2 [a.code, b.code]
  | inst x y a => node 3 [x, y, a.code]
  | dist x a b => node 4 [x, a.code, b.code]
  | refl x => node 5 [x]
  | subst x y a => node 6 [x, y, a.code]
  | zf z => node 7 [z.code]
  | scheme m => node 8 [m]

def decode (n : Nat) : Option Origin :=
  match unNode n with
  | some (0, [a,b]) => (Fm.decode a).bind fun p => (Fm.decode b).map (k p)
  | some (1, [a,b,c]) => (Fm.decode a).bind fun p =>
      (Fm.decode b).bind fun q => (Fm.decode c).map (s p q)
  | some (2, [a,b]) => (Fm.decode a).bind fun p => (Fm.decode b).map (contra p)
  | some (3, [x,y,a]) => (Fm.decode a).map (inst x y)
  | some (4, [x,a,b]) => (Fm.decode a).bind fun p => (Fm.decode b).map (dist x p)
  | some (5, [x]) => some (refl x)
  | some (6, [x,y,a]) => (Fm.decode a).map (subst x y)
  | some (7, [z]) => (ZAx.decode z).map zf
  | some (8, [m]) => some (scheme m)
  | _ => none

@[simp] theorem decode_code (o : Origin) : decode o.code = some o := by
  cases o <;> simp [code, decode]

theorem code_of_decode {n : Nat} {o : Origin} (h : decode n = some o) : o.code = n := by
  rw [decode] at h
  split at h
  · obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [code, Fm.code_of_decode hp, Fm.code_of_decode hq]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, hc⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [code, Fm.code_of_decode hp, Fm.code_of_decode hq, Fm.code_of_decode hr]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [code, Fm.code_of_decode hp, Fm.code_of_decode hq]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, Fm.code_of_decode hp]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [code, Fm.code_of_decode hp, Fm.code_of_decode hq]
    exact node_of_unNode (by assumption)
  · cases Option.some.inj h
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, Fm.code_of_decode hp]
    exact node_of_unNode (by assumption)
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, ZAx.code_of_decode hz]
    exact node_of_unNode (by assumption)
  · cases Option.some.inj h
    exact node_of_unNode (by assumption)
  · contradiction

end Origin

namespace Rule

/-- Tag 0 carries an axiom source, 1 an MP, 2 a generalization. -/
def code : Rule → Nat
  | ax o => node 0 [o.code]
  | mp i j a => node 1 [i, j, a.code]
  | gen i x a => node 2 [i, x, a.code]

def decode (n : Nat) : Option Rule :=
  match unNode n with
  | some (0, [o]) => (Origin.decode o).map ax
  | some (1, [i,j,a]) => (Fm.decode a).map (mp i j)
  | some (2, [i,x,a]) => (Fm.decode a).map (gen i x)
  | _ => none

@[simp] theorem decode_code (r : Rule) : decode r.code = some r := by
  cases r <;> simp [code, decode]

theorem code_of_decode {n : Nat} {r : Rule} (h : decode n = some r) : r.code = n := by
  rw [decode] at h
  split at h
  · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, Origin.code_of_decode ho]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, Fm.code_of_decode hp]
    exact node_of_unNode (by assumption)
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [code, Fm.code_of_decode hp]
    exact node_of_unNode (by assumption)
  · contradiction

end Rule

namespace Line

/-- Tag 0 has precisely two children, the conclusion and its rule. -/
def code (l : Line) : Nat := node 0 [l.out.code, l.rule.code]

def decode (n : Nat) : Option Line :=
  match unNode n with
  | some (0, [a,r]) => (Fm.decode a).bind fun p => (Rule.decode r).map (mk p)
  | _ => none

@[simp] theorem decode_code (l : Line) : decode l.code = some l := by
  cases l <;> simp [code, decode]

theorem code_of_decode {n : Nat} {l : Line} (h : decode n = some l) : l.code = n := by
  rw [decode] at h
  split at h
  · obtain ⟨p, hp, hu⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hu
    simp only [code, Fm.code_of_decode hp, Rule.code_of_decode hr]
    exact node_of_unNode (by assumption)
  · contradiction

end Line

def tapeCode (p : Tape) : Nat := encList Line.code p

def readTape (d : Nat) : Option Tape := decList Line.decode d

@[simp] theorem readTape_code (p : Tape) : readTape (tapeCode p) = some p :=
  decList_encList Line.decode_code p

theorem code_of_readTape {d : Nat} {p : Tape} (h : readTape d = some p) :
    tapeCode p = d :=
  encList_of_decList (fun h => Line.code_of_decode h) h

theorem readTape_eq_some_iff {d : Nat} {p : Tape} :
    readTape d = some p ↔ d = tapeCode p :=
  ⟨fun h => (code_of_readTape h).symm, by rintro rfl; exact readTape_code _⟩

/-- Total proof predicate. Ill-formed proof codes and target codes both fail. -/
def Prf (t : Theory) (d q : Nat) : Bool :=
  match readTape d, Fm.decode q with
  | some p, some a => check t p a
  | _, _ => false

@[simp] theorem Prf_code (t : Theory) (p : Tape) (a : Fm) :
    Prf t (tapeCode p) a.code = check t p a := by
  simp [Prf]

theorem Prf_iff {t : Theory} {d q : Nat} : Prf t d q = true ↔
    ∃ (p : Tape) (a : Fm), d = tapeCode p ∧ q = a.code ∧ check t p a = true := by
  constructor
  · intro h
    rw [Prf] at h
    split at h
    · exact ⟨_, _, readTape_eq_some_iff.mp (by assumption),
        Fm.decode_eq_some_iff.mp (by assumption), h⟩
    · contradiction
  · rintro ⟨p, a, rfl, rfl, h⟩
    exact (Prf_code t p a).trans h

end LTF.B
