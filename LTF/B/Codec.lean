import LTF.B.Code
import LTF.B.Syntax

namespace LTF.B.Fm

/-- Formula codes use variable indices directly, with no non-variable terms. -/
def code : Fm → Nat
  | eq x y => node 0 [x, y]
  | mem x y => node 1 [x, y]
  | neg a => node 2 [a.code]
  | imp a b => node 3 [a.code, b.code]
  | all x a => node 4 [x, a.code]

/-- The fuel bounds the *depth*, not the total number of nodes visited. -/
def parse : Nat → Nat → Option Fm
  | 0, _ => none
  | r+1, n =>
    match unNode n with
    | some (0, [x, y]) => some (eq x y)
    | some (1, [x, y]) => some (mem x y)
    | some (2, [a]) => (parse r a).map neg
    | some (3, [a, b]) => (parse r a).bind fun p => (parse r b).map (imp p)
    | some (4, [x, a]) => (parse r a).map (all x)
    | _ => none

def decode (n : Nat) : Option Fm := parse n n

theorem code_pos (a : Fm) : 0 < code a := by
  cases a <;> simp only [code, node] <;> exact cons_pos _ _

theorem parse_code (a : Fm) {r : Nat} (h : a.code ≤ r) : parse r a.code = some a := by
  induction a generalizing r with
  | eq x y | mem x y =>
    cases r with
    | zero => exact False.elim ((Nat.not_le_of_lt (code_pos _)) h)
    | succ r => simp [parse, code]
  | neg a ih =>
    cases r with
    | zero => exact False.elim ((Nat.not_le_of_lt (code_pos _)) h)
    | succ r =>
      have ht : a.code < (neg a).code :=
        child_lt_node (xs := [a.code]) 2 (by simp)
      simp [code, parse, ih (show a.code ≤ r by omega)]
  | imp a b iha ihb =>
    cases r with
    | zero => exact False.elim ((Nat.not_le_of_lt (code_pos _)) h)
    | succ r =>
      have ha : a.code < (imp a b).code :=
        child_lt_node (xs := [a.code, b.code]) 3 (by simp)
      have hb : b.code < (imp a b).code :=
        child_lt_node (xs := [a.code, b.code]) 3 (by simp)
      simp [code, parse, iha (show a.code ≤ r by omega), ihb (show b.code ≤ r by omega)]
  | all x a ih =>
    cases r with
    | zero => exact False.elim ((Nat.not_le_of_lt (code_pos _)) h)
    | succ r =>
      have ht : a.code < (all x a).code :=
        child_lt_node (xs := [x, a.code]) 4 (by simp)
      simp [code, parse, ih (show a.code ≤ r by omega)]

@[simp] theorem decode_code (a : Fm) : decode a.code = some a :=
  parse_code a (Nat.le_refl _)

theorem code_of_parse {r n : Nat} {a : Fm} (h : parse r n = some a) : a.code = n := by
  induction r generalizing n a with
  | zero => simp [parse] at h
  | succ r ih =>
    rw [parse] at h
    split at h
    · cases Option.some.inj h
      exact node_of_unNode (by assumption)
    · cases Option.some.inj h
      exact node_of_unNode (by assumption)
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [code, ih hp]
      exact node_of_unNode (by assumption)
    · obtain ⟨p, hp, h'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h'
      rw [code, ih hp, ih hq]
      exact node_of_unNode (by assumption)
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [code, ih hp]
      exact node_of_unNode (by assumption)
    · contradiction

theorem code_of_decode {n : Nat} {a : Fm} (h : decode n = some a) : a.code = n :=
  code_of_parse h

theorem decode_eq_some_iff {n : Nat} {a : Fm} : decode n = some a ↔ n = a.code :=
  ⟨fun h => (code_of_decode h).symm, by rintro rfl; exact decode_code a⟩

@[simp] theorem code_inj {a b : Fm} : a.code = b.code ↔ a = b :=
  ⟨fun h => by simpa using congrArg decode h, by rintro rfl; rfl⟩

end LTF.B.Fm
