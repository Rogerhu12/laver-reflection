import LTF.RULES.RankTailTruncate

/-! Actual atomic values and an internally finite universal-bit code. -/
namespace LTF.RULES.RankTail.Coded
open Laver.Arith
open LTF.A.Model LTF.H6
open Diagonal (atom Lookup)
variable {M : Type} [Ops M] [IsPA M]
variable {z key e i j x y : M}

def AtomicTruth (key : M) :=
  (∃ x, key = atom 0 (Key.freeKey x) (Key.freeKey x)) ∨
    ∃ x y, key = atom 1 (Key.freeKey x) (Key.freeKey y) ∧ Names.mem x y

def Terminal (z key : M) :=
  AtomicTruth key ∨ (Truncate.Universal key ∧ bit z key)

private theorem memDefined : Definable₂ (Names.mem (M := M)) := by
  change DP (n := 2) (fun ρ : Fin 2 → M => Names.mem (ρ 0) (ρ 1))
  have formula : DP (fun ρ : Fin 2 → M =>
      sat ρ (Names.Code.memF (.var 0) (.var 1))) :=
    Cutoff.dp_sat _ (fun ρ => ρ) (fun i => dt_var i)
  simpa only [Names.Code.sat_mem,val] using formula

private theorem atomDef {n : Nat} {a b : (Fin n → M) → M}
    (tag : Nat) (da : DT a) (db : DT b) :
    DT (fun ρ => atom tag (a ρ) (b ρ)) :=
  dt_pair (dt_const (num tag))
    (dt_pair da (dt_pair db (dt_const (num 0))))

theorem atomicDefined : Definable (AtomicTruth (M := M)) := by
  unfold Definable AtomicTruth
  apply dp_or
  · apply dp_ex
    exact dp_eq (dt_var 1) (atomDef 0
      (dt_pair (dt_const (num 1)) (dt_var 0))
      (dt_pair (dt_const (num 1)) (dt_var 0)))
  · apply dp_ex
    apply dp_ex
    exact dp_and (dp_eq (dt_var 2) (atomDef 1
      (dt_pair (dt_const (num 1)) (dt_var 1))
      (dt_pair (dt_const (num 1)) (dt_var 0))))
      (app₂ memDefined (dt_var 1) (dt_var 0))

theorem terminalUniform : Definable₂ (Terminal (M := M)) := by
  unfold Definable₂ Terminal
  exact dp_or (app₁ atomicDefined (dt_var 1))
    (dp_and (app₁ Truncate.universalDefined (dt_var 1))
      (dp_bit (dt_var 0) (dt_var 1)))

theorem terminalDefined (z : M) : Definable (Terminal z) := by
  unfold Definable
  exact app₂ terminalUniform (dt_const z) (dt_var 0)

private theorem splitAtom {tag : Nat} {a b c d : M}
    (equal : atom tag a b = atom tag c d) : a = c ∧ b = d :=
  ⟨(pair_inj (pair_inj equal).2).1,
    (pair_inj (pair_inj (pair_inj equal).2).2).1⟩

theorem atomicNotUniversal (yes : AtomicTruth key) : ¬ Truncate.Universal key := by
  rintro ⟨i,a,all⟩
  rcases yes with ⟨x,equal⟩ | ⟨x,y,equal,_⟩
  · have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans all)).1
    omega
  · have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj (equal.symm.trans all)).1
    omega

theorem atomicEq (x y : M) :
    AtomicTruth (atom 0 (Key.freeKey x) (Key.freeKey y)) ↔ x = y := by
  constructor
  · rintro (⟨a,equal⟩ | ⟨a,b,equal,_⟩)
    · have parts := splitAtom equal
      exact (Key.free_inj parts.1).trans (Key.free_inj parts.2).symm
    · have bad : (0 : Nat) = 1 := num_inj.mp (pair_inj equal).1
      omega
  · intro equal
    subst y
    exact .inl ⟨x,rfl⟩

theorem atomicMem (x y : M) :
    AtomicTruth (atom 1 (Key.freeKey x) (Key.freeKey y)) ↔ Names.mem x y := by
  constructor
  · rintro (⟨a,equal⟩ | ⟨a,b,equal,yes⟩)
    · have bad : (1 : Nat) = 0 := num_inj.mp (pair_inj equal).1
      omega
    · have parts := splitAtom equal
      have left : a = x := (Key.free_inj parts.1).symm
      have right : b = y := (Key.free_inj parts.2).symm
      subst a b
      exact yes
  · exact fun yes => .inr ⟨x,y,rfl,yes⟩

theorem indexZero (index : Key.Index (num 0) e i key) (lookup : Lookup e i x) :
    key = Key.freeKey x := by
  rcases index with ⟨bad,_⟩ | ⟨_,y,other,equal⟩
  · exact (not_lt_zero _ (Names.bit_lt bad)).elim
  · exact equal.trans (congrArg Key.freeKey (Diagonal.unique other lookup))

theorem graphEq (graph : Key.Graph (num 0) e (atom 0 i j) key)
    (left : Lookup e i x) (right : Lookup e j y) :
    key = atom 0 (Key.freeKey x) (Key.freeKey y) := by
  obtain ⟨a,b,equal,first,second⟩ := graph.eq
  rw [indexZero first left,indexZero second right] at equal
  exact equal

theorem graphMem (graph : Key.Graph (num 0) e (atom 1 i j) key)
    (left : Lookup e i x) (right : Lookup e j y) :
    key = atom 1 (Key.freeKey x) (Key.freeKey y) := by
  obtain ⟨a,b,equal,first,second⟩ := graph.mem
  rw [indexZero first left,indexZero second right] at equal
  exact equal

theorem terminalOrdinary (ordinary : ¬ Truncate.Universal key) :
    Terminal z key ↔ AtomicTruth key :=
  ⟨fun yes => yes.elim id (fun both => (ordinary both.1).elim),Or.inl⟩

theorem equality (z : M) (left : Lookup e i x) (right : Lookup e j y) :
    Truncate.Read (Terminal z) (atom 0 i j) e ↔ x = y := by
  obtain ⟨key,graph⟩ := Key.total e (atom 0 i j) (num 0)
  have reading := (Truncate.readAt (P := Terminal z) graph).trans
    (BooleanValue.truthLeaf (terminalDefined z) (Key.leaf graph ⟨i,j,.inl rfl⟩))
  rw [graphEq graph left right] at reading
  have ordinary : ¬ Truncate.Universal (atom 0 (Key.freeKey x) (Key.freeKey y)) := by
    rintro ⟨a,b,equal⟩
    have bad : (0 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    omega
  exact reading.trans ((terminalOrdinary ordinary).trans (atomicEq x y))

theorem membership (z : M) (left : Lookup e i x) (right : Lookup e j y) :
    Truncate.Read (Terminal z) (atom 1 i j) e ↔ Names.mem x y := by
  obtain ⟨key,graph⟩ := Key.total e (atom 1 i j) (num 0)
  have reading := (Truncate.readAt (P := Terminal z) graph).trans
    (BooleanValue.truthLeaf (terminalDefined z) (Key.leaf graph ⟨i,j,.inr (.inl rfl)⟩))
  rw [graphMem graph left right] at reading
  have ordinary : ¬ Truncate.Universal (atom 1 (Key.freeKey x) (Key.freeKey y)) := by
    rintro ⟨a,b,equal⟩
    have bad : (1 : Nat) = 4 := num_inj.mp (pair_inj equal).1
    omega
  exact reading.trans ((terminalOrdinary ordinary).trans (atomicMem x y))

theorem atomicAt (z e : M) : Truncate.AtomicAt (Terminal z) e :=
  fun _ _ _ _ left right => equality z left right

theorem zeroTerminal : Terminal (num 0 : M) key ↔ AtomicTruth key :=
  ⟨fun yes => yes.elim id (fun both =>
    (not_lt_zero _ (Names.bit_lt both.2)).elim),Or.inl⟩

theorem readLeaf {c : M} (leaf : Free.Leaf c)
    (graph : Key.Graph (num 0) e c key) :
    Truncate.Read (Terminal z) c e ↔ Terminal z key :=
  (Truncate.readAt graph).trans
    (BooleanValue.truthLeaf (terminalDefined z) (Key.leaf graph leaf))

#print axioms terminalUniform
#print axioms equality
#print axioms membership
#print axioms atomicAt
end LTF.RULES.RankTail.Coded
