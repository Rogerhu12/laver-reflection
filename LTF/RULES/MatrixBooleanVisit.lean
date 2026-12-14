import LTF.RULES.MatrixBooleanRead
import LTF.H6.Free
import LTF.H6.Join

/-! Internal finite visits for the Boolean part of arithmetic readback.
The induction is the PA model's definable strong induction, including
nonstandard visit tables. Every atomic sign is consumed at the same
actual state and address as its Boolean parents. -/
namespace LTF.RULES.MatrixBooleanVisit
open LTF.A.Model LTF.LA2.Checker LTF.TOP3 LTF.TOP3.Command
open LTF.TOP3.Command.Age LTF.TOP3.Command.Age.Matrix
open LTF.E.Coded.PAQuery (Table)
open Relative (Scale spanSize)
open Heredity (Graded)
open Syntax (peak)
open LTF.H6
open Diagonal (Lookup)
open MatrixAliases (Alias)
open MatrixOldNames (AtOld)
open MatrixBooleanRead (ReadAt)
variable {M : Type} [Ops M] [IsPA M]
  {s t h H l b d K R B v j i x k n m a c u table truth addrValue age : M}
  {T : Table s t} {L : Series T h H l} {P : Slots T h M}
  {e : Edit P} {atom : M → M → M → Prop}

def Atomic (c : M) :=
  ∃ i x, c = equal i x ∨ c = LTF.H.pack 1 [i,x]

def Rule (table c : M) :=
  Atomic c ∨
    (∃ a, c = opposite a ∧ mark table a (num 0)) ∨
    ∃ a b, c = arrow a b ∧ mark table a (num 0) ∧ mark table b (num 0)

def Closed (table : M) := ∀ c, mark table c (num 0) → Rule table c

def Form (c : M) := ∃ table, mark table c (num 0) ∧ Closed table

theorem Rule.mono {other : M} (rule : Rule table c)
    (keep : ∀ a, mark table a (num 0) → mark other a (num 0)) : Rule other c := by
  rcases rule with atom | ⟨a,eq,marked⟩ | ⟨a,b,eq,left,right⟩
  · exact .inl atom
  · exact .inr (.inl ⟨a,eq,keep a marked⟩)
  · exact .inr (.inr ⟨a,b,eq,keep a left,keep b right⟩)

theorem record (closed : Closed table) (rule : Rule table c) : Form c := by
  obtain ⟨single,spec⟩ := Diagonal.singleton c (num 0)
  obtain ⟨out,join⟩ := Join.combine table single
  have keep : ∀ a, mark table a (num 0) → mark out a (num 0) :=
    fun a hit => (join a (num 0)).mpr (.inl hit)
  refine ⟨out,(join c (num 0)).mpr (.inr ((spec c (num 0)).mpr ⟨rfl,rfl⟩)),?_⟩
  intro a hit
  rcases (join a (num 0)).mp hit with old | added
  · exact (closed a old).mono keep
  · obtain ⟨rfl,_⟩ := (spec a (num 0)).mp added
    exact rule.mono keep

theorem Form.atomic (leaf : Atomic c) : Form c :=
  record (table := num 0)
    (fun _ hit => (not_lt_zero _ (H6.Names.bit_lt hit)).elim) (.inl leaf)

theorem Form.negation (member : Form c) : Form (opposite c) := by
  obtain ⟨table,hit,closed⟩ := member
  exact record closed (.inr (.inl ⟨c,rfl,hit⟩))

theorem Form.implication (left : Form a) (right : Form c) : Form (arrow a c) := by
  obtain ⟨first,leftHit,leftClosed⟩ := left
  obtain ⟨last,rightHit,rightClosed⟩ := right
  obtain ⟨table,join⟩ := Join.combine first last
  have keepLeft : ∀ a, mark first a (num 0) → mark table a (num 0) :=
    fun a hit => (join a (num 0)).mpr (.inl hit)
  have keepRight : ∀ a, mark last a (num 0) → mark table a (num 0) :=
    fun a hit => (join a (num 0)).mpr (.inr hit)
  have closed : Closed table := by
    intro a hit
    exact ((join a (num 0)).mp hit).elim
      (fun found => (leftClosed a found).mono keepLeft)
      (fun found => (rightClosed a found).mono keepRight)
  exact record closed
    (.inr (.inr ⟨a,c,rfl,keepLeft a leftHit,keepRight c rightHit⟩))

def SignsAt (B v j age addrValue truth c : M) :=
  ∀ r q, Rank.Graph c r q →
    (Earlier r j (plus B v c) age addrValue → bit truth c) ∧
    (Earlier q j (minus B v c) age addrValue → ¬ bit truth c)

theorem signsDef (B v j age addrValue truth : M) :
    Definable (SignsAt B v j age addrValue truth) := by
  unfold Definable SignsAt Earlier le
  repeat' first
    | apply Rank.dpGraph
    | apply app₄ Stack.linkDef
    | apply dpPlus
    | apply dpMinus
    | apply dp_bit
    | apply dp_all
    | apply dp_imp
    | apply dp_not
    | apply dp_ex
    | apply dp_and
    | apply dp_or
    | apply dp_eq
    | apply dp_lt
    | apply dt_const
    | apply dt_var

variable (lines : Lines L e atom K R B v d)
  (hi : le (add R (S (S (peak d)))) H)
  (two : le (num 2) (peak d))
  {w : StateAt L P K (peak d)}
include lines hi two

private theorem room : le (add R (peak d)) H :=
  le_trans (add_le_add_left
    (le_of_lt (lt_trans (lt_succ_self _) (lt_succ_self _))) R) hi

private theorem positive : lt (num 0) (peak d) :=
  lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 2)) two

theorem sameRow (row : Row T h k)
    (col : w.1.col = image T k (L.col w.1.time))
    (low : lt c d) (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (bit truth c) ↔
      SignsAt B v (peak d) w.2.val (addr w.1.time k w.1.arg) truth c := by
  have read := lines.sameRow (w := w) low
    (MatrixCheckedRank.fits (positive lines hi two) bound)
    (room lines hi two) row col
  constructor
  · intro actual r q ranks
    obtain ⟨rfl,rfl⟩ := Rank.unique (Rank.value c) ranks
    exact ⟨fun yes => actual.1 (read.1.mpr yes),
      fun no => actual.2 (read.2.mpr no)⟩
  · intro numeric
    have actual := numeric _ _ (Rank.value c)
    exact ⟨fun yes => actual.1 (read.1.mp yes),
      fun no => actual.2 (read.2.mp no)⟩

/-- All true and false leaves are read at one fixed actual state.
The visit table is an internal PA object, not an external syntax tree. -/
theorem visitAt (row : Row T h k)
    (col : w.1.col = image T k (L.col w.1.time))
    (closed : Closed table)
    (laws : H6.Free.Laws d truth)
    (atoms : ∀ a, mark table a (num 0) → Atomic a →
      lt a d → MatrixCheckedRank.CodeBound (peak d) a →
      ReadAt B v w a (bit truth a))
    (hit : mark table c (num 0))
    (low : lt c d) (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (bit truth c) := by
  let Q := fun c => mark table c (num 0) → lt c d →
    MatrixCheckedRank.CodeBound (peak d) c →
    SignsAt B v (peak d) w.2.val (addr w.1.time k w.1.arg) truth c
  have defined : Definable Q := by
    unfold Definable Q MatrixCheckedRank.CodeBound
    repeat' first
      | apply app₁ (signsDef B v (peak d) w.2.val (addr w.1.time k w.1.arg) truth)
      | apply dp_mark
      | apply dp_imp
      | apply dp_lt
      | apply dt_const
      | apply dt_var
  have main : Q c := by
    apply strong_induction_on c defined
    intro a ih present small coded
    apply (sameRow lines hi two row col small coded).mp
    rcases closed a present with leaf | ⟨child,rfl,marked⟩ |
      ⟨left,right,rfl,markedLeft,markedRight⟩
    · exact atoms a present leaf small coded
    · have childLow := lt_trans (Height.negSmall child) small
      have childBound := lt_trans (Height.negSmall child) coded
      have old := (sameRow lines hi two row col childLow childBound).mpr
        (ih child (Height.negSmall child) marked childLow childBound)
      have read := MatrixBooleanRead.negation lines hi small old
      exact read.congr ((laws _ small child).1 rfl).symm
    · have leftLow := argL small
      have rightLow := argR small
      have leftBound := argL coded
      have rightBound := argR coded
      have first := (sameRow lines hi two row col leftLow leftBound).mpr
        (ih left (Height.left ..) markedLeft leftLow leftBound)
      have last := (sameRow lines hi two row col rightLow rightBound).mpr
        (ih right (Height.right ..) markedRight rightLow rightBound)
      have read := MatrixBooleanRead.implication lines hi two small coded first last
      exact read.congr ((laws _ small left).2 right rfl).symm
  exact (sameRow lines hi two row col low bound).mpr (main hit low bound)

theorem visit {length : M} {z : StateAt L P K (peak d)}
    (path : (Space L P K (peak d)).Step length w z)
    (closed : Closed table)
    (laws : H6.Free.Laws d truth)
    (atoms : ∀ a, mark table a (num 0) → Atomic a →
      lt a d → MatrixCheckedRank.CodeBound (peak d) a →
      ReadAt B v w a (bit truth a))
    (hit : mark table c (num 0))
    (low : lt c d) (bound : MatrixCheckedRank.CodeBound (peak d) c) :
    ReadAt B v w c (bit truth c) := by
  obtain ⟨x,m,address,ticket⟩ := Ticket.start path
  obtain ⟨rfl,k,row,col,rfl⟩ := address
  exact visitAt lines hi two row col closed laws atoms hit low bound

#print axioms signsDef
#print axioms sameRow
#print axioms visitAt
#print axioms visit
end LTF.RULES.MatrixBooleanVisit
