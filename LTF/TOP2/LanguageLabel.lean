import LTF.TOP2.LanguageRecord

/-!
# An old binary label carrying the syntax and the parameters

The descriptor in the source has a query slot and the two cell bounds.
Both the syntax and the parameter block are read from this slot by one
fixed pair of tests on the edge. The reader receives no external query.
Projection commutes with forming the old label before any current input
or query time has been named.
-/
namespace LTF.TOP2.RecordLabel
open Laver Laver.Columns
open LTF.E
open LTF.E.FGConsumer (Query Names)
open RecordView (slots order)
variable {V : Type} {s h H len n P : Nat} {B : Col} {path : Nat → Col}

abbrev Data (V : Type) := Query V × Cell × Cell

/-- The query payload is already at the target edge. -/
def payload (s h n : Nat) : Slots s h (Query (Fin n)) where
  ok _ _ := True
  push _ _ x := x
  valid _ _ _ _ := trivial
  unit _ := rfl
  mul _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ := rfl

abbrev oldSlots (s h n : Nat) := Cell.bundle (payload s h n)

abbrev frame (s h n : Nat) :=
  (oldSlots s h n).prod ((slots s h n).prod (slots s h n))

/-- The old label itself, in the native binary type. -/
def initial (path : Nat → Col) (P : Nat) (g : Query V) (m : Nat) (a : Fin 6 → Nat) :
    Binary (Data V) :=
  ⟨origin path P (g,.bot,.pos m a) (a 0),Cell.column a⟩

def label (path : Nat → Col) (P : Nat) (g : Query V) : Binary (Data V) :=
  initial (afterThree path) P g (path 1 0) (anchor path)

/-- Keep both old prefixes, the synchronized row, the cutoff and all
cells. Only the old parameter names change to their finite labels. -/
def project (e : F.Signs.Edge V) (z : Binary (Data V)) : Binary (Data (Fin e.width)) :=
  ⟨⟨z.src.O,z.src.PO,z.src.P,(RecordView.project e z.src.p.1,z.src.p.2),z.src.c⟩,z.cell⟩

theorem project_label (e : F.Signs.Edge V) (g : Query V) :
    project e (label path P g) = label path P (RecordView.project e g) := rfl

theorem old_query (e : F.Signs.Edge V) (g : Query V) :
    (project e (label path P g)).src.p.1 = ⟨g.n,g.expr,e.extend ∘ g.tail⟩ := rfl

/-- A push at any later column preserves the payload. -/
theorem shift_query (z : Binary (Data (Fin n))) (s h j : Nat) :
    (z.src.shift (oldSlots s h n) j).p.1 = z.src.p.1 := rfl

/-- Neither the formula nor its free arguments are indices of this
test. They enter through the first component of the old tuple. -/
def signs (s H : Nat) (B : Col) (e : F.Signs.Edge V) :
    Two (B := B) (H := H) (frame s (B H+1) e.width) 1 where
  pos v _ := RecordView.test e v.1.1 v.2.1.2 v.2.2.2
  neg v _ := ¬ RecordView.test e v.1.1 v.2.1.2 v.2.2.2
  hp := by
    constructor
    · intro T x j f h hj ht p
      exact p
    · intro S T x f g h he hl p
      exact p
  hn := by
    constructor
    · intro T x j f h hj ht p
      exact p
    · intro S T x f g h he hl p
      exact p

private theorem dual (e : F.Signs.Edge V) (hh : 1 < H)
    (Γ : E.Signs.Test (Point.frame H B (frame s (B H+1) e.width))) :
    E.Signs.Dual Γ ((signs s H B e).pair hh) 1 := by
  constructor
  · exact fun _ p => p.2.2 p.2.1
  · intro w _ _ p
    by_cases z : RecordView.test e w.arg.1.1 w.arg.2.1.2 w.arg.2.2.2
    · exact ((signs s H B e).hp.reject hh).clash (w := w) z p.2.1
    · exact ((signs s H B e).hn.reject hh).clash (w := w) z p.2.2

def guarded (s H : Nat) (B : Col) (e : F.Signs.Edge V) :=
  (signs s H B e).guard (topTest _ 1)

private theorem inputMono {D X : Type} {M : Slots s h D} {L : Slots s h X}
    (test : D × X × X → Col → Prop) : InputMono M L 1 (fun _ x y => x = y) test := by
  intro T p x y u v _ _ _ _ _ _ i j hit
  rw [← i,← j]
  exact hit

private def rules (s H : Nat) (B : Col) (e : F.Signs.Edge V) (ht : 6 ≤ H) :
    Guards (oldSlots s (B H+1) e.width) (slots s (B H+1) e.width) 5 4 0 8
      (fun _ _ => True) (fun _ _ => True) (fun x => x.1.top)
      (fun _ x y => x = y) (guarded s H B e) := by
  let Γ := (topTest (frame s (B H+1) e.width) 0).interp (Nat.zero_le H)
  let o := order (s := s) (n := e.width) (Nat.succ_pos (B H))
  have mm := (signs s H B e).guardMono (topTest _ 1) o
    (inputMono _) (inputMono _) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨by decide,ht,Nat.zero_le _,topTest _ _,topTest _ _,o,fun _ => rfl,mm.1,mm.2,
    Γ,?_,fun _ _ _ => trivial⟩
  exact ((signs s H B e).guardRule (topTest _ 1) (by omega)).guarded
    (dual e (by omega) (Γ.both ((topTest _ 1).interp (by omega))))

private theorem bounds (s H n : Nat) (B : Col) :
    Bounds (oldSlots s (B H+1) n) (slots s (B H+1) n) 5 (fun x => x.1.top)
      (Cell.range s Prod.fst) :=
  ⟨Cell.rangeBack,Cell.rangeMove RecordView.projection,Cell.rangeSafe Prod.fst,
    Cell.rangeExtend RecordView.projection⟩

def full (s H : Nat) (B : Col) (e : F.Signs.Edge V)
    (z : Binary (Data (Fin e.width))) (U : Col) :=
  Full (oldSlots s (B H+1) e.width) (slots s (B H+1) e.width) 5 8 (fun _ _ => True)
    (Cell.range s Prod.fst) (guarded s H B e) z.src z.cell U

def member (s H : Nat) (B : Col) (e : F.Signs.Edge V)
    (z : Binary (Data (Fin e.width))) (x y : Fin e.width) (d : Cell) (U : Col) :=
  Binary.member (oldSlots s (B H+1) e.width) (slots s (B H+1) e.width) 5 8
    (Cell.range s Prod.fst) (guarded s H B e).pos z (.bot,x) (d,y) U

/-- All target queries use the same test object. Only the old label
changes as the payload changes. -/
private theorem segment (sy : Sync s H len B P path) (ht : 6 ≤ H) (fit : 320 ≤ len)
    {m : Nat} {a : Fin 6 → Nat} (dom : Domain s H B P path .bot m a)
    (e : F.Signs.Edge V) (g : Query (Fin e.width)) :
    (∀ k, 162 ≤ k → k ≤ len → full s H B e (initial path P g m a) (path k)) ∧
    ∀ k, 162 ≤ k → k + 158 ≤ len → ∀ x y : Fin e.width,
      ∀ d : Cell, d.Valid (B H + 1) (path k 0) →
        (member s H B e (initial path P g m a) x y d (path (k+147)) ↔
          d.Below (.pos m a) ∧ RecordView.test e g x y) := by
  let L := slots s (B H+1) e.width
  let M := oldSlots s (B H+1) e.width
  have h₀ := (sy.usable 0 (Nat.zero_le _)).dst.lt (Nat.zero_le _)
  have hp : M.ok (path 0 0) (g,.bot,Cell.pos m a) :=
    ⟨trivial,⟨h₀,dom.small⟩,⟨h₀,dom.large⟩⟩
  have fa := dom.large.front (Nat.le_of_lt h₀)
  have hc : a 0 < path 0 0 :=
    Nat.lt_of_le_of_lt (fa.mono (Nat.zero_le _) (Nat.le_refl _)) dom.large.2.2.2
  have src := syncOrigin sy hp hc (show 5 ≤ H by omega) (by omega)
  obtain ⟨z,cell,source,qual,ans⟩ := fixed_record (A := signs s H B e) sy hp (topTest _ 1)
    (rules s H B e ht) trivial (bounds s H e.width B)
    ht fa dom.large.2.2.2 dom.witness (show 162 ≤ len by omega)
  have eq : z = initial path P g m a := by
    cases z
    exact congr (congrArg Binary.mk source) cell
  rw [← eq]
  refine ⟨qual,?_⟩
  intro k hk kl x y d hd
  have hs := (sy.usable k (by omega)).dst.lt (Nat.zero_le _)
  have hx : L.ok (path k 0) (.bot,x) := ⟨⟨hs,trivial⟩,trivial⟩
  have hy : L.ok (path k 0) (d,y) := ⟨⟨hs,hd⟩,trivial⟩
  have a₀ := ans k hk kl (.bot,x) (d,y) hx hy trivial trivial
    (fun _ => trivial) (fun _ => Classical.em _)
  have range : Cell.range s Prod.fst z.src (.bot,x) (d,y) ↔
      Cell.AtMost .bot .bot ∧ d.Below (.pos m a) := by
    rw [source]
    exact Cell.range_iff src rfl rfl dom.below dom.after
  rw [range,and_assoc,source] at a₀
  change member s H B e z x y (d.move s 0) (path (k+147)) ↔
    Cell.AtMost .bot .bot ∧ d.Below (.pos m a) ∧ RecordView.test e g x y at a₀
  have fixed : d.move s 0 = d := (Cell.slots s (B H+1)).unit hy.1
  rw [fixed,and_iff_right (show Cell.AtMost .bot .bot from .inl rfl)] at a₀
  exact a₀

/-- One original formula with its original parameter names projects to
a qualified binary label on the given trial. -/
theorem qualified (sy : Sync s H len B P path) (ht : 6 ≤ H) (fit : 323 ≤ len)
    (e : F.Signs.Edge V) (g : Query V) :
    (∀ k, 165 ≤ k → k ≤ len → full s H B e (project e (label path P g)) (path k)) ∧
    ∀ k, 165 ≤ k → k + 158 ≤ len → ∀ x y : Fin e.width,
      ∀ d : Cell, d.Valid (B H + 1) (path k 0) →
        (member s H B e (project e (label path P g)) x y d (path (k+147)) ↔
          d.Below (.pos (path 1 0) (anchor path)) ∧
            RecordView.test e (RecordView.project e g) x y) := by
  have base : Cell.Valid (B H+1) (path 0 0) .bot := trivial
  obtain ⟨qual,ans⟩ := segment (tailSync sy (by omega)) ht (by omega)
    (trialDomain sy ht (by omega) base) e (RecordView.project e g)
  rw [project_label]
  constructor
  · intro k hk kl
    simpa only [label,afterThree,show 3+(k-3)=k by omega] using
      qual (k-3) (by omega) (by omega)
  · intro k hk kl
    simpa only [label,afterThree,show 3+(k-3)=k by omega,show 3+(k-3+147)=k+147 by omega]
      using ans (k-3) (by omega) (by omega)

/-- For a held body claim, the actual two projected inputs read the
claimed sign on every qualifying trial. The old label is common to
all assignments y and to both signs. -/
theorem held {R : Type} {T : F.Trials R} {p : F.Cond} {D : T.Tasks} {hp : T.live p}
    (N : Names D hp V) (g : Query V) (w : R) (good : T.good w)
    (sy : Sync s H (T.edges w) B P path) (ht : 6 ≤ H)
    (link : T.holds w (N.link N.zero (N.h N.zero)))
    (y : V) (j : Bool) (body : T.holds w ((N.tags g).body (N.h N.zero) y j))
    (k : Nat) (hk : 165 ≤ k) (kl : k + 158 ≤ T.edges w)
    (d : Cell) (hd : d.Valid (B H+1) (path k 0)) :
    let e := N.schedule.edge w
    member s H B e (project e (label path P g)) (e.act N.zero) (e.extend y) d
      (path (k+147)) ↔ d.Below (.pos (path 1 0) (anchor path)) ∧ j = true := by
  let e := N.schedule.edge w
  have ans := (qualified sy ht (by omega) e g).2 k hk kl (e.act N.zero) (e.extend y) d hd
  exact ans.trans (and_congr Iff.rfl (RecordView.bodySign N g y j w good link body))

/-- The earlier comparison theorem can use a reading of this label.
The agreement follows from qualification at the same later column. -/
theorem read_eq (sy : Sync s H len B P path) (ht : 6 ≤ H) (fit : 323 ≤ len)
    (e : F.Signs.Edge V) (g : Query V) (k : Nat) (hk : 165 ≤ k) (kl : k + 158 ≤ len)
    (x y : Fin e.width) (d : Cell) (hd : d.Valid (B H+1) (path k 0)) :
    member s H B e (project e (label path P g)) x y d (path (k+147)) ↔
      RecordView.member e s H B (RecordView.record e g path P) x y d (path (k+147)) := by
  have h := (qualified sy ht fit e g).2 k hk kl x y d hd
  have a := (RecordView.qualified sy ht fit
    (RecordView.test e (RecordView.project e g))).2 k hk kl x y d hd
  exact h.trans a.symm

#print axioms project_label
#print axioms shift_query
#print axioms qualified
#print axioms held
#print axioms read_eq
end LTF.TOP2.RecordLabel
