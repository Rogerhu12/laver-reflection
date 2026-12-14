import LTF.TOP2.LanguageComprehension
import LTF.TOP2.TableBuild

/-!
# The five table cuts as instances of the ZF separation scheme

Use finite slots for the parameters of each matrix and for the arguments
of each of the five outer shapes. The arguments at an evaluated shape
are arbitrary ambient objects. Quantifiers in a clause still run over
every assignment in the corresponding mapsTo test.
-/
namespace LTF.TOP2
open LTF.B.ArithGraph (Entry u u₂ fresh)
open LTF.H6.FiniteGraph (Maps)
open Table (Clause)
variable {α : Type} {r : α → α → Prop} {m k : Nat}

namespace CutSyntax

/-- A clause over slot numbers denotes the corresponding instance over
the values of those slots. -/
def read (v : Fin m → α) : Clause (Fin m) → Clause α
  | .equal i j => .equal (v i) (v j)
  | .member i j => .member (v i) (v j)
  | .neg a => .neg (v a)
  | .imp a b => .imp (v a) (v b)
  | .all i a => .all (v i) (v a)

def valid (c : Clause (Fin m)) (n F p : Fin m) :
    Describes m (fun _ r v => (read v c).Valid r (v n) (v F) (v p)) := by
  cases c with
  | equal i j => exact .both (.mem i n) (.both (.mem j n) (.node 0 p i j))
  | member i j => exact .both (.mem i n) (.both (.mem j n) (.node 1 p i j))
  | neg a => exact .both (.mem a F) (.tagged 2 p a)
  | imp a b => exact .both (.mem a F) (.both (.mem b F) (.node 3 p a b))
  | all i a => exact .both (.mem i n) (.both (.mem a F) (.node 4 p i a))

def uses (c : Clause (Fin m)) (ρ : Fin m → Fin k) (a : Fin k) :
    Describes k (fun _ _ v => (read (v ∘ ρ) c).Uses (v a)) := by
  cases c with
  | equal _ _ => exact .bottom a
  | member _ _ => exact .bottom a
  | neg x => exact .eq a (ρ x)
  | imp x y => exact .either (.eq a (ρ x)) (.eq a (ρ y))
  | all _ x => exact .eq a (ρ x)

def value (c : Clause (Fin m)) (ρ : Fin m → Fin k) (n V S s : Fin k) :
    Describes k (fun _ r v => (read (v ∘ ρ) c).Value r (v n) (v V) (v S) (v s)) := by
  cases c with
  | equal i j => exact .equalValue s (ρ i) (ρ j)
  | member i j => exact .memberValue s (ρ i) (ρ j)
  | neg a => exact .neg (.entry S (ρ a) s)
  | imp a b => exact .imp (.entry S (ρ a) s) (.entry S (ρ b) s)
  | all i a => exact .allValue n V S s (ρ i) (ρ a)

/-- Expanding Each uses two new slots except at the unary constructor. -/
private def each {P : (A : Type) → (A → A → Prop) → (Fin m → A) → Clause A → Prop}
    (test : ∀ {j : Nat} (ρ : Fin m → Fin j) (c : Clause (Fin j)),
      Describes j (fun A r v => P A r (v ∘ ρ) (read v c))) :
    Describes m (fun A r v => Clause.Each (P A r v)) := by
  unfold Clause.Each
  apply Describes.both
  · apply Describes.all
    apply Describes.all
    exact test u₂ (.equal (u (fresh m)) (fresh (m+1)))
  apply Describes.both
  · apply Describes.all
    apply Describes.all
    exact test u₂ (.member (u (fresh m)) (fresh (m+1)))
  apply Describes.both
  · apply Describes.all
    exact test u (.neg (fresh m))
  apply Describes.both
  · apply Describes.all
    apply Describes.all
    exact test u₂ (.imp (u (fresh m)) (fresh (m+1)))
  · apply Describes.all
    apply Describes.all
    exact test u₂ (.all (u (fresh m)) (fresh (m+1)))

def partialTable (n V F D S : Fin m) :
    Describes m (fun _ r v => Table.Partial r (v n) (v V) (v F) (v D) (v S)) := by
  unfold Table.Partial
  apply Describes.all
  apply Describes.imp
  · exact .mem (fresh m) (u D)
  apply each
  intro j ρ c
  let p := ρ (fresh m)
  let i := ρ (u n)
  let A := ρ (u V)
  let T := ρ (u S)
  apply Describes.imp
  · exact valid c i (ρ (u F)) p
  apply Describes.both
  · apply Describes.all
    exact .imp (uses c u (fresh j)) (.mem (fresh j) (u (ρ (u D))))
  · apply Describes.all
    exact .imp (.maps (fresh j) (u i) (u A))
      (.iff' (.entry (u T) (u p) (fresh j)) (value c u (u i) (u A) (u T) (fresh j)))

def overlap (n V D S E T p : Fin m) :
    Describes m (fun _ r v => Table.Overlap r (v n) (v V) (v D) (v S) (v E) (v T) (v p)) := by
  unfold Table.Overlap Table.Same
  apply Describes.imp
  · exact .mem p D
  apply Describes.imp
  · exact .mem p E
  apply Describes.all
  exact .imp (.maps (fresh m) (u n) (u V))
    (.iff' (.entry (u S) (u p) (fresh m)) (.entry (u T) (u p) (fresh m)))

def doneAt (n V F p : Fin m) :
    Describes m (fun _ r v => Table.Done r (v n) (v V) (v F) (v p)) := by
  unfold Table.Done
  apply Describes.ex
  apply Describes.ex
  exact .both (partialTable (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.mem (u₂ p) (u (fresh m)))

def collected (n V F p s : Fin m) :
    Describes m (fun _ r v => Table.Collected r (v n) (v V) (v F) (v p) (v s)) := by
  unfold Table.Collected
  apply Describes.both
  · exact .mem p F
  apply Describes.both
  · exact .maps s n V
  apply Describes.ex
  apply Describes.ex
  exact .both (partialTable (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.both (.mem (u₂ p) (u (fresh m))) (.entry (fresh (m+1)) (u₂ p) (u₂ s)))

def extensionAt (n V F S p q s : Fin m) :
    Describes m (fun _ r v => Table.Extension r (v n) (v V) (v F) (v S) (v p) (v q) (v s)) := by
  unfold Table.Extension
  apply Describes.both
  · exact .mem q F
  apply Describes.both
  · exact .maps s n V
  apply Describes.either
  · exact .entry S q s
  apply Describes.both
  · exact .eq q p
  apply each
  intro j ρ c
  exact .imp (valid c (ρ n) (ρ F) (ρ p)) (value c id (ρ n) (ρ V) (ρ S) (ρ s))

def entries (n V F w : Fin m) :
    Describes m (fun _ r v => G.Scan r (Table.Collected r (v n) (v V) (v F)) (v w)) := by
  unfold G.Scan
  apply Describes.ex
  apply Describes.ex
  exact .both (collected (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.pair (u₂ w) (u (fresh m)) (fresh (m+1)))

def extend (n V F S p w : Fin m) :
    Describes m (fun _ r v => G.Scan r
      (Table.Extension r (v n) (v V) (v F) (v S) (v p)) (v w)) := by
  unfold G.Scan
  apply Describes.ex
  apply Describes.ex
  exact .both (extensionAt (u₂ n) (u₂ V) (u₂ F) (u₂ S) (u₂ p) (u (fresh m)) (fresh (m+1)))
    (.pair (u₂ w) (u (fresh m)) (fresh (m+1)))

def insert (D p q : Fin m) : Describes m (fun _ r v => r (v q) (v D) ∨ v q = v p) :=
  .either (.mem q D) (.eq q p)

/-- The five matrices and all their free argument positions. The signs
of the tests are fixed before a domain or a relation is supplied. -/
structure Five where
  overlap : Describes 7 (fun _ r v =>
    Table.Overlap r (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 0))
  doneAt : Describes 4 (fun _ r v => Table.Done r (v 1) (v 2) (v 3) (v 0))
  entries : Describes 4 (fun _ r v => G.Scan r
    (Table.Collected r (v 1) (v 2) (v 3)) (v 0))
  insert : Describes 3 (fun _ r v => r (v 0) (v 1) ∨ v 0 = v 2)
  extend : Describes 6 (fun _ r v => G.Scan r
    (Table.Extension r (v 1) (v 2) (v 3) (v 4) (v 5)) (v 0))

def compiled : Five :=
  ⟨overlap 1 2 3 4 5 6 0,doneAt 1 2 3 0,entries 1 2 3 0,
    insert 1 2 0,extend 1 2 3 4 5 0⟩

def Five.formulas (q : Five) : List B.Fm :=
  [q.overlap.code.body,q.doneAt.code.body,q.entries.code.body,
    q.insert.code.body,q.extend.code.body]

/-- Slot zero denotes the element being separated. Apply the
separation assumption to the actual code before filling any slots. -/
private theorem testSlice {P : Predicate m} (d : Describes m P)
    {ps : List B.Fm} (sep : ∀ p ∈ ps, B.Valid r (B.ZAx.sep p).form)
    (hd : d.code.body ∈ ps) (θ : Nat → α) :
    G.Slice r (fun x => P α r (fun i => B.Fm.setAt θ 0 x i)) :=
  d.slice (sep d.code.body hd) θ

private theorem Five.overlapRow (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (n V F D S E T : α) :
    G.Row r (fun p => r p F ∧ Table.Overlap r n V D S E T p) := by
  let θ := fun i : Nat => match i with
    | 1 => n
    | 2 => V
    | 3 => D
    | 4 => S
    | 5 => E
    | _ => T
  exact testSlice q.overlap sep (.head _) θ F

private theorem Five.domainRow (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (n V F : α) :
    G.Row r (fun p => r p F ∧ Table.Done r n V F p) := by
  let θ := fun i : Nat => match i with
    | 1 => n
    | 2 => V
    | _ => F
  exact testSlice q.doneAt sep (.tail _ (.head _)) θ F

private theorem Five.entrySlice (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (n V F : α) :
    G.Slice r (G.Scan r (Table.Collected r n V F)) := by
  let θ := fun i : Nat => match i with
    | 1 => n
    | 2 => V
    | _ => F
  exact testSlice q.entries sep (.tail _ (.tail _ (.head _))) θ

theorem Five.insertSlice (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (D p : α) :
    G.Slice r (fun x => r x D ∨ x = p) := by
  let θ := fun i : Nat => if i = 1 then D else p
  exact testSlice q.insert sep (.tail _ (.tail _ (.tail _ (.head _)))) θ

private theorem Five.extendSlice (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (n V F S p : α) :
    G.Slice r (G.Scan r (Table.Extension r n V F S p)) := by
  let θ := fun i : Nat => match i with
    | 1 => n
    | 2 => V
    | 3 => F
    | 4 => S
    | _ => p
  exact testSlice q.extend sep (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) θ

theorem Five.cuts (q : Five)
    (sep : ∀ p ∈ q.formulas, B.Valid r (B.ZAx.sep p).form) (n V F : α) :
    TableCuts r n V F :=
  ⟨q.overlapRow sep n V F,q.domainRow sep n V F,q.entrySlice sep n V F,
    fun D p => q.insertSlice sep D p F,q.extendSlice sep n V F⟩

end CutSyntax

theorem tableCutsOfSeparation (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (n V F : α) :
    TableCuts r n V F :=
  CutSyntax.compiled.cuts (fun p _ => sep p) n V F

theorem fullTableOfSeparation {n V F b : α} (lang : Language r n F)
    (box : Table.Box r n V F b) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ S, FullTable r n V F S :=
  fullTableOfBox lang box (tableCutsOfSeparation sep n V F)

#print axioms CutSyntax.compiled
#print axioms CutSyntax.Five.cuts
#print axioms tableCutsOfSeparation
#print axioms fullTableOfSeparation
end LTF.TOP2
