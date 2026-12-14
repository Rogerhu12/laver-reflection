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

theorem valid (c : Clause (Fin m)) (n F p : Fin m) :
    Describes r m (fun v => (read v c).Valid r (v n) (v F) (v p)) := by
  cases c with
  | equal i j => exact .both (.mem i n) (.both (.mem j n) (.node 0 p i j))
  | member i j => exact .both (.mem i n) (.both (.mem j n) (.node 1 p i j))
  | neg a => exact .both (.mem a F) (.tagged 2 p a)
  | imp a b => exact .both (.mem a F) (.both (.mem b F) (.node 3 p a b))
  | all i a => exact .both (.mem i n) (.both (.mem a F) (.node 4 p i a))

theorem uses (c : Clause (Fin m)) (ρ : Fin m → Fin k) (a : Fin k) :
    Describes r k (fun v => (read (v ∘ ρ) c).Uses (v a)) := by
  have empty : Describes r k (fun _ => False) := by
    have no : Describes r k (fun v => ¬ v a = v a) := .neg (.eq a a)
    simpa using no
  cases c with
  | equal _ _ => exact empty
  | member _ _ => exact empty
  | neg x => exact .eq a (ρ x)
  | imp x y => exact .either (.eq a (ρ x)) (.eq a (ρ y))
  | all _ x => exact .eq a (ρ x)

theorem value (c : Clause (Fin m)) (ρ : Fin m → Fin k) (n V S s : Fin k) :
    Describes r k (fun v => (read (v ∘ ρ) c).Value r (v n) (v V) (v S) (v s)) := by
  cases c with
  | equal i j => exact .equalValue s (ρ i) (ρ j)
  | member i j => exact .memberValue s (ρ i) (ρ j)
  | neg a => exact .neg (.entry S (ρ a) s)
  | imp a b => exact .imp (.entry S (ρ a) s) (.entry S (ρ b) s)
  | all i a => exact .allValue n V S s (ρ i) (ρ a)

/-- Expanding Each uses two new slots except at the unary constructor. -/
private theorem each {P : (Fin m → α) → Clause α → Prop}
    (test : ∀ {j : Nat} (ρ : Fin m → Fin j) (c : Clause (Fin j)),
      Describes r j (fun v => P (v ∘ ρ) (read v c))) :
    Describes r m (fun v => Clause.Each (P v)) := by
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

theorem partialTable (n V F D S : Fin m) :
    Describes r m (fun v => Table.Partial r (v n) (v V) (v F) (v D) (v S)) := by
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

theorem overlap (n V D S E T p : Fin m) :
    Describes r m (fun v => Table.Overlap r (v n) (v V) (v D) (v S) (v E) (v T) (v p)) := by
  unfold Table.Overlap Table.Same
  apply Describes.imp
  · exact .mem p D
  apply Describes.imp
  · exact .mem p E
  apply Describes.all
  exact .imp (.maps (fresh m) (u n) (u V))
    (.iff' (.entry (u S) (u p) (fresh m)) (.entry (u T) (u p) (fresh m)))

theorem doneAt (n V F p : Fin m) :
    Describes r m (fun v => Table.Done r (v n) (v V) (v F) (v p)) := by
  unfold Table.Done
  apply Describes.ex
  apply Describes.ex
  exact .both (partialTable (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.mem (u₂ p) (u (fresh m)))

theorem collected (n V F p s : Fin m) :
    Describes r m (fun v => Table.Collected r (v n) (v V) (v F) (v p) (v s)) := by
  unfold Table.Collected
  apply Describes.both
  · exact .mem p F
  apply Describes.both
  · exact .maps s n V
  apply Describes.ex
  apply Describes.ex
  exact .both (partialTable (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.both (.mem (u₂ p) (u (fresh m))) (.entry (fresh (m+1)) (u₂ p) (u₂ s)))

theorem extensionAt (n V F S p q s : Fin m) :
    Describes r m (fun v => Table.Extension r (v n) (v V) (v F) (v S) (v p) (v q) (v s)) := by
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

theorem entries (n V F w : Fin m) :
    Describes r m (fun v => G.Scan r (Table.Collected r (v n) (v V) (v F)) (v w)) := by
  unfold G.Scan
  apply Describes.ex
  apply Describes.ex
  exact .both (collected (u₂ n) (u₂ V) (u₂ F) (u (fresh m)) (fresh (m+1)))
    (.pair (u₂ w) (u (fresh m)) (fresh (m+1)))

theorem extend (n V F S p w : Fin m) :
    Describes r m (fun v => G.Scan r
      (Table.Extension r (v n) (v V) (v F) (v S) (v p)) (v w)) := by
  unfold G.Scan
  apply Describes.ex
  apply Describes.ex
  exact .both (extensionAt (u₂ n) (u₂ V) (u₂ F) (u₂ S) (u₂ p) (u (fresh m)) (fresh (m+1)))
    (.pair (u₂ w) (u (fresh m)) (fresh (m+1)))

theorem insert (D p q : Fin m) : Describes r m (fun v => r (v q) (v D) ∨ v q = v p) :=
  .either (.mem q D) (.eq q p)

end CutSyntax

/-- Five fixed separation matrices suffice, for
every internal width n. Slot zero always denotes the element being tested. -/
theorem tableCutsOfSeparation (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (n V F : α) :
    TableCuts r n V F := by
  let base := fun i : Nat => match i with
    | 1 => n
    | 2 => V
    | _ => F
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro D S E T
    let θ := fun i : Nat => match i with
      | 1 => n
      | 2 => V
      | 3 => D
      | 4 => S
      | 5 => E
      | _ => T
    exact (CutSyntax.overlap (r := r) (m := 7) 1 2 3 4 5 6 0).slice sep θ F
  · exact (CutSyntax.doneAt (r := r) (m := 4) 1 2 3 0).slice sep base F
  · exact (CutSyntax.entries (r := r) (m := 4) 1 2 3 0).slice sep base
  · intro D p
    let θ := fun i : Nat => if i = 1 then D else p
    exact (CutSyntax.insert (r := r) (m := 3) 1 2 0).slice sep θ F
  · intro S p
    let θ := fun i : Nat => match i with
      | 4 => S
      | 5 => p
      | _ => base i
    exact (CutSyntax.extend (r := r) (m := 6) 1 2 3 4 5 0).slice sep θ

theorem fullTableOfSeparation {n V F b : α} (lang : Language r n F)
    (box : Table.Box r n V F b) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) :
    ∃ S, FullTable r n V F S :=
  fullTableOfBox lang box (tableCutsOfSeparation sep n V F)

#print axioms CutSyntax.partialTable
#print axioms tableCutsOfSeparation
#print axioms fullTableOfSeparation
end LTF.TOP2
