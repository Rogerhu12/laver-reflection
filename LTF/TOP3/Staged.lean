import LTF.TOP3.Shift
import LTF.TOP2.TableShift

/-!
# Fix every internal code using the named graph

The graph is available on V. The first separation records its
diagonal there. On the internal language this diagonal is closed
under all constructors. The second separation compares two tables
at the same assignment. The rank histories put the chosen language
and source table inside W, independently of how they were obtained.
-/
namespace LTF.TOP3.Staged
open LTF.B.ArithGraph
open LTF.B.Fm (Holds setAt)
open LTF.TOP2 (Language FullTable RankBound rankBound)
open LTF.H6.Atomic (Agree Node Tagged)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)

variable {α : Type} {r : α → α → Prop} {l t n F V W S T e : α} {h : α → α}

/-- Alongside the four table templates, only pairing and the
bidirectional graph-entry test are used. -/
structure Tests (r : α → α → Prop) (W : α) (h : α → α) : Prop where
  table : TOP2.TableShift.Tests r W h
  pair : TOP2.TableShift.Carries r W h (orderedPair 0 1 2 (m := 3)).body
  read : ∀ s j x, r s W → r j W → r x W →
    (Entry r s j x ↔ Entry r (h s) (h j) (h x))

theorem Tests.rows (test : Tests r W h) : ShiftRows r (fun x => r x W) h :=
  ⟨fun _ _ _ _ a b c d => test.table.moveTable a b c d,test.read⟩

theorem Tests.fixNumber (test : Tests r W h) (ext : TOP2.Update.SetExt r)
    (upper : RankBound r W) {k : Nat} {x : α} (hx : B.IsNum r k x) : h x = x := by
  induction k generalizing x with
  | zero =>
    have m := test.table.moveZero (upper.numeral hx) hx
    exact ext (fun z => ⟨fun v => (m z v).elim,fun v => (hx z v).elim⟩)
  | succ k ih =>
    have xw := upper.numeral hx
    obtain ⟨u,hu,step⟩ := hx
    have moved := test.table.moveStep (upper.numeral hu) xw step
    rw [ih hu] at moved
    exact ext (fun z => (moved z).trans (step z).symm)

theorem Tests.fixPair (test : Tests r W h) (ext : TOP2.Update.SetExt r)
    (upper : RankBound r W) {p x y : α} (hx : r x W) (hy : r y W)
    (fx : h x = x) (fy : h y = y) (pair : Pair r p x y) : h p = p := by
  let v := fun k : Nat => if k = 0 then p else if k = 1 then x else y
  have all (k : Nat) : r (v k) W := by
    unfold v
    split
    · exact upper.pair hx hy pair
    split <;> assumption
  have a := test.pair v all
  rw [holds_pair,holds_pair] at a
  have q : Pair r (h p) (h x) (h y) := a pair
  rw [fx,fy] at q
  exact TOP2.Update.pair_unique ext q pair

theorem Tests.fixTag (test : Tests r W h) (ext : TOP2.Update.SetExt r)
    (upper : RankBound r W) {k : Nat} {p x : α} (hx : r x W)
    (fx : h x = x) (tag : Tagged r k p x) : h p = p := by
  obtain ⟨u,hu,pair⟩ := tag
  exact test.fixPair ext upper (upper.numeral hu) hx
    (test.fixNumber ext upper hu) fx pair

theorem Tests.fixNode (test : Tests r W h) (ext : TOP2.Update.SetExt r)
    (upper : RankBound r W) {k : Nat} {p x y : α} (hx : r x W) (hy : r y W)
    (fx : h x = x) (fy : h y = y) (node : Node r k p x y) : h p = p := by
  obtain ⟨d,pair,tag⟩ := node
  exact test.fixTag ext upper (upper.pair hx hy pair) (test.fixPair ext upper hx hy fx fy pair) tag

def diagonal : Scoped 2 := entry 1 0 0

theorem fixedLanguage (test : Tests r W h) (ext : TOP2.Update.SetExt r)
    (sep : B.Valid r (B.ZAx.sep diagonal.body).form)
    (lower : RankBound r V) (upper : RankBound r W) (inside : r V W)
    (maps : Maps r e V W) (act : ∀ x, r x V → Entry r e x (h x))
    (hn : InOmega r n) (names : ∀ i, r i n → h i = i)
    (lang : Language r n F) : ∀ p, r p F → h p = p := by
  have small := lang.2 V (lower.generated hn)
  have cut : G.Row r (fun p => r p F ∧ h p = p) := by
    obtain ⟨D,row⟩ := TOP2.separate sep (fun _ => e) F
    have get (p : α) :
        r p D ↔ r p F ∧ Entry r e p p :=
      (row p).trans (and_congr Iff.rfl
        (holds_entry (r := r) (s := setAt (fun _ => e) 0 p) (m := 2) 1 0 0))
    refine ⟨D,fun p => (get p).trans ?_⟩
    constructor
    · rintro ⟨hp,read⟩
      exact ⟨hp,H6.Atomic.single maps.1 p _ _ (act p (small p hp)) read⟩
    · rintro ⟨hp,d⟩
      have edge := act p (small p hp)
      rw [d] at edge
      exact ⟨hp,edge⟩
  have code (p : α) (hp : r p F) := upper.closed V inside p (small p hp)
  have slot := upper.closed n (upper.natural hn)
  refine lang.induct (P := fun p => h p = p) cut ?_ ?_ ?_ ?_
  · rintro i j p hi hj (eq|mem)
    · exact test.fixNode ext upper (slot i hi) (slot j hj) (names i hi) (names j hj) eq
    · exact test.fixNode ext upper (slot i hi) (slot j hj) (names i hi) (names j hj) mem
  · intro a p ha fa tag
    exact test.fixTag ext upper (code a ha) fa tag
  · intro a b p ha hb fa fb node
    exact test.fixNode ext upper (code a ha) (code b hb) fa fb node
  · intro i a p hi ha fa node
    exact test.fixNode ext upper (slot i hi) (code a ha) (names i hi) fa node

def comparison : Scoped 3 :=
  univ (equivF (entry (u (1 : Fin 3)) (u (0 : Fin 3)) (fresh 3))
    (entry (u (2 : Fin 3)) (u (0 : Fin 3)) (fresh 3)))

private theorem comparison_iff {θ : Nat → α} :
    Holds r θ comparison.body ↔ Common r (θ 1) (θ 2) (θ 0) := by
  simp only [comparison,holds_univ,holds_equiv,holds_entry,read_old,read_new,Common]
  <;> exact Iff.rfl

theorem common (sep : B.Valid r (B.ZAx.sep comparison.body).form) :
    CommonRow r F S T := by
  let θ := fun j : Nat => if j = 1 then S else T
  obtain ⟨C,row⟩ := TOP2.separate sep θ F
  exact ⟨C,fun p => (row p).trans
    (and_congr Iff.rfl (comparison_iff (r := r) (θ := setAt θ 0 p)))⟩

theorem atom (pairs : ∀ x y, ∃ w, Pair r w x y)
    (sep : B.Valid r (B.ZAx.sep (.neg (.eq 0 0))).form) (i : α) :
    ∃ p, Node r 0 p i i := by
  obtain ⟨z,hz⟩ := TOP2.separate sep (fun _ => i) i
  have empty : B.IsNum r 0 z := fun w hw => ((hz w).mp hw).2 rfl
  obtain ⟨q,pair⟩ := pairs i i
  obtain ⟨p,tag⟩ := pairs z q
  exact ⟨p,q,pair,z,empty,tag⟩

theorem agree (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (ext : TOP2.Update.SetExt r) (sep : ∀ p, B.Valid r (B.ZAx.sep p).form)
    (pairs : ∀ x y, ∃ w, Pair r w x y)
    (test : Tests r W h) (maps : Maps r e V W)
    (act : ∀ x, r x V → Entry r e x (h x)) (move : h V = W)
    (hn : InOmega r n) (lang : Language r n F)
    (source : FullTable r n V F S) (target : FullTable r n W F T) :
    Agree r e n V W F S T := by
  have lower := rankBound left src
  have upper := rankBound right tgt
  have nw := upper.natural hn
  have fw := lang.inStage (lower.generated hn) upper inside
  have sw := TOP2.TableDomain.inStage source.1 right tgt nw inside fw
  obtain ⟨fixed,names⟩ := TOP2.TableShift.fixedWidth test.table ext lower
    (upper.closed V inside) maps act (sep _) hn
  have moved := test.table.moveLanguage nw fw lang
  rw [fixed] at moved
  have fixF := ext (moved.same lang)
  have codes := fixedLanguage test ext (sep _) lower upper inside maps act hn names lang
  exact shiftAt ext (common (sep _)) (atom pairs (sep _)) test.rows
    (fun x y a b => upper.closed y a x b)
    nw fw fixed fixF names codes inside sw move act lang source target

#print axioms fixedLanguage
#print axioms agree
end LTF.TOP3.Staged
