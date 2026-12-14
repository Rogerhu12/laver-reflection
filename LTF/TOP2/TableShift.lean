import LTF.TOP2.TableLow

/-!
# The target table as an image of the source table

Here h acts on the ambient objects. The restriction graph e describes
its action on V. The additional preservation hypotheses are four fixed
B formulas in the ambient relation, for parameters lying in W. Knowing
the atomic behaviour of e alone does not give those hypotheses.

The proof uses one separation matrix on the actual diagonal of e to
fix an arbitrary internal width and every variable below it. Only then
does it move the selected source table, keeping the language unchanged.
This construction ends before the comparison of transported assignments.
-/
namespace LTF.TOP2
namespace TableShift
open LTF.B.Fm (Holds setAt)
open LTF.B.ArithGraph
open LTF.B.EmbeddingFormula (language tarski)
open LTF.H6.FiniteGraph (Maps)
open LTF.H6.Rank (Stage)
variable {α : Type} {r : α → α → Prop} {h : α → α} {l t n V W e F S : α}

/-- Preservation is in the *ambient* relation with all parameters in W.
The quantifiers of the preserved test still run over the whole world. -/
def Carries (r : α → α → Prop) (W : α) (h : α → α) (p : B.Fm) :=
  ∀ θ : Nat → α, (∀ i, r (θ i) W) → Holds r θ p → Holds r (h ∘ θ) p

structure Tests (r : α → α → Prop) (W : α) (h : α → α) : Prop where
  zero : Carries r W h (numeral (m := 1) 0 0).body
  step : Carries r W h (successor (m := 2) 0 1).body
  lang : Carries r W h (language (m := 2) 0 1).body
  truth : Carries r W h (tarski (m := 4) 0 1 2 3).body

namespace Tests

theorem moveZero (tests : Tests r W h) {x : α} (hx : r x W) (z : B.IsNum r 0 x) :
    B.IsNum r 0 (h x) := by
  have move := tests.zero (fun _ => x) (fun _ => hx)
  rw [holds_numeral,holds_numeral] at move
  exact move z

theorem moveStep (tests : Tests r W h) {x y : α} (hx : r x W) (hy : r y W)
    (s : B.IsSucc r x y) : B.IsSucc r (h x) (h y) := by
  let θ := fun i : Nat => if i = 0 then x else y
  have inside (i : Nat) : r (θ i) W := by
    unfold θ
    split <;> assumption
  have move := tests.step θ inside
  rw [holds_successor,holds_successor] at move
  exact move s

theorem moveLanguage (tests : Tests r W h) (hn : r n W) (hf : r F W)
    (lang : Language r n F) : Language r (h n) (h F) := by
  let θ := fun i : Nat => if i = 0 then n else F
  have inside (i : Nat) : r (θ i) W := by
    unfold θ
    split <;> assumption
  have move := tests.lang θ inside
  rw [holds_language,holds_language] at move
  exact move lang

theorem moveTable (tests : Tests r W h) (hn : r n W) (hv : r V W)
    (hf : r F W) (hs : r S W) (table : FullTable r n V F S) :
    FullTable r (h n) (h V) (h F) (h S) := by
  let θ := fun i : Nat => if i = 0 then n else if i = 1 then V else if i = 2 then F else S
  have inside (i : Nat) : r (θ i) W := by
    unfold θ
    split
    · exact hn
    split
    · exact hv
    split
    · exact hf
    · exact hs
  have move := tests.truth θ inside
  rw [holds_tarski,holds_tarski] at move
  exact move table

end Tests

/-- Separate from V the diagonal points all of whose members also
belong to the diagonal. Slot 0 is the element and slot 1 is e. -/
def diagonal : Scoped 2 :=
  let j := fresh 2
  conj (entry 1 0 0) (univ (arr (mem j (u (0 : Fin 2))) (entry (u (1 : Fin 2)) j j)))

theorem holds_diagonal {θ : Nat → α} :
    Holds r θ diagonal.body ↔ Entry r (θ 1) (θ 0) (θ 0) ∧
      ∀ i, r i (θ 0) → Entry r (θ 1) i i := by
  simp only [diagonal,holds_conj,holds_entry,holds_univ,holds_arr,holds_mem,read_old,read_new]
  <;> rfl

private theorem inductiveMember {D : α} (hn : InOmega r n)
    (empty : ∀ z, B.IsNum r 0 z → r z D)
    (step : ∀ z, r z D → ∀ v, B.IsSucc r z v → r v D) : r n D := by
  let f := fun (s z : α) => setAt (setAt (fun _ => n) 3 s) 4 z
  change (∀ s : α,
    (∀ z : α, Holds r (f s z) (B.emptyAt 4) → r z s) →
    (∀ z : α, r z s → ∀ v : α, Holds r (setAt (f s z) 5 v) (B.succAt 4 5) → r v s) →
    r n s) at hn
  apply hn D
  · exact fun z hz => empty z ((B.holds_emptyAt (r := r) (s := f D z) 4).mp hz)
  · exact fun z hz v hv => step z hz v
      ((B.holds_succAt (r := r) (s := setAt (f D z) 5 v) 4 5).mp hv)

/-- The fixed-point induction uses the internal natural test itself.
There is no recursion on a standard index representing n. -/
theorem fixedWidth (tests : Tests r W h) (ext : Update.SetExt r)
    (bound : RankBound r V) (sub : ∀ x, r x V → r x W)
    (maps : Maps r e V W) (act : ∀ x, r x V → Entry r e x (h x))
    (sep : B.Valid r (B.ZAx.sep diagonal.body).form) (hn : InOmega r n) :
    h n = n ∧ ∀ i, r i n → h i = i := by
  obtain ⟨D,row⟩ := separate sep (fun _ => e) V
  have cut (x : α) : r x D ↔ r x V ∧ Entry r e x x ∧ ∀ i, r i x → Entry r e i i :=
    (row x).trans (and_congr Iff.rfl
      (holds_diagonal (r := r) (θ := setAt (fun _ => e) 0 x)))
  have fixed (x : α) (hx : r x V) (entry : Entry r e x x) : h x = x :=
    H6.Atomic.single maps.1 x (h x) x (act x hx) entry
  have put (x : α) (hx : r x V) (eq : h x = x) : Entry r e x x := by
    have g := act x hx
    rwa [eq] at g
  have empty (x : α) (z : B.IsNum r 0 x) : r x D := by
    have hx := bound.empty x z
    have hz := tests.moveZero (sub x hx) z
    have eq : h x = x := ext (fun i => ⟨fun m => (hz i m).elim,fun m => (z i m).elim⟩)
    exact (cut x).mpr ⟨hx,put x hx eq,fun i hi => (z i hi).elim⟩
  have step (x : α) (dx : r x D) (y : α) (s : B.IsSucc r x y) : r y D := by
    obtain ⟨hx,xx,below⟩ := (cut x).mp dx
    have hy := bound.successor x hx y s
    have moved := tests.moveStep (sub x hx) (sub y hy) s
    rw [fixed x hx xx] at moved
    have eq : h y = y := ext (fun i => (moved i).trans (s i).symm)
    apply (cut y).mpr
    refine ⟨hy,put y hy eq,?_⟩
    intro i hi
    rcases (s i).mp hi with prior|last
    · exact below i prior
    · subst i
      exact xx
  obtain ⟨nv,nn,names⟩ := (cut n).mp (inductiveMember hn empty step)
  exact ⟨fixed n nv nn,fun i hi => fixed i (bound.closed n nv i hi) (names i hi)⟩

/-- Source and target tables on the identical internal width and
language. The target is the image of S. In particular its existence
requires neither a global power axiom nor an enclosing rank above W. -/
theorem tables (left : G.Limit r l) (src : Stage r l V)
    (right : G.Limit r t) (tgt : Stage r t W) (inside : r V W)
    (hn : InOmega r n) (pairs : ∀ x y, ∃ w, Pair r w x y)
    (sep : ∀ p, B.Valid r (B.ZAx.sep p).form) (ext : Update.SetExt r)
    (tests : Tests r W h) (maps : Maps r e V W)
    (act : ∀ x, r x V → Entry r e x (h x)) (image : h V = W) :
    h n = n ∧ (∀ i, r i n → h i = i) ∧
      ∃ F S D, r F W ∧ r S W ∧ r D W ∧ h F = F ∧ Language r n F ∧
        FullTable r n V F S ∧ FullTable r n W F (h S) ∧ ∀ s, r s D ↔ Maps r s n V := by
  have upper := rankBound right tgt
  have nw := upper.natural hn
  obtain ⟨fixed,names⟩ := fixedWidth tests ext (rankBound left src)
    (upper.closed V inside) maps act (sep diagonal.body) hn
  obtain ⟨F,S,D,fw,sw,dw,lang,table,row⟩ :=
    lowSourceOfStage left src right tgt inside hn pairs sep
  have movedLang := tests.moveLanguage nw fw lang
  rw [fixed] at movedLang
  have fixedLang : h F = F := ext (movedLang.same lang)
  have target := tests.moveTable nw inside fw sw table
  rw [fixed,image,fixedLang] at target
  exact ⟨fixed,names,F,S,D,fw,sw,dw,fixedLang,lang,table,target,row⟩

#print axioms Tests.moveTable
#print axioms fixedWidth
#print axioms tables
end TableShift
end LTF.TOP2
