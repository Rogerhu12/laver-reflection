import LTF.CHOICE.TapeModel
import LTF.A.DefTerm
import LTF.TOP3.Critical

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

open LTF.B.Fm (Holds setAt)

theorem allRead (P : X → Prop) : (∀ x, P x) ↔ ∀ i, P (D.read i) :=
  ⟨fun h _ => h _,fun h x => by simpa only [D.read_quote] using h (D.quote x)⟩

theorem exRead (P : X → Prop) : (∃ x, P x) ↔ ∃ i, P (D.read i) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨D.quote x,by rwa [D.read_quote]⟩
  exact fun ⟨_,h⟩ => ⟨_,h⟩

theorem holdsDef (p : B.Fm) {n : Nat} (a : (Fin n → M) → Nat → X)
    (h : ∀ i, ∃ f, DT f ∧ ∀ e, a e i = D.read (f e)) :
    DP (fun e => Holds r (a e) p) := by
  induction p generalizing n with
  | eq i j =>
    obtain ⟨f,d,l⟩ := h i
    obtain ⟨g,b,k⟩ := h j
    simp only [LTF.B.Fm.Holds,l,k]
    exact app₂ D.equality d b
  | mem i j =>
    obtain ⟨f,d,l⟩ := h i
    obtain ⟨g,b,k⟩ := h j
    simp only [LTF.B.Fm.Holds,l,k]
    exact app₂ D.edge d b
  | neg _ ih => exact dp_not (ih a h)
  | imp _ _ ih jh => exact dp_imp (ih a h) (jh a h)
  | all i p ih =>
    simp only [LTF.B.Fm.Holds,D.allRead]
    apply dp_all
    apply ih
    intro j
    by_cases e : j = i
    · exact ⟨_,dt_var 0,fun _ => by simp [setAt,e]⟩
    obtain ⟨f,d,k⟩ := h j
    exact ⟨_,Naming.raiseDT d,fun _ => by simp only [setAt,if_neg e,k]⟩

def ports {n : Nat} (e : Fin (n+1) → M) (i : Nat) :=
  D.read (e (if h : i < n+1 then ⟨i,h⟩ else 0))

theorem portsDef {n : Nat} (p : B.Fm) : DP (n := n+1) (fun e => Holds r (D.ports e) p) :=
  D.holdsDef p D.ports (fun i =>
    ⟨_,dt_var (if h : i < n+1 then ⟨i,h⟩ else 0),fun _ => rfl⟩)

theorem langDef : Definable₂ (fun n F => TOP2.Language r (D.read n) (D.read F)) := by
  have h := D.portsDef (n := 1) (B.EmbeddingFormula.language (m := 2) 0 1).body
  simp only [TOP2.holds_language] at h
  exact h

theorem tableDef : Definable₄ (fun n V F S =>
    TOP2.FullTable r (D.read n) (D.read V) (D.read F) (D.read S)) := by
  have h := D.portsDef (n := 3) (B.EmbeddingFormula.tarski (m := 4) 0 1 2 3).body
  simp only [TOP2.holds_tarski] at h
  exact h

theorem mapsDef : Definable₃ (fun s n V => MapsTo r (D.read s) (D.read n) (D.read V)) := by
  have h := D.portsDef (n := 2) (B.EmbeddingFormula.mapsTo (m := 3) 0 1 2).body
  simp only [FiniteGraph.holds_maps] at h
  simp only [Definable₃,TOP2.mapsTo_iff]
  exact h

theorem readDef : Definable₃ (fun s i x => Reads r (D.read s) (D.read i) (D.read x)) := by
  have h := D.portsDef (n := 2) (B.ArithGraph.entry (m := 3) 0 1 2).body
  simp only [B.ArithGraph.holds_entry] at h
  exact h

theorem tagDef (k : Nat) :
    Definable₂ (fun p x => Atomic.Tagged r k (D.read p) (D.read x)) := by
  have h := D.portsDef (n := 1) (B.EmbeddingFormula.tag (m := 2) k 0 1).body
  simp only [Atomic.holds_tag] at h
  exact h

theorem nodeDef (k : Nat) :
    Definable₃ (fun p x y => Atomic.Node r k (D.read p) (D.read x) (D.read y)) := by
  have h := D.portsDef (n := 2) (B.EmbeddingFormula.binary (m := 3) k 0 1 2).body
  simp only [Atomic.holds_node] at h
  exact h

theorem lookupDef : Definable₃ (fun e i u => D.value e i = D.read u) := by
  have h (e i u : M) : D.value e i = D.read u ↔
      ∃ v, Diagonal.Lookup e i v ∧ D.read v = D.read u := by
    obtain ⟨v,l⟩ := Diagonal.existsLookup e i
    exact ⟨fun g => ⟨v,l,(D.ofLookup l).symm.trans g⟩,
      fun ⟨_,t,g⟩ => (D.ofLookup t).trans g⟩
  simp only [Definable₃,h]
  apply dp_ex
  apply dp_and
  · apply Assignment.dpLookup <;> apply dt_var
  apply app₂ D.equality <;> apply dt_var

#print axioms tableDef
#print axioms nodeDef
end LTF.CHOICE.TapeModel.Data
