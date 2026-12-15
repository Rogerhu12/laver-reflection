import LTF.DESCENT.ReadLaws
import LTF.DESCENT.AssignmentLayout

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.H6

variable (w : World M X)

def Layout (a d e : M) : Prop :=
  ∀ i l n, add l (S i) = d → Gets a i n → w.value e (high l) = w.read n


theorem layoutOutside {a d e z : M} {x : X} (h : Layout w a d e)
    (out : ∀ l, lt l d → high l ≠ z) :
    Layout w a d (w.put e z x) := by
  intro i l n level read
  have lo : lt l d := by
    rw [← level]
    exact lt_add_of_pos_right l (zero_lt_succ i)
  rw [w.other _ _ (out l lo)]
  exact h i l n level read

theorem layoutExtend {a d e n : M} (h : Layout w a d e)
    (ha : Drops a d (num 0)) :
    Layout w (pair n a) (S d) (w.put e (high d) (w.read n)) := by
  intro i l v eq read
  rcases zero_or_succ i with rfl|⟨i,rfl⟩
  · rw [add_succ,add_zero] at eq
    have same := succ_inj eq
    subst l
    rw [gets_unique read (gets_first n a)]
    exact w.here _ _ _
  · rw [add_succ] at eq
    have level := succ_inj eq
    have il : lt i d := by
      rw [← level]
      exact lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i))
    obtain ⟨v',hv'⟩ := get_of_drop ha il
    rw [gets_unique read (gets_next n hv')]
    have lo : lt l d := by
      rw [← level]
      exact lt_add_of_pos_right l (zero_lt_succ i)
    have ne : high l ≠ high d := by
      intro eq
      have same : l = d := add_right_cancel eq
      rw [same] at lo
      exact lt_irrefl _ lo
    rw [w.other _ _ ne]
    exact h i l v' level hv'


theorem up {a d e j : M} (h : Layout w a d e) (hj : le d j) (x : X) :
    Layout w a d (w.put e (high j) x) := by
  apply layoutOutside w h
  intro l hl eq
  have id : l = j := add_right_cancel eq
  subst l
  exact lt_irrefl _ (lt_of_lt_of_le hl hj)

theorem slotDef : Definable₄ (fun e z n (_ : M) => w.value e z = w.read n) := by
  have eq (e z n : M) : w.value e z = w.read n ↔
      ∃ u, Diagonal.Lookup e z u ∧ w.read u = w.read n := by
    constructor
    · intro h
      obtain ⟨u,hu⟩ := Diagonal.existsLookup e z
      exact ⟨u,hu,(w.ofLookup hu).symm.trans h⟩
    · rintro ⟨u,hu,h⟩
      exact (w.ofLookup hu).trans h
  unfold Definable₄
  simp only [eq]
  apply dp_ex
  exact dp_and (Assignment.dpLookup (dt_var 1) (dt_var 2) (dt_var 0))
    (app₂ w.equality (dt_var 0) (dt_var 3))

private theorem getsDefined : Definable₄ (fun x y z (_ : M) => Gets x y z) := by
  unfold Definable₄ Gets Drops DropClosed mark bit pair S
  definable

theorem layoutDef : Definable₄ (fun a d e (_ : M) => Layout w a d e) := by
  unfold Definable₄ Layout
  apply dp_all
  apply dp_all
  apply dp_all
  apply dp_imp
  · unfold S
    definable
  apply dp_imp
  · exact app₄ getsDefined (dt_var 3) (dt_var 2) (dt_var 0) (dt_const (num 0))
  exact app₄ (slotDef w) (dt_var 5) (dt_add (dt_var 1) (dt_const (num 3)))
    (dt_var 0) (dt_const (num 0))


theorem goodDef : Definable (fun i => G.W w.mem (w.read i)) := by
  have eq (i : M) : G.W w.mem (w.read i) ↔ w.holds
      (num (TOP2.Quotient.Code.good (m := 1) 0).body.code) (pair i (num 0)) := by
    rw [w.standard,TOP2.Quotient.Code.holds_good]
    change _ ↔ G.W w.mem (w.value (pair i (num 0)) (num 0))
    rw [w.ofLookup (Assignment.first i _)]
  unfold Definable
  simp only [eq]
  exact app₂ w.defined (dt_const _) (dt_pair (dt_var 0) (dt_const _))

theorem natDef : Definable (fun i => B.ArithGraph.InOmega w.mem (w.read i)) := by
  have eq (i : M) : B.ArithGraph.InOmega w.mem (w.read i) ↔ w.holds
      (num (B.ArithGraph.natural (m := 1) 0).body.code) (pair i (num 0)) := by
    rw [w.standard,B.ArithGraph.holds_natural]
    change _ ↔ B.ArithGraph.InOmega w.mem (w.value (pair i (num 0)) (num 0))
    rw [w.ofLookup (Assignment.first i _)]
  unfold Definable
  simp only [eq]
  exact app₂ w.defined (dt_const _) (dt_pair (dt_var 0) (dt_const _))

theorem digitDef (L : Kit D.raw) (A : D.Arithmetic) : Definable (L.Digit A) := by
  change Definable (fun i => D.raw.mem (D.raw.read i) (D.raw.read A.block) ∧
    G.W L.outer.mem (L.outer.read i) ∧ B.ArithGraph.InOmega L.world.mem (L.world.read i))
  unfold Definable
  exact dp_and (app₂ D.raw.memDef (dt_var 0) (dt_const A.block))
    (dp_and (app₁ (goodDef L.outer) (dt_var 0)) (app₁ (natDef L.world) (dt_var 0)))

def Names (L : Kit D.raw) (A : D.Arithmetic) (e d : M) :=
  Drops e d (num 0) ∧ ∀ i, lt i d → ∀ x, Gets e i x → L.Digit A x

theorem namesDef (L : Kit D.raw) (A : D.Arithmetic) : Definable₂ (Names L A) := by
  unfold Definable₂ Names
  apply dp_and
  · apply H.dp_drops <;> first | apply dt_var | apply dt_const
  apply dp_all
  apply dp_imp
  · apply dp_lt <;> apply dt_var
  apply dp_all
  exact dp_imp (app₄ getsDefined (dt_var 2) (dt_var 1) (dt_var 0) (dt_const (num 0)))
    (app₁ (digitDef L A) (dt_var 0))

theorem Names.extend {e d x : M} (h : Names L A e d) (hx : L.Digit A x) :
    Names L A (pair x e) (S d) := by
  refine ⟨drops_next x h.1,?_⟩
  intro i hi y r
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [gets_unique r (gets_first x e)]
    exact hx
  have low := lt_of_lt_of_le (lt_succ_self i) (lt_succ.mp hi)
  obtain ⟨z,hz⟩ := get_of_drop h.1 low
  rw [gets_unique r (gets_next x hz)]
  exact h.2 i low _ hz

theorem extendTuple {e a u x v : M} (h : Tuple (J u) e a) (hx : J u x v) :
    Tuple (J u) (pair x e) (pair v a) := by
  obtain ⟨d,h,g,hg⟩ := h
  refine ⟨S d,drops_next x h,drops_next v g,?_⟩
  intro i hi y m r s
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [gets_unique r (gets_first x e),gets_unique s (gets_first v a)]
    exact hx
  have low := lt_of_lt_of_le (lt_succ_self i) (lt_succ.mp hi)
  obtain ⟨z,hz⟩ := get_of_drop h low
  obtain ⟨n,hn⟩ := get_of_drop g low
  rw [gets_unique r (gets_next x hz),gets_unique s (gets_next v hn)]
  exact hg i low _ _ hz hn

#print axioms digitDef
#print axioms namesDef
end LTF.DESCENT.Readout
