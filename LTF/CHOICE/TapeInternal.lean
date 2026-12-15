import LTF.CHOICE.TapeLists
import LTF.CHOICE.TapeTreeRead

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})

def Frame (n : M) (F T : X) :=
  TOP2.Language r (D.label n) F ∧ TOP2.FullTable r (D.label n) A F T

theorem frameDef : Definable₃ (fun n F T => D.Frame A n (D.read F) (D.read T)) := by
  have h (n : M) (F T : X) : D.Frame A n F T ↔
      ∃ x, D.label n = D.read x ∧ TOP2.Language r (D.read x) F ∧
        TOP2.FullTable r (D.read x) (D.read (D.quote A)) F T := by
    rw [D.read_quote]
    constructor
    · exact fun m => ⟨D.quote _,(D.read_quote _).symm,by rwa [D.read_quote]⟩
    rintro ⟨x,k,m⟩
    unfold Frame
    rwa [k]
  simp only [Definable₃,h]
  apply dp_ex
  exact dp_and (app₂ D.labelDef (dt_var 1) (dt_var 0))
    (dp_and (app₂ D.langDef (dt_var 0) (dt_var 2))
      (app₄ D.tableDef (dt_var 0) (dt_const (D.quote A)) (dt_var 2) (dt_var 3)))

theorem frames (n : M) : ∃ F T, D.Frame A n F T := by
  obtain ⟨F,l⟩ := D.coding.lang _ (D.naturalLabel n)
  obtain ⟨T,h⟩ := D.coding.truth _ A _ (D.naturalLabel n) l
  exact ⟨F,T,l,h⟩

def Sat (p e : M) :=
  ∃ F T s, D.Frame A p F T ∧ D.Lists A x₀ p e s ∧ Reads r T (D.tree p) s

theorem entryDef : Definable₃ (fun t p s => Reads r (D.read t) (D.tree p) (D.read s)) := by
  have h (t s : X) (p : M) : Reads r t (D.tree p) s ↔
      ∃ z, D.tree p = D.read z ∧ Reads r t (D.read z) s := by
    constructor
    · exact fun h => ⟨D.quote _,(D.read_quote _).symm,by rwa [D.read_quote]⟩
    rintro ⟨z,g,u⟩
    rwa [g]
  simp only [Definable₃,h]
  apply dp_ex
  exact dp_and (app₂ D.treeDef (dt_var 2) (dt_var 0))
    (app₃ D.readDef (dt_var 1) (dt_var 0) (dt_var 3))

theorem satDef : Definable₂ (D.Sat A x₀) := by
  simp only [Definable₂,Sat,D.exRead]
  apply dp_ex
  apply dp_ex
  apply dp_ex
  exact dp_and (app₃ (D.frameDef A) (dt_var 3) (dt_var 2) (dt_var 1))
    (dp_and (app₃ (D.listsDef A x₀) (dt_var 3) (dt_var 4) (dt_var 0))
      (app₃ D.entryDef (dt_var 1) (dt_var 3) (dt_var 0)))

theorem inDef : Definable₂ (fun p f => r (D.tree p) (D.read f)) := by
  have h (p : M) (F : X) : r (D.tree p) F ↔ ∃ z, D.tree p = D.read z ∧ r (D.read z) F := by
    constructor
    · exact fun h => ⟨D.quote _,(D.read_quote _).symm,by rwa [D.read_quote]⟩
    rintro ⟨z,g,u⟩
    rwa [g]
  simp only [Definable₂,h]
  apply dp_ex
  exact dp_and (app₂ D.treeDef (dt_var 1) (dt_var 0))
    (app₂ D.edge (dt_var 0) (dt_var 2))

def ReadsAs (p : M) (P : M → Prop) :=
  ∀ n, le p n → ∀ F T, D.Frame A n F T →
    r (D.tree p) F ∧ ∀ e s, D.Lists A x₀ n e s → (Reads r T (D.tree p) s ↔ P e)

def Correct (p : M) := D.ReadsAs A x₀ p (D.Sat A x₀ p)

theorem correctDef : Definable (D.Correct A x₀) := by
  simp only [Definable,Correct,ReadsAs,D.allRead]
  apply dp_all
  apply dp_imp
  · unfold le
    definable
  apply dp_all
  apply dp_all
  apply dp_imp (app₃ (D.frameDef A) (dt_var 2) (dt_var 1) (dt_var 0))
  apply dp_and (app₂ D.inDef (dt_var 3) (dt_var 1))
  apply dp_all
  apply dp_all
  exact dp_imp (app₃ (D.listsDef A x₀) (dt_var 4) (dt_var 1) (dt_var 0))
    (dp_iff (app₃ D.entryDef (dt_var 2) (dt_var 5) (dt_var 0))
      (app₂ (D.satDef A x₀) (dt_var 5) (dt_var 1)))

variable {D A x₀} {p : M} {P : M → Prop}

theorem ReadsAs.sat (h : D.ReadsAs A x₀ p P) (e : M) : D.Sat A x₀ p e ↔ P e := by
  constructor
  · rintro ⟨F,T,s,f,l,k⟩
    exact ((h p (le_refl _) F T f).2 e s l).mp k
  intro k
  obtain ⟨F,T,f⟩ := D.frames A p
  obtain ⟨s,l⟩ := D.listed A x₀ p e
  exact ⟨F,T,s,f,l,((h p (le_refl _) F T f).2 e s l).mpr k⟩

theorem ReadsAs.correct (h : D.ReadsAs A x₀ p P) : D.Correct A x₀ p := by
  intro n l F T f
  obtain ⟨a,b⟩ := h n l F T f
  exact ⟨a,fun e s u => (b e s u).trans (h.sat e).symm⟩

#print axioms correctDef
end LTF.CHOICE.TapeModel.Data
