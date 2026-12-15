import LTF.CHOICE.TapeLabels

namespace LTF.CHOICE.TapeModel.Data
open LTF.A.Model LTF.DESCENT LTF.H6 LTF.RULES
open LTF.G (Reads MapsTo OP)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
variable (D : Data M X r)

variable (A : X) (x₀ : {x // r x A})

noncomputable def clip (i : M) : {x // r x A} := by
  classical
  exact if h : r (D.read i) A then ⟨D.read i,h⟩ else x₀

theorem onto (x : {x // r x A}) : D.clip A x₀ (D.quote x.val) = x := by
  have h : r (D.read (D.quote x.val)) A := by rw [D.read_quote]; exact x.property
  rw [clip,dif_pos h]
  exact Subtype.ext (D.read_quote _)

theorem clipDef : Definable₂ (fun i j => (D.clip A x₀ i).val = D.read j) := by
  have h (i j : M) : (D.clip A x₀ i).val = D.read j ↔
      (r (D.read i) A ∧ D.read i = D.read j) ∨
      (¬ r (D.read i) A ∧ D.read (D.quote x₀.val) = D.read j) := by
    by_cases m : r (D.read i) A <;> simp [clip,m,D.read_quote]
  have d := app₂ D.edge (dt_var (0 : Fin 2)) (dt_const (D.quote A))
  rw [D.read_quote] at d
  simp only [Definable₂,h]
  exact dp_or (dp_and d D.equality)
    (dp_and (dp_not d) (app₂ D.equality (dt_const _) (dt_var 1)))

theorem clipEq : Definable₂ (fun i j => D.clip A x₀ i = D.clip A x₀ j) := by
  have h (i j : M) : D.clip A x₀ i = D.clip A x₀ j ↔
      ∃ k, (D.clip A x₀ i).val = D.read k ∧ (D.clip A x₀ j).val = D.read k := by
    constructor
    · intro e
      exact ⟨D.quote (D.clip A x₀ j).val,by rw [D.read_quote,e],(D.read_quote _).symm⟩
    exact fun ⟨_,p,q⟩ => Subtype.ext (p.trans q.symm)
  simp only [Definable₂,h]
  apply dp_ex
  exact dp_and (app₂ (D.clipDef A x₀) (dt_var 1) (dt_var 0))
    (app₂ (D.clipDef A x₀) (dt_var 2) (dt_var 0))

noncomputable def names : Naming M {x // r x A} :=
  ⟨D.clip A x₀,fun x => D.quote x.val,D.onto A x₀,D.clipEq A x₀⟩

theorem valueDef :
    Definable₃ (fun e i x => ((D.names A x₀).value e i).val = D.read x) := by
  have h (e i x : M) : ((D.names A x₀).value e i).val = D.read x ↔
      ∃ u, Diagonal.Lookup e i u ∧ (D.clip A x₀ u).val = D.read x := by
    constructor
    · obtain ⟨u,g⟩ := Diagonal.existsLookup e i
      rw [(D.names A x₀).ofLookup g]
      exact fun t => ⟨_,g,t⟩
    rintro ⟨u,g,t⟩
    rw [(D.names A x₀).ofLookup g]
    exact t
  simp only [Definable₃,h]
  apply dp_ex
  apply dp_and
  · apply Assignment.dpLookup <;> apply dt_var
  exact app₂ (D.clipDef A x₀) (dt_var 0) (dt_var 3)

def Lists (n e : M) (s : X) :=
  MapsTo r s (D.label n) A ∧
    ∀ i, lt i n → Reads r s (D.label i) ((D.names A x₀).value e i).val

theorem listsDef : Definable₃ (fun n e s => D.Lists A x₀ n e (D.read s)) := by
  have a (n s : M) : MapsTo r (D.read s) (D.label n) A ↔
      ∃ u, D.label n = D.read u ∧ MapsTo r (D.read s) (D.read u) (D.read (D.quote A)) := by
    rw [D.read_quote]
    constructor
    · intro h
      exact ⟨D.quote _,(D.read_quote _).symm,by rwa [D.read_quote]⟩
    rintro ⟨u,g,t⟩
    rwa [g]
  have b (e i s : M) : Reads r (D.read s) (D.label i) ((D.names A x₀).value e i).val ↔
      ∃ u v, D.label i = D.read u ∧ ((D.names A x₀).value e i).val = D.read v ∧
        Reads r (D.read s) (D.read u) (D.read v) := by
    constructor
    · intro h
      exact ⟨D.quote _,D.quote _,(D.read_quote _).symm,(D.read_quote _).symm,
        by rwa [D.read_quote,D.read_quote]⟩
    rintro ⟨u,v,g,t,k⟩
    rwa [g,t]
  simp only [Definable₃,Lists,a,b]
  apply dp_and
  · apply dp_ex
    exact dp_and (app₂ D.labelDef (dt_var 1) (dt_var 0))
      (app₃ D.mapsDef (dt_var 3) (dt_var 0) (dt_const (D.quote A)))
  apply dp_all
  apply dp_imp (dp_lt (dt_var 0) (dt_var 1))
  apply dp_ex
  apply dp_ex
  exact dp_and (app₂ D.labelDef (dt_var 2) (dt_var 1))
    (dp_and (app₃ (D.valueDef A x₀) (dt_var 4) (dt_var 2) (dt_var 0))
      (app₃ D.readDef (dt_var 5) (dt_var 1) (dt_var 0)))

#print axioms listsDef
end LTF.CHOICE.TapeModel.Data
