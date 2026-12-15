import LTF.EXPORT.TranslationWriter
import LTF.EXPORT.LogicalTickets

/-! The numeral writer also constructs the formation and name
certificates needed by the independent logical rules. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.Recode
open LTF.EXPORT.Logical
open LTF.B.FromTape.Translate
variable {M : Type} [Ops M] [IsPA M]

theorem successorFormed (x y i : M) : Formed (Graph.succZ x y i) := by
  have p := Formed.member i y
  have q := (Formed.member i x).not.arrow (Formed.equal i x)
  exact Formed.all i ((p.arrow q).conj (q.arrow p))

theorem successorSelf (x y i : M) : Self (Graph.succZ x y i) := by
  have p := Self.member i y
  have q := (Self.member i x).not.arrow (Self.equal i x)
  exact Self.all i ((p.arrow q).conj (q.arrow p))

theorem successorAbsent (x y i v : M) (hx : x ≠ v) (hy : y ≠ v) :
    Absent (Graph.succZ x y i) v := by
  classical
  by_cases hi : i = v
  · subst v
    exact Absent.bound _ _
  · have p := Absent.member hi hy
    have q := (Absent.member hi hx).not.arrow (Absent.equal hi hx)
    exact Absent.all i ((p.arrow q).conj (q.arrow p))

theorem emptyNamed (z : M) : Named z (emptyAt z) := by
  refine ⟨Formed.all (S z) (Formed.member (S z) z).not,
    Self.all (S z) (Self.member (S z) z).not,?_⟩
  intro v hv
  classical
  by_cases h : S z = v
  · subst v
    exact Absent.bound _ _
  · exact Absent.all (S z) (Absent.member h (Ne.symm hv)).not

theorem nextNamed {z f : M} (h : Named (S z) f) :
    Named z (Graph.nextValue z f) := by
  refine ⟨Formed.exAnd (S z) h.1 (successorFormed (S z) z (S (S z))),
    Self.exAnd (S z) h.2.1 (successorSelf (S z) z (S (S z))),?_⟩
  intro v hv
  classical
  by_cases e : S z = v
  · subst v
    exact (Absent.bound _ _).not
  · exact Absent.exAnd (S z) (h.2.2 v (Ne.symm e))
      (successorAbsent _ _ _ _ e (Ne.symm hv))

private theorem namedDef : Definable₂ (Named (M := M)) := by
  change DP (fun e : Fin 2 → M =>
    Formed (e 1) ∧ Self (e 1) ∧
      ∀ y, y ≠ e 0 → Certificate (absentRow (e 1) y))
  apply dp_and
  · exact app₁ formedDefinable (dt_var 1)
  · apply dp_and
    · exact app₁ selfDefinable (dt_var 1)
    · apply dp_all
      exact dp_imp
        (dp_not (dp_eq (dt_var 0) (dt_var 1)))
        (app₁ certificateDefinable
          (dt_pair (dt_const (num 1))
            (dt_pair (dt_var 2) (dt_pair (dt_var 0) (dt_const (num 0))))))

private def NamedValueWritten (d t : M) :=
  ∀ z, (¬ lt z d) → ∃ f, Written (LTF.H.pack 0 [d,t,z,f]) ∧ Named z f

private def NamesRead (a d k : M) :=
  ∀ t, Inst.Cert a (num 0) k d t → NamedValueWritten d t

private theorem namesReadDef (a d : M) : Definable (NamesRead a d) := by
  have valid := Inst.valid_def a
  unfold Definable NamesRead Inst.Cert NamedValueWritten Inst.Has Inst.key LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₁ valid
    | apply app₁ writtenDef
    | apply app₂ namedDef
    | apply dp_bit
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

/-- The returned f has exactly the one permitted free name z. Its
complete arithmetic value trace and all name certificates are written
inside the model, even when the numeral code is nonstandard. -/
theorem numeralNamed {a d k t z : M} (h : Inst.Cert a (num 0) k d t)
    (bound : ¬ lt z d) :
    ∃ f, Written (LTF.H.pack 0 [d,t,z,f]) ∧ Named z f := by
  have read : NamesRead a d k := by
    apply strong_induction_on k (namesReadDef a d)
    intro k ih t cert z bound
    obtain ⟨s,hs,hst⟩ := cert
    have edge : Inst.NS s k d t := by
      have e := hs _ _ _ _ hst
      simpa [Inst.Step,num_inj] using e
    rcases edge with ⟨rfl,rfl⟩ | ⟨i,u,rfl,rfl,hu⟩
    · exact ⟨_,value_zero d z bound,emptyNamed z⟩
    · have nextBound : ¬ lt (S z) d :=
        fun b => bound (lt_trans (lt_succ_self _) b)
      obtain ⟨f,hf,nf⟩ := ih i (lt_succ_self _) u ⟨s,hs,hu⟩ (S z) nextBound
      exact ⟨_,value_succ bound hf,nextNamed nf⟩
  exact read t h z bound

#print axioms numeralNamed
end LTF.EXPORT.Translation
