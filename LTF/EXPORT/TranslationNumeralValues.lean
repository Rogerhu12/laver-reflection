import LTF.EXPORT.TranslationLocalization
import LTF.EXPORT.TranslationZero
import LTF.EXPORT.SchemeNumeralsBack

/-! Compare a numeral read by the independent checker with every
actual value row written for its arithmetic numeral. Both numeral
indices and every output name range over the PA model. -/
namespace LTF.EXPORT.Translation
open LTF.A.Model
open LTF.B.Recode
open LTF.B.FromTape.Translate
open LTF.EXPORT.Logical LTF.EXPORT.SchemeLogic
variable {M : Type} [Ops M] [IsPA M]

def Equivalent (a b : M) := Implies a b ∧ Implies b a

namespace Equivalent
variable {a b c : M}

theorem refl (ha : Formed a) : Equivalent a a :=
  ⟨Implies.refl ha,Implies.refl ha⟩

theorem trans (ab : Equivalent a b) (bc : Equivalent b c) : Equivalent a c :=
  ⟨ab.1.trans bc.1,bc.2.trans ab.2⟩

theorem next {z a b : M} (ab : Equivalent a b) (sa : Self a) (sb : Self b) :
    Equivalent (Graph.nextValue z a) (Graph.nextValue z b) := by
  have step := Implies.refl (successorFormed (S z) z (S (S z)))
  have selfStep := successorSelf (S z) z (S (S z))
  exact ⟨Implies.exAnd (S z) ab.1 step sb selfStep,
    Implies.exAnd (S z) ab.2 step sa selfStep⟩

end Equivalent

theorem emptyNumeralNamed (x : M) : Named x (emptyCode x) := by
  refine ⟨Formed.all (num 2) (Formed.member (num 2) x).not,
    Self.all (num 2) (Self.member (num 2) x).not,?_⟩
  intro v hv
  classical
  by_cases h : (num 2 : M) = v
  · subst v
    exact Absent.bound _ _
  · exact Absent.all (num 2) (Absent.member h (Ne.symm hv)).not

theorem nextNumeralNamed (x y : M) {p : M} (np : Named y p) :
    Named x (nextCode y x p) := by
  refine ⟨Formed.exAnd y np.1 (successorFormed y x (num 2)),
    Self.exAnd y np.2.1 (successorSelf y x (num 2)),?_⟩
  intro v hv
  classical
  by_cases h : y = v
  · subst v
    exact (Absent.bound _ _).not
  · exact Absent.exAnd y (np.2.2 v (Ne.symm h))
      (successorAbsent y x (num 2) v h (Ne.symm hv))

private theorem numeralNamedDef : Definable₂ (Named (M := M)) := by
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

private theorem equivalentDef : Definable₂ (Equivalent (M := M)) :=
  dp_and impliesDefinable
    (app₂ impliesDefinable (dt_var 1) (dt_var 0))

/-- The same output value formula agrees with both independently
checked numeral presentations. -/
def CompatibleValues (d t u w : M) :=
  Named (num 0) u ∧ Named (num 1) w ∧
    ∀ z, (¬ lt z (num 2)) → (¬ lt z d) →
      ∃ f, Written (LTF.H.pack 0 [d,t,z,f]) ∧ Named z f ∧
        Equivalent (localize (num 0) z u) f ∧
        Equivalent (localize (num 1) z w) f

private theorem localizeDT {n : Nat} {x z p : (Fin n → M) → M}
    (hx : DT x) (hz : DT z) (hp : DT p) :
    DT (fun e => localize (x e) (z e) (p e)) :=
  Polynomial.ex hx (Polynomial.conj (Polynomial.equal hx hz) hp)

private theorem compatibleDef : Definable₄ (CompatibleValues (M := M)) := by
  unfold Definable₄ CompatibleValues
  simp only [LTF.H.pack,List.foldr]
  repeat' first
    | apply app₂ numeralNamedDef
    | apply app₂ equivalentDef
    | apply app₁ writtenDef
    | apply dp_eq
    | apply dp_lt
    | apply dp_not
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply localizeDT
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private def ReadValues (B c l a d k : M) :=
  ∀ t u w, Inst.Cert a (num 0) k d t →
    LTF.H.Seen B c l 4 [k,num 0,u] →
    LTF.H.Seen B c l 4 [k,num 1,w] →
      CompatibleValues d t u w

private theorem readValuesDef (B c l a d : M) :
    Definable (ReadValues B c l a d) := by
  have valid := Inst.valid_def a
  have digit := LTF.H.digit_def B c
  unfold Definable ReadValues Inst.Cert Inst.Has Inst.key LTF.H.Seen LTF.H.pack
  simp only [List.foldr]
  repeat' first
    | apply app₄ compatibleDef
    | apply app₁ valid
    | apply app₂ digit
    | apply dp_bit
    | apply dp_eq
    | apply dp_lt
    | apply dp_and
    | apply dp_imp
    | apply dp_all
    | apply dp_ex
    | apply dt_pair
    | apply dt_var
    | apply dt_const

private theorem nextBound {z d : M} (h : ¬ lt z d) : ¬ lt (S z) d :=
  fun q => h (lt_trans (lt_succ_self _) q)

/-- This induction reads actual earlier numeral rows and the original
arithmetic numeral certificate. It does not use induction on a
standard syntax tree for the numeral. -/
theorem checkedNumeralValues {B c l a d k t u w : M}
    (ok : LTF.B.FromTape.Source.Checked B c l)
    (cert : Inst.Cert a (num 0) k d t)
    (left : LTF.H.Seen B c l 4 [k,num 0,u])
    (right : LTF.H.Seen B c l 4 [k,num 1,w]) :
    CompatibleValues d t u w := by
  have read : ReadValues B c l a d k := by
    apply strong_induction_on k (readValuesDef B c l a d)
    intro k ih t u w cert left right
    obtain ⟨s,hs,hst⟩ := cert
    have edge : Inst.NS s k d t := by
      have e := hs _ _ _ _ hst
      simpa [Inst.Step,num_inj] using e
    rcases edge with ⟨rfl,rfl⟩ | ⟨i,v,rfl,rfl,hv⟩
    · rw [SchemeNumerals.readZero ok left,SchemeNumerals.readZero ok right]
      refine ⟨emptyNumeralNamed _,emptyNumeralNamed _,?_⟩
      intro z hz hd
      exact ⟨_,value_zero d z hd,emptyNamed z,
        zeroBoth 0 z (.inl rfl) hz,
        zeroBoth 1 z (.inr rfl) hz⟩
    · obtain ⟨p,hp,eu⟩ := SchemeNumerals.readSucc ok (zero_add (num 1)) left
      obtain ⟨q,hq,ew⟩ := SchemeNumerals.readSucc ok (add_zero (num 1)) right
      obtain ⟨nq,np,values⟩ :=
        ih i (lt_succ_self _) v q p ⟨s,hs,hv⟩ hq hp
      rw [eu,ew]
      refine ⟨nextNumeralNamed _ _ np,nextNumeralNamed _ _ nq,?_⟩
      intro z hz hd
      obtain ⟨f,hf,nf,eqQ,eqP⟩ := values (S z) (nextBound hz) (nextBound hd)
      have lp := localizeNamed (x := num 1) (z := S z) np
      have lq := localizeNamed (x := num 0) (z := S z) nq
      have first : Equivalent
          (localize (num 0) z (nextCode (num 1) (num 0) p))
          (Graph.nextValue z f) :=
        Equivalent.trans (localizedSucc 0 1 (by decide) z hz np)
          (Equivalent.next eqP lp.2.1 nf.2.1)
      have second : Equivalent
          (localize (num 1) z (nextCode (num 0) (num 1) q))
          (Graph.nextValue z f) :=
        Equivalent.trans (localizedSucc 1 0 (by decide) z hz nq)
          (Equivalent.next eqQ lq.2.1 nf.2.1)
      exact ⟨_,value_succ hd hf,nextNamed nf,first,second⟩
  exact read t u w cert left right

theorem numeralValues {a d k t u w : M}
    (cert : Inst.Cert a (num 0) k d t) (pair : NumeralPair k u w) :
    CompatibleValues d t u w := by
  obtain ⟨B,c,l,ok,left,right⟩ :=
    SchemeReader.numeralRows pair (builtRefl (num 0 : M))
  exact checkedNumeralValues ok cert left right

#print axioms numeralValues
end LTF.EXPORT.Translation
