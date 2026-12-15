import LTF.Transfer.Language.Derive

/-! Independent syntax tapes can be joined and extended in the arithmetic
model. A witness to an input row consists only of its syntax and scope. -/
namespace LTF.B.FromTape.Translate.Language
open LTF.A.Model hiding slot
open LTF.Transfer.Language (formation)
open LaverReflection (someF tape slot)
variable {M : Type} [Ops M]

theorem inputMono : Sequence.Monotone (Input (M := M)) := by
  intro P Q f r a
  rcases a with ⟨h,t,e,v⟩|⟨h,p,e,v⟩
  · refine .inl ⟨h,t,e,?_⟩
    rcases v with x|x|⟨u,b,k⟩|⟨u,v,b,c,d⟩
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl ⟨u,b,f _ k⟩))
    exact .inr (.inr (.inr ⟨u,v,f _ b,f _ c,d⟩))
  refine .inr ⟨h,p,e,?_⟩
  rcases v with x|⟨u,v,t⟩|⟨u,b,d⟩
  · exact .inl x
  · refine .inr (.inl ⟨u,v,?_⟩)
    rcases t with ⟨b,c,d⟩|⟨b,c,d⟩|⟨b,c,d⟩
    · exact .inl ⟨f _ b,f _ c,d⟩
    · exact .inr (.inl ⟨f _ b,f _ c,d⟩)
    exact .inr (.inr ⟨f _ b,f _ c,d⟩)
  exact .inr (.inr ⟨u,f _ b,d⟩)

theorem inputDef : Definable (Sequence.Prov (Input (M := M))) := by
  let p := someF fun d => tape formation d (slot 1)
  let put := fun e : Fin 1 → M => ext (e 0) (ext (num 0) Fin.elim0)
  have d : DP (fun e : Fin 1 → M => Sequence.E (put e) p) := by
    apply Cutoff.dp_sat (p 2) put
    intro i
    match i with
    | 0 => exact dt_var 0
    | 1 => exact dt_const _
  have eq : (fun e : Fin 1 → M => Sequence.E (put e) p) =
      (fun e => Sequence.Prov Input (e 0)) := by
    funext e
    exact propext (inputTape (put e) (Sequence.stable_slot (by decide : 1 < 2)))
  rw [eq] at d
  exact d

theorem wellTermDef : Definable₂ (WellTerm (M := M)) := by
  unfold Definable₂ WellTerm
  exact app₁ inputDef (dt_pair (dt_const (num 0))
    (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))

theorem wellFormDef : Definable₂ (WellForm (M := M)) := by
  unfold Definable₂ WellForm
  exact app₁ inputDef (dt_pair (dt_const (num 1))
    (dt_pair (dt_var 1) (dt_pair (dt_var 0) (dt_const (num 0)))))

variable [IsPA M] {h x y : M}

private theorem arithmeticInput (a : WellTerm x h) (b : WellTerm y h)
    {k : Nat} (d : k = 3 ∨ k = 4 ∨ k = 5) : WellTerm (A.Model.node k x y) h := by
  refine Sequence.emitTwo inputMono a b (.inl ⟨h,_,rfl,.inr (.inr (.inr
    ⟨x,y,.inl rfl,.inr rfl,?_⟩))⟩)
  rcases d with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem wellRules : Grammar.Rules (WellTerm (M := M)) WellForm where
  zero h := Sequence.emit inputMono (.inl ⟨h,_,rfl,.inr (.inl rfl)⟩)
  var h x a := Sequence.emit inputMono (.inl ⟨h,_,rfl,.inl ⟨x,rfl,a⟩⟩)
  succ h x a := Sequence.emitOne inputMono a
    (.inl ⟨h,_,rfl,.inr (.inr (.inl ⟨x,rfl,rfl⟩))⟩)
  add _ _ _ a b := arithmeticInput a b (.inl rfl)
  mul _ _ _ a b := arithmeticInput a b (.inr (.inl rfl))
  pow _ _ _ a b := arithmeticInput a b (.inr (.inr rfl))
  bot h := Sequence.emit inputMono (.inr ⟨h,_,rfl,.inl rfl⟩)
  eq h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inl ⟨.inl rfl,.inr rfl,.inl rfl⟩⟩)⟩)
  ltF h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inl ⟨.inl rfl,.inr rfl,.inr rfl⟩⟩)⟩)
  imp h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inr (.inl ⟨.inl rfl,.inr rfl,.inl rfl⟩)⟩)⟩)
  conj h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inr (.inl ⟨.inl rfl,.inr rfl,.inr rfl⟩)⟩)⟩)
  all h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inr (.inr ⟨.inl rfl,.inr rfl,.inl rfl⟩)⟩)⟩)
  ex h x y a b := Sequence.emitTwo inputMono a b
    (.inr ⟨h,_,rfl,.inr (.inl ⟨x,y,.inr (.inr ⟨.inl rfl,.inr rfl,.inr rfl⟩)⟩)⟩)

theorem wellBinder (a : WellForm x (S h)) {k : Nat} (d : k = 13 ∨ k = 14) :
    WellForm (A.Model.node k (num 0) x) h := by
  refine Sequence.emitOne inputMono a (.inr ⟨h,_,rfl,.inr (.inr ⟨x,rfl,?_⟩)⟩)
  rcases d with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

#print axioms inputDef
#print axioms wellRules
#print axioms wellBinder
end LTF.B.FromTape.Translate.Language
