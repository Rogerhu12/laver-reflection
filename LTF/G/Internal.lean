import LTF.G.Rows

/-! Transfer for set-coded syntax. Formulas themselves need not be numbers. -/
namespace LTF.G
variable {α : Type}

def MapsTo (r : α → α → Prop) (f a b : α) :=
  (∀ p, r p f → ∃ x y, r x a ∧ OP r x y p) ∧
  (∀ x, r x a → ∃ y, Reads r f x y ∧ ∀ z, Reads r f x z → z = y) ∧
  (∀ x y, Reads r f x y → r y b)

namespace Internal

def Agreement (r : α → α → Prop) (e n a b lang src tgt : α) :=
  ∀ v, MapsTo r v n a → ∃ w, MapsTo r w n b ∧
    (∀ i, r i n → ∃ x y, Reads r v i x ∧ Reads r w i y ∧ Reads r e x y) ∧
    (∀ p, r p lang → (Reads r src p v ↔ Reads r tgt p w))

/-- Interpretations of the language and truth-relation formulas.
No satisfaction or agreement between two structures is built in. -/
structure Forms (α : Type) where
  language : α → α → Prop
  tarski : α → α → α → α → Prop

def Elementary (r : α → α → Prop) (S : Forms α) (ω e a b : α) :=
  MapsTo r e a b ∧ ∀ n, r n ω → ∃ F U V,
    S.language n F ∧ S.tarski n a F U ∧ S.tarski n b F V ∧ Agreement r e n a b F U V

/-- A family of ambient lemmas about sets of codes and assignments.
Proving these for the concrete coding still requires the internal set development. -/
structure Coding (r : α → α → Prop) (S : Forms α) (ω : α) : Prop where
  lang : ∀ n, r n ω → ∃ F, S.language n F
  truth : ∀ n a F, r n ω → S.language n F → ∃ U, S.tarski n a F U
  tuples : ∀ n a, r n ω → Row r (fun v => MapsTo r v n a)

/-- Fixed formula instances of existential elementarity and shift. The
existential instances can be applied to nonstandard internal parameters. -/
structure Transfer (r : α → α → Prop) (S : Forms α) (base lo : α → Prop) (h : α → α) : Prop where
  lang : ∀ n, base n → (∃ F, S.language n F) → ∃ F, base F ∧ S.language n F
  truth : ∀ n a F, lo n → lo a → lo F → (∃ U, S.tarski n a F U) →
    ∃ U, lo U ∧ S.tarski n a F U
  tuples : ∀ n a, lo n → lo a → Row r (fun v => MapsTo r v n a) →
    ∃ t, lo t ∧ ∀ v, r v t ↔ MapsTo r v n a
  shiftTruth : ∀ n a F U, lo n → lo a → lo F → lo U →
    S.tarski n a F U → S.tarski (h n) (h a) (h F) (h U)
  shiftMaps : ∀ v n a, lo v → lo n → lo a →
    MapsTo r v n a → MapsTo r (h v) (h n) (h a)
  shiftRead : ∀ v x y, lo v → lo x → lo y →
    (Reads r v x y ↔ Reads r (h v) (h x) (h y))

theorem transferSat {r : α → α → Prop} {S : Forms α} {ω e a : α}
    {base lo : α → Prop} {h : α → α}
    (C : Coding r S ω) (T : Transfer r S base lo h)
    (tr0 : ∀ x y, base y → r x y → base x)
    (tr : ∀ x y, lo y → r x y → lo x)
    (sub : ∀ x, base x → lo x)
    (fix0 : ∀ x, base x → h x = x) (hw : base ω) (ha : lo a)
    (maps : MapsTo r e a (h a))
    (graph : ∀ x, r x a → Reads r e x (h x)) :
    Elementary r S ω e a (h a) := by
  refine ⟨maps,?_⟩
  intro n hn
  have bn := tr0 n ω hw hn
  have ln := sub n bn
  obtain ⟨F,bf,lang⟩ := T.lang n bn (C.lang n hn)
  have lf := sub F bf
  obtain ⟨U,lu,truth⟩ := T.truth n a F ln ha lf (C.truth n a F hn lang)
  have tgt := T.shiftTruth n a F U ln ha lf lu truth
  rw [fix0 n bn,fix0 F bf] at tgt
  refine ⟨F,U,h U,lang,truth,tgt,?_⟩
  intro v good
  obtain ⟨t,lt,ts⟩ := T.tuples n a ln ha (C.tuples n a hn)
  have lv := tr v t lt ((ts v).mpr good)
  have good' := T.shiftMaps v n a lv ln ha good
  rw [fix0 n bn] at good'
  refine ⟨h v,good',?_,?_⟩
  · intro i hi
    have bi := tr0 i n bn hi
    obtain ⟨x,entry,_⟩ := good.2.1 i hi
    have xa := good.2.2 i x entry
    have ex := (T.shiftRead v i x lv (sub i bi) (tr x a ha xa)).mp entry
    rw [fix0 i bi] at ex
    exact ⟨x,h x,entry,ex,graph x xa⟩
  · intro p hp
    have bp := tr0 p F bf hp
    have eq := T.shiftRead U p v lu (sub p bp) lv
    rw [fix0 p bp] at eq
    exact eq

#check transferSat
#print axioms transferSat
end Internal
end LTF.G
