import LTF.TOP3.FiberAtoms

/-! T3-R. Agreement of all digits below an internal cut is preserved
and reflected. The reverse direction only uses image digits. The
forward direction also accounts for the new digits in the gaps. -/
namespace LTF.TOP3.Command.Low
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Entry Digit dpAct dpEntry)
open LTF.TOP3.Trial.Binary (Rem remainder fixed inject reduceInput bitTransport)
variable {M : Type} [Ops M] [IsPA M] {s t h p q i j k u v x y z a b w : M}


private theorem truncate (T : Table s t) (H : Trial.Table s t)
    (r : lt j (pow (num 2) s)) (d : lt a (pow (num 2) i)) (f : lt b (pow (num 2) k))
    (ai : lt (T.action j i) s) (ik : lt i k) (ks : lt k s)
    (rx : Rem (T.action j i) (T.star j a) x) (ry : Rem (T.action j k) (T.star j b) y) :
    Rem i b a → Rem (T.action j i) y x := by
  intro e
  have g := (T.graph r _ _).mpr ⟨lt_trans ik ks,ai,rfl⟩
  have bk := lt_trans f (pow_lt_pow_two ks)
  have ea := (T.star_def r (lt_trans d (pow_lt_pow_two (lt_trans ik ks))) _).mpr rfl
  have eb := (T.star_def r bk _).mpr rfl
  obtain ⟨w,q⟩ := remainder (T.action j i) (T.star j b)
  rw [rx.unique (reduceInput H r bk g e eb ea q)]
  exact q.lower ry (le_of_lt (T.act_strict ai ik))

theorem below (T : Table s t) (H : Trial.Table s t) : Invariant T Below := by
  rintro u x y j ⟨l,i,a,rfl,m,d⟩ ⟨_,k,b,rfl,n,f⟩ r v
  have ai := lt_of_le_of_lt (T.act_mono (le_of_lt m)) v
  have ak := lt_of_le_of_lt (T.act_mono (le_of_lt n)) v
  obtain ⟨x,rx⟩ := remainder (T.action j i) (T.star j a)
  obtain ⟨y,ry⟩ := remainder (T.action j k) (T.star j b)
  rw [push_eq T r (lt_trans m l) ai d rx,push_eq T r (lt_trans n l) ak f ry,
    Below,Below,atPair,atPair]
  constructor
  · rintro ⟨ik,e⟩
    exact ⟨T.act_strict ai ik,truncate T H r d f ai ik (lt_trans n l) rx ry e⟩
  rintro ⟨o,e⟩
  have ik : lt i k := by
    apply Classical.byContradiction
    exact fun e => not_lt_of_le (T.act_mono (le_of_not_lt e)) o
  refine ⟨ik,?_⟩
  obtain ⟨c,t₀⟩ := remainder i b
  obtain ⟨z,q⟩ := remainder (T.action j i) (T.star j c)
  have eq := e.unique (truncate T H r t₀.1 f ai ik (lt_trans n l) q ry t₀)
  subst z
  have ib := lt_trans m l
  have g := (T.graph r _ _).mpr ⟨ib,ai,rfl⟩
  have ea := (T.star_def r (lt_trans d (pow_lt_pow_two ib)) _).mpr rfl
  have ec := (T.star_def r (lt_trans t₀.1 (pow_lt_pow_two ib)) _).mpr rfl
  rw [inject H r g d t₀.1 ea ec rx q]
  exact t₀

omit [IsPA M] in
theorem lowerDef : Definable₂ (Lower (M := M)) := by
  unfold Definable₂ Lower Lift pair S
  definable

omit [IsPA M] in
theorem markedDef : Definable₂ (Marked (M := M)) := by
  have d : Definable₂ (bit (M := M)) := by
    unfold Definable₂ bit pair S
    definable
  unfold Definable₂ Marked Lift pair S
  definable

omit [IsPA M] in
theorem belowDef : Definable₂ (Below (M := M)) := by
  unfold Definable₂ Below Lift Rem pair S
  definable

#print axioms below
#print axioms belowDef
end LTF.TOP3.Command.Low
