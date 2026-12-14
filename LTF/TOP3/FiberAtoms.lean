import LTF.TOP3.FiberSlots

/-! T3-R. Equality, height order, and digit lookup between two actual
slot values are preserved and reflected by every legal row move. -/
namespace LTF.TOP3.Command.Low
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table Act Entry Digit dpAct dpEntry)
open LTF.TOP3.Trial.Binary (Rem remainder fixed inject reduceInput bitTransport)
variable {M : Type} [Ops M] [IsPA M] {s t h p q i j k u v x y z a b w : M}

variable {T : Table s t}

/-- Transfer on a common legal front. -/
def Invariant (T : Table s t) (R : M → M → Prop) :=
  ∀ {u x y j}, Ok s u x → Ok s u y → lt j (pow (num 2) s) → lt (T.action j u) s →
    (R x y ↔ R (push s t j x) (push s t j y))

def Lift (R : M → M → M → M → Prop) (x y : M) :=
  ∃ i a k b, x = pair i a ∧ y = pair k b ∧ R i a k b

theorem atPair (R : M → M → M → M → Prop) (i a k b : M) :
    Lift R (pair i a) (pair k b) ↔ R i a k b := by
  constructor
  · rintro ⟨r,x,l,y,e,f,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj e
    obtain ⟨rfl,rfl⟩ := pair_inj f
    exact g
  exact fun e => ⟨i,a,k,b,rfl,rfl,e⟩

def Lower (x y : M) := Lift (fun i _ k _ => lt i k) x y
def Marked (x y : M) := Lift (fun i _ _ b => bit b i) x y
def Below (x y : M) := Lift (fun i a k b => lt i k ∧ Rem i b a) x y

private theorem order (a : lt (T.action j i) s) :
    lt i k ↔ lt (T.action j i) (T.action j k) := by
  refine ⟨T.act_strict a,fun h => ?_⟩
  apply Classical.byContradiction
  exact fun n => not_lt_of_le (T.act_mono (le_of_not_lt n)) h

theorem equality (T : Table s t) (H : Trial.Table s t) : Invariant T Eq := by
  rintro u x y j ⟨l,i,a,rfl,m,d⟩ ⟨_,k,b,rfl,n,f⟩ r v
  have ai := lt_of_le_of_lt (T.act_mono (le_of_lt m)) v
  have ak := lt_of_le_of_lt (T.act_mono (le_of_lt n)) v
  refine ⟨congrArg (push s t j),fun e => ?_⟩
  obtain ⟨x,rx⟩ := remainder (T.action j i) (T.star j a)
  obtain ⟨y,ry⟩ := remainder (T.action j k) (T.star j b)
  rw [push_eq T r (lt_trans m l) ai d rx,push_eq T r (lt_trans n l) ak f ry] at e
  obtain ⟨e,p⟩ := pair_inj e
  have eq : i = k := by
    rcases lt_trichotomy i k with t|t|t
    · exact (not_lt_of_le (.inr e.symm) (T.act_strict ai t)).elim
    · exact t
    · exact (not_lt_of_le (.inr e) (T.act_strict ak t)).elim
  subst k
  subst y
  have ib := lt_trans m l
  have g := (T.graph r _ _).mpr ⟨ib,ai,rfl⟩
  have ea := (T.star_def r (lt_trans d (pow_lt_pow_two ib)) _).mpr rfl
  have eb := (T.star_def r (lt_trans f (pow_lt_pow_two ib)) _).mpr rfl
  rw [inject H r g d f ea eb rx ry]

theorem lower (T : Table s t) : Invariant T Lower := by
  rintro u x y j ⟨l,i,a,rfl,m,d⟩ ⟨_,k,b,rfl,n,f⟩ r v
  have ai := lt_of_le_of_lt (T.act_mono (le_of_lt m)) v
  have ak := lt_of_le_of_lt (T.act_mono (le_of_lt n)) v
  obtain ⟨x,rx⟩ := remainder (T.action j i) (T.star j a)
  obtain ⟨y,ry⟩ := remainder (T.action j k) (T.star j b)
  rw [push_eq T r (lt_trans m l) ai d rx,push_eq T r (lt_trans n l) ak f ry,
    Lower,Lower,atPair,atPair]
  exact order ai

private theorem cutBit (b₀ : lt b (pow (num 2) k)) (h : bit b i) : lt i k := by
  obtain ⟨q,_,x,_,e⟩ := h
  have a : le (pow (num 2) i) b := by
    rw [e,pair]
    exact le_trans (le_mul_of_pos_right _ (zero_lt_succ _)) (le_add_right _ _)
  apply Classical.byContradiction
  intro n
  exact not_lt_of_le (le_trans (pow_le_pow_two (le_of_not_lt n)) a) b₀

theorem marked (T : Table s t) (H : Trial.Table s t) : Invariant T Marked := by
  rintro u x y j ⟨l,i,a,rfl,m,d⟩ ⟨_,k,b,rfl,n,f⟩ r v
  have ai := lt_of_le_of_lt (T.act_mono (le_of_lt m)) v
  have ak := lt_of_le_of_lt (T.act_mono (le_of_lt n)) v
  obtain ⟨x,rx⟩ := remainder (T.action j i) (T.star j a)
  obtain ⟨y,ry⟩ := remainder (T.action j k) (T.star j b)
  rw [push_eq T r (lt_trans m l) ai d rx,push_eq T r (lt_trans n l) ak f ry,
    Marked,Marked,atPair,atPair]
  by_cases ik : lt i k
  · have bk := lt_trans f (pow_lt_pow_two (lt_trans n l))
    have g := (T.graph r _ _).mpr ⟨lt_trans m l,ai,rfl⟩
    have eb := (T.star_def r bk _).mpr rfl
    exact (bitTransport H r bk g eb).trans (ry.keeps (T.act_strict ai ik))
  exact ⟨fun t => (ik (cutBit f t)).elim,
    fun t => (ik ((order ai).mpr (cutBit ry.1 t))).elim⟩

#print axioms equality
#print axioms lower
#print axioms marked
end LTF.TOP3.Command.Low
