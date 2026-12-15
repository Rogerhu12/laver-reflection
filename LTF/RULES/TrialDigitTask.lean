import LTF.RULES.TrialDigitRequest
import LTF.SUPPLY.OutputLeaf

/-! Every request has a single address. Three tags compute the
numerical operations. The remaining two select truth or falsity
witnesses for the original bounded evaluator. The bound is a name,
not a metatheoretic integer. -/
namespace LTF.RULES.LongTrial.Number
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {A B : M → M → Prop} {i j k x y z u v n m a c d e t : M}

def Tuple (A : M → M → Prop) (e a : M) :=
  ∃ t, Drops e t (num 0) ∧ Drops a t (num 0) ∧
    ∀ i, lt i t → ∀ x v, Gets e i x → Gets a i v → A x v

def Act (k u v n : M) :=
  (k = num 0 ∧ n = add u v) ∨ (k = num 1 ∧ n = mul u v) ∨
    (k = num 2 ∧ n = pow u v)

def Mode (k c a : M) :=
  (k = num 3 ∧ Holds c a) ∨ (k = num 4 ∧ ¬ Holds c a)

def op (k x y : M) := pair k (pair x y)
def seek (k x c e : M) := pair k (pair x (pair c e))

def Task (A : M → M → Prop) (i n : M) :=
  (∃ k x y u v, i = op k x y ∧ A x u ∧ A y v ∧ Act k u v n) ∨
  ∃ k x c e a v, i = seek k x c e ∧ A x v ∧ lt n v ∧ Tuple A e a ∧ Mode k c (pair n a)

theorem hitsBelow (r : Gets e j x) : lt x e := by
  obtain ⟨y,_,d⟩ := r
  exact lt_of_lt_of_le (fst_lt_pair x y) (lt_succ.mp d.2.1)

theorem Tuple.move (q : Tuple A e a) (f : ∀ j, lt j e → ∀ m, A j m → B j m) :
    Tuple B e a := by
  obtain ⟨t,s,u,r⟩ := q
  exact ⟨t,s,u,fun j l x v h g => f x (hitsBelow h) v (r j l x v h g)⟩

theorem Task.move (q : Task A i n) (f : ∀ j, lt j i → ∀ m, A j m → B j m) :
    Task B i n := by
  rcases q with ⟨k,x,y,u,v,rfl,a,b,t⟩|⟨k,x,c,e,a,v,rfl,u,l,h,t⟩
  · exact .inl ⟨k,x,y,u,v,rfl,f _ (lt_trans (fst_lt_pair x y) (snd_lt_pair ..)) _ a,
      f _ (lt_trans (snd_lt_pair x y) (snd_lt_pair ..)) _ b,t⟩
  have low : lt e (seek k x c e) := lt_trans (snd_lt_pair c e)
    (lt_trans (snd_lt_pair x _) (snd_lt_pair k _))
  exact .inr ⟨k,x,c,e,a,v,rfl,f _ (lt_trans (fst_lt_pair x _) (snd_lt_pair k _)) _ u,
    l,h.move (fun j s => f j (lt_trans s low)),t⟩

theorem Task.fit (q : Task A i n)
    (fit : ∀ j, lt j i → ∀ m, A j m → TOP3.Command.Names.Fits u m) :
    TOP3.Command.Names.Fits (S u) n := by
  rcases q with ⟨k,x,y,m,v,rfl,a,b,t⟩|⟨k,x,c,e,a,v,rfl,b,l,_⟩
  · have f := fit x (lt_trans (fst_lt_pair x y) (snd_lt_pair ..)) m a
    have g := fit y (lt_trans (snd_lt_pair x y) (snd_lt_pair ..)) v b
    rcases t with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact f.add g
    · exact f.mul g
    exact f.pow g
  have h := fit x (lt_trans (fst_lt_pair x _) (snd_lt_pair k _)) v b
  exact TOP3.Command.Names.fits_iff.mpr
    (lt_trans l (TOP3.Command.Names.fits_iff.mp (h.mono (le_of_lt (lt_succ_self _)))))

def Least (A : M → M → Prop) (i n : M) :=
  Task A i n ∧ ∀ m, lt m n → ¬ Task A i m

theorem Least.map (t : Least A i n) (f : ∀ j, lt j i → ∀ m, A j m ↔ B j m) :
    Least B i n :=
  ⟨t.1.move (fun j l v => (f j l v).mp),
    fun m l r => t.2 m l (r.move (fun j l v => (f j l v).mpr))⟩

theorem Least.only (q : Least A i n) (p : Least A i m) : n = m := by
  rcases lt_trichotomy n m with l|rfl|l
  · exact (p.2 _ l q.1).elim
  · rfl
  exact (q.2 _ l p.1).elim

#print axioms Task.fit
#print axioms Least.map
end LTF.RULES.LongTrial.Number
