import LTF.TOP3.ActivationPair
import LTF.TOP3.FullRead

/-! A doubleton is specified by its readings under every later row
and at every larger admissible support. No choice of representative
is built into this predicate. -/
namespace LTF.TOP3.Command.Heredity.Expiry.Graph
open LTF.A.Model
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k u v d f q x y z l r a c E : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}

def Two (p : Env.Finite P b) (raw : Tri M) (u x y z : M) :=
  ∀ a, presentIn p raw u a z ↔ Full p raw u a x ∨ Full p raw u a y

def Double (g : Graded P raw rank s) (p : Env.Finite P b) (u x y z : M) :=
  (slots g p).ok u x ∧ (slots g p).ok u y ∧ (slots g p).ok u z ∧
    ∀ j v, Row T h j → le (T.action j u) v → lt v s →
      Two p raw v (P.push j x) (P.push j y) (P.push j z)

theorem Double.read (a : Double g p u x y z) (base : le h s)
    (l : le u v) (sm : lt v s) : Two p raw v x y z := by
  have t := a.2.2.2 _ v (Row.zero T base)
    (by rw [T.atZero (le_trans l (le_of_lt sm))]; exact l) sm
  rwa [P.unit (oldOk g a.1),P.unit (oldOk g a.2.1),P.unit (oldOk g a.2.2.1)] at t

theorem Double.raise (a : Double g p u x y z) (l : le u v) (sm : lt v s) :
    Double g p v x y z :=
  ⟨(slots g p).extend a.1 l sm,(slots g p).extend a.2.1 l sm,
    (slots g p).extend a.2.2.1 l sm,fun j t r m =>
      a.2.2.2 _ _ r (le_trans (T.act_mono l) m)⟩

theorem Double.move (a : Double g p u x y z) (r : Row T h j)
    (sm : lt (T.action j u) s) :
    Double g p (T.action j u) (P.push j x) (P.push j y) (P.push j z) := by
  refine ⟨(slots g p).valid a.1 r sm,(slots g p).valid a.2.1 r sm,
    (slots g p).valid a.2.2.1 r sm,?_⟩
  intro q v w l m
  obtain ⟨k,e⟩ := compose T q j
  have b : le (T.action k u) v := by rw [e.action]; exact l
  have h := lt_of_le_of_lt b m
  rw [P.mul (oldOk g a.1) w r e h,P.mul (oldOk g a.2.1) w r e h,
    P.mul (oldOk g a.2.2.1) w r e h]
  exact a.2.2.2 _ _ (e.row w r) b m

theorem makeDouble (a : (slots g p).ok u x) (b : (slots g p).ok u y)
    (base : le h u) (lim : lt (S (S (S u))) s) :
    ∃ z, Double g p (S (S (S u))) x y z := by
  have l := le_trans (le_of_lt (lt_succ_self u)) (le_of_lt (lt_succ_self _))
  have sm := lt_trans (lt_succ_self _) lim
  have c := pairFamily (finite g p) (restrictedLocal g p)
    ((slots g p).extend a l sm) ((slots g p).extend b l sm)
  have inputs : ∀ j z, couple (slots g p) (S (S u)) x y j z →
      (slots g p).ok (T.action j u) z := by
    rintro j z ⟨r,t,m⟩
    have live := lt_of_le_of_lt (T.act_mono l) t
    rcases m with rfl|rfl
    · exact (slots g p).valid a r live
    exact (slots g p).valid b r live
  obtain ⟨z,rep⟩ := collectLow g c (le_refl _) (le_trans base l) lim inputs
  have n := le_trans l (le_of_lt (lt_succ_self _))
  refine ⟨z,(slots g p).extend a n lim,(slots g p).extend b n lim,rep.1,?_⟩
  intro j v r m t w
  have live := lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self _)))
    (lt_of_le_of_lt m t)
  rw [rep.fullRead r m t]
  constructor
  · rintro ⟨i,⟨_,_,f⟩,e⟩
    rcases f with rfl|rfl
    · exact .inl e
    exact .inr e
  rintro (e|e)
  · exact ⟨_,⟨r,live,.inl rfl⟩,e⟩
  exact ⟨_,⟨r,live,.inr rfl⟩,e⟩

/-- The usual Kuratowski pair, with action and its support explicit. -/
def Ordered (g : Graded P raw rank s) (p : Env.Finite P b) (u x y z : M) :=
  ∃ l r, Double g p u x x l ∧ Double g p u x y r ∧ Double g p u l r z

theorem Ordered.ok (a : Ordered g p u x y z) : (slots g p).ok u z := by
  obtain ⟨_,_,_,_,t⟩ := a
  exact t.2.2.1

theorem Ordered.move (a : Ordered g p u x y z) (r : Row T h j)
    (sm : lt (T.action j u) s) :
    Ordered g p (T.action j u) (P.push j x) (P.push j y) (P.push j z) := by
  obtain ⟨_,_,b,c,d⟩ := a
  exact ⟨_,_,b.move r sm,c.move r sm,d.move r sm⟩

theorem makeOrdered (a : (slots g p).ok u x) (b : (slots g p).ok u y)
    (base : le h u) (gap : le (S (S (S (S (S (S u)))))) v) (lim : lt v s) :
    ∃ z, Ordered g p v x y z := by
  have l := lt_of_le_of_lt gap lim
  have low := le_trans (le_of_lt (lt_succ_self (S (S (S u)))))
    (le_trans (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _)))
  have sm := lt_of_le_of_lt low l
  obtain ⟨m,left⟩ := makeDouble a a base sm
  obtain ⟨n,right⟩ := makeDouble a b base sm
  have lo := le_trans (le_of_lt (lt_succ_self u))
    (le_trans (le_of_lt (lt_succ_self _)) (le_of_lt (lt_succ_self _)))
  obtain ⟨z,w⟩ := makeDouble left.2.2.1 right.2.2.1 (le_trans base lo) l
  exact ⟨z,m,n,left.raise (le_trans low gap) lim,right.raise (le_trans low gap) lim,
    w.raise gap lim⟩

#print axioms makeDouble
#print axioms makeOrdered
end LTF.TOP3.Command.Heredity.Expiry.Graph
