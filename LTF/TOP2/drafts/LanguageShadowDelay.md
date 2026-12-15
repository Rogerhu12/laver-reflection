import LTF.TOP2.LanguagePathLow

/-!
# A label whose first member is delayed

Take the family with sole possible child the original zero. It
appears when the image of U exceeds the parameter a. The threshold
is fixed throughout the construction of this one label. Collection
uses two coordinates of space above U in the graded domain.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Shadow
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
open Names (Ok beta holds)
open Relative (Look)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}

def delay (T : Table s t) (h U E a j x : M) :=
  Row T h j ∧ lt (T.action j E) s ∧ lt a (T.action j U) ∧ x = beta (num 0)

section Family
variable (G : Graded P raw rank s) (p : Env.Finite P b)
variable (pos : lt (num 0) h) (base : le h U) (low : le U E) (sm : lt U s)
include pos base low sm

private theorem ready (e : delay T h U E a j x) :
    Ok s (T.action j U) x := by
  obtain ⟨_,l,_,rfl⟩ := e
  exact ⟨lt_of_le_of_lt (T.act_mono low) l,
    Names.betaDepth (lt_of_lt_of_le pos (le_trans base (T.act_ge (le_of_lt sm) j)))⟩

theorem delayFamily (a : M) : Relative.Family (slots G p) E (delay T h U E a) where
  defin := by
    have e : delay T h U E a = fun j z => Row T h j ∧
        ∃ u v, ActionAt T j U u ∧ ActionAt T j E v ∧ lt v s ∧ lt a u ∧ z = beta (num 0) := by
      funext j z
      apply propext
      exact ⟨fun ⟨w,m,r⟩ => ⟨w,_,_,⟨w.small,rfl⟩,⟨w.small,rfl⟩,m,r⟩,
        fun ⟨w,_,_,⟨_,rfl⟩,⟨_,rfl⟩,m,r⟩ => ⟨w,m,r⟩⟩
    rw [e]
    unfold Definable₂
    repeat' first
      | apply dpRow
      | apply dpActionAt
      | apply dp_ex
      | apply dp_and
      | apply dp_lt
      | apply dp_eq
      | apply dt_const
      | apply dt_var
  small := by
    intro j x e
    exact ⟨e.1,e.2.1,(slots G p).extend (oldPresent G p (ready pos base low sm e))
      (T.act_mono low) e.2.1⟩
  congr := by
    rintro j k z _ v e ⟨_,m,u,rfl⟩
    exact ⟨v,by rw [← e _ (le_refl _)]; exact m,by rw [← e _ low]; exact u,rfl⟩
  move := by
    intro j q k z w t m e
    have ok := ready pos base low sm e
    have lim := lt_of_le_of_lt (T.act_mono low) m
    rw [t.action] at lim
    refine ⟨t.row w e.1,m,?_,?_⟩
    · rw [t.action]
      exact lt_of_lt_of_le e.2.2.1 (T.act_ge (le_of_lt ok.1) _)
    change P.push q z = beta (num 0)
    rw [G.base.step ok w lim,e.2.2.2,Names.betaPush pos (lt_of_le_of_lt base sm) w]

end Family

theorem makeDelay (G : Graded P raw rank s) (p : Env.Finite P b)
    (pos : lt (num 0) h) (base : le h U) (room : le (S (S U)) E)
    (lim : lt (S E) s) (a : M) :
    ∃ y, Represents G p E (delay T h U E a) y := by
  have low := le_trans (le_of_lt (lt_succ_self U)) (le_trans (le_of_lt (lt_succ_self _)) room)
  have sm := lt_of_le_of_lt low (lt_trans (lt_succ_self _) lim)
  exact collectLow G (delayFamily G p pos base low sm a) room (le_trans base low) lim
    (fun _ _ e => oldPresent G p (ready pos base low sm e))

theorem shortDelay (rep : Represents g p E (delay T h U E a) y)
    (pos : lt (num 0) h) (base : le h V) (limV : lt V s)
    (row : Row T h j) (size : le (T.action j (S E)) V) :
    (look g p).absent V (P.push j y) (S (S (num 0))) := by
  intro q w lim path
  obtain ⟨z,m,e⟩ := Look.pathStep.mp path
  obtain ⟨k,c⟩ := compose T q j
  have fit : le (T.action k (S E)) (T.action q V) := by rw [c.action]; exact T.act_mono size
  have sm := lt_of_le_of_lt fit lim
  have kr := c.row w row
  change raw _ _ (P.push q (P.push j y)) at m
  rw [P.mul (oldOk g rep.1) w row c sm] at m
  have ok := P.extend (P.valid (oldOk g rep.1) kr sm) fit lim
  obtain ⟨_,⟨_,_,_,rfl⟩,eq⟩ := (rep.fullRead kr fit lim).mp (presentRaw g ok m)
  have bs := le_trans base (le_of_lt limV)
  obtain ⟨x,m',_⟩ := Look.pathStep.mp (Full.path g bs eq _ e)
  have zero : Ok s (T.action q V) (beta (num 0)) :=
    ⟨lim,Names.betaDepth (lt_of_lt_of_le pos (le_trans base (T.act_ge (le_of_lt limV) q)))⟩
  exact H6.History.empty x ((g.base.entry zero x).mp m').2

#print axioms makeDelay
#print axioms shortDelay
end LTF.TOP3.Command.Heredity.Expiry.Shadow
