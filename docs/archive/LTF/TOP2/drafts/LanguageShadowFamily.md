import LTF.TOP2.LanguageShadowDelay

/-!
# A collected family of short labels

Require absence of a two-edge path at every row from the smaller
support. The test is PA definable, stable under composition, and
can be transported across the full matching of a representative.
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


private theorem absentDef (G : Graded P raw rank s) (p : Env.Finite P b) (n : M) :
    Definable₂ (fun U x => (look G p).absent U x n) := by
  have e (U x : M) : (look G p).absent U x n ↔
      ∀ j V y, Row T h j → ActionAt T j U V → lt V s →
        P.push j x = y → ¬ Look.path raw V y n := by
    constructor
    · rintro a j _ _ row ⟨_,rfl⟩ lim rfl
      exact a j row lim
    exact fun a j w l => a j _ _ w ⟨w.small,rfl⟩ l rfl
  unfold Definable₂
  simp only [e]
  repeat' first
    | apply Look.dpPath G.context.rows
    | apply dpRow
    | apply dpActionAt
    | apply p.dpPush
    | apply dp_all
    | apply dp_imp
    | apply dp_not
    | apply dp_lt
    | apply dt_const
    | apply dt_var

def pool (g : Graded P raw rank s) (p : Env.Finite P b) (V D j z : M) :=
  Row T h j ∧ lt (T.action j D) s ∧ (slots g p).ok (T.action j V) z ∧
    (look g p).absent (T.action j V) z (S (S (num 0)))

theorem poolFamily (G : Graded P raw rank s) (p : Env.Finite P b) (low : le V D) :
    Relative.Family (slots G p) D (pool G p V D) where
  defin := by
    have e : pool G p V D = fun j z => Row T h j ∧
        ∃ u v, ActionAt T j V u ∧ ActionAt T j D v ∧ lt v s ∧ (slots G p).ok u z ∧
          (look G p).absent u z (S (S (num 0))) := by
      funext j z
      apply propext
      exact ⟨fun ⟨w,m,r⟩ => ⟨w,_,_,⟨w.small,rfl⟩,⟨w.small,rfl⟩,m,r⟩,
        fun ⟨w,_,_,⟨_,rfl⟩,⟨_,rfl⟩,m,r⟩ => ⟨w,m,r⟩⟩
    rw [e]
    unfold Definable₂
    repeat' first
      | apply dpRow
      | apply dpActionAt
      | apply app₂ (finite G p).dom
      | apply app₂ (absentDef G p (S (S (num 0))))
      | apply dp_ex
      | apply dp_and
      | apply dp_lt
      | apply dt_const
      | apply dt_var
  small := by
    rintro j z ⟨w,m,t,_⟩
    exact ⟨w,m,(slots G p).extend t (T.act_mono low) m⟩
  congr := by
    rintro j k z _ v e ⟨_,m,a⟩
    exact ⟨v,by rw [← e _ (le_refl _)]; exact m,by rw [← e _ low]; exact a⟩
  move := by
    rintro j q k z w t m ⟨v,_,o,f⟩
    have lim := lt_of_le_of_lt (T.act_mono low) m
    refine ⟨t.row w v,m,?_⟩
    rw [t.action] at lim ⊢
    exact ⟨(slots G p).valid o w lim,(look G p).absentMove o w f⟩

theorem makePool (G : Graded P raw rank s) (p : Env.Finite P b)
    (base : le h V) (room : le (S (S V)) D) (lim : lt (S D) s) :
    ∃ a, Represents G p D (pool G p V D) a := by
  have low := le_trans (le_of_lt (lt_succ_self V)) (le_trans (le_of_lt (lt_succ_self _)) room)
  exact collectLow G (poolFamily G p low) room (le_trans base low) lim (fun _ _ e => e.2.2.1)

theorem shortMember (pos : lt (S (S (num 0))) h)
    (rep : Represents g p D (pool g p V D) a) (row : Row T h j)
    (base : le h (T.action j V)) (early : le (T.action j V) R)
    (size : le (T.action j (S D)) R) (lim : lt R s)
    (hit : presentIn p raw R x (P.push j a)) :
    (look g p).absent R x (S (S (num 0))) := by
  obtain ⟨z,⟨_,_,ok,short⟩,eq⟩ := (rep.fullRead row size lim).mp hit
  have e := (look g p).absentUp ok early lim (Names.oldFits (lt_of_lt_of_le pos base)) short
  intro q w sm path
  exact e q w sm (Full.path g (le_trans base (le_trans early (le_of_lt lim)))
    (Full.act g eq w sm) _ path)

theorem oldMember (pos : lt (S (S (num 0))) h)
    (rep : Represents g p D (pool g p V D) a) (row : Row T h j)
    (base : le h (T.action j V)) (early : lt (T.action j V) s)
    (size : le (T.action j (S D)) R) (two : Ok s R (beta (S (S (num 0)))))
    (hit : presentIn p raw R x (beta (S (S (num 0))))) :
    presentIn p raw R x (P.push j a) := by
  obtain ⟨i,l,eq⟩ := (presentBeta g two).mp hit
  have small := lt_of_le_of_lt (le_trans (T.act_mono (le_of_lt (lt_succ_self D))) size) two.1
  have ok : Ok s (T.action j V) (beta i) :=
    ⟨early,Names.betaDepth (lt_of_lt_of_le (lt_trans l pos) base)⟩
  apply (rep.fullRead row size two.1).mpr
  refine ⟨_,⟨row,small,oldPresent g p ok,?_⟩,eq⟩
  intro q w sm path
  have ge := T.act_ge (le_of_lt early) q
  have now : Ok s (T.action q (T.action j V)) (beta i) := ⟨sm,ok.2.mono ge ge⟩
  have p₀ := lt_trans (zero_lt_succ _) pos
  change Look.path raw _ (P.push q (beta i)) _ at path
  rw [g.base.step ok w sm,Names.betaPush p₀ (lt_of_le_of_lt base early) w] at path
  exact not_lt_of_le ((Look.betaPath g.context.rows g.base now _).mp path) l

#print axioms makePool
#print axioms shortMember
#print axioms oldMember
end LTF.TOP3.Command.Heredity.Expiry.Shadow
