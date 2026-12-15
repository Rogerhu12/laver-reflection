import LTF.TOP2.LanguageShadowFamily
import LTF.TOP2.LanguageFullCover

/-!
# Separating the two labels in the full matching

At each comparison world choose a delayed child with its threshold
equal to the current image of the first coordinate. This child is
currently childless. The row of the edge at position zero makes
its first member visible. The child can match no original number.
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

theorem notNumber (pos : lt (num 0) h)
    (rep : Represents g p E (delay T h U E (T.action j U)) y)
    (base : le h R) (row : Row T h j) (size : le (T.action j (S E)) R)
    (w : Row T h k) (move : lt (T.action j U) (T.action k (T.action j U)))
    (lim : lt (T.action k R) s) (ok : Ok s R (beta i))
    (eq : Full p raw R (P.push j y) (beta i)) : False := by
  have bs := le_trans base (le_of_lt ok.1)
  rcases zero_le i with l|e
  · have edge := (Look.betaEdge (x := beta (num 0)) g.base ok).mpr ⟨_,l,rfl⟩
    obtain ⟨z,m,_⟩ := (eq.now bs).2 _ edge
    obtain ⟨_,⟨_,_,gt,_⟩,_⟩ := (rep.2 _ _ row size ok.1).2 z m
    exact not_lt_of_le (le_refl _) gt
  rw [← e] at ok eq
  obtain ⟨q,t⟩ := compose T k j
  have fit : le (T.action q (S E)) (T.action k R) := by rw [t.action]; exact T.act_mono size
  have sm := lt_of_le_of_lt fit lim
  have qr := t.row w row
  have child : delay T h U E (T.action j U) q (beta (num 0)) :=
    ⟨qr,lt_of_le_of_lt (T.act_mono (le_of_lt (lt_succ_self _))) sm,
      by rw [t.action]; exact move,rfl⟩
  obtain ⟨z,m,_⟩ := (rep.2 _ _ qr fit lim).1 _ child
  have moved := Full.act g eq w lim
  rw [P.mul (oldOk g rep.1) w row t sm,g.base.step ok w lim,
    Names.betaPush pos (lt_of_le_of_lt base ok.1) w] at moved
  obtain ⟨x,m',_⟩ := (moved.now bs).1 z m
  have ge := T.act_ge (le_of_lt ok.1) k
  have now : Ok s (T.action k R) (beta (num 0)) := ⟨lim,ok.2.mono ge ge⟩
  exact H6.History.empty x ((g.base.entry now x).mp m').2

abbrev Ready (w : Assign c g p d) (a : M) :=
  Represents g p (w.col H) (pool g p (w.col (num 3)) (w.col H)) a

theorem prepare (w : Assign c g p d) (tall : le (num 5) H)
    (lim : lt (S (w.col H)) s) : ∃ a, Ready w a := by
  have four := le_trans (le_of_lt (num_lt.mpr (by decide : 4 < 5))) tall
  have l := w.front.inc (num_lt.mpr (by decide : 3 < 4)) four
  have m := w.front.inc (num_lt.mpr (by decide : 4 < 5)) tall
  have room := succ_le_of_lt (lt_of_le_of_lt (succ_le_of_lt l) m)
  have low := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 4))) four
  exact makePool g p (le_trans w.front.start (w.front.mono (zero_le _) low))
    (le_trans room (w.front.mono tall (le_refl _))) lim

theorem distinct (pos : lt (num 0) h) (tall : le (num 5) H)
    (rep : Ready w a) (tr : Shelter.Pin w a k u j)
    (two : Ok s (u.col (num 0)) (beta (S (S (num 0))))) :
    ¬ Full p raw (u.col (num 0)) (P.push j a) (beta (S (S (num 0)))) := by
  intro eq
  have three := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 5))) tall
  have high : lt (num 2 : M) (num 3) := num_lt.mpr (by decide : 2 < 3)
  have low := le_trans (le_of_lt high) three
  have size := succ_le_of_lt (w.front.inc high three)
  have sm := lt_of_le_of_lt size (w.front.bound three)
  obtain ⟨y,built⟩ := makeDelay g p pos w.front.start (twoSteps w.front low) sm
    (T.action j (w.col (num 0)))
  have limit : lt (T.action j (w.col (num 3))) s := tr.edge.src.bound three
  have base := le_trans tr.edge.src.start (tr.edge.src.mono (zero_le _) three)
  have fit : le (T.action j (S (w.col (num 2)))) (T.action j (w.col (num 3))) :=
    T.act_mono size
  have valid := (slots g p).extend
    ((slots g p).valid built.1 tr.row (lt_of_le_of_lt fit limit)) fit limit
  have seen : pool g p (w.col (num 3)) (w.col H) j (P.push j y) :=
    ⟨tr.row,tr.edge.src.top,valid,shortDelay built pos base limit tr.row fit⟩
  have here := le_of_lt (tr.edge.before three (zero_le _))
  have self := fullSelf g p (oldOk g ((slots g p).extend valid here two.1))
  have hit : presentIn p raw (u.col (num 0)) (P.push j y) (P.push j a) :=
    (Represents.fullRead rep tr.row tr.fits two.1).mpr ⟨_,seen,self⟩
  obtain ⟨i,l,e⟩ := (presentBeta g two).mp (presentCongr g u.front.base self eq hit)
  have hp := lt_of_lt_of_le (num_lt.mpr (by decide : 0 < 5)) tall
  obtain ⟨q,wit⟩ := tr.edge.atPos (num 0) hp
  have row : Row T h q :=
    ⟨wit.row.small,fun i hi => wit.row.fix i (lt_of_lt_of_le hi tr.edge.src.start)⟩
  have moved : lt (image T j w.col (num 0)) (T.action q (image T j w.col (num 0))) := by
    rw [wit.agree _ (le_refl _)]
    exact tr.edge.before (zero_le _) (zero_le _)
  exact notNumber pos built u.front.start tr.row (le_trans fit here) row moved
    (lt_of_le_of_lt wit.guard (u.front.bound (succ_le_of_lt hp))) (Look.betaBelow two l) e

#print axioms notNumber
#print axioms distinct
end LTF.TOP3.Command.Heredity.Expiry.Shadow
