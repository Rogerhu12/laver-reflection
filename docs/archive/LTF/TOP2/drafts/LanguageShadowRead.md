import LTF.TOP2.LanguageShadowDistinct
import LTF.TOP2.LanguagePathMove

/-!
# The two possible membership clashes

From the old numeral to the collected label, a raw child with
the required matching is already available. In the other direction
use one step of the original interval. A negative membership sign
survives a row move. The moved label has a child and still has no
two-edge path, so it matches the old one.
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

def track (w : Assign c g p d) (rep : Ready w a) (k : M) :
    Test (Point.frame c.series (Env.slots (finite g p) d)) where
  holds z := ∃ j, Shelter.Pin w a k z j
  stable := by
    rintro _ _ _ e ⟨j,t⟩
    exact ⟨j,t.later e⟩
  cov := by
    rintro _ _ e ⟨j,t⟩
    exact t.shift rep.1 e

def follow (w : Assign c g p d) (rep : Ready w a) (k r : M) (pos : lt (num 0) h) :=
  (track w rep k).both
    (atFixed c g p d r (beta (S (S (num 0)))) (fun _ l f => Names.betaPush pos l f _))

private theorem atTwo (tbl : Certified c g p v d) (high : lt d H)
    (lo : lt (holds i r) d) (atX : Env.At d b u.arg i x)
    (two : atOld u r (beta (S (S (num 0)))))
    (no : (verdict c g p v high (holds i r)).neg u)
    (low : lt n (S (S (num 0)))) (eq : Full p raw (u.col (num 0)) x (beta n)) : False :=
  (verdict c g p v high _).reject.clash
    ((fullMem (w := u) tbl high lo atX two.1).1.mpr ((presentBeta g two.2).mpr ⟨n,low,eq⟩)) no

section
variable (tbl : Certified c g p v d) (high : lt d H)
    (pos : lt (S (S (num 0))) h) (tall : le (num 5) H)
    (left : lt (holds i k) d) (right : lt (holds i r) d) (rep : Ready w a)
include tbl high pos tall left right rep

theorem original (tr : Shelter.Pin w a k u j)
    (two : atOld u r (beta (S (S (num 0)))))
    (yes : (verdict c g p v high (holds i r)).pos u)
    (no : (verdict c g p v high (holds i k)).neg u) : False := by
  obtain ⟨x,atX⟩ := Env.Good.get u.valid (Names.lhs (j := 1) r right)
  have three := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 5))) tall
  have base := le_trans tr.edge.src.start (tr.edge.src.mono (zero_le _) three)
  have hit := (fullMem (w := u) tbl high right atX two.1).1.mp yes
  have child := oldMember pos rep tr.row base (tr.edge.src.bound three) tr.fits two.2 hit
  exact (verdict c g p v high _).reject.clash
    ((fullMem (w := u) tbl high left atX tr.value).1.mpr child) no

theorem collected (tr : Shelter.Pin w a k u j)
    (two : atOld u r (beta (S (S (num 0)))))
    (step : Point.Step (num 1) u o)
    (yes : (verdict c g p v high (holds i k)).pos u)
    (no : (verdict c g p v high (holds i r)).neg u) : False := by
  have p₁ := lt_trans (lt_succ_self _) pos
  have p₀ := lt_trans (lt_succ_self _) p₁
  obtain ⟨x,atX⟩ := Env.Good.get u.valid (Names.lhs (j := 1) r right)
  have last : Env.At d b o.arg i x := by rw [step.2.1]; exact atX
  have may : ¬ (look g p).absent (o.col (num 0)) x (S (num 0)) := by
    intro e
    have eq := Short.matchesZero p₀ o.front.start (Env.Good.ok o.valid last)
      (Names.oldFits (lt_of_lt_of_le p₁ o.front.start)) e
    exact atTwo tbl high right last (two.later step)
      ((verdict c g p v high _).neg.stable step no) (zero_lt_succ _) eq
  obtain ⟨u',_,mov,_,y,atY,path⟩ := Short.reveal (k := 0) step p₁ atX may
  have tracked : follow w rep k r p₀ u' := (follow w rep k r p₀).cov mov ⟨⟨j,tr⟩,two⟩
  obtain ⟨⟨q,pin⟩,old⟩ := tracked
  have seen := (fullMem (w := u') tbl high left atY pin.value).1.mp
    ((verdict c g p v high _).pos.cov mov yes)
  have three := le_trans (le_of_lt (num_lt.mpr (by decide : 3 < 5))) tall
  have base := le_trans pin.edge.src.start (pin.edge.src.mono (zero_le _) three)
  have short := shortMember pos rep pin.row base
    (le_of_lt (pin.edge.before three (zero_le _))) pin.fits (u'.front.bound (zero_le _)) seen
  obtain ⟨_,edge,_⟩ := Look.pathStep.mp path
  have eq := Short.matchesOne pos u'.front.start (Env.Good.ok u'.valid atY) edge short
  exact atTwo tbl high right atY old
    ((verdict c g p v high _).neg.cov mov no) (lt_succ_self _) eq

end

#print axioms original
#print axioms collected
end LTF.TOP3.Command.Heredity.Expiry.Shadow
