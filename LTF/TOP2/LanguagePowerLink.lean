import LTF.TOP2.LanguagePowerEdge

/-!
# Two simultaneous copies of a proposed subset

A single return q takes the support of the pool into the last
column. In the compressed point both the original proposal and
its translate have a full edge to the same prefix. The translating
row fixes the support of the original domain. These data persist
through later steps and through arbitrary changes of row.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

def Link (g : Graded P raw rank s) (p : Env.Finite P b)
    (R : M) (C : M → M) (a z y : M) : Prop :=
  ∃ F L q, Edge T h R F C ∧ Edge T h R (image T q F) C ∧
    Row T h q ∧ Row T L q ∧ le L (F (num 0)) ∧ (slots g p).ok L a ∧
    (slots g p).ok (F (num 0)) z ∧ y = P.push q z

theorem Link.later (l : Link g p R C a z y) (room : lt R H) (e : Edge T h H C G) :
    Link g p R G a z y := by
  obtain ⟨F,L,q,left,right,rest⟩ := l
  exact ⟨F,L,q,left.trans (clip e (le_of_lt room)),right.trans (clip e (le_of_lt room)),rest⟩

theorem Link.shift (l : Link g p R C a z y) (row : Row T h j)
    (lim : lt (T.action j (C R)) s) :
    Link g p R (image T j C) (P.push j a) (P.push j z) (P.push j y) := by
  obtain ⟨F,L,q,left,right,small,fix,leL,oa,oz,rfl⟩ := l
  have f := left.src
  have h := f.base
  have bound := (left.map lim).src.bound (zero_le _)
  have lL := lt_of_le_of_lt leL (f.bound (zero_le _))
  refine ⟨image T j F,T.action j L,T.star j q,left.map lim,?_,small.lift h j,
    ⟨T.star_lt ..,T.fix_lift (le_of_lt lL) fix.fix j⟩,T.act_mono leL,
    (slots g p).valid oa row (lt_of_le_of_lt (T.act_mono leL) bound),
    (slots g p).valid oz row bound,?_⟩
  · rw [imageStar]
    exact right.map lim
  exact (pushStar g p h oz row small ((right.map lim).src.bound (zero_le _))).symm

theorem start (pre : Edge T h H (image T j F) B) (e : Edge T h H B G)
    (ret : Relative.Return T h H (S R) j q m F G) (room : lt (S R) H)
    (front : Front s h H C) (eq : ∀ i, le i R → C i = T.action q (G i))
    (src : (slots g p).ok (image T j F (num 0)) a)
    (old : (slots g p).ok (B (num 0)) z) :
    Link g p R C a z (P.push q z) := by
  have hi : le R H := le_of_lt (lt_trans (lt_succ_self _) room)
  have low : lt (T.action q (G R)) s := lt_of_le_of_lt (T.act_mono (e.dst.mono (le_of_lt (lt_succ_self _))
    (le_of_lt room))) ret.low
  have top := front.cut hi
  have main := clip e hi
  refine ⟨B,image T j F (num 0),q,?_,?_,ret.row,ret.witness.row,
    le_of_lt (pre.before (zero_le _) (zero_le _)),src,old,rfl⟩
  · obtain ⟨row,same⟩ := ret.witness.twin ret.edge.src
    have sm : lt (T.action (T.star q q) (G R)) s := by
      rw [same _ (le_of_lt (lt_succ_self _))]
      exact low
    apply alter (main.map sm) main.src top
    · intro i b
      exact row.fix _ (e.before (le_trans b hi) (zero_le _))
    intro i b
    exact (same i (le_trans b (le_of_lt (lt_succ_self _)))).trans (eq i b).symm
  exact alter (main.map low) (main.map low).src top (fun _ _ => rfl)
    (fun i b => (eq i b).symm)

#print axioms Link.later
#print axioms Link.shift
#print axioms start
end LTF.TOP3.Command.Heredity.Expiry.Power
