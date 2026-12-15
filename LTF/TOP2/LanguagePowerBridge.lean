import LTF.TOP2.LanguagePowerLink

/-!
# Bringing an old and a new membership query together

For the old column F and its translate qF choose a witness j
from F to the query column C. The row j ⋆ q carries C to j(qF)
through the required depth. The other edge from qF to C now
gives an edge from that image to jC. Both rows fix every raw
member of the early domain, even when first visible at C.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

structure Bridge (T : Table s t) (h r : M) (C : M → M) (i j : M) : Prop where
  first : Row T h i
  second : Row T h j
  guard : lt (T.action j (C (S r))) s
  step : Edge T h r (image T i C) (image T j C)

theorem bridgeOf (left : Edge T h R F C) (right : Edge T h R (image T q F) C)
    (small : Row T h q) (l : lt (S r) R) (w : Witness T (S r) F C j) :
    Bridge T h r C (T.star j q) j := by
  have m := lt_of_le_of_lt w.guard (left.dst.bound (succ_le_of_lt l))
  have d := le_of_lt (lt_succ_self r)
  have b := le_trans d (le_of_lt l)
  have k := lt_of_le_of_lt (T.act_mono (left.dst.mono d (le_of_lt l))) m
  have edge := (clip right b).map k
  have same (i) (h : le i r) :
      image T j (image T q F) i = image T (T.star j q) C i := by
    unfold image
    rw [← w.agree i (le_trans h d),T.act_intertwine]
  have bound : lt (T.action (T.star j q) (C r)) s := by
    change lt (image T (T.star j q) C r) s
    rw [← same _ (le_refl _)]
    exact edge.src.top
  exact ⟨small.lift left.src.base j,
    ⟨w.row.small,fun i hi => w.row.fix i (lt_of_lt_of_le hi left.src.start)⟩,m,
    alter edge ((left.dst.cut b).map bound) edge.dst same (fun _ _ => rfl)⟩

theorem Bridge.atZero (h : Bridge T E r C i j) :
    lt (T.action i (C (num 0))) (T.action j (C (num 0))) :=
  h.step.before (zero_le _) (zero_le _)

theorem Link.bridge (l : Link g p R C a z y) (guard : lt (S r) R)
    (hit : presentIn p raw (C (num 0)) x a) :
    ∃ i j, Bridge T h r C i j ∧ P.push i z = P.push j y ∧
      Full p raw (T.action j (C (num 0))) (P.push i x) (P.push j x) := by
  obtain ⟨F,L,q,left,right,small,fix,leL,oa,oz,rfl⟩ := l
  obtain ⟨j,w⟩ := left.atPos (S r) guard
  have br := bridgeOf left right small guard w
  have lim : lt (T.action j (C (num 0))) s := br.step.dst.bound (zero_le _)
  have early : Row T L j := ⟨w.row.small,fun i u => w.row.fix i (lt_of_lt_of_le u leL)⟩
  have low := lt_of_le_of_lt leL (left.src.bound (zero_le _))
  have lf := lt_of_le_of_lt leL (left.before (zero_le _) (zero_le _))
  refine ⟨T.star j q,j,br,?_,?_⟩
  · have bound : lt (T.action j (T.action q (F (num 0)))) s := lt_of_le_of_lt
      (T.act_mono (le_of_lt (right.before (zero_le _) (zero_le _)))) lim
    have eq := pushStar g p left.src.base oz br.second small bound
    rw [P.fixed (oldOk g oz) w.row] at eq
    exact eq
  obtain ⟨u,m,e⟩ := hit
  have now := (slots g p).extend oa (le_of_lt lf) (left.dst.bound (zero_le _))
  have keep₁ : P.push (T.star j q) u = u :=
    restrictedPrior g p oa now m (fix.lift (le_of_lt low) j)
  have keep₂ : P.push j u = u := restrictedPrior g p oa now m early
  have old := Full.act g e br.first (lt_trans br.atZero lim)
  have new := Full.act g e br.second lim
  rw [keep₁] at old
  rw [keep₂] at new
  exact Full.chain g (Full.raise g old (le_of_lt br.atZero) lim) (Full.rev g new)

#print axioms bridgeOf
#print axioms Link.bridge
end LTF.TOP3.Command.Heredity.Expiry.Power
