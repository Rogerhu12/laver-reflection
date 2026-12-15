import LTF.TOP3.FullZF

/-!
# Prefixes used by a pair of related columns

The common height can be shorter than the trial. Each witness still
has its guard at the next coordinate within the chosen prefix.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

theorem clip (e : Edge T h H C G) (l : le R H) : Edge T h R C G :=
  ⟨e.src.cut l,e.dst.cut l,e.before l (zero_le _),
    fun i hi => e.atPos i (lt_of_lt_of_le hi l)⟩

theorem alter (e : Edge T h R F G) (x : Front s h R B) (y : Front s h R C)
    (a : ∀ i, le i R → F i = B i) (b : ∀ i, le i R → G i = C i) :
    Edge T h R B C := by
  refine ⟨x,y,?_,?_⟩
  · rw [← a _ (le_refl _),← b _ (zero_le _)]
    exact e.sep
  intro i hi
  obtain ⟨q,w⟩ := e.atPos i hi
  refine ⟨q,?_,?_,?_⟩
  · rw [← a _ (zero_le _)]
    exact w.row
  · intro m hm
    rw [← a _ (le_trans hm (le_of_lt hi)),← b _ (le_trans hm (le_of_lt hi))]
    exact w.agree m hm
  rw [← b _ (le_of_lt hi),← b _ (succ_le_of_lt hi)]
  exact w.guard

theorem imageStar (T : Table s t) (j q : M) (F : M → M) :
    image T (T.star j q) (image T j F) = image T j (image T q F) :=
  funext (fun i => T.act_intertwine j q (F i))

theorem pushStar (g : Graded P raw rank s) (p : Env.Finite P b)
    (base : le h s) (a : (slots g p).ok U x)
    (r : Row T h j) (w : Row T h q)
    (small : lt (T.action j (T.action q U)) s) :
    P.push (T.star j q) (P.push j x) = P.push j (P.push q x) := by
  obtain ⟨i,l⟩ := compose T (T.star j q) j
  obtain ⟨k,t⟩ := compose T j q
  have d : lt (T.action i U) s := by rw [l.action,T.act_intertwine]; exact small
  have e : lt (T.action k U) s := by rw [t.action]; exact small
  rw [P.mul (oldOk g a) (w.lift base j) r l d,P.mul (oldOk g a) r w t e]
  apply (restrictedLocal g p).congr a (l.row (w.lift base j) r) (t.row r w) d
  apply Through.equal
  intro m
  rw [l.law,t.law,T.ld j q m]

#print axioms clip
#print axioms alter
#print axioms pushStar
end LTF.TOP3.Command.Heredity.Expiry.Power
