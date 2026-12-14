import LTF.TOP2.LanguagePowerBridge

/-!
# Reading the positive command on the common prefix

The first row is used only at the depth of the command.
The second row also pays for the following coordinate, so an
actual movement of the challenged assignment is available.
-/
namespace LTF.TOP3.Command.Heredity.Expiry.Power
open LTF.A.Model LTF.LA2.Checker
open LTF.E.Coded.PAQuery (Table)
variable {M : Type} [Ops M] [IsPA M] {s t h b i j k v d H X x y n r l z U E R V D a q m f : M}
  {T : Table s t} {P : Slots T h M} {raw : Tri M} {rank : M → M}
  {g : Graded P raw rank s} {p : Env.Finite P b}
  {c : Chain T h H l X} {hi : lt d H} {w u o : Assign c g p d}
  {C F G B : M → M}

theorem Link.forward (l : Link g p R C a z y) (room : lt R H) (e : Edge T h H C G)
    (guard : lt (S r) R) (hit : presentIn p raw (C (num 0)) x a) :
    ∃ i j, Bridge T h r G i j ∧ P.push i z = P.push j y ∧
      Full p raw (T.action j (G (num 0))) (P.push i x) (P.push j x) := by
  apply (l.later room e).bridge guard
  obtain ⟨F,L,q,left,_,_,_,leL,oa,_⟩ := l
  obtain ⟨m,edge,matchX⟩ := hit
  have old := (slots g p).extend oa
    (le_of_lt (lt_of_le_of_lt leL (left.before (zero_le _) (zero_le _))))
    (e.src.bound (zero_le _))
  have lo := le_of_lt (e.before (zero_le _) (zero_le _))
  have hi := e.dst.bound (zero_le _)
  exact ⟨m,(restrictedRows g p).up old lo hi edge,Full.raise g matchX lo hi⟩

theorem Bridge.carry {Q : Slots T h M} (br : Bridge T h r C i j)
    (e : Q.ok (C (num 0)) x) (A : Prefix Q r)
    (front : Front s h r C) (target : Front s h r G)
    (eq : ∀ n, le n r → G n = T.action j (C n))
    (yes : A.holds x C) :
    Q.ok (G (num 0)) (Q.push i x) ∧ A.holds (Q.push i x) G := by
  have old := Q.valid e br.first (br.step.src.bound (zero_le _))
  have fresh := Q.extend old (le_of_lt br.atZero) (br.step.dst.bound (zero_le _))
  have pushed := A.move front e br.first br.step.src.top yes
  refine ⟨?_,A.congr br.step.dst target fresh (fun n hn => (eq n hn).symm)
    (A.along (le_refl _) br.step old pushed)⟩
  rw [eq _ (zero_le _)]
  exact fresh

theorem Bridge.relatedPair (br : Bridge T h r C i j) (eq : P.push i z = P.push j y)
    (g : Graded P raw rank s)
    (a : Full p raw (C (num 0)) x z) (b : Full p raw (C (num 0)) k y) :
    Full p raw (T.action j (C (num 0))) (P.push i x) (P.push j k) := by
  have lim := br.step.dst.bound (zero_le _)
  have old := Full.act g a br.first (lt_trans br.atZero lim)
  rw [eq] at old
  exact Full.chain g (Full.raise g old (le_of_lt br.atZero) lim)
    (Full.rev g (Full.act g b br.second lim))

#print axioms Link.forward
#print axioms Bridge.carry
#print axioms Bridge.relatedPair
end LTF.TOP3.Command.Heredity.Expiry.Power
