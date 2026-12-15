import LTF.CHOICE.ArGuard
import LTF.CHOICE.ArDecode

namespace LTF.CHOICE.Comparison
open LTF.A.Model LTF.DESCENT LTF.B.FromTape LTF.B.FromTape.Translate
variable {M X Y Z : Type} [Ops M] [IsPA M] {w : World M X} {v : World M Y}
  {s : Z → Z → Prop} {h g f p : M} {C : Comparison w v s}

private theorem univ (w : World M X) (h g e : M) :
    w.holds (Source.allS h (Source.impS (Graph.natZ h (S h)) g)) e ↔
      ∀ x, CHOICE.Arithmetic.Natural w.mem x → w.holds g (w.put e h x) :=
  (w.allAt h _ e).trans (forall_congr' fun x =>
    (w.impAt (Graph.natZ h (S h)) g _).trans (imp_congr (testNat w e h x) Iff.rfl))

private theorem exist (w : World M X) (h g e : M) :
    w.holds (Graph.binder h g) e ↔
      ∃ x, CHOICE.Arithmetic.Natural w.mem x ∧ w.holds g (w.put e h x) :=
  (w.someAt h _ e).trans (exists_congr fun x =>
    (w.conjAt (Graph.natZ h (S h)) g _).trans (and_congr (testNat w e h x) Iff.rfl))

theorem Formula.univ (u : C.Formula (S h) g) :
    C.Formula h (Source.allS h (Source.impS (Graph.natZ h (S h)) g)) := by
  intro e l k
  rw [Comparison.univ,Comparison.univ]
  constructor
  · intro f y n
    obtain ⟨x,m⟩ := C.fromRight n
    exact (u _ _ (k.next m)).mp (f x m.1)
  intro f x n
  obtain ⟨y,m⟩ := C.fromLeft n
  exact (u _ _ (k.next m)).mpr (f y m.2.1)

theorem Formula.exist (u : C.Formula (S h) g) : C.Formula h (Graph.binder h g) := by
  intro e l k
  rw [Comparison.exist,Comparison.exist]
  constructor
  · rintro ⟨x,n,t⟩
    obtain ⟨y,m⟩ := C.fromLeft n
    exact ⟨y,m.2.1,(u _ _ (k.next m)).mp t⟩
  rintro ⟨y,n,t⟩
  obtain ⟨x,m⟩ := C.fromRight n
  exact ⟨x,m.1,(u _ _ (k.next m)).mpr t⟩

theorem matRow {R : H.Prior M} (step : MatRow R h p f)
    (term : ∀ h u z g, R 0 [h,u,z,g] → C.Term h z g)
    (formula : ∀ h u g, R 1 [h,u,g] → C.Formula h g) : C.Formula h f := by
  rcases step with ⟨_,rfl⟩|⟨u,v,g,l,k⟩
  · exact Formula.bottom
  rcases k with ⟨a,b,q⟩|⟨a,b,q⟩|⟨a,b,q⟩
  · have x := term _ _ _ _ a
    have y := term _ _ _ _ b
    rcases q with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact x.atomEq y
    exact x.atomMem y
  · have x := formula _ _ _ a
    have y := formula _ _ _ b
    rcases q with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact x.imp y
    exact x.both y
  have x := term _ _ _ _ a
  have y := formula _ _ _ b
  rcases q with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact x.univ y
  exact x.exist y

#print axioms matRow
end LTF.CHOICE.Comparison
