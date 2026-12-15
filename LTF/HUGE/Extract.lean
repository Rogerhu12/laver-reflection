import LTF.HUGE.Rows

/-! Every cited result can be emitted again at the end of the same
tape. Its formation proof is therefore available without building the
fixed axiom body a second time. -/
namespace LTF.HUGE.Rows
open LTF.A.Model
open LTF.A.Model.Sequence (Seen Good Prov Monotone)
open LTF.B.FromTape.Source
open LTF.Transfer.Tapes (Steps monotone)

variable {M : Type} [Ops M] [IsPA M] {R : Steps M}
  {I : SchemeData M} {z b n c p q h : M}

private theorem cited (g : Good R b n c) (mono : Monotone R)
    (old : Seen b c n z) : Prov R z := by
  obtain ⟨i,hi,read⟩ := old
  obtain ⟨r,dr,st⟩ := g.2.2 i hi
  have same := dr.unique read
  subst r
  refine g.finish mono read.1 (mono ?_ z st)
  rintro x ⟨j,hj,rj⟩
  exact ⟨j,lt_trans hj hi,rj⟩

theorem lastRule (mono : Monotone R) (pr : Prov R z) : R (Prov R) z := by
  obtain ⟨b,n,c,g,i,hi,_,read⟩ := pr
  obtain ⟨r,dr,st⟩ := g.2.2 i hi
  have same := dr.unique read
  subst r
  refine mono ?_ z st
  rintro x ⟨j,hj,rj⟩
  exact cited g mono ⟨j,lt_trans hj hi,rj⟩

private theorem pair_eq {a b c d : M} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj, by rintro ⟨rfl,rfl⟩; rfl⟩

theorem formedOf (pr : Prov (row I) (H.pack 5 [q])) :
    ∃ k, Prov (row I) (H.pack 0 [q,k]) := by
  have st := lastRule (monotone (finite I)) pr
  have typed : inference I (refs (Prov (row I))) q ∨
      (q = ac ∧ ∃ k, refs (Prov (row I)) 0 [ac,k]) := by
    simpa [row, initial, H.pack, pair_eq, num_inj] using st
  rcases typed with t | ⟨rfl,w⟩
  · exact t.1
  · exact w

theorem readFormation (pr : Prov (row I) (H.pack 0 [q,h])) :
    WF (refs (Prov (row I))) q h := by
  have st := lastRule (monotone (finite I)) pr
  simp [row, initial, H.pack, pair_eq, num_inj] at st
  obtain ⟨_,_,⟨rfl,rfl⟩,t⟩ := st
  exact t

theorem antecedent (pr : Prov (row I) (H.pack 5 [impS p q])) :
    ∃ k, Prov (row I) (H.pack 0 [p,k]) := by
  obtain ⟨k,w⟩ := formedOf pr
  have v := readFormation w
  have children : refs (Prov (row I)) 0 [p,k] ∧ refs (Prov (row I)) 0 [q,k] := by
    simp [WF, IsAtom, impS, allS, equal, member, negS, H.pack, pair_eq, num_inj] at v
    obtain ⟨_,_,⟨rfl,rfl⟩,a,b'⟩ := v
    exact ⟨a,b'⟩
  exact ⟨k,children.1⟩

#print axioms antecedent
end LTF.HUGE.Rows
