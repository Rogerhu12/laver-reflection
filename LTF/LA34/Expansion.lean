import LTF.LA34.Projection

/-! Reconstruct actual masks with all the required updated valuations.
No infinitary selection of diagrams or uniform bounds on witnesses from
different diagrams are used. -/
namespace LTF.LA34
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

private theorem mask {P : M → Prop} {L B : M} (dp : Definable P)
    (h : ∀ z, P z → lt z L) :
    ∃ p, ∀ c e, mark p c e ↔ P c ∧ Box L B e := by
  have hb := box_def L B
  have hd : Definable (fun t => ∃ c e, pair c e = t ∧ P c ∧ Box L B e) := by
    unfold pair S
    definable
  obtain ⟨p,put,get⟩ := B.HeadCheck.table hd (pair L (cap L B))
  refine ⟨p,?_⟩
  intro c e
  constructor
  · intro m
    obtain ⟨x,y,eq,hx,hy⟩ := get (pair c e) m
    obtain ⟨rfl,rfl⟩ := pair_inj eq
    exact ⟨hx,hy⟩
  · rintro ⟨hc,he⟩
    exact put _ (pair_lt_pair (h c hc) he.1) ⟨c,e,rfl,hc,he⟩

private theorem expand {D P T : M → Prop} {r e b L B : M}
    (dp : Definable P) (dt : Definable T)
    (bounded : ∀ c, P c → lt c L) (sheet : Sheet P T)
    (one : D (num 1)) (hb : lt b B) (large : lt (num 1) B)
    (seen : P r) (yes : T r) (box : Box L B e) :
    ∃ p s, mark p r e ∧ mark s r e ∧ Diagram D b p s := by
  obtain ⟨p,visit⟩ := mask (B := B) dp bounded
  have d : Definable (fun c => P c ∧ T c) := dp_and dp dt
  obtain ⟨s,lit⟩ := mask (B := B) d (fun c hc => bounded c hc.1)
  have sign (c v : M) (hc : P c) (hv : Box L B v) : mark s c v ↔ T c :=
    ⟨fun g => ((lit c v).mp g).1.2,fun g => (lit c v).mpr ⟨⟨hc,g⟩,hv⟩⟩
  refine ⟨p,s,(visit r e).mpr ⟨seen,box⟩,(sign r e seen box).mpr yes,?_⟩
  intro c v m
  obtain ⟨hc,hv⟩ := (visit c v).mp m
  obtain ⟨atoms,neg,arr,univ⟩ := sheet c hc
  have root := sign c v hc hv
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact ⟨fun eq g => (atoms i j).1 eq (root.mp g),
      fun eq g => (atoms i j).2 eq (root.mp g)⟩
  · intro x
    constructor
    · intro eq
      obtain ⟨hx,t⟩ := neg x eq
      exact ⟨(visit x v).mpr ⟨hx,hv⟩,root.trans
        (t.trans (not_congr (sign x v hx hv).symm))⟩
    · intro y eq
      obtain ⟨hx,hy,t⟩ := arr x y eq
      exact ⟨(visit x v).mpr ⟨hx,hv⟩,(visit y v).mpr ⟨hy,hv⟩,
        root.trans (t.trans (imp_congr (sign x v hx hv).symm (sign y v hy hv).symm))⟩
  · intro i y eq
    obtain ⟨hy,t⟩ := univ i y eq
    have small := bounded c hc
    rw [eq] at small
    have hi := lt_trans (leftSmall 4 i y) small
    constructor
    · intro pos x hx _
      obtain ⟨u,changeV,hu⟩ := box_update hv large hi (lt_trans hx hb)
      exact ⟨u,changeV,(visit y u).mpr ⟨hy,hu⟩,
        (sign y u hy hu).mpr (t.mp (root.mp pos))⟩
    · intro no
      obtain ⟨u,changeV,hu⟩ := box_update hv large hi large
      exact ⟨num 1,one,u,changeV,(visit y u).mpr ⟨hy,hu⟩,
        fun pos => no (root.mpr (t.mpr ((sign y u hy hu).mp pos)))⟩

private theorem seenDef (w a p : M) : Definable (Seen w a p) := by
  have db : Definable (bit w) := by unfold bit pair S; definable
  unfold Definable Seen
  repeat' first
    | apply dp_mark
    | apply app₁ db
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_lt
    | apply dp_ex

private theorem hotDef (p s : M) : Definable (Hot p s) := by
  unfold Definable Hot
  repeat' first
    | apply dp_mark
    | apply dt_var
    | apply dt_const
    | apply dp_and
    | apply dp_ex

private theorem insertDef (r : M) {P : M → Prop} (hp : Definable P) :
    Definable (Insert r P) := by
  unfold Insert
  definable

/-- The source is evaluated at the initial assignment. Each quantified
name has an actual finite update in the newly coded diagram. -/
theorem generalizeAt {D : M → Prop} {a : M} (i : M) (one : D (num 1))
    (wf : Formed a) (premise : ValidAt D a) : ValidAt D (binaryCode 4 i a) := by
  intro e legal b
  obtain ⟨w,ha,tree⟩ := wf
  obtain ⟨k,_,big⟩ := larger b
  obtain ⟨p,s,seen,yes,d⟩ := premise e legal k
  let r := binaryCode 4 i a
  have sheet := extend one big d tree ha seen yes i
  let L := S (add e r)
  have he : lt e L := lt_succ.mpr (le_add_right _ _)
  have hr : lt r L := by
    unfold L
    rw [add_comm]
    exact lt_succ.mpr (le_add_right _ _)
  have bounded : ∀ c, Insert r (Seen w a p) c → lt c L := by
    rintro c (rfl|h)
    · exact hr
    · exact lt_trans (lt_of_le_of_lt (lt_succ.mp h.2.1) (rightSmall 4 i a)) hr
  obtain ⟨B,h,oneB⟩ := larger (add e b)
  have heB := lt_of_le_of_lt (le_add_right e b) h
  rw [add_comm] at h
  have hb := lt_of_le_of_lt (le_add_right b e) h
  exact expand (insertDef r (seenDef w a p)) (insertDef r (hotDef p s)) bounded
    sheet one hb oneB (.inl rfl) (.inl rfl) (box_root he heB)

#print axioms generalizeAt
end LTF.LA34
