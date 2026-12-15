import LTF.CHOICE.CollapseSections

/-! At a singular ordinal, short DC suffices. The common branch
is a union in the model, not a sequence assembled outside it. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d K A c a h u : X}

def Cofinal (r : X → X → Prop) (c a d : X) :=
  MapsTo r c a d ∧ ∀ i, r i d → ∃ j b, Reads r c j b ∧ r i b

def BelowDC (r : X → X → Prop) (d : X) := ∀ b, r b d → DC r b

theorem Combined.solution (e : Combined r h u) (ord : Ordinal r d)
    (old : Family r d K A h) (agree : Together r h)
    (cover : ∀ i, r i d → ∃ j f x, Reads r h j f ∧ Reads r f i x) :
    Solution r d K (Reads r A) u := by
  have uniq (i x y) (q : Reads r u i x) (p : Reads r u i y) : x = y := by
    obtain ⟨j,f,m,l⟩ := (e.atKey i x).mp q
    obtain ⟨k,g,n,t⟩ := (e.atKey i y).mp p
    exact agree j k f g m n i x y l t
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p mp
    obtain ⟨j,f,m,l⟩ := (e p).mp mp
    obtain ⟨b,mb,s⟩ := old j f m
    obtain ⟨i,x,mi,op⟩ := s.1.1 p l
    exact ⟨i,x,ord.1 b mb i mi,op⟩
  · intro i mi
    obtain ⟨j,f,x,m,l⟩ := cover i mi
    have hit := (e.atKey i x).mpr ⟨j,f,m,l⟩
    exact ⟨x,hit,fun y q => uniq i y x q hit⟩
  · intro i x q
    obtain ⟨j,f,m,l⟩ := (e.atKey i x).mp q
    obtain ⟨_,_,s⟩ := old j f m
    exact s.1.2.2 i x l
  intro i x q
  obtain ⟨j,f,m,l⟩ := (e.atKey i x).mp q
  obtain ⟨b,mb,s⟩ := old j f m
  obtain ⟨t,hist,ok⟩ := s.2 i x l
  refine ⟨t,hist.change ?_,ok⟩
  intro k mk y
  refine ⟨fun v => (e.atKey k y).mpr ⟨j,f,m,v⟩,?_⟩
  intro v
  have kb := ord.2.1 b mb i (inDomain s.1 l) k mk
  obtain ⟨z,w,_⟩ := s.1.2.1 k kb
  exact uniq k z y ((e.atKey k z).mpr ⟨j,f,m,w⟩) v ▸ w

theorem BelowDC.singular (short : BelowDC r d) (S : Sets r) (ord : Ordinal r d)
    (ma : r a d) (co : Cofinal r c a d) : DC r d := by
  intro K A serial
  obtain ⟨B,h,path⟩ := (short a ma).segments S ord ma co.1 short serial
  obtain ⟨old,agree⟩ := segments S (ord.down ma) co.1 path
  obtain ⟨u,e⟩ := S.combine path.1
  refine ⟨u,e.solution ord old agree ?_⟩
  intro i mi
  obtain ⟨j,b,q,l⟩ := co.2 i mi
  obtain ⟨f,m,_⟩ := path.1.2.1 j (inDomain co.1 q)
  obtain ⟨k,p,sol⟩ := (segmentAt S (ord.down ma) path m).1
  rw [single co.1 q p] at l
  obtain ⟨x,hit,_⟩ := sol.1.2.1 i l
  exact ⟨j,f,x,m,hit⟩

#print axioms BelowDC.singular
end LTF.CHOICE.Collapse
