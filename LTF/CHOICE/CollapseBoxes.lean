import LTF.CHOICE.CollapseLevels

/-! Bounding the new names for all subsets of one low envelope. -/
namespace LTF.CHOICE.Collapse
open LTF.G
variable {X : Type} {r : X → X → Prop} {d i j A B H V : X}

theorem commonAbove (lim : Limit r d) (m : r i d) (n : r j d) :
    ∃ b, r b d ∧ r i b ∧ r j b := by
  rcases lim.1.2.2 i j m n with l|l|l
  · subst j
    obtain ⟨b,mb,e⟩ := lim.2.2 i m
    exact ⟨b,mb,e,e⟩
  · obtain ⟨b,mb,e⟩ := lim.2.2 j n
    exact ⟨b,mb,lim.1.2.1 b mb j e i l,e⟩
  obtain ⟨b,mb,e⟩ := lim.2.2 i m
  exact ⟨b,mb,e,lim.1.2.1 b mb i e j l⟩

theorem Levels.pairBox (h : Levels r d V H) (S : Sets r) (lim : Limit r d)
    (m : r i d) (a : Reads r H i A) (b : r B V) :
    ∃ k R, r k d ∧ Reads r H k R ∧
      ∀ x y, r x A → r y B → ∃ u, r u R ∧ OP r x y u := by
  obtain ⟨j,Y,mj,g,e⟩ := (h.rule _ _ h.atEnd _).mp b
  obtain ⟨t,mt,l,u⟩ := commonAbove lim m mj
  obtain ⟨T,w⟩ := h.total t mt
  obtain ⟨n,mn,tn⟩ := lim.2.2 t mt
  obtain ⟨N,v⟩ := h.total n mn
  obtain ⟨k,mk,nk⟩ := lim.2.2 n mn
  obtain ⟨R,q⟩ := h.total k mk
  have pair {x y p} (mx : r x T) (my : r y T) (o : Double r x y p) : r p N := by
    refine (h.rule _ _ v _).mpr ⟨t,T,tn,w,?_⟩
    intro z mz
    rcases (o z).mp mz with rfl|rfl
    · exact mx
    exact my
  refine ⟨k,R,mk,q,?_⟩
  intro x y mx my
  have hx := h.mono (lim.1.2.1 t mt) l a w x mx
  have hy := h.mono (lim.1.2.1 t mt) u g w y (e y my)
  obtain ⟨p,o⟩ := S.rows.op x y
  refine ⟨p,(h.rule _ _ q _).mpr ⟨n,N,nk,v,?_⟩,o⟩
  obtain ⟨c,f,s,z,op⟩ := o
  intro a' ma
  rcases (op _).mp ma with rfl|rfl
  · exact pair hx hx s
  exact pair hx hy z

end LTF.CHOICE.Collapse

namespace LTF.CHOICE.Poset.Context
open LTF.G LTF.CHOICE.Collapse
variable {X : Type} {r : X → X → Prop} {P : LTF.CHOICE.Poset r} {H : P.Cond → Prop}
  (C : P.Context H) {d i A F V : X}

theorem lowNames (h : Levels r d V F) (S : Sets r) (lim : Limit r d)
    (m : r i d) (a : Reads r F i A) (small : r P.base V) :
    ∃ j B, r j d ∧ Reads r F j B ∧
      ∀ y, (∀ z, C.mem z y → C.Inside A z) → C.Inside B y := by
  obtain ⟨k,R,mk,q,e⟩ := h.pairBox S lim m a small
  obtain ⟨j,mj,l⟩ := lim.2.2 k mk
  obtain ⟨B,b⟩ := h.total j mj
  refine ⟨j,B,mj,b,?_⟩
  intro y u
  obtain ⟨c,s,v⟩ := C.boundName e y u
  exact ⟨c,(h.rule _ _ b _).mpr ⟨k,R,l,q,s⟩,v⟩

#print axioms lowNames
end LTF.CHOICE.Poset.Context
