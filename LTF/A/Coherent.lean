import LTF.A.Entry

/-! Every completed table obeys the bounded evaluation rules. -/
namespace LTF.A.Model
variable {M : Type} [Ops M] [IsPA M] {B s u a x y : M}

theorem Accurate.atomic (t : Accurate B B s u) (ha : lt a B) : Atomic B s u a x y := by
  intro v w hv hw
  constructor
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_eq] at av pos
    refine ⟨av.mpr ⟨v,w,hv,hw,trivial⟩,pos.trans ⟨?_,fun h => ⟨v,w,hv,hw,h⟩⟩⟩
    rintro ⟨v',w',hv',hw',e⟩
    rw [tb_unique hv hv',tb_unique hw hw']
    exact e
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_lt] at av pos
    refine ⟨av.mpr ⟨v,w,hv,hw,trivial⟩,pos.trans ⟨?_,fun h => ⟨v,w,hv,hw,h⟩⟩⟩
    rintro ⟨v',w',hv',hw',e⟩
    rw [tb_unique hv hv',tb_unique hw hw']
    exact e

theorem Accurate.binary (t : Accurate B B s u) (ha : lt a B) : Binary B s u a x y := by
  intro hx hy
  constructor
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_imp] at av pos
    exact ⟨av.mpr ⟨hx,hy,trivial⟩,pos.trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩⟩
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_conj] at av pos
    exact ⟨av.mpr ⟨hx,hy,trivial⟩,pos.trans ⟨fun h => h.2.2,fun h => ⟨hx,hy,h⟩⟩⟩

theorem Accurate.binder (t : Accurate B B s u) (ha : lt a B) : Binder B s u a x y := by
  intro v hv q
  constructor
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_all] at av pos
    refine ⟨av.mpr ⟨v,hv,q,trivial⟩,pos.trans ⟨?_,fun h => ⟨v,hv,q,h⟩⟩⟩
    rintro ⟨v',hv',_,e⟩
    rw [tb_unique hv hv']
    exact e
  · intro hc
    obtain ⟨av,pos⟩ := t _ _ hc hc ha
    rw [entry_ex] at av pos
    refine ⟨av.mpr ⟨v,hv,q,trivial⟩,pos.trans ⟨?_,fun h => ⟨v,hv,q,h⟩⟩⟩
    rintro ⟨v',hv',_,e⟩
    rw [tb_unique hv hv']
    exact e

theorem Accurate.closed (t : Accurate B B s u) : Closed B s u := by
  intro a ha
  refine ⟨?_,fun _ _ _ _ => ⟨t.atomic ha,t.binary ha,t.binder ha⟩⟩
  intro hc
  obtain ⟨av,pos⟩ := t _ _ hc hc ha
  exact ⟨av.mpr (entry_bot.mpr trivial),pos.trans entry_bot⟩

end LTF.A.Model
