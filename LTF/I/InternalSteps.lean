import LTF.I.InternalReading

namespace LTF.I.Translate.Internal
open A.Model Source PAInd
variable {M : Type} [Ops M] [IsPA M] {R : Reading M} {a b c d p q k j z : M}

private theorem below {d j z : M} (h : Fresh d j z) : le d j := by
  obtain ⟨i,_,l,r⟩ := h
  exact le_of_lt (lt_of_le_of_lt l r)

private theorem left (h : le d j) : Fresh d (S (S j)) (high j) :=
  ⟨j,rfl,h,lt_trans (lt_succ_self j) (lt_succ_self _)⟩

private theorem right (h : le d j) : Fresh d (S (S j)) (high (S j)) :=
  ⟨S j,rfl,le_of_lt (lt_of_le_of_lt h (lt_succ_self j)),lt_succ_self _⟩

theorem varRule (L : Laws R) (i l j z : M) :
    Val R (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  intro a ha hz
  obtain ⟨v,hv⟩ := get_of_drop ha
    (lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i)))
  exact ⟨v,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,hv⟩)), L.var l i j z a v ha hz hv⟩

theorem zeroRule (L : Laws R) (d j z : M) :
    Val R (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  intro a ha hz
  exact ⟨num 0,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩), L.zero d j z a ha hz⟩

theorem succRule (L : Laws R) (h : Val R c d (S j) (high j) p) (z : M) :
    Val R (node 2 c (num 0)) d j z (succAt j z p) := by
  intro a ha hz
  obtain ⟨v,hv,g⟩ := h a ha ⟨j,rfl,below hz,lt_succ_self _⟩
  exact ⟨S v,joinSteps hv hv (fun _ u _ => .inr (.inr ⟨u,.inl ⟨rfl,rfl⟩⟩)),
    L.succ d j z a p v ha hz g⟩

theorem plusRule (L : Laws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 3 a b) d j z (opAt B.ArithGraph.addition j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨add v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inl ⟨rfl,rfl⟩⟩⟩)),
    L.plus d j z e p q v w he hz g h⟩

theorem timesRule (L : Laws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 4 a b) d j z (opAt B.ArithGraph.multiplication j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨mul v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inl ⟨rfl,rfl⟩)⟩⟩)),
    L.times d j z e p q v w he hz g h⟩

theorem powerRule (L : Laws R)
    (l : Val R a d (S (S j)) (high j) p) (r : Val R b d (S (S j)) (high (S j)) q)
    (z : M) : Val R (node 5 a b) d j z (opAt B.ArithGraph.exponentiation j z p q) := by
  intro e he hz
  obtain ⟨v,hv,g⟩ := l e he (left (below hz))
  obtain ⟨w,hw,h⟩ := r e he (right (below hz))
  exact ⟨pow v w, joinSteps hv hw (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inr ⟨rfl,rfl⟩)⟩⟩)),
    L.power d j z e p q v w he hz g h⟩

private theorem align {P : Prop} (h : Cell c a P) (g : R.claim p a P) :
    Cell c a (Holds c a) ∧ R.claim p a (Holds c a) := by
  refine ⟨h.canonical,?_⟩
  rw [h.truth]
  exact g

theorem eqRule (L : Laws R)
    (l : Val R a d (S (S d)) (high d) p) (r : Val R b d (S (S d)) (high (S d)) q) :
    Mat R (node 6 a b) d (relationAt 0 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (left (le_refl _))
  obtain ⟨w,hw,h⟩ := r e he (right (le_refl _))
  exact align (eqCell hv hw) (L.eq d e p q v w he g h)

theorem memRule (L : Laws R)
    (l : Val R a d (S (S d)) (high d) p) (r : Val R b d (S (S d)) (high (S d)) q) :
    Mat R (node 7 a b) d (relationAt 1 d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (left (le_refl _))
  obtain ⟨w,hw,h⟩ := r e he (right (le_refl _))
  exact align (ltCell hv hw) (L.mem d e p q v w he g h)

theorem impRule (L : Laws R) (l : Mat R a d p) (r : Mat R b d q) :
    Mat R (node 8 a b) d (bin 3 p q) := by
  intro e he
  obtain ⟨hl,g⟩ := l e he
  obtain ⟨hr,h⟩ := r e he
  exact align (impCell hl hr) (L.imp p q e _ _ g h)

theorem bothRule (L : Laws R) (l : Mat R a d p) (r : Mat R b d q) :
    Mat R (node 9 a b) d (conj p q) := by
  intro e he
  obtain ⟨hl,g⟩ := l e he
  obtain ⟨hr,h⟩ := r e he
  exact align (conjCell hl hr) (L.both p q e _ _ g h)

theorem botRule (L : Laws R) (d : M) :
    Mat R (node 10 (num 0) (num 0)) d (botCode M) :=
  fun e _ => align (Source.bot e) (L.bot e)

theorem allRule (L : Laws R)
    (l : Val R a d (S (S d)) (high (S d)) p) (r : Mat R b (S d) q) :
    Mat R (node 11 a b) d (allAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (right (le_refl _))
  exact align (allCell hv (fun i => (r _ (drops_next i he)).1))
    (L.all d p q e v (fun i => Holds b (pair i e)) he g
      (fun i => (r _ (drops_next i he)).2))

theorem exRule (L : Laws R)
    (l : Val R a d (S (S d)) (high (S d)) p) (r : Mat R b (S d) q) :
    Mat R (node 12 a b) d (exAt d p q) := by
  intro e he
  obtain ⟨v,hv,g⟩ := l e he (right (le_refl _))
  exact align (exCell hv (fun i => (r _ (drops_next i he)).1))
    (L.ex d p q e v (fun i => Holds b (pair i e)) he g
      (fun i => (r _ (drops_next i he)).2))

theorem baseRule (h : Mat R a d p) : Blk R (num 0) a d p := by
  intro e he
  rw [PrefixPA.zero]
  exact (h e he).2

theorem stepRule (L : Laws R) (h : Blk R k a (S d) p) :
    Blk R (S k) a d (wrap d p) := by
  intro e he
  rw [PrefixPA.succ]
  exact L.bind d p e (fun i => PrefixPA.Accept k a (pair i e)) he
    (fun i => h _ (drops_next i he))

theorem resultRule (L : Laws R) (h : Blk R k a (num 0) p) :
    R.closed p ↔ TrueBlock (pair k a) := by
  refine (L.root p _ (h _ (drops_start _))).trans ⟨fun e => ⟨k,a,rfl,e⟩,?_⟩
  rintro ⟨l,b,hb,r⟩
  obtain ⟨rfl,rfl⟩ := pair_inj hb
  exact r

end LTF.I.Translate.Internal
