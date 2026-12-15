import LTF.DESCENT.ReadDefine

namespace LTF.DESCENT.Readout
open LTF.A.Model LTF.TOPQUOT LTF.RULES.LongTrial.Number
open LTF.I.Translate.Internal (high)
variable {M X : Type} [Ops M] [IsPA M] {D : Table M} {L : Kit D.raw} {A : D.Arithmetic}
open LTF.I.Translate LTF.I.Translate.Internal
open LTF.I.Translate.PAInd LTF.I.Translate.Source
namespace Bridge
variable (T : Bridge L A)
variable {a b c d p q k j z : M}

theorem below {d j z : M} (h : Fresh d j z) : le d j := by
  obtain ⟨i,_,l,r⟩ := h
  exact le_of_lt (lt_of_le_of_lt l r)

theorem left (h : le d j) : Fresh d (S (S j)) (high j) :=
  ⟨j,rfl,h,lt_trans (lt_succ_self j) (lt_succ_self _)⟩

theorem right (h : le d j) : Fresh d (S (S j)) (high (S j)) :=
  ⟨S j,rfl,le_of_lt (lt_of_le_of_lt h (lt_succ_self j)),lt_succ_self _⟩


private theorem graphVar (w : World M X) {i l z e x : M} (hx : Gets e i x) :
    Graph w (bin 0 (high l) z) e (add l (S i)) z x := by
  intro g hg
  change w.reads (LTF.H6.Binders.bin 0 (high l) z) g ↔ _
  rw [w.readEq,hg i l x rfl hx]
  exact eq_comm

theorem varRule (i l j z : M) :
    T.TermAt (node 0 i (num 0)) (add l (S i)) j z (bin 0 (high l) z) := by
  refine ⟨BoundedReading.varRule blankLaws i l j z,?_⟩
  intro e he _
  have low := lt_of_lt_of_le (lt_succ_self i) (le_add_left l (S i))
  obtain ⟨x,hx⟩ := get_of_drop he.1 low
  refine ⟨x,he.2 _ low _ hx,?_,?_⟩
  · refine ⟨num 0,?_⟩
    rintro k u _ _ a ⟨t,et,atLen,h⟩
    have eq := World.lengthUnique et he.1
    subst t
    obtain ⟨v,hv⟩ := get_of_drop atLen low
    exact ⟨v,h _ low _ _ hx hv,leaf (x := i) (fun _ => .inr (.inl ⟨rfl,hv⟩))⟩
  · exact graphVar L.world hx

theorem zeroRule (d j z : M) :
    T.TermAt (node 1 (num 0) (num 0)) d j z (emptyAt z) := by
  refine ⟨BoundedReading.zeroRule blankLaws d j z,?_⟩
  intro e _ hz
  refine ⟨A.zero,T.arith.zero,?_,graphZero L.world L.ambient T.arith.empty hz⟩
  refine ⟨A.zero,?_⟩
  intro k u hk hu a _
  exact ⟨num 0,T.zero k u hu hk,leaf (x := num 0) (fun _ => .inl ⟨rfl,rfl⟩)⟩

theorem succRule (h : T.TermAt c d (S j) (high j) p) (z : M) :
    T.TermAt (node 2 c (num 0)) d j z (succAt j z p) := by
  refine ⟨BoundedReading.succRule blankLaws h.1 z,?_⟩
  intro e he hz
  obtain ⟨x,hx,r,g⟩ := h.2 e he ⟨j,rfl,below hz,lt_succ_self _⟩
  refine ⟨A.succ x,T.arith.succ _ hx,?_,graphSucc L.world L.ambient (T.arith.next _ hx) hz g⟩
  apply T.lift (T.join r (T.join (T.above x) (T.above (A.succ x))))
  rintro k u hu ⟨f,l,m⟩ a ha
  obtain ⟨v,hv,r⟩ := f a ha
  exact ⟨S v,T.succ k u hu x l m hx.1 v hv,
    joinSteps r r (fun _ b _ => .inr (.inr ⟨b,.inl ⟨rfl,rfl⟩⟩))⟩

theorem plusRule
    (l : T.TermAt a d (S (S j)) (high j) p) (r : T.TermAt b d (S (S j)) (high (S j)) q)
    (z : M) : T.TermAt (node 3 a b) d j z (opAt B.ArithGraph.addition j z p q) := by
  refine ⟨BoundedReading.plusRule blankLaws l.1 r.1 z,?_⟩
  intro e he hz
  obtain ⟨x,hx,fx,g⟩ := l.2 e he (left (below hz))
  obtain ⟨y,hy,fy,h⟩ := r.2 e he (right (below hz))
  obtain ⟨digit,law⟩ := T.arith.add x y hx hy
  refine ⟨A.add x y,digit,?_,graphOperation L.world B.ArithGraph.addition
    (B.ArithGraph.AddGraph L.world.mem) (fun _ => B.ArithGraph.holds_addition (m := 3) 0 1 2)
    law hz g h⟩
  apply T.lift (T.join (T.join fx fy) (T.join (T.above x)
    (T.join (T.above y) (T.above (A.add x y)))))
  rintro k u hu ⟨⟨sx,sy⟩,ix,iy,iz⟩ a ha
  obtain ⟨v,hv,ev⟩ := sx a ha
  obtain ⟨w,hw,ew⟩ := sy a ha
  exact ⟨add v w,T.plus k u hu x y ix iy iz hx.1 hy.1 v w hv hw,
    joinSteps ev ew (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inl ⟨rfl,rfl⟩⟩⟩))⟩

theorem timesRule
    (l : T.TermAt a d (S (S j)) (high j) p) (r : T.TermAt b d (S (S j)) (high (S j)) q)
    (z : M) : T.TermAt (node 4 a b) d j z (opAt B.ArithGraph.multiplication j z p q) := by
  refine ⟨BoundedReading.timesRule blankLaws l.1 r.1 z,?_⟩
  intro e he hz
  obtain ⟨x,hx,fx,g⟩ := l.2 e he (left (below hz))
  obtain ⟨y,hy,fy,h⟩ := r.2 e he (right (below hz))
  obtain ⟨digit,law⟩ := T.arith.mul x y hx hy
  refine ⟨A.mul x y,digit,?_,graphOperation L.world B.ArithGraph.multiplication
    (B.ArithGraph.MulGraph L.world.mem) (fun _ => B.ArithGraph.holds_multiplication (m := 3) 0 1 2)
    law hz g h⟩
  apply T.lift (T.join (T.join fx fy) (T.join (T.above x)
    (T.join (T.above y) (T.above (A.mul x y)))))
  rintro k u hu ⟨⟨sx,sy⟩,ix,iy,iz⟩ a ha
  obtain ⟨v,hv,ev⟩ := sx a ha
  obtain ⟨w,hw,ew⟩ := sy a ha
  exact ⟨mul v w,T.times k u hu x y ix iy iz hx.1 hy.1 v w hv hw,
    joinSteps ev ew (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inl ⟨rfl,rfl⟩)⟩⟩))⟩

theorem powerRule
    (l : T.TermAt a d (S (S j)) (high j) p) (r : T.TermAt b d (S (S j)) (high (S j)) q)
    (z : M) : T.TermAt (node 5 a b) d j z (opAt B.ArithGraph.exponentiation j z p q) := by
  refine ⟨BoundedReading.powerRule blankLaws l.1 r.1 z,?_⟩
  intro e he hz
  obtain ⟨x,hx,fx,g⟩ := l.2 e he (left (below hz))
  obtain ⟨y,hy,fy,h⟩ := r.2 e he (right (below hz))
  obtain ⟨digit,law⟩ := T.arith.pow x y hx hy
  refine ⟨A.pow x y,digit,?_,graphOperation L.world B.ArithGraph.exponentiation
    (B.ArithGraph.PowGraph L.world.mem) (fun _ => B.ArithGraph.holds_exponentiation (m := 3) 0 1 2)
    law hz g h⟩
  apply T.lift (T.join (T.join fx fy) (T.join (T.above x)
    (T.join (T.above y) (T.above (A.pow x y)))))
  rintro k u hu ⟨⟨sx,sy⟩,ix,iy,iz⟩ a ha
  obtain ⟨v,hv,ev⟩ := sx a ha
  obtain ⟨w,hw,ew⟩ := sy a ha
  exact ⟨pow v w,T.power k u hu x y ix iy iz hx.1 hy.1 v w hv hw,
    joinSteps ev ew (fun _ x y =>
    .inr (.inr ⟨x,.inr ⟨y,.inr (.inr ⟨rfl,rfl⟩)⟩⟩))⟩

#print axioms succRule
#print axioms powerRule
end Bridge
end LTF.DESCENT.Readout
